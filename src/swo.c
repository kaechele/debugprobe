/*
 * The MIT License (MIT)
 *
 * Copyright (c) 2024 Debugprobe contributors
 *
 * Permission is hereby granted, free of charge, to any person obtaining a copy
 * of this software and associated documentation files (the "Software"), to deal
 * in the Software without restriction, including without limitation the rights
 * to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
 * copies of the Software, and to permit persons to whom the Software is
 * furnished to do so, subject to the following conditions:
 *
 * The above copyright notice and this permission notice shall be included in
 * all copies or substantial portions of the Software.
 *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
 * FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
 * AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
 * LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
 * OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
 * THE SOFTWARE.
 *
 * ----------------------------------------------------------------------------
 *
 * RP2040/RP2350 SWO (Serial Wire Output) trace capture for CMSIS-DAP.
 *
 * This provides the SWO command handlers that CMSIS-DAP's DAP.c dispatches
 * (SWO_Transport / SWO_Mode / SWO_Baudrate / SWO_Control / SWO_Status /
 * SWO_ExtendedStatus / SWO_Data), implemented against the Pico SDK instead of
 * the ARM CMSIS USART driver model used by the vendored SWO.c.
 *
 * UART (NRZ) trace is captured with a dedicated PIO state machine running an
 * 8x-oversampling UART receiver, with a free-running DMA channel streaming
 * received bytes into a power-of-two ring buffer. Capture progress is derived
 * from the DMA write pointer when the host polls (no per-byte interrupts),
 * mirroring the approach already used by autobaud.c.
 *
 * Manchester encoding and the SWO_STREAM (USB bulk) transport are not
 * implemented; the polled DAP_SWO_Data transport is supported, which is what
 * OpenOCD, pyOCD and Keil use by default.
 */

#include <pico/stdlib.h>
#include <string.h>

#include <hardware/clocks.h>
#include <hardware/dma.h>
#include <hardware/gpio.h>
#include <hardware/pio.h>

#include "DAP_config.h"
#include "DAP.h"
#include "probe_config.h"
#include "autobaud.h"
#include "swo.pio.h"

#if ((SWO_UART != 0) || (SWO_MANCHESTER != 0))

#ifndef PROBE_PIN_SWO
#error "PROBE_PIN_SWO must be defined to build with SWO support"
#endif

/* PIO block used for SWO capture. The SWD probe and autobaud both live on
 * pio0, so use pio1 to avoid contending for instruction memory / state
 * machines. */
#define SWO_PIO pio1

/* The trace ring buffer must be a power of two and naturally aligned so the
 * DMA write-address wrap (ring) lines up with the buffer. */
static uint8_t  trace_buf[SWO_BUFFER_SIZE] __attribute__((aligned(SWO_BUFFER_SIZE)));

/* Monotonic byte counters. index_i counts bytes captured into the ring (kept
 * in sync with the DMA write pointer); index_o counts bytes consumed by the
 * host. Both wrap naturally; (index_i - index_o) is the pending byte count. */
static volatile uint32_t index_i;
static volatile uint32_t index_o;
static uint32_t          last_ring;   /* last DMA write offset within the ring */

static uint8_t  trace_transport;      /* 0 = none, 1 = DAP_SWO_Data */
static uint8_t  trace_mode;           /* DAP_SWO_OFF / DAP_SWO_UART */
static uint8_t  trace_status;         /* DAP_SWO_CAPTURE_ACTIVE | _PAUSED */
static uint8_t  trace_error;          /* DAP_SWO_BUFFER_OVERRUN | _STREAM_ERROR */

static uint32_t cur_baudrate;         /* requested UART baudrate */

#if (TIMESTAMP_CLOCK != 0U)
static volatile struct {
  uint32_t index;
  uint32_t tick;
} trace_ts;
#endif

/* PIO / DMA resources (claimed while a trace mode is active). */
static int      pio_sm     = -1;
static int      pio_offset = -1;
static int      data_chan  = -1;
static int      ctrl_chan  = -1;

/* Control channel reloads this into the data channel's transfer count to keep
 * the ring writer running perpetually. */
static const uint32_t dma_reload_count = SWO_BUFFER_SIZE;

/* Number of address bits that wrap for a SWO_BUFFER_SIZE ring. */
#define SWO_RING_BITS  (__builtin_ctz(SWO_BUFFER_SIZE))

/* Bound on the DMA abort BUSY spin below; a plain register poll, so this is
 * comfortably longer than any legitimate in-flight transfer can take. */
#define SWO_DMA_ABORT_SPIN_LIMIT  100000U


// ---------------------------------------------------------------------------
// Hardware helpers
// ---------------------------------------------------------------------------

// Stop data_chan and ctrl_chan without the unbounded wait in
// dma_channel_abort(). data_chan chains to ctrl_chan, and ctrl_chan reloads
// and re-triggers data_chan on every wrap (see swo_dma_arm()), so the pair
// keeps re-arming each other for as long as either stays enabled. Aborting
// one channel at a time (as dma_channel_abort() does) races that retrigger
// and can spin forever.
//
// Clear each channel's enable bit first, through the non-triggering CTRL
// alias (al1_ctrl) -- writing the CTRL_TRIG alias instead would itself count
// as a trigger. With EN=0 on both channels neither can retrigger the other,
// so the abort+BUSY-wait that follows is bounded for real rather than by
// coincidence. This mirrors the RP2350-E5 errata workaround (disable EN on
// the aborted channel and any chained channels before asserting abort).
static void swo_dma_stop(void) {
  uint32_t abort_mask = 0U;

  if (ctrl_chan >= 0) {
    hw_clear_bits(&dma_hw->ch[ctrl_chan].al1_ctrl, DMA_CH0_CTRL_TRIG_EN_BITS);
    abort_mask |= 1u << (uint)ctrl_chan;
  }
  if (data_chan >= 0) {
    hw_clear_bits(&dma_hw->ch[data_chan].al1_ctrl, DMA_CH0_CTRL_TRIG_EN_BITS);
    abort_mask |= 1u << (uint)data_chan;
  }
  if (abort_mask == 0U) {
    return;
  }

  dma_hw->abort = abort_mask;
  for (uint32_t i = 0; i < SWO_DMA_ABORT_SPIN_LIMIT; i++) {
    uint32_t busy = 0U;
    if (ctrl_chan >= 0) {
      busy |= dma_hw->ch[ctrl_chan].ctrl_trig & DMA_CH0_CTRL_TRIG_BUSY_BITS;
    }
    if (data_chan >= 0) {
      busy |= dma_hw->ch[data_chan].ctrl_trig & DMA_CH0_CTRL_TRIG_BUSY_BITS;
    }
    if (busy == 0U) {
      break;
    }
  }
}

// Compute the PIO clock divider for the requested baudrate (8x oversampling)
// and return the baudrate that will actually be produced.
static uint32_t swo_apply_baudrate(uint32_t baudrate) {
  if (baudrate == 0U) {
    return 0U;
  }
  if (baudrate > SWO_UART_MAX_BAUDRATE) {
    baudrate = SWO_UART_MAX_BAUDRATE;
  }

  float    sys_hz = (float)clock_get_hz(clk_sys);
  float    div    = sys_hz / (8.0f * (float)baudrate);
  if (div < 1.0f) {
    div = 1.0f;
  }
  if (div > 65536.0f) {
    div = 65536.0f;
  }

  if (pio_sm >= 0) {
    pio_sm_set_clkdiv(SWO_PIO, pio_sm, div);
  }

  return (uint32_t)((sys_hz / (8.0f * div)) + 0.5f);
}

// Configure (re)start the free-running DMA ring writer feeding trace_buf.
static void swo_dma_arm(void) {
  // Data channel: PIO RX FIFO byte -> trace_buf, wrapping over the ring.
  dma_channel_config dc = dma_channel_get_default_config(data_chan);
  channel_config_set_transfer_data_size(&dc, DMA_SIZE_8);
  channel_config_set_read_increment(&dc, false);
  channel_config_set_write_increment(&dc, true);
  channel_config_set_dreq(&dc, pio_get_dreq(SWO_PIO, pio_sm, false));
  channel_config_set_chain_to(&dc, ctrl_chan);
  channel_config_set_ring(&dc, true, SWO_RING_BITS);

  // The received byte is left-justified in the FIFO word; read byte 3.
  const volatile void *rxf = (const uint8_t *)&SWO_PIO->rxf[pio_sm] + 3;
  dma_channel_configure(data_chan, &dc, trace_buf, rxf, SWO_BUFFER_SIZE, false);

  // Control channel: reload the data channel's transfer count when it wraps.
  dma_channel_config cc = dma_channel_get_default_config(ctrl_chan);
  channel_config_set_transfer_data_size(&cc, DMA_SIZE_32);
  channel_config_set_read_increment(&cc, false);
  channel_config_set_write_increment(&cc, false);
  dma_channel_configure(ctrl_chan, &cc,
                        &dma_hw->ch[data_chan].al1_transfer_count_trig,
                        &dma_reload_count, 1, false);
}

// Claim PIO + DMA resources and route the SWO pin to the capture state machine.
// Returns true on success.
static bool swo_hw_setup(void) {
  // The SWO pin is shared with the UART bridge RX; stop autobaud so it does
  // not fight us for the pin's function select.
  if (autobaud_running) {
    autobaud_wait_stop();
  }

  pio_sm = pio_claim_unused_sm(SWO_PIO, false);
  if (pio_sm < 0) {
    return false;
  }
  if (!pio_can_add_program(SWO_PIO, &swo_uart_rx_program)) {
    pio_sm_unclaim(SWO_PIO, pio_sm);
    pio_sm = -1;
    return false;
  }
  pio_offset = pio_add_program(SWO_PIO, &swo_uart_rx_program);

  data_chan = dma_claim_unused_channel(false);
  ctrl_chan = dma_claim_unused_channel(false);
  if ((data_chan < 0) || (ctrl_chan < 0)) {
    if (data_chan >= 0) { dma_channel_unclaim(data_chan); data_chan = -1; }
    if (ctrl_chan >= 0) { dma_channel_unclaim(ctrl_chan); ctrl_chan = -1; }
    pio_remove_program(SWO_PIO, &swo_uart_rx_program, pio_offset);
    pio_sm_unclaim(SWO_PIO, pio_sm);
    pio_sm = -1;
    pio_offset = -1;
    return false;
  }

  // Initialise the state machine (takes over the pin's function select) and
  // apply the requested baudrate. Capture stays stopped until SWO_Control.
  float sys_hz = (float)clock_get_hz(clk_sys);
  float div    = (cur_baudrate != 0U)
                   ? (sys_hz / (8.0f * (float)cur_baudrate)) : 1.0f;
  if (div < 1.0f) div = 1.0f;
  swo_uart_rx_program_init(SWO_PIO, pio_sm, pio_offset, PROBE_PIN_SWO, div);

  return true;
}

// Release PIO + DMA resources and hand the SWO pin back to the UART bridge.
static void swo_hw_teardown(void) {
  if (pio_sm >= 0) {
    pio_sm_set_enabled(SWO_PIO, pio_sm, false);
  }
  swo_dma_stop();
  if (data_chan >= 0) {
    dma_channel_unclaim(data_chan);
    data_chan = -1;
  }
  if (ctrl_chan >= 0) {
    dma_channel_unclaim(ctrl_chan);
    ctrl_chan = -1;
  }
  if (pio_offset >= 0) {
    pio_remove_program(SWO_PIO, &swo_uart_rx_program, pio_offset);
    pio_offset = -1;
  }
  if (pio_sm >= 0) {
    pio_sm_unclaim(SWO_PIO, pio_sm);
    pio_sm = -1;
  }

  // The SWO pin doubles as the UART bridge RX on this hardware; restore it.
#if (PROBE_PIN_SWO == PROBE_UART_RX)
  gpio_set_function(PROBE_PIN_SWO, GPIO_FUNC_UART);
#endif
}

// Begin capturing: reset counters, arm the DMA ring and enable the SM.
static void swo_capture_start(void) {
  index_i   = 0U;
  index_o   = 0U;
  last_ring = 0U;
#if (TIMESTAMP_CLOCK != 0U)
  trace_ts.index = 0U;
  trace_ts.tick  = 0U;
#endif

  pio_sm_set_enabled(SWO_PIO, pio_sm, false);
  pio_sm_clear_fifos(SWO_PIO, pio_sm);
  pio_sm_restart(SWO_PIO, pio_sm);
  pio_sm_clkdiv_restart(SWO_PIO, pio_sm);
  pio_sm_exec(SWO_PIO, pio_sm, pio_encode_jmp(pio_offset));

  swo_dma_arm();
  dma_channel_start(data_chan);

  pio_sm_set_enabled(SWO_PIO, pio_sm, true);
}

// Stop capturing but keep the hardware claimed (mode stays selected).
static void swo_capture_stop(void) {
  if (pio_sm >= 0) {
    pio_sm_set_enabled(SWO_PIO, pio_sm, false);
  }
  swo_dma_stop();
}

// Synchronise index_i with the DMA write pointer and flag any overrun.
static void swo_sync(void) {
  if ((data_chan < 0) || !(trace_status & DAP_SWO_CAPTURE_ACTIVE)) {
    return;
  }

  uint32_t wa   = dma_hw->ch[data_chan].write_addr;
  uint32_t ring = (wa - (uint32_t)(uintptr_t)trace_buf) & (SWO_BUFFER_SIZE - 1U);
  uint32_t delta = (ring - last_ring) & (SWO_BUFFER_SIZE - 1U);

  if (delta != 0U) {
    index_i  += delta;
    last_ring = ring;
#if (TIMESTAMP_CLOCK != 0U)
    trace_ts.index = index_i;
    trace_ts.tick  = TIMESTAMP_GET();
#endif
  }

  // More than a full buffer pending means the oldest bytes were overwritten.
  if ((index_i - index_o) > SWO_BUFFER_SIZE) {
    trace_error |= DAP_SWO_BUFFER_OVERRUN;
    index_o = index_i - SWO_BUFFER_SIZE;
  }
}

static uint32_t swo_get_count(void) {
  swo_sync();
  return index_i - index_o;
}

static uint8_t swo_get_status(void) {
  uint8_t status = trace_status | trace_error;
  trace_error = 0U;
  return status;
}


// ---------------------------------------------------------------------------
// CMSIS-DAP SWO command handlers (dispatched from DAP.c)
// ---------------------------------------------------------------------------

// Select the SWO data transport. 0 = none, 1 = read via DAP_SWO_Data.
uint32_t SWO_Transport(const uint8_t *request, uint8_t *response) {
  uint32_t result = 0U;

  if ((trace_status & DAP_SWO_CAPTURE_ACTIVE) == 0U) {
    uint8_t transport = *request;
    if ((transport == 0U) || (transport == 1U)) {
      trace_transport = transport;
      result = 1U;
    }
  }

  *response = result ? DAP_OK : DAP_ERROR;
  return ((1U << 16) | 1U);
}

// Select the SWO capture mode (off / UART / Manchester).
uint32_t SWO_Mode(const uint8_t *request, uint8_t *response) {
  uint8_t  mode = *request;
  uint32_t result;

  // Leaving any active mode releases the hardware first.
  if (trace_mode != DAP_SWO_OFF) {
    swo_capture_stop();
    swo_hw_teardown();
  }

  switch (mode) {
    case DAP_SWO_OFF:
      result = 1U;
      break;
#if (SWO_UART != 0)
    case DAP_SWO_UART:
      result = swo_hw_setup() ? 1U : 0U;
      break;
#endif
    default:
      result = 0U;
      break;
  }

  trace_mode   = result ? mode : DAP_SWO_OFF;
  trace_status = 0U;
  trace_error  = 0U;

  *response = result ? DAP_OK : DAP_ERROR;
  return ((1U << 16) | 1U);
}

// Set the UART baudrate; returns the baudrate actually configured.
uint32_t SWO_Baudrate(const uint8_t *request, uint8_t *response) {
  uint32_t baudrate;

  baudrate = (uint32_t)(*(request + 0) <<  0) |
             (uint32_t)(*(request + 1) <<  8) |
             (uint32_t)(*(request + 2) << 16) |
             (uint32_t)(*(request + 3) << 24);

  if (trace_mode == DAP_SWO_UART) {
    baudrate     = swo_apply_baudrate(baudrate);
    cur_baudrate = baudrate;
  } else {
    baudrate = 0U;
  }

  if (baudrate == 0U) {
    trace_status = 0U;
  }

  *response++ = (uint8_t)(baudrate >>  0);
  *response++ = (uint8_t)(baudrate >>  8);
  *response++ = (uint8_t)(baudrate >> 16);
  *response   = (uint8_t)(baudrate >> 24);

  return ((4U << 16) | 4U);
}

// Start / stop trace capture.
uint32_t SWO_Control(const uint8_t *request, uint8_t *response) {
  uint8_t  active = *request & DAP_SWO_CAPTURE_ACTIVE;
  uint32_t result = 1U;

  if (active != (trace_status & DAP_SWO_CAPTURE_ACTIVE)) {
    if (active) {
      if ((trace_mode == DAP_SWO_OFF) || (pio_sm < 0)) {
        result = 0U;
      } else {
        trace_error = 0U;
        swo_capture_start();
        trace_status = DAP_SWO_CAPTURE_ACTIVE;
      }
    } else {
      swo_sync();              /* account for the last bytes received */
      swo_capture_stop();
      trace_status = 0U;
    }
  }

  *response = result ? DAP_OK : DAP_ERROR;
  return ((1U << 16) | 1U);
}

// Report capture status and the number of pending trace bytes.
uint32_t SWO_Status(uint8_t *response) {
  uint8_t  status = swo_get_status();
  uint32_t count  = swo_get_count();

  *response++ = status;
  *response++ = (uint8_t)(count >>  0);
  *response++ = (uint8_t)(count >>  8);
  *response++ = (uint8_t)(count >> 16);
  *response   = (uint8_t)(count >> 24);

  return (5U);
}

// Extended status: optional status byte, pending count and timestamp.
uint32_t SWO_ExtendedStatus(const uint8_t *request, uint8_t *response) {
  uint8_t  cmd = *request;
  uint32_t num = 0U;

  if (cmd & 0x01U) {
    *response++ = swo_get_status();
    num += 1U;
  }

  if (cmd & 0x02U) {
    uint32_t count = swo_get_count();
    *response++ = (uint8_t)(count >>  0);
    *response++ = (uint8_t)(count >>  8);
    *response++ = (uint8_t)(count >> 16);
    *response++ = (uint8_t)(count >> 24);
    num += 4U;
  }

#if (TIMESTAMP_CLOCK != 0U)
  if (cmd & 0x04U) {
    uint32_t index = trace_ts.index;
    uint32_t tick  = trace_ts.tick;
    *response++ = (uint8_t)(index >>  0);
    *response++ = (uint8_t)(index >>  8);
    *response++ = (uint8_t)(index >> 16);
    *response++ = (uint8_t)(index >> 24);
    *response++ = (uint8_t)(tick  >>  0);
    *response++ = (uint8_t)(tick  >>  8);
    *response++ = (uint8_t)(tick  >> 16);
    *response++ = (uint8_t)(tick  >> 24);
    num += 8U;
  }
#endif

  return ((1U << 16) | num);
}

// Return status, pending count and (for transport 1) up to the requested
// number of trace bytes from the ring buffer.
uint32_t SWO_Data(const uint8_t *request, uint8_t *response) {
  uint8_t  status = swo_get_status();
  uint32_t count  = swo_get_count();

  if (trace_transport == 1U) {
    uint32_t n = (uint32_t)(*(request + 0) << 0) |
                 (uint32_t)(*(request + 1) << 8);
    if (n > (DAP_PACKET_SIZE - 4U)) {
      n = DAP_PACKET_SIZE - 4U;
    }
    if (count > n) {
      count = n;
    }
  } else {
    count = 0U;
  }

  *response++ = status;
  *response++ = (uint8_t)(count >> 0);
  *response++ = (uint8_t)(count >> 8);

  if (trace_transport == 1U) {
    uint32_t index = index_o;
    for (uint32_t n = count; n; n--) {
      *response++ = trace_buf[index++ & (SWO_BUFFER_SIZE - 1U)];
    }
    index_o += count;
  }

  return ((2U << 16) | (3U + count));
}

#endif  /* ((SWO_UART != 0) || (SWO_MANCHESTER != 0)) */
