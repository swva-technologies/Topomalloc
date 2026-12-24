/* SPDX-License-Identifier: MIT */
/* A program in the RAM of QEMU's `virt` board, which starts at 0x40000000 with
   the device tree. */
ENTRY(entry)
SECTIONS
{
  . = 0x40200000;
  .text : { KEEP(*(.text.entry)) *(.text .text.*) }
  .rodata : { *(.rodata .rodata.*) }
  .data : { *(.data .data.*) }
  .bss (NOLOAD) : { *(.bss .bss.*) }
  .stack (NOLOAD) : ALIGN(16) { . += 0x20000; stack_top = .; }
  /DISCARD/ : { *(.eh_frame*) *(.comment) }
}
