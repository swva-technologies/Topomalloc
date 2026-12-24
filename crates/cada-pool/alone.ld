/* SPDX-License-Identifier: MIT */
/* Links the core with nothing else. An undefined symbol fails this link, so a
   core that refers to Lean's runtime, its allocator or its reference counter
   does not build. Writable data is refused too: Lean fills a compiled constant
   from a module initialiser, which never runs here. */
SECTIONS
{
  .text : { *(.text .text.*) }
  .rodata : { *(.rodata .rodata.*) }
  .data : { *(.data .data.* .bss .bss.* COMMON) }
  ASSERT(SIZEOF(.data) == 0, "the core has writable data, which only Lean's module initialiser would fill")
}
