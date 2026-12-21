# compiler: where Cir and the module could disagree
# =================================================
#
# Facts, by evaluation, at the two edges of the simulation:
#
# 1. A byte of output at address 2^32 - 1 (a limit of 65536 pages, next =
#    268435455 and outn = 15): Cir.exec.emit takes it (its check and
#    Cir.room pass), and so does the model's store8 since Wasm.fits takes an
#    end of exactly 2^32 in 65536 pages: the two agree.
# 2. A halt 0 with no output while next's first byte is past the memory (e.g.
#    cell 4097 at byte 65552 in 1 page): the host's check of the output's place
#    fails (trap), and Cir.ended makes the same check, so it gives a trap too:
#    the two agree.

import Base
import ../../Wasm/i32/impl.bend as Wa
import ./impl.bend as Cr

# 1: Cir's check of emit and its room pass at 16 × 268435455 + 15
def gap.emit.cir() -> {Bool.and(U32.is_lt(268435455, 268435456), U32.is_ge(U32.add(Cr.Cir.at(268435455), 15), 15)) == True{} : Bool}:
  {==}

def gap.emit.room() -> {Cr.Cir.room(U32.add(Cr.Cir.at(268435455), 15), 65536, 65536) == Some{65536} : Maybe<&2, U32>}:
  {==}

def gap.emit.at() -> {U32.add(Cr.Cir.at(268435455), 15) == 4294967295 : U32}:
  {==}

# 1: the model's store8 there is inside a memory of 65536 pages
def gap.emit.wasm() -> {Wa.Wasm.inside(65536, 4294967295, 0, 1) == True{} : Bool}:
  {==}

# 2: no book's cells, an input of 65520 bytes from byte 16: alloc gives one
# page, the first cell of the machine is 4096 (exact page boundary 65536)
def gap.halt.pages() -> {Cr.Cir.alloc.pages(0, 65520, 1, 65536) == Some{1} : Maybe<&2, U32>}:
  {==}

def gap.halt.first() -> {Cr.Cir.first(0, U32.add(Cr.Cir.input.at(0), 65520)) == 4096 : U32}:
  {==}

# 2: the host's check of an empty output at 16 × 4097 fails in one page
def gap.halt.wasm() -> {Wa.Wasm.fits(1, Cr.Cir.at(4097), 0) == False{} : Bool}:
  {==}

# 2: and Cir gives a trap for halt{0}
def gap.halt.cir() -> {Cr.Cir.ended(Cr.Cir.Out.halt{0, Cr.Cir.State{[], Cr.Cir.Cells.none{}, 0, 4097, 4097, 0, 1, 65536, [], [], 0}}) ==
  Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}:
  {==}
