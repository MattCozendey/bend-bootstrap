# compiler: full WASM encode/decode round-trip for Codegen
# ========================================================
#
# Combines Codegen/valid.bend (cg.round.of_size) with Codegen/size.bend
# (cg.with.size) to establish the full WASM decode(encode(module)) == Some{module}
# round-trip for Cg.compile(ds).

import Base
import ../../Book/impl.bend as Bk
import ../../Wasm/i32/impl.bend as Wa
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ./impl.bend as C
import ./spec.bend as S
import ./size.bend as Sz
import ./valid.bend as Vd

def cg.round(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool}
) -> {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(),
        S.Result.funcs(C.Cg.compile(ds)), S.Result.cells(C.Cg.compile(ds))))) ==
      Some{Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(),
        S.Result.funcs(C.Cg.compile(ds)), S.Result.cells(C.Cg.compile(ds)))} : Maybe<&2, Wa.Wasm.Module>}:
  Vd.cg.round.of_size(p, ds, rd, small, Sz.cg.with.size(ds))
