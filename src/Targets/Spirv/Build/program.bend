# The SPIR-V program of a book
# ============================

import Base
import ../tuning.bend as Tune
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Select/proofs/spec.bend as Ss
import ../Machine/impl.bend as Ma
import ../Link/impl.bend as Lk
import ../Link/spec.bend as Ls
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bup
import ./impl.bend as Sb

# Laws of the program (Build and Link)
# ------------------------------------

# w is the SPIR-V program of the book ds with the homes hs and local limit most, for some hs
def Program.of(+n: Nat, +ds: List<&2, Bk.Def>, +most: U32, +w: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, hs =>
    Sigma<&2, &2, Bup.Homes.are_ok(~Tune.limits(), n, ds, hs), _ =>
      {Ls.Source.bytes(Ss.Prog.source(~Tune.layout(), ~Tune.limits(), Bup.Book.prog(~Tune.limits(), n, ds, hs)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}>>

# LAW: a compiled SPIR-V program of the book ds is that of its program with some closed homes hs
law program.prog:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  for +most: U32
  for +w: List<&2, Word(8n)>
  for e: {Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  Program.of(n, ds, most, w)

# LAW: a book has a SPIR-V program of its plain code when it has at most 4,186,111 nodes
law program.plain:
  for +ds: List<&2, Bk.Def>
  for few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(4186111)) == True{} : Bool}
  exs w: List<&2, Word(8n)>
  {Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), Sb.Locals.most()) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}

# LAW: the frames of a plain-code program fit in the pages granted by Spirv.need
law program.plain.frames:
  for +ds: List<&2, Bk.Def>
  for +hs: List<&2, Nt.Home>
  for +hs.ok: Bup.Homes.are_ok(~Tune.limits(), 0n, ds, hs)
  for +L: Nat
  for +m: Word(64n)
  for big: {Nat.is_le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), L)), 16777216n), Nat.mul(960n, Pg.Form.size.defs(ds))), Nat.mul(65536n, Ls.Pages(m))) == True{} : Bool}
  {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(Ss.Prog.source(~Tune.layout(), ~Tune.limits(), Bup.Book.prog(~Tune.limits(), 0n, ds, hs))), 8n)))), Ls.Pages(m)) == True{} : Bool}

# LAW: the program that ends at once with a status is that of Status.source(none)
law program.status:
  for +none: Bool
  {Ls.Source.bytes(Ss.Status.source(~Tune.layout(), none), Sb.Locals.few()) == Some{Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(~Tune.layout()), Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}
