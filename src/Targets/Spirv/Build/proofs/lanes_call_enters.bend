# The start of a call is the start of a function of the program
# =============================================================
#
# N.Enters of ./lanes_now.bend looks where the machine is; N.Prog.calls says which call it is at. LEMMA enters: at a call the machine enters, or Flow has no block with this name, and then its run is wrong.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/order.bend as Od
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Sa
import ../../../../Compiler/Select/impl.bend as Slt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/place.bend as Pl
import ../../Model/shared/memory.bend as Mm
import ../../Link/impl.bend as Lk
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_now.bend as N

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def or.l(a: Bool, +b: Bool, h: Yes(a)) -> Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(Yes(b), h)

def or.r(a: Bool, +b: Bool, h: Yes(b)) -> Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def u32.is(+x: U32) -> Yes(U32.is_eq(x, x)):
  %Equal.sym(Cmp, U32.cmp(x, x), EQ{}, Od.u32.refl(x)) : Yes(Cmp.is_eq(_))
  {==}

# the function f starts at pc
def Is(+f: Nt.Fn, +ps: Pl.Places, +pc: U32) -> Bool:
  N.Place.is(Pl.Places.get(ps, Lk.Fn.key(f), 5), pc)

def is.at(+f: Nt.Fn, +ps: Pl.Places, +at: U32, +pc: U32, +h: {Pl.Places.get(ps, Lk.Fn.key(f), 5) == Some{at} : Maybe<&2, U32>}, +e: {pc == U32.inc(at) : U32}) -> Yes(Is(f, ps, pc)):
  %Equal.sym(Maybe<&2, U32>, Pl.Places.get(ps, Lk.Fn.key(f), 5), Some{at}, h) : Yes(N.Place.is(_, pc))
  %Equal.sym(U32, pc, U32.inc(at), e) : Yes(U32.is_eq(_, U32.inc(at)))
  u32.is(U32.inc(at))

# one of the six of the runtime
def Six(+ps: Pl.Places, +pc: U32) -> Bool:
  N.Starts.at(N.Fns(Nil{}), ps, pc)

def six(bs: S.Blocks(), +ps: Pl.Places, +pc: U32, +h: Yes(Six(ps, pc))) -> Yes(N.Starts.at(N.Fns(bs), ps, pc)):
  match bs:
    case Nil{}:
      h
    case Con{Fl.Block{+f, _, _, _}, +rest}:
      or.r(Is(f, ps, pc), N.Starts.at(N.Fns(rest), ps, pc), six(rest, ps, pc, h))

def D() -> Nt.Fn:
  Nt.Fn.rt{Slt.Rt.done()}

def E() -> Nt.Fn:
  Nt.Fn.rt{Slt.Rt.eval()}

def A(+t: Bool) -> Nt.Fn:
  Nt.Fn.rt{Slt.Rt.apply(t)}

def C(+t: Bool) -> Nt.Fn:
  Nt.Fn.rt{Rt.Rt.call(t)}

def Rest(+ps: Pl.Places, +pc: U32, fs: List<&2, Nt.Fn>) -> Bool:
  N.Starts.at(fs, ps, pc)

def done(+ps: Pl.Places, +pc: U32, h: Yes(Is(D(), ps, pc))) -> Yes(Six(ps, pc)):
  or.l(Is(D(), ps, pc), Rest(ps, pc, [E(), A(False{}), A(True{}), C(False{}), C(True{})]), h)

def eval(+ps: Pl.Places, +pc: U32, h: Yes(Is(E(), ps, pc))) -> Yes(Six(ps, pc)):
  or.r(Is(D(), ps, pc), Rest(ps, pc, [E(), A(False{}), A(True{}), C(False{}), C(True{})]), or.l(Is(E(), ps, pc), Rest(ps, pc, [A(False{}), A(True{}), C(False{}), C(True{})]), h))

def two(+ps: Pl.Places, +pc: U32, h: Yes(Rest(ps, pc, [A(False{}), A(True{}), C(False{}), C(True{})]))) -> Yes(Six(ps, pc)):
  or.r(Is(D(), ps, pc), Rest(ps, pc, [E(), A(False{}), A(True{}), C(False{}), C(True{})]), or.r(Is(E(), ps, pc), Rest(ps, pc, [A(False{}), A(True{}), C(False{}), C(True{})]), h))

def apply(t: Bool, +ps: Pl.Places, +pc: U32, h: Yes(Is(A(t), ps, pc))) -> Yes(Six(ps, pc)):
  match t h:
    case False{} h:
      two(ps, pc, or.l(Is(A(False{}), ps, pc), Rest(ps, pc, [A(True{}), C(False{}), C(True{})]), h))
    case True{} h:
      two(ps, pc, or.r(Is(A(False{}), ps, pc), Rest(ps, pc, [A(True{}), C(False{}), C(True{})]), or.l(Is(A(True{}), ps, pc), Rest(ps, pc, [C(False{}), C(True{})]), h)))

def four(+ps: Pl.Places, +pc: U32, h: Yes(Rest(ps, pc, [C(False{}), C(True{})]))) -> Yes(Six(ps, pc)):
  two(ps, pc, or.r(Is(A(False{}), ps, pc), Rest(ps, pc, [A(True{}), C(False{}), C(True{})]), or.r(Is(A(True{}), ps, pc), Rest(ps, pc, [C(False{}), C(True{})]), h)))

def call(t: Bool, +ps: Pl.Places, +pc: U32, h: Yes(Is(C(t), ps, pc))) -> Yes(Six(ps, pc)):
  match t h:
    case False{} h:
      four(ps, pc, or.l(Is(C(False{}), ps, pc), Rest(ps, pc, [C(True{})]), h))
    case True{} h:
      four(ps, pc, or.r(Is(C(False{}), ps, pc), Rest(ps, pc, [C(True{})]), or.l(Is(C(True{}), ps, pc), False{}, h)))

# A block
# -------

def block.if(b: Bool, +g: Nt.Fn, +f: Nt.Fn, +x: Fl.Block, +rest: S.Blocks(), +y: Fl.Block, +ps: Pl.Places, +pc: U32, +e: {Nt.Fn.is_eq(g, f) == b : Bool}, +h: Yes(Is(f, ps, pc)), k: {Fl.Block.find.if(b, x, u => Fl.Block.find(rest, f)) == Some{y} : Maybe<&2, Fl.Block>},
  next: {Fl.Block.find(rest, f) == Some{y} : Maybe<&2, Fl.Block>} -> Yes(N.Starts.at(N.Fns(rest), ps, pc))) -> Yes(Is(g, ps, pc) || N.Starts.at(N.Fns(rest), ps, pc)):
  match b:
    case True{}:
      or.l(Is(g, ps, pc), N.Starts.at(N.Fns(rest), ps, pc), (%Equal.sym(Nt.Fn, g, f, Sa.fn.eq(g, f, e)) : Yes(Is(_, ps, pc)); h))
    case False{}:
      or.r(Is(g, ps, pc), N.Starts.at(N.Fns(rest), ps, pc), next(k))

def block(bs: S.Blocks(), +f: Nt.Fn, +y: Fl.Block, +ps: Pl.Places, +pc: U32, +h: Yes(Is(f, ps, pc)), k: {Fl.Block.find(bs, f) == Some{y} : Maybe<&2, Fl.Block>}) -> Yes(N.Starts.at(N.Fns(bs), ps, pc)):
  match bs:
    case Nil{}:
      K.none.some(Fl.Block, Yes(N.Starts.at(N.Fns(Nil{}), ps, pc)), y, k)
    case Con{Fl.Block{+g, +a, +b, +c}, +rest}:
      block.if(Nt.Fn.is_eq(g, f), g, f, Fl.Block{g, a, b, c}, rest, y, ps, pc, {==}, h, k, k2 => block(rest, f, y, ps, pc, h, k2))

# The call
# --------

def Goal(+bs: S.Blocks(), +d: Ss.Call, +ps: Pl.Places, +pc: U32) -> Data:
  Gc.Alt(Yes(N.Starts.at(N.Fns(bs), ps, pc)), {Ss.Call.step(bs, d) == Fl.Step.wrong{} : Fl.Step})

def none(w: Fl.Way, +vs: Fl.Val, +fs: S.Frames()) -> {Ss.Block.step(w, None{}, vs, fs) == Fl.Step.wrong{} : Fl.Step}:
  match w:
    case Fl.Way.run{}:
      {==}
    case Fl.Way.fun{_}:
      {==}
    case Fl.Way.exp{}:
      {==}
    case Fl.Way.frame{}:
      {==}

def found(m: Maybe<&2, Fl.Block>, +bs: S.Blocks(), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: S.Frames(), +ps: Pl.Places, +pc: U32, +h: Yes(Is(f, ps, pc)), +e: {Fl.Block.find(bs, f) == m : Maybe<&2, Fl.Block>}) -> Goal(bs, Ss.Call.block{f, w, vs, fs}, ps, pc):
  match m:
    case Some{+y}:
      Inl{block(bs, f, y, ps, pc, h, e)}
    case None{}:
      Inr{(%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), None{}, e) : {Ss.Block.step(w, _, vs, fs) == Fl.Step.wrong{} : Fl.Step}; none(w, vs, fs))}

def of.call(d: Ss.Call, +bs: S.Blocks(), +ps: Pl.Places, +pc: U32, +h: Yes(Is(Ss.Call.fn(d), ps, pc))) -> Goal(bs, d, ps, pc):
  match d:
    case Ss.Call.done{_}:
      Inl{six(bs, ps, pc, done(ps, pc, h))}
    case Ss.Call.block{+f, +w, +vs, +fs}:
      found(Fl.Block.find(bs, f), bs, f, w, vs, fs, ps, pc, h, {==})
    case Ss.Call.eval{_, _}:
      Inl{six(bs, ps, pc, eval(ps, pc, h))}
    case Ss.Call.apply{+t, _, _, _}:
      Inl{six(bs, ps, pc, apply(t, ps, pc, h))}
    case Ss.Call.call{+t, _, _, _, _}:
      Inl{six(bs, ps, pc, call(t, ps, pc, h))}

def sp(+sp: U32, +x: Bool, +e: {sp == 1 : U32}, h: Yes(x)) -> Yes(U32.is_eq(sp, 1) && x):
  %Equal.sym(U32, sp, 1, e) : Yes(U32.is_eq(_, 1) && x)
  h

def last(-X: Data, -Y: Data, -Z: Data, h: Gc.Alt(X, Y), f: X -> Z) -> Gc.Alt(Z, Y):
  match h:
    case Inl{x}:
      Inl{f(x)}
    case Inr{y}:
      Inr{y}

# LEMMA
def enters(g: N.Prog, +l: Nat, +d: Ss.Call, +w: Nt.Wd, z: S.Cpu, +u: Mm.Buffers, cs: S.Cells, +s: S.Space, h: N.Prog.calls(g, l, d, w, z, u, cs, s)) -> Gc.Alt(Yes(N.Enters(g, z)), {Ss.Call.step(N.Prog.blocks(g), d) == Fl.Step.wrong{} : Fl.Step}):
  match g z cs h:
    case N.Prog{+bs, Lr.Nums{+ps, _, _}, _, _, _, _} S.Cpu{+pc, _, _, +q, _} S.Cells{_, _, _, _} Tuple{_, Tuple{+at, Tuple{_, Tuple{Tuple{+e, _}, Tuple{+p, Tuple{+i, _}}}}}}:
      last(Yes(N.Starts.at(N.Fns(bs), ps, pc)), {Ss.Call.step(bs, d) == Fl.Step.wrong{} : Fl.Step}, Yes(U32.is_eq(q, 1) && N.Starts.at(N.Fns(bs), ps, pc)), of.call(d, bs, ps, pc, is.at(Ss.Call.fn(d), ps, at, pc, p, i)), x => sp(q, N.Starts.at(N.Fns(bs), ps, pc), e, x))
