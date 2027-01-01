# A call of the program stands at the start of a function
# =======================================================
#
# LEMMA enters: where the lane is at the call c (Prog.calls), N.Enters says so too, or c has no block and Flow is wrong there. For the turn that comes to the next call: Meets.law of ./lanes_meets.bend asks for Enters.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Sm
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/impl.bend as Slt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Link/impl.bend as Lk
import ../../../shared/place.bend as Pl
import ../../Link/proofs/rel.bend as Lr
import ../../../../Shared/proofs/numop.bend as Q
import ./lanes_state.bend as S
import ./lanes_now.bend as N

def At(+ps: Pl.Places, +f: Nt.Fn, +pc: U32) -> Data:
  {N.Place.is(Pl.Places.get(ps, Lk.Fn.key(f), 5), pc) == True{} : Bool}

def Is(+fs: List<&2, Nt.Fn>, +ps: Pl.Places, +pc: U32) -> Data:
  {N.Starts.at(fs, ps, pc) == True{} : Bool}

def head(+ps: Pl.Places, +f: Nt.Fn, +rest: List<&2, Nt.Fn>, +pc: U32, +h: At(ps, f, pc)) -> Is(Con{f, rest}, ps, pc):
  %Equal.sym(Bool, N.Place.is(Pl.Places.get(ps, Lk.Fn.key(f), 5), pc), True{}, h) : {Bool.or(_, N.Starts.at(rest, ps, pc)) == True{} : Bool}
  {==}

def or.right(a: Bool, +b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def tail(+ps: Pl.Places, +f: Nt.Fn, +rest: List<&2, Nt.Fn>, +pc: U32, +h: Is(rest, ps, pc)) -> Is(Con{f, rest}, ps, pc):
  or.right(N.Place.is(Pl.Places.get(ps, Lk.Fn.key(f), 5), pc), N.Starts.at(rest, ps, pc), h)

def up(bs: S.Blocks(), +ps: Pl.Places, +pc: U32, +h: Is(N.Fns(Nil{}), ps, pc)) -> Is(N.Fns(bs), ps, pc):
  match bs:
    case Nil{}:
      h
    case Con{Fl.Block{+f, _, _, _}, +rest}:
      tail(ps, f, N.Fns(rest), pc, up(rest, ps, pc, h))

def L5() -> List<&2, Nt.Fn>:
  [Nt.Fn.rt{Slt.Rt.eval()}, Nt.Fn.rt{Slt.Rt.apply(False{})}, Nt.Fn.rt{Slt.Rt.apply(True{})}, Nt.Fn.rt{Rt.Rt.call(False{})}, Nt.Fn.rt{Rt.Rt.call(True{})}]

def L4() -> List<&2, Nt.Fn>:
  [Nt.Fn.rt{Slt.Rt.apply(False{})}, Nt.Fn.rt{Slt.Rt.apply(True{})}, Nt.Fn.rt{Rt.Rt.call(False{})}, Nt.Fn.rt{Rt.Rt.call(True{})}]

def L3() -> List<&2, Nt.Fn>:
  [Nt.Fn.rt{Slt.Rt.apply(True{})}, Nt.Fn.rt{Rt.Rt.call(False{})}, Nt.Fn.rt{Rt.Rt.call(True{})}]

def L2() -> List<&2, Nt.Fn>:
  [Nt.Fn.rt{Rt.Rt.call(False{})}, Nt.Fn.rt{Rt.Rt.call(True{})}]

def four(+ps: Pl.Places, +pc: U32, +h: Is(L5(), ps, pc)) -> Is(N.Fns(Nil{}), ps, pc):
  tail(ps, Nt.Fn.rt{Slt.Rt.done()}, L5(), pc, h)

def three(+ps: Pl.Places, +pc: U32, +h: Is(L4(), ps, pc)) -> Is(N.Fns(Nil{}), ps, pc):
  four(ps, pc, tail(ps, Nt.Fn.rt{Slt.Rt.eval()}, L4(), pc, h))

def two(+ps: Pl.Places, +pc: U32, +h: Is(L3(), ps, pc)) -> Is(N.Fns(Nil{}), ps, pc):
  three(ps, pc, tail(ps, Nt.Fn.rt{Slt.Rt.apply(False{})}, L3(), pc, h))

def one(+ps: Pl.Places, +pc: U32, +h: Is(L2(), ps, pc)) -> Is(N.Fns(Nil{}), ps, pc):
  two(ps, pc, tail(ps, Nt.Fn.rt{Slt.Rt.apply(True{})}, L2(), pc, h))

def block.if(b: Bool, +bs: S.Blocks(), +ps: Pl.Places, +pc: U32, +f: Nt.Fn, +g: Nt.Fn, +a: At(ps, f, pc), +e: {Nt.Fn.is_eq(g, f) == b : Bool}, +q: Maybe<&2, Fl.Block>, +d: Fl.Block, no: {Maybe.is_some(&2, Fl.Block, Fl.Block.find.if(b, d, _ => q)) == True{} : Bool}, next: @+r: {Maybe.is_some(&2, Fl.Block, q) == True{} : Bool} -> Is(N.Fns(bs), ps, pc)) -> Is(Con{g, N.Fns(bs)}, ps, pc):
  match b:
    case True{}:
      head(ps, g, N.Fns(bs), pc, (%Equal.sym(Nt.Fn, g, f, Sm.fn.eq(g, f, e)) : At(ps, _, pc); a))
    case False{}:
      tail(ps, g, N.Fns(bs), pc, next(no))

def block(bs: S.Blocks(), +ps: Pl.Places, +pc: U32, +f: Nt.Fn, +a: At(ps, f, pc), no: {Maybe.is_some(&2, Fl.Block, Fl.Block.find(bs, f)) == True{} : Bool}) -> Is(N.Fns(bs), ps, pc):
  match bs:
    case Nil{}:
      K.ff(Is(N.Fns(Nil{}), ps, pc), no)
    case Con{Fl.Block{+g, +x, +y, +z}, +rest}:
      block.if(Nt.Fn.is_eq(g, f), rest, ps, pc, f, g, a, {==}, Fl.Block.find(rest, f), Fl.Block{g, x, y, z}, no, +r => block(rest, ps, pc, f, a, r))

# the block is there, or Flow is wrong at the call
def Wrong(+bs: S.Blocks(), +c: Ss.Call) -> Data:
  {Ss.Call.step(bs, c) == Fl.Step.wrong{} : Fl.Step}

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

def found(m: Maybe<&2, Fl.Block>, +w: Fl.Way, +vs: Fl.Val, +fs: S.Frames()) -> Gc.Alt({Maybe.is_some(&2, Fl.Block, m) == True{} : Bool}, {Ss.Block.step(w, m, vs, fs) == Fl.Step.wrong{} : Fl.Step}):
  match m:
    case Some{_}:
      Inl{{==}}
    case None{}:
      Inr{none(w, vs, fs)}

def block.at(+bs: S.Blocks(), +ps: Pl.Places, +pc: U32, +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: S.Frames(), +a: At(ps, f, pc), h: Gc.Alt({Maybe.is_some(&2, Fl.Block, Fl.Block.find(bs, f)) == True{} : Bool}, {Ss.Block.step(w, Fl.Block.find(bs, f), vs, fs) == Fl.Step.wrong{} : Fl.Step})) -> Gc.Alt(Is(N.Fns(bs), ps, pc), Wrong(bs, Ss.Call.block{f, w, vs, fs})):
  match h:
    case Inl{e}:
      Inl{block(bs, ps, pc, f, a, e)}
    case Inr{e}:
      Inr{e}

def fns(+bs: S.Blocks(), +ps: Pl.Places, +pc: U32, c: Ss.Call, +a: At(ps, Ss.Call.fn(c), pc)) -> Gc.Alt(Is(N.Fns(bs), ps, pc), Wrong(bs, c)):
  match c:
    case Ss.Call.done{_}:
      Inl{up(bs, ps, pc, head(ps, Nt.Fn.rt{Slt.Rt.done()}, L5(), pc, a))}
    case Ss.Call.block{+f, +w, +vs, +fs}:
      block.at(bs, ps, pc, f, w, vs, fs, a, found(Fl.Block.find(bs, f), w, vs, fs))
    case Ss.Call.eval{_, _}:
      Inl{up(bs, ps, pc, four(ps, pc, head(ps, Nt.Fn.rt{Slt.Rt.eval()}, L4(), pc, a)))}
    case Ss.Call.apply{False{}, _, _, _}:
      Inl{up(bs, ps, pc, three(ps, pc, head(ps, Nt.Fn.rt{Slt.Rt.apply(False{})}, L3(), pc, a)))}
    case Ss.Call.apply{True{}, _, _, _}:
      Inl{up(bs, ps, pc, two(ps, pc, head(ps, Nt.Fn.rt{Slt.Rt.apply(True{})}, L2(), pc, a)))}
    case Ss.Call.call{False{}, _, _, _, _}:
      Inl{up(bs, ps, pc, one(ps, pc, head(ps, Nt.Fn.rt{Rt.Rt.call(False{})}, [Nt.Fn.rt{Rt.Rt.call(True{})}], pc, a)))}
    case Ss.Call.call{True{}, _, _, _, _}:
      Inl{up(bs, ps, pc, one(ps, pc, tail(ps, Nt.Fn.rt{Rt.Rt.call(False{})}, [Nt.Fn.rt{Rt.Rt.call(True{})}], pc, head(ps, Nt.Fn.rt{Rt.Rt.call(True{})}, Nil{}, pc, a))))}

def starts(n: Lr.Nums, +bs: S.Blocks(), +at: U32, +c: Ss.Call, +p: Lr.Place.at(n, Ss.Call.fn(c), at)) -> Gc.Alt({N.Starts.nums(n, N.Fns(bs), U32.inc(at)) == True{} : Bool}, Wrong(bs, c)):
  match n:
    case Lr.Nums{+ps, _, _}:
      fns(bs, ps, U32.inc(at), c, (%Equal.sym(Maybe<&2, U32>, Pl.Places.get(ps, Lk.Fn.key(Ss.Call.fn(c)), 5), Some{at}, p) : {N.Place.is(_, U32.inc(at)) == True{} : Bool}; Q.eq.same(U32.inc(at))))

# LEMMA
def enters(g: N.Prog, +l: Nat, +c: Ss.Call, +w: Nt.Wd, z: S.Cpu, +v: Mm.Buffers, cs: S.Cells, +s: S.Space, h: N.Prog.calls(g, l, c, w, z, v, cs, s)) -> Gc.Alt({N.Enters(g, z) == True{} : Bool}, Wrong(N.Prog.blocks(g), c)):
  match g z cs h:
    case N.Prog{+bs, +n, +a1, +a2, +a3, +a4} S.Cpu{+pc, _, _, +sp, _} S.Cells{_, _, _, _} Tuple{_, Tuple{+at, Tuple{_, Tuple{Tuple{+e, _}, Tuple{+p, Tuple{+q, _}}}}}}:
      %Equal.sym(U32, sp, 1, e) : Gc.Alt({Bool.and(U32.is_eq(_, 1), N.Starts.nums(n, N.Fns(bs), pc)) == True{} : Bool}, Wrong(bs, c))
      %Equal.sym(U32, pc, U32.inc(at), q) : Gc.Alt({N.Starts.nums(n, N.Fns(bs), _) == True{} : Bool}, Wrong(bs, c))
      starts(n, bs, at, c, p)
