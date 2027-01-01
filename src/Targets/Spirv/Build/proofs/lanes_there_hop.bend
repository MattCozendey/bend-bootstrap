# A call from which a lane goes on is there
# =========================================
#
# There of ./lanes_state.bend for the calls of a way in Flow (Hop of ./lanes_meets.bend), and for a call whose block is wrong (Block of ./wrong_near.bend)

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ./lanes_state.bend as S
import ./lanes_meets.bend as Mt
import ./wrong_near.bend as Wn
import ./lanes_there_gives.bend as Gi

def Is.next(t: Fl.Step) -> Bool:
  match t:
    case Fl.Step.next{_}:
      True{}
    case _:
      False{}

def runs(i: Nat, t: Fl.Step, +bs: S.Blocks(), +u: Fl.State, e: {Fl.State.run(i, bs, t) == Fl.Step.next{u} : Fl.Step}) -> {S.Is.stuck(t) == False{} : Bool}:
  match i t:
    case _ Fl.Step.next{_}:
      {==}
    case _ Fl.Step.done{_}:
      {==}
    case _ Fl.Step.wrong{}:
      {==}
    case 0n Fl.Step.stuck{}:
      K.ft({True{} == False{} : Bool}, Equal.sym(Bool, False{}, True{}, Equal.cong(Fl.Step, Bool, r => Is.next(r), Fl.Step.stuck{}, Fl.Step.next{u}, e)))
    case 1n+_ Fl.Step.stuck{}:
      K.ft({True{} == False{} : Bool}, Equal.sym(Bool, False{}, True{}, Equal.cong(Fl.Step, Bool, r => Is.next(r), Fl.Step.stuck{}, Fl.Step.next{u}, e)))

# only the block of a function with its argument can be stuck at its start
def there(c: Ss.Call, +bs: S.Blocks(), e: {S.Is.stuck(Ss.Call.step(bs, c)) == False{} : Bool}) -> S.There(bs, c):
  match c:
    case Ss.Call.block{_, _, _, _}:
      e
    case Ss.Call.done{_}:
      Unit{}
    case Ss.Call.eval{_, _}:
      Unit{}
    case Ss.Call.apply{_, _, _, _}:
      Unit{}
    case Ss.Call.call{_, _, _, _, _}:
      Unit{}

def Is.pass(t: Th.Then) -> Bool:
  match t:
    case Th.Then.pass{_}:
      True{}
    case _:
      False{}

def Is.eval(c: Ss.Call) -> Bool:
  match c:
    case Ss.Call.eval{_, _}:
      True{}
    case _:
      False{}

def passes(c: Ss.Call, +bs: S.Blocks(), +d: Ss.Call, o: Th.Goes.over(c, d)) -> S.There(bs, c):
  match c o:
    case Ss.Call.block{+f, +w, +vs, +fs} Inl{e}:
      K.ft(S.There(bs, Ss.Call.block{f, w, vs, fs}), Equal.sym(Bool, False{}, True{}, Equal.cong(Th.Then, Bool, r => Is.pass(r), Th.Then.none{}, Th.Then.pass{d}, e)))
    case Ss.Call.block{+f, +w, +vs, +fs} Inr{Tuple{+k, Tuple{+v, Tuple{+gs, Tuple{e, _}}}}}:
      K.ft(S.There(bs, Ss.Call.block{f, w, vs, fs}), Equal.sym(Bool, False{}, True{}, Equal.cong(Ss.Call, Bool, r => Is.eval(r), Ss.Call.block{f, w, vs, fs}, Ss.Call.eval{Fl.Val.ctor{k, v}, gs}, e)))
    case Ss.Call.done{_} _:
      Unit{}
    case Ss.Call.eval{_, _} _:
      Unit{}
    case Ss.Call.apply{_, _, _, _} _:
      Unit{}
    case Ss.Call.call{_, _, _, _, _} _:
      Unit{}

# LEMMA
def hop(+bs: S.Blocks(), +c: Ss.Call, +d: Ss.Call, h: Mt.Hop(bs, c, d)) -> S.There(bs, c):
  match h:
    case Inl{Tuple{+i, Tuple{+u, Tuple{Tuple{Tuple{Tuple{e, _}, _}, _}, _}}}}:
      there(c, bs, runs(i, Ss.Call.step(bs, c), bs, u, e))
    case Inr{Tuple{_, o}}:
      passes(c, bs, d, o)

def wrong.at(+x: Ss.Fix, +c: Ss.Call, h: Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Gc.And(Ss.Path(i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), s), {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.wrong{} : Fl.Step})))) -> S.There(Ss.Fix.bs(x), c):
  (+i, (+u, ((e, _), _))) = h
  there(c, Ss.Fix.bs(x), runs(i, Ss.Call.step(Ss.Fix.bs(x), c), Ss.Fix.bs(x), u, e))

# LEMMA
def wrong(+x: Ss.Fix, +c: Ss.Call, h: Wn.Block(x, c)) -> S.There(Ss.Fix.bs(x), c):
  match h:
    case Inl{e}:
      there(c, Ss.Fix.bs(x), (%Equal.sym(Fl.Step, Ss.Call.step(Ss.Fix.bs(x), c), Fl.Step.wrong{}, e) : {S.Is.stuck(_) == False{} : Bool}; {==}))
    case Inr{g}:
      wrong.at(x, c, Wn.block.wrong(x, c, g))
