# done_spec.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own_done.py

import Base
import ../../../Native/impl.bend as Nt
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./deep.bend as Dp9
import ../../../Flow/impl.bend as Fl
import ../rel.bend as Re
import ./sim_spec.bend as SsQ
import ../done_spec.bend as Me9
import ../../../Runtime/impl.bend as Rt
import ../sim_val.bend as Sv
import ../../../Flow/spec.bend as Fs
import ./last.bend as Ls

def Here.keeps(+own9: Dp9.Deep(), h: Ss.Here, +m: List<&2, Nt.Wd>, +a: Nat, +k: Nat) -> Data:
  match h:
    case Ss.Here{+m0, _, +g, +new, +old}:
      Gc.And(Ow.Keeps(Dp9.own(own9), m0, new, old, m, new, old), Gc.And({Hp.Mem.words(k, m, a) == Hp.Mem.words(k, m0, a) : List<&2, Nt.Wd>}, Ow.Flats(Dp9.own(own9), m, Hp.Eng.max(g))))

def Here.fields(+own9: Dp9.Deep(), h: Ss.Here, v: Fl.Val, +m: List<&2, Nt.Wd>, a: Nat) -> Data:
  match h v:
    case Ss.Here{_, _, _, +new, +old} Fl.Val.ctor{_, vs}:
      Ow.Holds.list(Dp9.own(own9), Re.Val.tree(vs, True{}), m, new, old, a)
    case _ _:
      Unit

law strict:
  for +own9: Dp9.Deep()
  for +x: Ss.Fix
  for +fine: Ss.Fix.fine(x)
  for +h: Ss.Here
  for +live: SsQ.Here.live(Dp9.own(own9), x, h)
  for +spare: Me9.Here.spare(x, h)
  for +v: Fl.Val
  for +term: Ss.T(Fl.Val.is_term(v))
  for +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))
  for +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool}
  for +w: Nt.Wd
  for +holds: SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), w)
  for +a: Nat
  for +past: Me9.Here.past(h, a)
  for +k: Nat
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(Dp9.own(own9), x, n, Rt.Rt.strict(), [w], h)),
    Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({SsQ.Helper.run(Dp9.own(own9), x, n, Rt.Rt.strict(), [w], h) == Nt.Res.ret{Sv.Val.cell(Me9.Val.strict(v), Rt.Strict.fields(), False{}), SsQ.Here.state(Dp9.own(own9), Me9.Here.with(h, m))} : Nt.Res},
      Gc.And(Here.keeps(own9, h, m, a, k), Here.fields(own9, h, Me9.Val.strict(v), m, Rt.Strict.fields())))))

law byte:
  for +own9: Dp9.Deep()
  for +x: Ss.Fix
  for +fine: Ss.Fix.fine(x)
  for +h: Ss.Here
  for +live: SsQ.Here.live(Dp9.own(own9), x, h)
  for +spare: Me9.Here.spare(x, h)
  for +v: Fl.Val
  for +term: Ss.T(Fl.Val.is_term(v))
  for +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))
  for +w: Nt.Wd
  for +holds: SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), w)
  for +a: Nat
  for +past: Me9.Here.past(h, a)
  for +k: Nat
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Me9.Byte.steps(x), n, SsQ.Helper.run(Dp9.own(own9), x, n, Rt.Rt.byte(), [w], h)),
    Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({SsQ.Helper.run(Dp9.own(own9), x, n, Rt.Rt.byte(), [w], h) == Nt.Res.ret{Me9.Byte.word(Me9.Val.byte(v)), SsQ.Here.state(Dp9.own(own9), Me9.Here.with(h, m))} : Nt.Res}, Here.keeps(own9, h, m, a, k))))

def Here.next(+own9: Dp9.Deep(), h: Ss.Here, z: Gc.Tree) -> Data:
  match h:
    case Ss.Here{+m, r, _, +new, +old}:
      Ow.Holds(Dp9.own(own9), z, m, new, old, Gc.Regs.next(r))

def Ended(+own9: Ls.Lane(), +x: Ss.Fix, t: Fs.Turn, +r: Nt.Res) -> Data:
  match t:
    case Fs.Turn.halt{+out}:
      Hp.Ex(Nt.State, s => Gc.And({r == Nt.Res.ret{Nt.Status.ok(), s} : Nt.Res}, {Nt.State.read(s) == Some{out} : Maybe<&2, List<&2, Word(8n)>>}))
    case Fs.Turn.ask{+req, +k}:
      Hp.Ex(Ss.Here, h => Gc.And({r == Nt.Res.ret{Nt.Status.more(), SsQ.Here.state(Ls.own(own9), h)} : Nt.Res}, Gc.And({Nt.State.read(SsQ.Here.state(Ls.own(own9), h)) == Some{req} : Maybe<&2, List<&2, Word(8n)>>},
        Gc.And(Ls.Here.live(own9, x, h), Gc.And(Here.next(Ls.deep(own9), h, Re.Tree.of(k)), Ss.T(Fl.Val.is_term(k) && Re.Val.is_good(k, Re.Place.value{})))))))
    case Fs.Turn.none{}:
      Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res})
    case _:
      Empty

law ends:
  for +own9: Ls.Lane()
  for +x: Ss.Fix
  for +fine: Ss.Fix.fine(x)
  for +v: Fl.Val
  for +good: Ss.T(Ss.Call.is_good(Ss.Call.done{v}))
  for +h: Ss.Here
  for +live: Ls.Here.tight(own9, x, h)
  for +ws: List<&2, Nt.Wd>
  for +holds: SsQ.Here.all(Ls.own(own9), h, Ss.Call.trees(Ss.Call.done{v}), ws)
  for +asks: Ss.Call.asks(x, Ss.Call.done{v})
  for +o: Ss.Go
  for +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(Ss.Call.done{v})} : Maybe<&2, Nt.Fn>}
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Me9.Done.steps(Ss.Fix.max(x), v), n, Ss.Go.run(n, o, ws, SsQ.Here.state(Ls.own(own9), h), Ss.Fix.fs(x))), Gc.Alt(Me9.Ends.full(x, Ss.Go.run(n, o, ws, SsQ.Here.state(Ls.own(own9), h), Ss.Fix.fs(x))),
    Ended(own9, x, Fs.Val.turn(v), Ss.Go.run(n, o, ws, SsQ.Here.state(Ls.own(own9), h), Ss.Fix.fs(x)))))
