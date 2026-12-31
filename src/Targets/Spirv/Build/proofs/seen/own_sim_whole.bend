# sim_whole.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/sim_whole.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./own_sim_two.bend as SwQ0
import ./own_sim_env.bend as SeQ0
import ../../../../../Book/impl.bend as Bk
import ../../../../../Compiler/Select/impl.bend as Sl
import ./own_sim_test.bend as StQ0
import ./own_sim_end.bend as SnQ0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv

def if.run(+own9: Ow.Own, c: Bool, h: Ss.Here, +o: Nt.Test, +e1: Nt.Exp, +e2: Nt.Exp, +a: Nt.Exp, +b: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, t: {Gv9.State.test(own9, SsQ.Here.state(own9, h), o, e1, e2, ls) == Some{c} : Maybe<&2, Bool>},
  g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Me9.Exp.pick(c, a, b), ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.if{o, e1, e2, a, b}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match c h:
    case True{} Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Bool>, Gv9.State.test(own9, Ow.state(own9, m, r0, g0), o, e1, e2, ls), Some{True{}}, t) : {Nt.Exp.if.run(_, Gv9.State.exp(own9, Ow.state(own9, m, r0, g0), a, ls), Gv9.State.exp(own9, Ow.state(own9, m, r0, g0), b, ls)) == Some{w} : Maybe<&2, Nt.Wd>}
      g
    case False{} Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Bool>, Gv9.State.test(own9, Ow.state(own9, m, r0, g0), o, e1, e2, ls), Some{False{}}, t) : {Nt.Exp.if.run(_, Gv9.State.exp(own9, Ow.state(own9, m, r0, g0), a, ls), Gv9.State.exp(own9, Ow.state(own9, m, r0, g0), b, ls)) == Some{w} : Maybe<&2, Nt.Wd>}
      g

def test.q2(+own9: Ow.Own, +h: Ss.Here, +x: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +c: Bool, g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), x, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  t: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, w, Nt.Wd.none{}) == Some{c} : Maybe<&2, Bool>}) -> {Gv9.State.test(own9, SsQ.Here.state(own9, h), Nt.Test.pair{Bk.Quan.Q2{}}, x, Sl.Exp.any(), ls) == Some{c} : Maybe<&2, Bool>}:
  SwQ0.test.two(own9, h, Nt.Test.pair{Bk.Quan.Q2{}}, x, Sl.Exp.any(), ls, w, Nt.Wd.none{}, c, g, SeQ0.exp.imm(own9, h, Nt.Wd.none{}, ls), t)

def given.next(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +a: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(own9, x, pt, Nat.add(2n, room)), +fits: Ss.T(Fl.Atom.fits(a)),
  +u: Fl.Val, +eu: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +wc: Nt.Wd, +i: Ss.Here, +live: SsQ.Here.live(own9, x, i), +after: SsQ.Here.after(own9, 2n, Sp.Pt.h(pt), i)) -> Hp.Ex(Sv.Ad, l => StQ0.Given(own9, Sp.Pt.local(pt, wc, i), a, u, l)):
  +p1 = Sp.Pt.local(pt, wc, i)
  StQ0.given.word(own9, p1, a, u, SnQ0.atom.word(own9, a, p1, x, fine, room, SpQ.at.local(own9, x, 2n, room, pt, at, wc, i, live, after), fits, u, eu))
