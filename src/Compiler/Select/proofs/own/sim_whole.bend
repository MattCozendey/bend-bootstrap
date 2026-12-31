# sim_whole.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../sim_whole.bend as Me9
import ../../../Native/impl.bend as Nt
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./sim_two.bend as SwQ
import ./sim_env.bend as SeQ
import ../../../../Book/impl.bend as Bk
import ../../impl.bend as Sl
import ./sim_pt.bend as SpQ
import ./sim_test.bend as StQ
import ./sim_end.bend as SnQ
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../sim_pt.bend as Sp
import ../sim_val.bend as Sv
import ./sim_heap.bend as ShQ
import ./sim_val.bend as SvQ
import ./sim_call.bend as ScQ
import ./sim_atoms.bend as SaQ
import ./sim_op.bend as SoQ
import ./sim_pair.bend as SqQ
import ./rt_fields.bend as RfQ

def if.run(+own9: Ow.Own, c: Bool, h: Ss.Here, +o: Nt.Test, +e1: Nt.Exp, +e2: Nt.Exp, +a: Nt.Exp, +b: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, t: {Nt.State.test(SsQ.Here.state(own9, h), o, e1, e2, ls) == Some{c} : Maybe<&2, Bool>},
  g: {Nt.State.exp(SsQ.Here.state(own9, h), Me9.Exp.pick(c, a, b), ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.if{o, e1, e2, a, b}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match c h:
    case True{} Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Ow.state(own9, m, r0, g0), o, e1, e2, ls), Some{True{}}, t) : {Nt.Exp.if.run(_, Nt.State.exp(Ow.state(own9, m, r0, g0), a, ls), Nt.State.exp(Ow.state(own9, m, r0, g0), b, ls)) == Some{w} : Maybe<&2, Nt.Wd>}
      g
    case False{} Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Ow.state(own9, m, r0, g0), o, e1, e2, ls), Some{False{}}, t) : {Nt.Exp.if.run(_, Nt.State.exp(Ow.state(own9, m, r0, g0), a, ls), Nt.State.exp(Ow.state(own9, m, r0, g0), b, ls)) == Some{w} : Maybe<&2, Nt.Wd>}
      g

def test.q2(+own9: Ow.Own, +h: Ss.Here, +x: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +c: Bool, g: {Nt.State.exp(SsQ.Here.state(own9, h), x, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  t: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, w, Nt.Wd.none{}) == Some{c} : Maybe<&2, Bool>}) -> {Nt.State.test(SsQ.Here.state(own9, h), Nt.Test.pair{Bk.Quan.Q2{}}, x, Sl.Exp.any(), ls) == Some{c} : Maybe<&2, Bool>}:
  SwQ.test.two(own9, h, Nt.Test.pair{Bk.Quan.Q2{}}, x, Sl.Exp.any(), ls, w, Nt.Wd.none{}, c, g, SeQ.exp.imm(own9, h, Nt.Wd.none{}, ls), t)

def given.next(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +a: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(own9, x, pt, Nat.add(2n, room)), +fits: Ss.T(Fl.Atom.fits(a)),
  +u: Fl.Val, +eu: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +wc: Nt.Wd, +i: Ss.Here, +live: SsQ.Here.live(own9, x, i), +after: SsQ.Here.after(own9, 2n, Sp.Pt.h(pt), i)) -> Hp.Ex(Sv.Ad, l => StQ.Given(own9, Sp.Pt.local(pt, wc, i), a, u, l)):
  +p1 = Sp.Pt.local(pt, wc, i)
  StQ.given.word(own9, p1, a, u, SnQ.atom.word(own9, a, p1, x, fine, room, SpQ.at.local(own9, x, 2n, room, pt, at, wc, i, live, after), fits, u, eu))
