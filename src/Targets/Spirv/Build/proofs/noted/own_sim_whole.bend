# sim_whole.bend, for the run that notes the frames that it makes (Compiler/Native/proofs/logged.bend). Made by handover/inside/noted.py

import Base
import ./own_sim_pt.bend as SpQ0
import ./own_sim_end.bend as SnQ0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/own/sim_test.bend as StQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../lane_tops.bend as Tp

def given.next(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +a: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: SpQ0.At(own9, top9, x, pt, Nat.add(2n, room)), +fits: Ss.T(Fl.Atom.fits(a)),
  +u: Fl.Val, +eu: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +wc: Nt.Wd, +i: Ss.Here, +live: SsQ.Here.live(own9, x, i), +after: SsQ.Here.after(own9, 2n, Sp.Pt.h(pt), i)) -> Hp.Ex(Sv.Ad, l => StQ.Given(own9, Sp.Pt.local(pt, wc, i), a, u, l)):
  +p1 = Sp.Pt.local(pt, wc, i)
  StQ.given.word(own9, p1, a, u, SnQ0.atom.word(own9, top9, a, p1, x, fine, room, SpQ0.at.local(own9, top9, x, 2n, room, pt, at, wc, i, live, after), fits, u, eu))
