# sim_whole.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_pt.bend as SpQ
import ./sim_spec.bend as SsQ
import ./sim_test.bend as StQ
import ./sim_end.bend as SnQ
import ../sim_pt.bend as Sp
import ../../../Native/impl.bend as Nt
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../sim_val.bend as Sv
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./sim_heap.bend as ShQ
import ./sim_val.bend as SvQ
import ./sim_env.bend as SeQ
import ./sim_atoms.bend as SaQ
import ./sim_op.bend as SoQ
import ./sim_pair.bend as SqQ
import ./rt_fields.bend as RfQ

def given.next(+own9: Ow.Own, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(own9, x, pt, Nat.add(2n, room)), +fits: Ss.T(Fl.Atom.fits(a)),
  +u: Fl.Val, +eu: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +wc: Nt.Wd, +i: Ss.Here, +live: SsQ.Here.live(own9, x, i), +after: SsQ.Here.after(own9, 2n, Sp.Pt.h(pt), i)) -> Hp.Ex(Sv.Ad, l => StQ.Given(own9, Sp.Pt.local(pt, wc, i), a, u, l)):
  +p1 = Sp.Pt.local(pt, wc, i)
  StQ.given.word(own9, p1, a, u, SnQ.atom.word(own9, a, p1, x, fine, room, SpQ.at.local(own9, x, 2n, room, pt, at, wc, i, live, after), fits, u, eu))
