# sim_whole.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ./sim_pt.bend as SpQ
import ./sim_end.bend as SnQ
import ../../../Flow/impl.bend as Fl
import ../sim_spec.bend as Ss
import ../sim_test.bend as St
import ../sim_pt.bend as Sp
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../sim_val.bend as Sv
import ./sim_heap.bend as ShQ
import ./sim_env.bend as SeQ
import ./sim_atoms.bend as SaQ
import ./sim_pair.bend as SqQ
import ./rt_fields.bend as RfQ

def given.next(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +a: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(x, pt, Nat.add(2n, room)), +fits: Ss.T(Fl.Atom.fits(a)),
  +u: Fl.Val, +eu: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +wc: Nt.Wd, +i: Ss.Here, +live: SsQ.Here.live(x, i), +after: Ss.Here.after(2n, Sp.Pt.h(pt), i)) -> Hp.Ex(Sv.Ad, l => St.Given(Sp.Pt.local(pt, wc, i), a, u, l)):
  +p1 = Sp.Pt.local(pt, wc, i)
  St.given.word(p1, a, u, SnQ.atom.word(a, p1, x, fine, room, SpQ.at.local(x, 2n, room, pt, at, wc, i, live, after), fits, u, eu))
