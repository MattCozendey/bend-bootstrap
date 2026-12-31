# sim_atoms.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_pt.bend as SpQ
import ./sim_spec.bend as SsQ
import ../sim_spec.bend as Ss
import ../sim_pt.bend as Sp
import ../rel.bend as Re
import ../sim_atoms.bend as Me9
import ../../../../Shared/proofs/kit.bend as K
import ./sim_end.bend as SnQ
import ../../../Flow/impl.bend as Fl
import ../../../Native/impl.bend as Nt
import ../sim_env.bend as Se
import ./sim_heap.bend as ShQ
import ./sim_env.bend as SeQ

def at.live(-x: Ss.Fix, -a: Nat, -pt: Sp.Pt, at: SpQ.At(x, pt, a)) -> SsQ.Here.live(x, Sp.Pt.h(pt)):
  match at:
    case Tuple{live, _}:
      live

def at.good(-x: Ss.Fix, -a: Nat, -pt: Sp.Pt, at: SpQ.At(x, pt, a)) -> Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})):
  match at:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{ge, _}}}}}}:
      ge

def at.top(-x: Ss.Fix, -a: Nat, -pt: Sp.Pt, at: SpQ.At(x, pt, a)) -> Ss.T(Re.Frames.are_good(Sp.Pt.fs(pt))):
  match at:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, gs}}}}}}:
      gs

def at.tight(+x: Ss.Fix, +a: Nat, pt: Sp.Pt, at: SpQ.At(x, pt, a)) -> SsQ.Here.tight(x, Sp.Pt.h(pt)):
  match pt at:
    case Sp.Pt{_, _, _, _, Ss.Here{_, +r, _, _, _}, _, _} Tuple{live, Tuple{room, _}}:
      (live, Me9.room.of(r, 0n, a, room))

def at.room(-x: Ss.Fix, a: Nat, +c: Nat, pt: Sp.Pt, at: SpQ.At(x, pt, Nat.add(a, c)), some: Ss.T(Nat.is_lt(0n, a))) -> Ss.Here.room(Sp.Pt.h(pt), a):
  match a pt at:
    case 1n+(+p) Sp.Pt{_, _, _, _, Ss.Here{_, +r, _, _, _}, _, _} Tuple{_, Tuple{room, _}}:
      Me9.room.of(r, 1n+p, c, room)
    case 0n Sp.Pt{_, _, _, _, +h0, _, _} _:
      K.ff(Ss.Here.room(h0, 0n), some)

def atoms.word(as: List<&2, Fl.Atom>, +p: Sp.Pt, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), -room: Nat, +at: SpQ.At(x, p, room), +fits: Ss.T(Fl.Atoms.fit(as)), +vs: Fl.Val, e: {Fl.Atom.vals(Sp.Pt.e(p), as) == Some{vs} : Maybe<&2, Fl.Val>}) -> Me9.Atoms.word(p, as, vs):
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, e) : Me9.Atoms.word(p, Nil{}, _)
      Me9.words.nil(p)
    case Con{+a, +rest}:
      Me9.atoms.con(p, a, rest, vs, Me9.vals.con(Sp.Pt.val(p, a), Fl.Atom.vals(Sp.Pt.e(p), rest), vs, e),
        +u => e1 => SnQ.atom.word(a, p, x, fine, room, at, K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit(rest), fits), u, e1),
        +us => e2 => atoms.word(rest, p, x, fine, room, at, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit(rest), fits), us, e2))

def at.new(+x: Ss.Fix, +a: Nat, p: Sp.Pt, at: SpQ.At(x, p, a), +w: Nt.Wd, +i: Ss.Here) -> {Nt.State.exp(Ss.Here.state(i), Sp.Pt.loc(p), Nt.Wds.snoc(Sp.Pt.ls(p), w)) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{len, _}}}:
      Se.exp.loc(i, m, Nt.Wds.snoc(ls, w), w, (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)))
