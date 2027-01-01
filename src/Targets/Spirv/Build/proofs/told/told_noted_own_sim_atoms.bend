# own_sim_atoms.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_noted_own_sim_pt.bend as SpQ0Tz
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../lane_tops.bend as Tp
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../../../../../Compiler/Select/proofs/sim_atoms.bend as Me9
import ../../../../../Shared/proofs/kit.bend as K
import ./told_noted_own_sim_end.bend as SnQ0Tz
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/own/sim_atoms.bend as Me0
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ

def at.live(+own9: Ow.Own, +top9: Tp.Top, -x: Ss.Fix, -a: Nat, -pt: Sp.Pt, at: SpQ0Tz.At(own9, top9, x, pt, a)) -> SsQTz.Here.live(own9, x, Sp.Pt.h(pt)):
  match at:
    case Tuple{live, _}:
      live

def at.good(+own9: Ow.Own, +top9: Tp.Top, -x: Ss.Fix, -a: Nat, -pt: Sp.Pt, at: SpQ0Tz.At(own9, top9, x, pt, a)) -> Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})):
  match at:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{ge, _}}}}}}:
      ge

def at.top(+own9: Ow.Own, +top9: Tp.Top, -x: Ss.Fix, -a: Nat, -pt: Sp.Pt, at: SpQ0Tz.At(own9, top9, x, pt, a)) -> Ss.T(SgQ.Frames.good(own9, Sp.Pt.fs(pt))):
  match at:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{gs, _}}}}}}}:
      gs

def at.tight(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +a: Nat, pt: Sp.Pt, at: SpQ0Tz.At(own9, top9, x, pt, a)) -> SsQTz.Here.tight(own9, x, Sp.Pt.h(pt)):
  match pt at:
    case Sp.Pt{_, _, _, _, Ss.Here{_, +r, _, _, _}, _, _} Tuple{live, Tuple{room, _}}:
      (live, Me9.room.of(r, 0n, a, room))

def at.room(+own9: Ow.Own, +top9: Tp.Top, -x: Ss.Fix, a: Nat, +c: Nat, pt: Sp.Pt, at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(a, c)), some: Ss.T(Nat.is_lt(0n, a))) -> Ss.Here.room(Sp.Pt.h(pt), a):
  match a pt at:
    case 1n+(+p) Sp.Pt{_, _, _, _, Ss.Here{_, +r, _, _, _}, _, _} Tuple{_, Tuple{room, _}}:
      Me9.room.of(r, 1n+p, c, room)
    case 0n Sp.Pt{_, _, _, _, +h0, _, _} _:
      K.ff(Ss.Here.room(h0, 0n), some)

def atoms.word(+own9: Ow.Own, +top9: Tp.Top, as: List<&2, Fl.Atom>, +p: Sp.Pt, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -room: Nat, +at: SpQ0Tz.At(own9, top9, x, p, room), +fits: Ss.T(Fl.Atoms.fit(as)), +vs: Fl.Val, e: {Fl.Atom.vals(Sp.Pt.e(p), as) == Some{vs} : Maybe<&2, Fl.Val>}) -> Me0.Atoms.word(own9, p, as, vs):
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, e) : Me0.Atoms.word(own9, p, Nil{}, _)
      Me0.words.nil(own9, p)
    case Con{+a, +rest}:
      Me0.atoms.con(own9, p, a, rest, vs, Me9.vals.con(Sp.Pt.val(p, a), Fl.Atom.vals(Sp.Pt.e(p), rest), vs, e),
        +u => e1 => SnQ0Tz.atom.word(own9, top9, a, p, x, fine, room, at, K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit(rest), fits), u, e1),
        +us => e2 => atoms.word(own9, top9, rest, p, x, fine, room, at, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit(rest), fits), us, e2))

def at.new(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +a: Nat, p: Sp.Pt, at: SpQ0Tz.At(own9, top9, x, p, a), +w: Nt.Wd, +i: Ss.Here) -> {Nt.State.exp(SsQ.Here.state(own9, i), Sp.Pt.loc(p), Nt.Wds.snoc(Sp.Pt.ls(p), w)) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{len, _}}}:
      SeQ.exp.loc(own9, i, m, Nt.Wds.snoc(ls, w), w, (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)))
