# sim_pair.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./own_sim_env.bend as SeQ0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./own_sim_test.bend as StQ0
import ./own_sim_end.bend as SnQ0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Book/impl.bend as Bk
import ../../../../../Compiler/Code/impl.bend as Cd
import ../../../../../Compiler/Select/impl.bend as Sl

def get.new(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, p: Sp.Pt, at: SpQ.At(own9, x, p, a), +w: Nt.Wd, +i: Ss.Here) -> {Gv9.State.exp(own9, SsQ.Here.state(own9, i), Sp.Pt.loc(p), Sp.Pt.ls(Sp.Pt.local(p, w, i))) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{+len, _}}}:
      SeQ0.exp.loc(own9, i, n, Nt.Wds.snoc(ls, w), w, (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)))

def again(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +room: Nat, +pt: Sp.Pt, +at: SpQ.At(own9, x, pt, room), +b: Fl.Atom, fits: Ss.T(Fl.Atom.fits(b)), +v: Fl.Val, ev: {Sp.Pt.val(pt, b) == Some{v} : Maybe<&2, Fl.Val>}, +w: Nt.Wd,
  +live: SsQ.Here.live(own9, x, Sp.Pt.h(pt))) -> Hp.Ex(Sv.Ad, a => StQ0.Given(own9, Sp.Pt.local(pt, w, Sp.Pt.h(pt)), b, v, a)):
  StQ0.given.word(own9, Sp.Pt.local(pt, w, Sp.Pt.h(pt)), b, v, SnQ0.atom.word(own9, b, Sp.Pt.local(pt, w, Sp.Pt.h(pt)), x, fine, room, SpQ.at.local(own9, x, 0n, room, pt, at, w, Sp.Pt.h(pt), live, ShQ.after.refl(own9, Sp.Pt.h(pt))), fits, v, ev))

def flag.of(+own9: Ow.Own, q1: Bk.Quan, i: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Gv9.State.exp(own9, SsQ.Here.state(own9, i), e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  t: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, w, Nt.Wd.none{}) == Some{Cd.Quan.is_dead(q1)} : Maybe<&2, Bool>}) -> {Gv9.State.exp(own9, SsQ.Here.state(own9, i), Sl.Exp.flag(e), ls) == Some{Nt.Wd.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}} : Maybe<&2, Nt.Wd>}:
  match q1 i:
    case Bk.Quan.Q0{} Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, Ow.state(own9, m, r, g0), e, ls), Some{w}, g) :
        {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.pair{Bk.Quan.Q0{}}, _, Some{Nt.Wd.none{}}), Some{Nt.Wd.lab{Cd.Name.quan(True{})}}, Some{Nt.Wd.lab{Cd.Name.quan(False{})}}) == Some{Nt.Wd.lab{Cd.Name.quan(True{})}} : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, w, Nt.Wd.none{}), Some{True{}}, t) :
        {Nt.Exp.if.run(_, Some{Nt.Wd.lab{Cd.Name.quan(True{})}}, Some{Nt.Wd.lab{Cd.Name.quan(False{})}}) == Some{Nt.Wd.lab{Cd.Name.quan(True{})}} : Maybe<&2, Nt.Wd>}
      {==}
    case Bk.Quan.Q1{} Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, Ow.state(own9, m, r, g0), e, ls), Some{w}, g) :
        {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.pair{Bk.Quan.Q0{}}, _, Some{Nt.Wd.none{}}), Some{Nt.Wd.lab{Cd.Name.quan(True{})}}, Some{Nt.Wd.lab{Cd.Name.quan(False{})}}) == Some{Nt.Wd.lab{Cd.Name.quan(False{})}} : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, w, Nt.Wd.none{}), Some{False{}}, t) :
        {Nt.Exp.if.run(_, Some{Nt.Wd.lab{Cd.Name.quan(True{})}}, Some{Nt.Wd.lab{Cd.Name.quan(False{})}}) == Some{Nt.Wd.lab{Cd.Name.quan(False{})}} : Maybe<&2, Nt.Wd>}
      {==}
    case Bk.Quan.Q2{} Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, Ow.state(own9, m, r, g0), e, ls), Some{w}, g) :
        {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.pair{Bk.Quan.Q0{}}, _, Some{Nt.Wd.none{}}), Some{Nt.Wd.lab{Cd.Name.quan(True{})}}, Some{Nt.Wd.lab{Cd.Name.quan(False{})}}) == Some{Nt.Wd.lab{Cd.Name.quan(False{})}} : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, w, Nt.Wd.none{}), Some{False{}}, t) :
        {Nt.Exp.if.run(_, Some{Nt.Wd.lab{Cd.Name.quan(True{})}}, Some{Nt.Wd.lab{Cd.Name.quan(False{})}}) == Some{Nt.Wd.lab{Cd.Name.quan(False{})}} : Maybe<&2, Nt.Wd>}
      {==}
