# sim_atoms.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ./own_sim_call.bend as ScQ0
import ./own_sim_end.bend as SnQ0
import ../../../../../Compiler/Select/proofs/own/sim_atoms.bend as Me0
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_atoms.bend as Me9
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ./own_sim_env.bend as SeQ0
import ../../../../../Compiler/Select/proofs/sim_env.bend as Se

def Words(+own9: Ow.Own, +h: Ss.Here, +ls: List<&2, Nt.Wd>, +es: List<&2, Nt.Exp>, +vs: Fl.Val, +ws: List<&2, Nt.Wd>) -> Data:
  Gc.And({Gv9.State.exps(own9, SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, SsQ.Here.all(own9, h, Re.Val.tree(vs, True{}), ws))

def Atoms.word(+own9: Ow.Own, +p: Sp.Pt, +as: List<&2, Fl.Atom>, +vs: Fl.Val) -> Data:
  Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.held{})), Hp.Ex(List<&2, Nt.Wd>, ws => Words(own9, Sp.Pt.h(p), Sp.Pt.ls(p), Sp.Pt.exps(p, as), vs, ws)))

def words.nil(+own9: Ow.Own, +p: Sp.Pt) -> Atoms.word(own9, p, Nil{}, Fl.Val.nil{}):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, Ss.Here{+ms, +r, +g, +new, +old}, +e, +fs}:
      ({==}, (Nil{}, (ScQ0.exps.nil(own9, Ss.Here{ms, r, g, new, old}, ls), Unit{})))

def words.con(+own9: Ow.Own, p: Sp.Pt, +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +u: Fl.Val, +us: Fl.Val, one: SnQ0.Atom.word(own9, p, a, u), more: Atoms.word(own9, p, rest, us)) -> Atoms.word(own9, p, Con{a, rest}, Fl.Val.con{u, us}):
  match p one more:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs} Tuple{Tuple{+w, Tuple{g, holds}}, good} Tuple{goods, Tuple{+ws, Tuple{gs, all}}}:
      (K.and.i(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(us, Re.Place.held{}), good, goods),
        (Con{w, ws}, (ScQ0.exps.con(own9, h, Sl.Atom.exp(env, a), Sl.Atom.exps(env, rest), ls, w, ws, g, gs), Me0.all.con(own9, h, Re.Tree.of(u), Re.Val.tree(us, True{}), w, ws, holds, all))))

def atoms.con(+own9: Ow.Own, +p: Sp.Pt, +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +vs: Fl.Val, i: Me9.Vals.con(Sp.Pt.val(p, a), Fl.Atom.vals(Sp.Pt.e(p), rest), vs),
  one: @+u: Fl.Val -> {Sp.Pt.val(p, a) == Some{u} : Maybe<&2, Fl.Val>} -> SnQ0.Atom.word(own9, p, a, u), more: @+us: Fl.Val -> {Fl.Atom.vals(Sp.Pt.e(p), rest) == Some{us} : Maybe<&2, Fl.Val>} -> Atoms.word(own9, p, rest, us)) -> Atoms.word(own9, p, Con{a, rest}, vs):
  match i:
    case Tuple{+u, Tuple{+us, Tuple{e1, Tuple{e2, e3}}}}:
      %e3 : Atoms.word(own9, p, Con{a, rest}, _)
      words.con(own9, p, a, rest, u, us, one(u, e1), more(us, e2))

def atoms.word(+own9: Ow.Own, as: List<&2, Fl.Atom>, +p: Sp.Pt, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -room: Nat, +at: SpQ.At(own9, x, p, room), +fits: Ss.T(Fl.Atoms.fit(as)), +vs: Fl.Val, e: {Fl.Atom.vals(Sp.Pt.e(p), as) == Some{vs} : Maybe<&2, Fl.Val>}) -> Atoms.word(own9, p, as, vs):
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, e) : Atoms.word(own9, p, Nil{}, _)
      words.nil(own9, p)
    case Con{+a, +rest}:
      atoms.con(own9, p, a, rest, vs, Me9.vals.con(Sp.Pt.val(p, a), Fl.Atom.vals(Sp.Pt.e(p), rest), vs, e),
        +u => e1 => SnQ0.atom.word(own9, a, p, x, fine, room, at, K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit(rest), fits), u, e1),
        +us => e2 => atoms.word(own9, rest, p, x, fine, room, at, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit(rest), fits), us, e2))

def at.new(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, p: Sp.Pt, at: SpQ.At(own9, x, p, a), +w: Nt.Wd, +i: Ss.Here) -> {Gv9.State.exp(own9, SsQ.Here.state(own9, i), Sp.Pt.loc(p), Nt.Wds.snoc(Sp.Pt.ls(p), w)) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{len, _}}}:
      SeQ0.exp.loc(own9, i, m, Nt.Wds.snoc(ls, w), w, (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)))
