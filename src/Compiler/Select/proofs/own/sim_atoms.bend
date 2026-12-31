# sim_atoms.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_pt.bend as SpQ
import ./sim_spec.bend as SsQ
import ../sim_pt.bend as Sp
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../rel.bend as Re
import ../sim_atoms.bend as Me9
import ../../../../Shared/proofs/kit.bend as K
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ./sim_call.bend as ScQ
import ./sim_end.bend as SnQ
import ../../impl.bend as Sl
import ../../../Native/proofs/view.bend as Nv
import ./sim_val.bend as SvQ
import ./sim_env.bend as SeQ
import ../sim_env.bend as Se
import ./sim_heap.bend as ShQ
import ./sim_test.bend as StQ

def at.live(+own9: Ow.Own, -x: Ss.Fix, -a: Nat, -pt: Sp.Pt, at: SpQ.At(own9, x, pt, a)) -> SsQ.Here.live(own9, x, Sp.Pt.h(pt)):
  match at:
    case Tuple{live, _}:
      live

def at.good(+own9: Ow.Own, -x: Ss.Fix, -a: Nat, -pt: Sp.Pt, at: SpQ.At(own9, x, pt, a)) -> Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})):
  match at:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{ge, _}}}}}}:
      ge

def at.top(+own9: Ow.Own, -x: Ss.Fix, -a: Nat, -pt: Sp.Pt, at: SpQ.At(own9, x, pt, a)) -> Ss.T(Re.Frames.are_good(Sp.Pt.fs(pt))):
  match at:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, gs}}}}}}:
      gs

def at.tight(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, pt: Sp.Pt, at: SpQ.At(own9, x, pt, a)) -> SsQ.Here.tight(own9, x, Sp.Pt.h(pt)):
  match pt at:
    case Sp.Pt{_, _, _, _, Ss.Here{_, +r, _, _, _}, _, _} Tuple{live, Tuple{room, _}}:
      (live, Me9.room.of(r, 0n, a, room))

def at.room(+own9: Ow.Own, -x: Ss.Fix, a: Nat, +c: Nat, pt: Sp.Pt, at: SpQ.At(own9, x, pt, Nat.add(a, c)), some: Ss.T(Nat.is_lt(0n, a))) -> Ss.Here.room(Sp.Pt.h(pt), a):
  match a pt at:
    case 1n+(+p) Sp.Pt{_, _, _, _, Ss.Here{_, +r, _, _, _}, _, _} Tuple{_, Tuple{room, _}}:
      Me9.room.of(r, 1n+p, c, room)
    case 0n Sp.Pt{_, _, _, _, +h0, _, _} _:
      K.ff(Ss.Here.room(h0, 0n), some)

def Words(+own9: Ow.Own, +h: Ss.Here, +ls: List<&2, Nt.Wd>, +es: List<&2, Nt.Exp>, +vs: Fl.Val, +ws: List<&2, Nt.Wd>) -> Data:
  Gc.And({Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, SsQ.Here.all(own9, h, Re.Val.tree(vs, True{}), ws))

def Atoms.word(+own9: Ow.Own, +p: Sp.Pt, +as: List<&2, Fl.Atom>, +vs: Fl.Val) -> Data:
  Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.held{})), Hp.Ex(List<&2, Nt.Wd>, ws => Words(own9, Sp.Pt.h(p), Sp.Pt.ls(p), Sp.Pt.exps(p, as), vs, ws)))

def words.nil(+own9: Ow.Own, +p: Sp.Pt) -> Atoms.word(own9, p, Nil{}, Fl.Val.nil{}):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, Ss.Here{+ms, +r, +g, +new, +old}, +e, +fs}:
      ({==}, (Nil{}, (ScQ.exps.nil(own9, Ss.Here{ms, r, g, new, old}, ls), Unit{})))

def all.con(+own9: Ow.Own, h: Ss.Here, +z: Gc.Tree, +zs: Gc.Tree, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, a: SsQ.Here.holds(own9, h, z, w), b: SsQ.Here.all(own9, h, zs, ws)) -> SsQ.Here.all(own9, h, Gc.Tree.con{z, zs}, Con{w, ws}):
  match h:
    case Ss.Here{_, _, _, _, _}:
      (a, b)

def words.con(+own9: Ow.Own, p: Sp.Pt, +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +u: Fl.Val, +us: Fl.Val, one: SnQ.Atom.word(own9, p, a, u), more: Atoms.word(own9, p, rest, us)) -> Atoms.word(own9, p, Con{a, rest}, Fl.Val.con{u, us}):
  match p one more:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs} Tuple{Tuple{+w, Tuple{g, holds}}, good} Tuple{goods, Tuple{+ws, Tuple{gs, all}}}:
      (K.and.i(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(us, Re.Place.held{}), good, goods),
        (Con{w, ws}, (ScQ.exps.con(own9, h, Sl.Atom.exp(env, a), Sl.Atom.exps(env, rest), ls, w, ws, g, gs), all.con(own9, h, Re.Tree.of(u), Re.Val.tree(us, True{}), w, ws, holds, all))))

def atoms.con(+own9: Ow.Own, +p: Sp.Pt, +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +vs: Fl.Val, i: Me9.Vals.con(Sp.Pt.val(p, a), Fl.Atom.vals(Sp.Pt.e(p), rest), vs),
  one: @+u: Fl.Val -> {Sp.Pt.val(p, a) == Some{u} : Maybe<&2, Fl.Val>} -> SnQ.Atom.word(own9, p, a, u), more: @+us: Fl.Val -> {Fl.Atom.vals(Sp.Pt.e(p), rest) == Some{us} : Maybe<&2, Fl.Val>} -> Atoms.word(own9, p, rest, us)) -> Atoms.word(own9, p, Con{a, rest}, vs):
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
        +u => e1 => SnQ.atom.word(own9, a, p, x, fine, room, at, K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit(rest), fits), u, e1),
        +us => e2 => atoms.word(own9, rest, p, x, fine, room, at, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit(rest), fits), us, e2))

def all.length.of(+own9: Ow.Own, vs: Fl.Val, ws: List<&2, Nt.Wd>, +ms: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), all: Ow.Holds.all(own9, Re.Val.tree(vs, True{}), ms, new, old, ws)) -> {Nv.Wds.length(ws) == Fl.Val.length(vs) : Nat}:
  match vs ws all:
    case Fl.Val.con{+a, +b} Con{_, +more} Tuple{_, r}:
      Equal.cong(Nat, Nat, n => 1n+n, Nv.Wds.length(more), Fl.Val.length(b), all.length.of(own9, b, more, ms, new, old, K.and.r(Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.held{}), good), r))
    case Fl.Val.nil{} Nil{} _:
      {==}
    case Fl.Val.con{+a, +b} Nil{} r:
      Empty.absurd({0n == 1n+Fl.Val.length(b) : Nat}, r)
    case Fl.Val.nil{} Con{+w, +more} r:
      Empty.absurd({1n+Nv.Wds.length(more) == 0n : Nat}, r)
    case Fl.Val.lab{+k1} +ws0 _:
      K.ff({Nv.Wds.length(ws0) == Fl.Val.length(Fl.Val.lab{k1}) : Nat}, good)
    case Fl.Val.rfl{} +ws0 _:
      K.ff({Nv.Wds.length(ws0) == Fl.Val.length(Fl.Val.rfl{}) : Nat}, good)
    case Fl.Val.opq{} +ws0 _:
      K.ff({Nv.Wds.length(ws0) == Fl.Val.length(Fl.Val.opq{}) : Nat}, good)
    case Fl.Val.tup{+q1, +a1, +b1} +ws0 _:
      K.ff({Nv.Wds.length(ws0) == Fl.Val.length(Fl.Val.tup{q1, a1, b1}) : Nat}, good)
    case Fl.Val.ctor{+k1, +vs1} +ws0 _:
      K.ff({Nv.Wds.length(ws0) == Fl.Val.length(Fl.Val.ctor{k1, vs1}) : Nat}, good)
    case Fl.Val.nat{+n1} +ws0 _:
      K.ff({Nv.Wds.length(ws0) == Fl.Val.length(Fl.Val.nat{n1}) : Nat}, good)
    case Fl.Val.u32{+u1} +ws0 _:
      K.ff({Nv.Wds.length(ws0) == Fl.Val.length(Fl.Val.u32{u1}) : Nat}, good)
    case Fl.Val.word{+n1, +w1} +ws0 _:
      K.ff({Nv.Wds.length(ws0) == Fl.Val.length(Fl.Val.word{n1, w1}) : Nat}, good)
    case Fl.Val.odd{+k1} +ws0 _:
      K.ff({Nv.Wds.length(ws0) == Fl.Val.length(Fl.Val.odd{k1}) : Nat}, good)
    case Fl.Val.fun{+f1, +vs1} +ws0 _:
      K.ff({Nv.Wds.length(ws0) == Fl.Val.length(Fl.Val.fun{f1, vs1}) : Nat}, good)
    case Fl.Val.exp{+f1, +vs1} +ws0 _:
      K.ff({Nv.Wds.length(ws0) == Fl.Val.length(Fl.Val.exp{f1, vs1}) : Nat}, good)

def all.length(+own9: Ow.Own, h: Ss.Here, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), all: SsQ.Here.all(own9, h, Re.Val.tree(vs, True{}), ws)) -> {Nv.Wds.length(ws) == Fl.Val.length(vs) : Nat}:
  match h:
    case Ss.Here{+ms, _, _, +new, +old}:
      all.length.of(own9, vs, ws, ms, new, old, good, all)

def word.is_data(+own9: Ow.Own, +v: Fl.Val, +w: Nt.Wd, +h: Ss.Here, term: Ss.T(Fl.Val.is_term(v)), good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w)) -> {Nt.Wd.is_data(w) == Fl.Val.is_data(v) : Bool}:
  Me9.word.data.of(v, w, term, good, SvQ.tree.word(own9, Re.Tree.of(v), h, w, Sp.tree.value(v), holds))

def all.data.of(+own9: Ow.Own, vs: Fl.Val, ws: List<&2, Nt.Wd>, +ms: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), all: Ow.Holds.all(own9, Re.Val.tree(vs, True{}), ms, new, old, ws)) ->
  {Nt.Wd.all_data(ws) == Fl.Val.is_data.go(vs, True{}) : Bool}:
  match vs ws all:
    case Fl.Val.con{+a, +b} Con{+w, +more} Tuple{one, rest}:
      Me9.and.eq(Nt.Wd.is_data(w), Fl.Val.is_data(a), Nt.Wd.all_data(more), Fl.Val.is_data.go(b, True{}),
        word.is_data(own9, a, w, Ss.Here{ms, r, g, new, old}, K.and.l(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), K.and.l(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.fields{}), good)),
          K.and.r(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), K.and.l(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.fields{}), good)), one),
        all.data.of(own9, b, more, ms, r, g, new, old, K.and.r(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.fields{}), good), rest))
    case Fl.Val.nil{} Nil{} _:
      {==}
    case Fl.Val.con{+a, +b} Nil{} r0:
      Empty.absurd({True{} == Fl.Val.is_data.go(Fl.Val.con{a, b}, True{}) : Bool}, r0)
    case Fl.Val.nil{} Con{+w, +more} r0:
      Empty.absurd({Nt.Wd.all_data(Con{w, more}) == True{} : Bool}, r0)
    case Fl.Val.lab{+k1} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.lab{k1}, True{}) : Bool}, good)
    case Fl.Val.rfl{} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.rfl{}, True{}) : Bool}, good)
    case Fl.Val.opq{} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.opq{}, True{}) : Bool}, good)
    case Fl.Val.tup{+q1, +a1, +b1} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.tup{q1, a1, b1}, True{}) : Bool}, good)
    case Fl.Val.ctor{+k1, +vs1} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.ctor{k1, vs1}, True{}) : Bool}, good)
    case Fl.Val.nat{+n1} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.nat{n1}, True{}) : Bool}, good)
    case Fl.Val.u32{+u1} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.u32{u1}, True{}) : Bool}, good)
    case Fl.Val.word{+n1, +w1} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.word{n1, w1}, True{}) : Bool}, good)
    case Fl.Val.odd{+k1} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.odd{k1}, True{}) : Bool}, good)
    case Fl.Val.fun{+f1, +vs1} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.fun{f1, vs1}, True{}) : Bool}, good)
    case Fl.Val.exp{+f1, +vs1} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.exp{f1, vs1}, True{}) : Bool}, good)

def all.data(+own9: Ow.Own, h: Ss.Here, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), all: SsQ.Here.all(own9, h, Re.Val.tree(vs, True{}), ws)) -> {Nt.Wd.all_data(ws) == Fl.Val.is_data.go(vs, True{}) : Bool}:
  match h:
    case Ss.Here{+ms, +r, +g, +new, +old}:
      all.data.of(own9, vs, ws, ms, r, g, new, old, good, all)

def at.new(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, p: Sp.Pt, at: SpQ.At(own9, x, p, a), +w: Nt.Wd, +i: Ss.Here) -> {Nt.State.exp(SsQ.Here.state(own9, i), Sp.Pt.loc(p), Nt.Wds.snoc(Sp.Pt.ls(p), w)) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{len, _}}}:
      SeQ.exp.loc(own9, i, m, Nt.Wds.snoc(ls, w), w, (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)))
