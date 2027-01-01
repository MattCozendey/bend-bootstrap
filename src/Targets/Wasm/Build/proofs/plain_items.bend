# Build: the homes of a book have the plain objects
# =================================================
#
# With no fuel the optimizer leaves the plain code. So each home that the walk finds has the
# object of the plain blocks of its def, and the parts of the program have at most what
# plain_defs.bend counts.

import Base
import ../../tuning.bend as Tune
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Compiler/Naive/proofs/ghost.bend as Gh
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/plain.bend as Pl
import ../../../../Compiler/Flat/proofs/whole_plain.bend as Wp2
import ../../../../Compiler/Drive/impl.bend as Dr
import ../../../../Compiler/Drive/proofs/call_defs.bend as Cf
import ../../../../Compiler/Drive/proofs/prog_land.bend as A
import ../../../../Compiler/Drive/proofs/prog_part.bend as T
import ../../../../Compiler/Drive/proofs/prog_bare.bend as Pb
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nb
import ../../Link/proofs/object.bend as Oj
import ../../../../Compiler/Build/impl.bend as Bd
import ../spec.bend as Sp
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Build/proofs/whole.bend as Bw
import ./status_code.bend as Sc
import ./status_objs.bend as So
import ../impl.bend as Bui
import ../../../shared/proofs/walk_homes.bend as H
import ../../../shared/proofs/walk_step.bend as S
import ../../../shared/proofs/walk_ends.bend as E
import ../../../shared/proofs/walk_book.bend as Swb
import ./walk_book.bend as Wb
import ./walk_prog.bend as Wp
import ./plain_size.bend as Sz
import ./plain_labs.bend as Lb
import ./plain_names.bend as Na
import ./plain_low.bend as Lw
import ./plain_walk.bend as Wa
import ./plain_defs.bend as De
import ../../Flat/proofs/plain.bend as Pla
import ../../../shared/parts.bend as Pt
import ../../../../Shared/proofs/nums.bend as Nu

# One home
# --------

def Get(+ds: List<&2, Bk.Def>, +k: Wa.Key()) -> Maybe<&2, Bk.Def>:
  Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds))

def plain.is(s: Nt.Side, +ds: List<&2, Bk.Def>, +k: Wa.Key(), +v: Bk.Term, +g: T.Body.at(ds, k, v)) -> {Bp.Def.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds), s, Cf.core(k, v)) == Wa.Blocks(ds, s, Cf.core(k, v)) : List<&2, Fl.Block>}:
  match s:
    case Nt.Side.call{}:
      %Equal.sym(List<&2, Bool>, Dr.Info.ds(T.Info.at(~Tune.limits(), ds, k, v)), Pl.Def.args(Cf.core(k, v)), T.args.same(~Tune.limits(), ds, k, v, g)) : {Fa.Def.call(A.Known.infos(~Tune.limits(), T.Own.at(~Tune.limits(), ds, k, v), T.Names.at(k, v), ds), _, Cf.code(ds, k, v)) == Wa.Blocks(ds, Nt.Side.call{}, Cf.core(k, v)) : List<&2, Fl.Block>}
      %Equal.sym(Cd.Def, Cf.code(ds, k, v), Wp2.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))), T.code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), Cf.core(k, v))) : {Fa.Def.call(A.Known.infos(~Tune.limits(), T.Own.at(~Tune.limits(), ds, k, v), T.Names.at(k, v), ds), Pl.Def.args(Cf.core(k, v)), _) == Wa.Blocks(ds, Nt.Side.call{}, Cf.core(k, v)) : List<&2, Fl.Block>}
      {==}
    case Nt.Side.value{}:
      %Equal.sym(List<&2, Bool>, Dr.Info.ds(T.Info.at(~Tune.limits(), ds, k, v)), Pl.Def.args(Cf.core(k, v)), T.args.same(~Tune.limits(), ds, k, v, g)) : {Fa.Def.value(_, Cf.code(ds, k, v)) == Wa.Blocks(ds, Nt.Side.value{}, Cf.core(k, v)) : List<&2, Fl.Block>}
      %Equal.sym(Cd.Def, Cf.code(ds, k, v), Wp2.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))), T.code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), Cf.core(k, v))) : {Fa.Def.value(Pl.Def.args(Cf.core(k, v)), _) == Wa.Blocks(ds, Nt.Side.value{}, Cf.core(k, v)) : List<&2, Fl.Block>}
      {==}
    case Nt.Side.tree{}:
      %Equal.sym(Cd.Def, Cf.code(ds, k, v), Wp2.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))), T.code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), Cf.core(k, v))) : {Fa.Def.tree(A.Known.infos(~Tune.limits(), None{}, T.Names.at(k, v), ds), _) == Wa.Blocks(ds, Nt.Side.tree{}, Cf.core(k, v)) : List<&2, Fl.Block>}
      {==}

# o is the plain object of the side s of k, whose first def has the body q
def Its.if(q: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +o: Ob.Obj) -> Data:
  match q:
    case Some{+v}:
      K.P2({Get(ds, k) == Some{Cf.core(k, v)} : Maybe<&2, Bk.Def>}, {o == Wa.Obj(ds, s, Cf.core(k, v)) : Ob.Obj})
    case None{}:
      Empty

def Its(+ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +o: Ob.Obj) -> Data:
  Its.if(Gh.bod(El.Book.get(ds, k)), ds, s, k, o)

def its.if(q: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +o: Ob.Obj, +g: {Get(ds, k) == Cf.core.of(q, k) : Maybe<&2, Bk.Def>}, e: {Swb.Def.obj(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, Bd.Known.of(~Tune.limits(), 0n, ds), s, Get(ds, k)) == Some{o} : Maybe<&2, Ob.Obj>}) -> Its.if(q, ds, s, k, o):
  match q:
    case Some{+v}:
      +d = Cf.core(k, v)
      +kn = Bd.Known.of(~Tune.limits(), 0n, ds)
      (g, Equal.trans(Ob.Obj, o, Ob.Obj.of(Sl.Home.funs(~Tune.limits(), Bp.Def.blocks(~Tune.limits(), kn, s, d))), Wa.Obj(ds, s, d), Swb.obj.blocks(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, kn, s, d, o, (%g : {Swb.Def.obj(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, kn, s, _) == Some{o} : Maybe<&2, Ob.Obj>}; e)),
        Equal.cong(List<&2, Fl.Block>, Ob.Obj, bs => Ob.Obj.of(Sl.Home.funs(~Tune.limits(), bs)), Bp.Def.blocks(~Tune.limits(), kn, s, d), Wa.Blocks(ds, s, d), plain.is(s, ds, k, v, g))))
    case None{}:
      K.none.some(Ob.Obj, Empty, o, (%g : {Swb.Def.obj(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, Bd.Known.of(~Tune.limits(), 0n, ds), s, _) == Some{o} : Maybe<&2, Ob.Obj>}; e))

def its(+ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +o: Ob.Obj, e: {Swb.Def.obj(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, Bd.Known.of(~Tune.limits(), 0n, ds), s, Get(ds, k)) == Some{o} : Maybe<&2, Ob.Obj>}) -> Its(ds, s, k, o):
  its.if(Gh.bod(El.Book.get(ds, k)), ds, s, k, o, Cf.get(ds, k), e)

# All homes
# ---------

# each item of qs has the plain object of its home
def All(+ds: List<&2, Bk.Def>, qs: Wa.Qs()) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{H.Item{+s, +k, v}, rest}:
      K.P2(Its(ds, s, k, S.Seen.obj(Ob.Obj, v)), All(ds, rest))

# FACT: so it is for the items of a walk of the book ds
def all(qs: Wa.Qs(), +ds: List<&2, Bk.Def>, -ss: List<&2, Nt.Home>, h: S.Items.ok(Ob.Obj, Bui.Obj.homes, qs, ss, g => Wp.The.obj(0n, ds, g))) -> All(ds, qs):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (e, (_, (_, (_, ok)))) = h
      (its(ds, s, k, S.Seen.obj(Ob.Obj, v), e), all(rest, ds, ss, ok))

# Sums
# ----

def load.if(q: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +o: Ob.Obj, x: Its.if(q, ds, s, k, o)) -> {Nat.is_le(Pla.Obj.load(o), Wa.One(~De.Load, ds, s, Get(ds, k))) == True{} : Bool}:
  match q:
    case Some{+v}:
      (g, i) = x
      %Equal.sym(Maybe<&2, Bk.Def>, Get(ds, k), Some{Cf.core(k, v)}, g) : {Nat.is_le(Pla.Obj.load(o), Wa.One(~De.Load, ds, s, _)) == True{} : Bool}
      %Equal.sym(Ob.Obj, o, Wa.Obj(ds, s, Cf.core(k, v)), i) : {Nat.is_le(Pla.Obj.load(_), De.Load(Cf.core(k, v), Wa.Obj(ds, s, Cf.core(k, v)))) == True{} : Bool}
      K.le.refl(De.Load(Cf.core(k, v), Wa.Obj(ds, s, Cf.core(k, v))))
    case None{}:
      Empty.absurd({Nat.is_le(Pla.Obj.load(o), Wa.One(~De.Load, ds, s, Get(ds, k))) == True{} : Bool}, x)

def load(qs: Wa.Qs(), +ds: List<&2, Bk.Def>, +r: List<&2, Nb.Part>, h: All(ds, qs)) -> {Nat.is_le(Sz.Load(Wb.Items.parts(qs, r)), Nat.add(Wa.Items(~De.Load, ds, qs, Bd.Defs.of(ds)), Sz.Load(r))) == True{} : Bool}:
  match qs:
    case Nil{}:
      K.le.refl(Sz.Load(r))
    case Con{H.Item{+s, +k, +v}, +rest}:
      (x, a) = h
      +o = S.Seen.obj(Ob.Obj, v)
      +p = Sz.Load(Wb.Items.parts(rest, Con{Pt.Part{Nt.Home.def{s, k}, o}, r}))
      +q = Wa.Items(~De.Load, ds, rest, Bd.Defs.of(ds))
      +y = Wa.One(~De.Load, ds, s, Get(ds, k))
      +m = {Pla.Obj.load(o) : Nat}
      Li.lin([p, q, m, Sz.Load(r), y], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{4n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}, {==}, (load(rest, ds, Con{Pt.Part{Nt.Home.def{s, k}, o}, r}, a), (load.if(Gh.bod(El.Book.get(ds, k)), ds, s, k, o, x), {==})))

def funs.if(q: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +o: Ob.Obj, x: Its.if(q, ds, s, k, o)) -> {Nat.is_le(Lk.Obj.count(o), Wa.One(~De.Funs, ds, s, Get(ds, k))) == True{} : Bool}:
  match q:
    case Some{+v}:
      (g, i) = x
      %Equal.sym(Maybe<&2, Bk.Def>, Get(ds, k), Some{Cf.core(k, v)}, g) : {Nat.is_le(Lk.Obj.count(o), Wa.One(~De.Funs, ds, s, _)) == True{} : Bool}
      %Equal.sym(Ob.Obj, o, Wa.Obj(ds, s, Cf.core(k, v)), i) : {Nat.is_le(Lk.Obj.count(_), De.Funs(Cf.core(k, v), Wa.Obj(ds, s, Cf.core(k, v)))) == True{} : Bool}
      K.le.refl(De.Funs(Cf.core(k, v), Wa.Obj(ds, s, Cf.core(k, v))))
    case None{}:
      Empty.absurd({Nat.is_le(Lk.Obj.count(o), Wa.One(~De.Funs, ds, s, Get(ds, k))) == True{} : Bool}, x)

def funs(qs: Wa.Qs(), +ds: List<&2, Bk.Def>, +r: List<&2, Nb.Part>, h: All(ds, qs)) -> {Nat.is_le(Sz.Count(Wb.Items.parts(qs, r)), Nat.add(Wa.Items(~De.Funs, ds, qs, Bd.Defs.of(ds)), Sz.Count(r))) == True{} : Bool}:
  match qs:
    case Nil{}:
      K.le.refl(Sz.Count(r))
    case Con{H.Item{+s, +k, +v}, +rest}:
      (x, a) = h
      +o = S.Seen.obj(Ob.Obj, v)
      +p = Sz.Count(Wb.Items.parts(rest, Con{Pt.Part{Nt.Home.def{s, k}, o}, r}))
      +q = Wa.Items(~De.Funs, ds, rest, Bd.Defs.of(ds))
      +y = Wa.One(~De.Funs, ds, s, Get(ds, k))
      +m = {Lk.Obj.count(o) : Nat}
      Li.lin([p, q, m, Sz.Count(r), y], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{4n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}, {==}, (funs(rest, ds, Con{Pt.Part{Nt.Home.def{s, k}, o}, r}, a), (funs.if(Gh.bod(El.Book.get(ds, k)), ds, s, k, o, x), {==})))

def labs.if(q: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +o: Ob.Obj, x: Its.if(q, ds, s, k, o)) -> {Nat.is_le(Sc.Trie.count(Ob.Place, Lk.Obj.labels(o)), Wa.One(~De.Labs, ds, s, Get(ds, k))) == True{} : Bool}:
  match q:
    case Some{+v}:
      (g, i) = x
      %Equal.sym(Maybe<&2, Bk.Def>, Get(ds, k), Some{Cf.core(k, v)}, g) : {Nat.is_le(Sc.Trie.count(Ob.Place, Lk.Obj.labels(o)), Wa.One(~De.Labs, ds, s, _)) == True{} : Bool}
      %Equal.sym(Ob.Obj, o, Wa.Obj(ds, s, Cf.core(k, v)), i) : {Nat.is_le(Sc.Trie.count(Ob.Place, Lk.Obj.labels(_)), De.Labs(Cf.core(k, v), Wa.Obj(ds, s, Cf.core(k, v)))) == True{} : Bool}
      K.le.refl(De.Labs(Cf.core(k, v), Wa.Obj(ds, s, Cf.core(k, v))))
    case None{}:
      Empty.absurd({Nat.is_le(Sc.Trie.count(Ob.Place, Lk.Obj.labels(o)), Wa.One(~De.Labs, ds, s, Get(ds, k))) == True{} : Bool}, x)

def labs(qs: Wa.Qs(), +ds: List<&2, Bk.Def>, +r: List<&2, Nb.Part>, h: All(ds, qs)) -> {Nat.is_le(Lb.Labs(Wb.Items.parts(qs, r)), Nat.add(Wa.Items(~De.Labs, ds, qs, Bd.Defs.of(ds)), Lb.Labs(r))) == True{} : Bool}:
  match qs:
    case Nil{}:
      K.le.refl(Lb.Labs(r))
    case Con{H.Item{+s, +k, +v}, +rest}:
      (x, a) = h
      +o = S.Seen.obj(Ob.Obj, v)
      +p = Lb.Labs(Wb.Items.parts(rest, Con{Pt.Part{Nt.Home.def{s, k}, o}, r}))
      +q = Wa.Items(~De.Labs, ds, rest, Bd.Defs.of(ds))
      +y = Wa.One(~De.Labs, ds, s, Get(ds, k))
      +m = {Sc.Trie.count(Ob.Place, Lk.Obj.labels(o)) : Nat}
      Li.lin([p, q, m, Lb.Labs(r), y], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{4n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}, {==}, (labs(rest, ds, Con{Pt.Part{Nt.Home.def{s, k}, o}, r}, a), (labs.if(Gh.bod(El.Book.get(ds, k)), ds, s, k, o, x), {==})))

def long.if(q: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +o: Ob.Obj, x: Its.if(q, ds, s, k, o)) -> {Nat.is_le(12n+List.length(&2, Word(8n), k), Wa.One(~De.Long, ds, s, Get(ds, k))) == True{} : Bool}:
  match q:
    case Some{+v}:
      (g, i) = x
      %Equal.sym(Maybe<&2, Bk.Def>, Get(ds, k), Some{Cf.core(k, v)}, g) : {Nat.is_le(12n+List.length(&2, Word(8n), k), Wa.One(~De.Long, ds, s, _)) == True{} : Bool}
      %Equal.sym(Ob.Obj, o, Wa.Obj(ds, s, Cf.core(k, v)), i) : {Nat.is_le(12n+List.length(&2, Word(8n), k), De.Long(Cf.core(k, v), Wa.Obj(ds, s, Cf.core(k, v)))) == True{} : Bool}
      K.le.refl(De.Long(Cf.core(k, v), Wa.Obj(ds, s, Cf.core(k, v))))
    case None{}:
      Empty.absurd({Nat.is_le(12n+List.length(&2, Word(8n), k), Wa.One(~De.Long, ds, s, Get(ds, k))) == True{} : Bool}, x)

def long(qs: Wa.Qs(), +ds: List<&2, Bk.Def>, +r: List<&2, Nb.Part>, h: All(ds, qs)) -> {Nat.is_le(Na.Names(Wb.Items.parts(qs, r)), Nat.add(Wa.Items(~De.Long, ds, qs, Bd.Defs.of(ds)), Na.Names(r))) == True{} : Bool}:
  match qs:
    case Nil{}:
      K.le.refl(Na.Names(r))
    case Con{H.Item{+s, +k, +v}, +rest}:
      (x, a) = h
      +o = S.Seen.obj(Ob.Obj, v)
      +p = Na.Names(Wb.Items.parts(rest, Con{Pt.Part{Nt.Home.def{s, k}, o}, r}))
      +q = Wa.Items(~De.Long, ds, rest, Bd.Defs.of(ds))
      +y = Wa.One(~De.Long, ds, s, Get(ds, k))
      +m = {12n+List.length(&2, Word(8n), k) : Nat}
      Li.lin([p, q, m, Na.Names(r), y], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{4n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}, {==}, (long(rest, ds, Con{Pt.Part{Nt.Home.def{s, k}, o}, r}, a), (long.if(Gh.bod(El.Book.get(ds, k)), ds, s, k, o, x), {==})))

# Types
# -----

# the types of the objects are small
def Lows(ps: List<&2, Nb.Part>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Pt.Part{_, o}, rest}:
      K.P2({So.Bodies.low(Oj.Obj.bs(o), 32768) == True{} : Bool}, Lows(rest))

def low.if(q: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +o: Ob.Obj, x: Its.if(q, ds, s, k, o)) -> {So.Bodies.low(Oj.Obj.bs(o), 32768) == True{} : Bool}:
  match q:
    case Some{+v}:
      (_, i) = x
      %Equal.sym(Ob.Obj, o, Wa.Obj(ds, s, Cf.core(k, v)), i) : {So.Bodies.low(Oj.Obj.bs(_), 32768) == True{} : Bool}
      Lw.obj.low(Wa.Blocks(ds, s, Cf.core(k, v)), Pb.plain.bare.with(Bw.Book.found(ds), s, Nv.Sigs.of(ds), Wa.Tab(s, ds, k, v), Cf.core(k, v)))
    case None{}:
      Empty.absurd({So.Bodies.low(Oj.Obj.bs(o), 32768) == True{} : Bool}, x)

def lows(qs: Wa.Qs(), +ds: List<&2, Bk.Def>, +r: List<&2, Nb.Part>, h: All(ds, qs), l: Lows(r)) -> Lows(Wb.Items.parts(qs, r)):
  match qs:
    case Nil{}:
      l
    case Con{H.Item{+s, +k, +v}, +rest}:
      (x, a) = h
      lows(rest, ds, Con{Pt.Part{Nt.Home.def{s, k}, S.Seen.obj(Ob.Obj, v)}, r}, a, (low.if(Gh.bod(El.Book.get(ds, k)), ds, s, k, S.Seen.obj(Ob.Obj, v), x), l))

# each home is that of a def
def defs(qs: Wa.Qs(), +r: List<&2, Nb.Part>, d: Na.Defs(r)) -> Na.Defs(Wb.Items.parts(qs, r)):
  match qs:
    case Nil{}:
      d
    case Con{H.Item{+s, +k, +v}, +rest}:
      defs(rest, Con{Pt.Part{Nt.Home.def{s, k}, S.Seen.obj(Ob.Obj, v)}, r}, ({==}, d))

# The program
# -----------

# what the parts ps have, against the nodes of the book ds
def Fit(+ds: List<&2, Bk.Def>, +ps: List<&2, Nb.Part>) -> Data:
  +n = Pg.Form.size.defs(ds)
  K.P2({Nat.is_le(Sz.Load(ps), Nat.mul(Nu.n64(), n)) == True{} : Bool}, K.P2({Nat.is_le(Nat.mul(2n, Sz.Count(ps)), n) == True{} : Bool}, K.P2({Nat.is_le(Nat.mul(4n, Lb.Labs(ps)), n) == True{} : Bool}, K.P2({Nat.is_le(Na.Names(ps), Nat.mul(2n, n)) == True{} : Bool}, K.P2(Lows(ps), Na.Defs(ps))))))

# FACT: the parts of a walk of the book
def fit(+ds: List<&2, Bk.Def>, +qs: Wa.Qs(), +o: E.Once(Ob.Obj, qs), +a: All(ds, qs)) -> Fit(ds, Wb.Items.parts(qs, Nil{})):
  +n = Pg.Form.size.defs(ds)
  +ps = Wb.Items.parts(qs, Nil{})
  +t = Bd.Defs.of(ds)
  (Li.lin([Sz.Load(ps), Wa.Items(~De.Load, ds, qs, t), Wa.Defs(~De.Load, ds, ds), n], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{Nu.n64(), Li.Ex.v{3n}}}], Li.Ex.v{0n}, Li.Ex.mul{Nu.n64(), Li.Ex.v{3n}}, {==}, (load(qs, ds, Nil{}, a), (Wa.book(~De.Load, ds, ds, qs, o), (De.load.all(ds, ds), {==})))),
    (Li.lin([Sz.Count(ps), Wa.Items(~De.Funs, ds, qs, t), Wa.Defs(~De.Funs, ds, ds), n], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Hy{2n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{3n}}], Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{3n}, {==}, (funs(qs, ds, Nil{}, a), (Wa.book(~De.Funs, ds, ds, qs, o), (De.funs.all(ds, ds), {==})))),
      (Li.lin([Lb.Labs(ps), Wa.Items(~De.Labs, ds, qs, t), Wa.Defs(~De.Labs, ds, ds), n], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Hy{4n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.v{3n}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{3n}, {==}, (labs(qs, ds, Nil{}, a), (Wa.book(~De.Labs, ds, ds, qs, o), (De.labs.all(ds, ds), {==})))),
        (Li.lin([Na.Names(ps), Wa.Items(~De.Long, ds, qs, t), Wa.Defs(~De.Long, ds, ds), n], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}], Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{3n}}, {==}, (long(qs, ds, Nil{}, a), (Wa.book(~De.Long, ds, ds, qs, o), (De.long.all(ds, ds), {==})))),
          (lows(qs, ds, Nil{}, a, Unit{}), defs(qs, Nil{}, Unit{}))))))

# One by one
# ----------

def fit.load(+ds: List<&2, Bk.Def>, +ps: List<&2, Nb.Part>, h: Fit(ds, ps)) -> {Nat.is_le(Sz.Load(ps), Nat.mul(Nu.n64(), Pg.Form.size.defs(ds))) == True{} : Bool}:
  (a, _) = h
  a

def fit.count(+ds: List<&2, Bk.Def>, +ps: List<&2, Nb.Part>, h: Fit(ds, ps)) -> {Nat.is_le(Nat.mul(2n, Sz.Count(ps)), Pg.Form.size.defs(ds)) == True{} : Bool}:
  (_, r0) = h
  (a, _) = r0
  a

def fit.names(+ds: List<&2, Bk.Def>, +ps: List<&2, Nb.Part>, h: Fit(ds, ps)) -> {Nat.is_le(Na.Names(ps), Nat.mul(2n, Pg.Form.size.defs(ds))) == True{} : Bool}:
  (_, r0) = h
  (_, r1) = r0
  (_, r2) = r1
  (a, _) = r2
  a

def fit.lows(+ds: List<&2, Bk.Def>, +ps: List<&2, Nb.Part>, h: Fit(ds, ps)) -> Lows(ps):
  (_, r0) = h
  (_, r1) = r0
  (_, r2) = r1
  (_, r3) = r2
  (a, _) = r3
  a

def fit.defs(+ds: List<&2, Bk.Def>, +ps: List<&2, Nb.Part>, h: Fit(ds, ps)) -> Na.Defs(ps):
  (_, r0) = h
  (_, r1) = r0
  (_, r2) = r1
  (_, r3) = r2
  (_, a) = r3
  a
