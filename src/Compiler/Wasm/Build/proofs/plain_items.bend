# Build: the homes of a book have the plain objects
# =================================================
#
# With no fuel the optimizer leaves the plain code. So each home that the walk finds has the
# object of the plain blocks of its def, and the parts of the program have at most what
# plain_defs.bend counts.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/kit.bend as K
import ../../../Names/impl.bend as Nm
import ../../../Code/impl.bend as Cd
import ../../../Naive/impl.bend as Nv
import ../../../Naive/proofs/ghost.bend as Gh
import ../../../../Shared/proofs/lin.bend as L
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Flat/impl.bend as Fa
import ../../../Flat/proofs/plain.bend as Pl
import ../../../Flat/proofs/whole_plain.bend as Wp2
import ../../../Drive/impl.bend as Dr
import ../../../Drive/proofs/call_defs.bend as Cf
import ../../../Drive/proofs/prog_land.bend as A
import ../../../Drive/proofs/prog_part.bend as T
import ../../../Drive/proofs/prog_bare.bend as Pb
import ../../../Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nb
import ../../Link/proofs/object.bend as Oj
import ../../../Build/impl.bend as Bd
import ../spec.bend as Sp
import ../../../Build/program.bend as Bp
import ../../../Build/proofs/whole.bend as Bw
import ./status_code.bend as Sc
import ./status_objs.bend as So
import ./walk_homes.bend as H
import ./walk_step.bend as S
import ./walk_ends.bend as E
import ./walk_book.bend as Wb
import ./walk_prog.bend as Wp
import ./plain_size.bend as Sz
import ./plain_labs.bend as Lb
import ./plain_names.bend as Na
import ./plain_low.bend as Lw
import ./plain_walk.bend as Wa
import ./plain_defs.bend as De
import ../../Flat/proofs/plain.bend as Pla
import ../../../../Shared/proofs/split.bend as Spl
import ../../../Build/proofs/join_names.bend as Joi
import ../../../Drive/proofs/terms.bend as Te

# One home
# --------

def Get(+ds: List<&2, Bk.Def>, +k: Wa.Key()) -> Maybe<&2, Bk.Def>:
  Te.get.of(k, ds)

# o is the plain object of the side s of k, whose first def has the body q
def Its.if(q: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +o: Ob.Obj) -> Data:
  match q:
    case Some{+v}:
      K.P2({Get(ds, k) == Some{Cf.core(k, v)} : Maybe<&2, Bk.Def>}, {o == Wa.Obj(ds, s, Cf.core(k, v)) : Ob.Obj})
    case None{}:
      Empty

def Its(+ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +o: Ob.Obj) -> Data:
  Its.if(Gh.bod(El.Book.get(ds, k)), ds, s, k, o)

# All homes
# ---------

# each item of qs has the plain object of its home
def All(+ds: List<&2, Bk.Def>, qs: Wa.Qs()) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{H.Item{+s, +k, v}, rest}:
      K.P2(Its(ds, s, k, S.Seen.obj(v)), All(ds, rest))

# FACT: so it is for the items of a walk of the book ds
def all(qs: Wa.Qs(), +ds: List<&2, Bk.Def>, -ss: List<&2, Nt.Home>, h: S.Items.ok(qs, ss, g => Wp.The.obj(0n, ds, g))) -> All(ds, qs):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (e, (_, (_, (_, ok)))) = h
      ({\{Some: +v2 => +g2 => (-t4 = Cf.code(ds, k, v2); (-t2 = Wp2.Def.with(Bw.Book.found(ds), Cf.code.of(ds, k, v2)); (+t1 = Cf.core(k, v2); -t5 = Pl.Def.args(t1); +t3 = T.code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), t1); (+d = t1; +kn = Bd.Known.of(0n, ds); (g2, (%Equal.cong(List<&2, Fl.Block>, Ob.Obj, bs => Ob.Obj.of(Sl.Home.funs(bs)), Bp.Def.blocks(kn, s, d), Wa.Blocks(ds, s, d), {\{Nt.Side.call: (%Equal.sym(List<&2, Bool>, Dr.Info.ds(T.Info.at(ds, k, v2)), t5, T.args.same(ds, k, v2, g2)) : {Fa.Def.call(T.infos.at(ds, k, v2), _, t4) == Wa.Blocks(ds, Nt.Side.call{}, t1) : List<&2, Fl.Block>}; %Equal.sym(Cd.Def, t4, t2, t3) : {Fa.Def.call(T.infos.at(ds, k, v2), t5, _) == Wa.Blocks(ds, Nt.Side.call{}, t1) : List<&2, Fl.Block>}; {==}); \{Nt.Side.value: (%Equal.sym(List<&2, Bool>, Dr.Info.ds(T.Info.at(ds, k, v2)), t5, T.args.same(ds, k, v2, g2)) : {Fa.Def.value(_, t4) == Wa.Blocks(ds, Nt.Side.value{}, t1) : List<&2, Fl.Block>}; %Equal.sym(Cd.Def, t4, t2, t3) : {Fa.Def.value(t5, _) == Wa.Blocks(ds, Nt.Side.value{}, t1) : List<&2, Fl.Block>}; {==}); \{Nt.Side.tree: (%Equal.sym(Cd.Def, t4, t2, t3) : {Fa.Def.tree(A.Known.infos(None{}, T.Names.at(k, v2), ds), _) == Wa.Blocks(ds, Nt.Side.tree{}, t1) : List<&2, Fl.Block>}; {==}); \{}}}} : @s2: Nt.Side -> {Bp.Def.blocks(Bd.Known.of(0n, ds), s2, t1) == Wa.Blocks(ds, s2, t1) : List<&2, Fl.Block>}}(s)) : {S.Seen.obj(v) == _ : Ob.Obj}; Wp.obj.blocks(kn, s, d, S.Seen.obj(v), (%g2 : {Sp.Def.obj(kn, s, _) == Some{S.Seen.obj(v)} : Maybe<&2, Ob.Obj>}; e)))))))); \{None: g2 => Wp.none.some(Empty, S.Seen.obj(v), (%g2 : {Sp.Def.obj(Bd.Known.of(0n, ds), s, _) == Some{S.Seen.obj(v)} : Maybe<&2, Ob.Obj>}; e)); \{}}} : @q2: Maybe<Bk.Term> -> @+g2: {Get(ds, k) == Cf.core.of(q2, k) : Maybe<&2, Bk.Def>} -> Its.if(q2, ds, s, k, S.Seen.obj(v))}(Gh.bod(El.Book.get(ds, k)), Cf.get(ds, k)), all(rest, ds, ss, ok))

def load(qs: Wa.Qs(), +ds: List<&2, Bk.Def>, +r: List<&2, Nb.Part>, h: All(ds, qs)) -> K.Yes(Nat.is_le(Sz.Load(Wb.Items.parts(qs, r)), Nat.add(Wa.Items(~De.Load, ds, qs, Bd.Defs.of(ds)), Sz.Load(r)))):
  match qs:
    case Nil{}:
      K.le.refl(Sz.Load(r))
    case Con{H.Item{+s, +k, +v}, +rest}:
      (x, a) = h
      +o = S.Seen.obj(v)
      -t1 = K.Yes(Nat.is_le(Pla.Obj.load(o), Wa.One(~De.Load, ds, s, Get(ds, k))))
      +p = Sz.Load(Wb.Items.parts(rest, Con{Nb.Part{Nt.Home.def{s, k}, o}, r}))
      +q = Wa.Items(~De.Load, ds, rest, Bd.Defs.of(ds))
      +y = Wa.One(~De.Load, ds, s, Get(ds, k))
      +m = {Pla.Obj.load(o) : Nat}
      L.le([p, q, m, Sz.Load(r), y], [L.F{L.V{0n}, L.p.V3()}, L.F{L.V{2n}, L.V{4n}}], L.V{0n}, L.P{L.P{L.V{4n}, L.V{1n}}, L.V{3n}}, (load(rest, ds, Con{Nb.Part{Nt.Home.def{s, k}, o}, r}, a), ({\{Some: +v2 => (+t2 = Cf.core(k, v2); \{Tuple: g => i => (%Equal.sym(Maybe<&2, Bk.Def>, Get(ds, k), Some{t2}, g) : K.Yes(Nat.is_le(Pla.Obj.load(o), Wa.One(~De.Load, ds, s, _))); %Equal.sym(Ob.Obj, o, Wa.Obj(ds, s, t2), i) : K.Yes(Nat.is_le(Pla.Obj.load(_), De.Load(t2, Wa.Obj(ds, s, t2)))); K.le.refl(De.Load(t2, Wa.Obj(ds, s, t2)))); \{}}); \{None: x2 => Empty.absurd(t1, x2); \{}}} : @q2: Maybe<Bk.Term> -> @x2: Its.if(q2, ds, s, k, o) -> t1}(Gh.bod(El.Book.get(ds, k)), x), {==})))

def funs(qs: Wa.Qs(), +ds: List<&2, Bk.Def>, +r: List<&2, Nb.Part>, h: All(ds, qs)) -> K.Yes(Nat.is_le(Sz.Count(Wb.Items.parts(qs, r)), Nat.add(Wa.Items(~De.Funs, ds, qs, Bd.Defs.of(ds)), Sz.Count(r)))):
  match qs:
    case Nil{}:
      K.le.refl(Sz.Count(r))
    case Con{H.Item{+s, +k, +v}, +rest}:
      (x, a) = h
      +o = S.Seen.obj(v)
      -t1 = K.Yes(Nat.is_le(Lk.Obj.count(o), Wa.One(~De.Funs, ds, s, Get(ds, k))))
      +p = Sz.Count(Wb.Items.parts(rest, Con{Nb.Part{Nt.Home.def{s, k}, o}, r}))
      +q = Wa.Items(~De.Funs, ds, rest, Bd.Defs.of(ds))
      +y = Wa.One(~De.Funs, ds, s, Get(ds, k))
      +m = {Lk.Obj.count(o) : Nat}
      L.le([p, q, m, Sz.Count(r), y], [L.F{L.V{0n}, L.p.V3()}, L.F{L.V{2n}, L.V{4n}}], L.V{0n}, L.P{L.P{L.V{4n}, L.V{1n}}, L.V{3n}}, (funs(rest, ds, Con{Nb.Part{Nt.Home.def{s, k}, o}, r}, a), ({\{Some: +v2 => (+t2 = Cf.core(k, v2); \{Tuple: g => i => (%Equal.sym(Maybe<&2, Bk.Def>, Get(ds, k), Some{t2}, g) : K.Yes(Nat.is_le(Lk.Obj.count(o), Wa.One(~De.Funs, ds, s, _))); %Equal.sym(Ob.Obj, o, Wa.Obj(ds, s, t2), i) : K.Yes(Nat.is_le(Lk.Obj.count(_), De.Funs(t2, Wa.Obj(ds, s, t2)))); K.le.refl(De.Funs(t2, Wa.Obj(ds, s, t2)))); \{}}); \{None: x2 => Empty.absurd(t1, x2); \{}}} : @q2: Maybe<Bk.Term> -> @x2: Its.if(q2, ds, s, k, o) -> t1}(Gh.bod(El.Book.get(ds, k)), x), {==})))

def labs(qs: Wa.Qs(), +ds: List<&2, Bk.Def>, +r: List<&2, Nb.Part>, h: All(ds, qs)) -> K.Yes(Nat.is_le(Lb.Labs(Wb.Items.parts(qs, r)), Nat.add(Wa.Items(~De.Labs, ds, qs, Bd.Defs.of(ds)), Lb.Labs(r)))):
  match qs:
    case Nil{}:
      K.le.refl(Lb.Labs(r))
    case Con{H.Item{+s, +k, +v}, +rest}:
      (x, a) = h
      +o = S.Seen.obj(v)
      -t1 = K.Yes(Nat.is_le(Sc.count.labels(o), Wa.One(~De.Labs, ds, s, Get(ds, k))))
      +p = Lb.Labs(Wb.Items.parts(rest, Con{Nb.Part{Nt.Home.def{s, k}, o}, r}))
      +q = Wa.Items(~De.Labs, ds, rest, Bd.Defs.of(ds))
      +y = Wa.One(~De.Labs, ds, s, Get(ds, k))
      +m = {Sc.count.labels(o) : Nat}
      L.le([p, q, m, Lb.Labs(r), y], [L.F{L.V{0n}, L.p.V3()}, L.F{L.V{2n}, L.V{4n}}], L.V{0n}, L.P{L.P{L.V{4n}, L.V{1n}}, L.V{3n}}, (labs(rest, ds, Con{Nb.Part{Nt.Home.def{s, k}, o}, r}, a), ({\{Some: +v2 => (+t2 = Cf.core(k, v2); \{Tuple: g => i => (%Equal.sym(Maybe<&2, Bk.Def>, Get(ds, k), Some{t2}, g) : K.Yes(Nat.is_le(Sc.count.labels(o), Wa.One(~De.Labs, ds, s, _))); %Equal.sym(Ob.Obj, o, Wa.Obj(ds, s, t2), i) : K.Yes(Nat.is_le(Sc.Trie.count(Ob.Place, Lk.Obj.labels(_)), De.Labs(t2, Wa.Obj(ds, s, t2)))); K.le.refl(De.Labs(t2, Wa.Obj(ds, s, t2)))); \{}}); \{None: x2 => Empty.absurd(t1, x2); \{}}} : @q2: Maybe<Bk.Term> -> @x2: Its.if(q2, ds, s, k, o) -> t1}(Gh.bod(El.Book.get(ds, k)), x), {==})))

def long(qs: Wa.Qs(), +ds: List<&2, Bk.Def>, +r: List<&2, Nb.Part>, h: All(ds, qs)) -> K.Yes(Nat.is_le(Na.Names(Wb.Items.parts(qs, r)), Nat.add(Wa.Items(~De.Long, ds, qs, Bd.Defs.of(ds)), Na.Names(r)))):
  match qs:
    case Nil{}:
      K.le.refl(Na.Names(r))
    case Con{H.Item{+s, +k, +v}, +rest}:
      (x, a) = h
      -t1 = K.Yes(Nat.is_le(12n+List.length(&2, Word(8n), k), Wa.One(~De.Long, ds, s, Get(ds, k))))
      +o = S.Seen.obj(v)
      +p = Na.Names(Wb.Items.parts(rest, Con{Nb.Part{Nt.Home.def{s, k}, o}, r}))
      +q = Wa.Items(~De.Long, ds, rest, Bd.Defs.of(ds))
      +y = Wa.One(~De.Long, ds, s, Get(ds, k))
      +m = {12n+List.length(&2, Word(8n), k) : Nat}
      L.le([p, q, m, Na.Names(r), y], [L.F{L.V{0n}, L.p.V3()}, L.F{L.V{2n}, L.V{4n}}], L.V{0n}, L.P{L.P{L.V{4n}, L.V{1n}}, L.V{3n}}, (long(rest, ds, Con{Nb.Part{Nt.Home.def{s, k}, o}, r}, a), ({\{Some: +v2 => (+t2 = Cf.core(k, v2); \{Tuple: g => i => (%Equal.sym(Maybe<&2, Bk.Def>, Get(ds, k), Some{t2}, g) : K.Yes(Nat.is_le(12n+List.length(&2, Word(8n), k), Wa.One(~De.Long, ds, s, _))); %Equal.sym(Ob.Obj, o, Wa.Obj(ds, s, t2), i) : K.Yes(Nat.is_le(12n+List.length(&2, Word(8n), k), De.Long(t2, Wa.Obj(ds, s, t2)))); K.le.refl(De.Long(t2, Wa.Obj(ds, s, t2)))); \{}}); \{None: x2 => Empty.absurd(t1, x2); \{}}} : @q2: Maybe<Bk.Term> -> @x2: Its.if(q2, ds, s, k, o) -> t1}(Gh.bod(El.Book.get(ds, k)), x), {==})))

# Types
# -----

# the types of the objects are small
def Lows(ps: List<&2, Nb.Part>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Nb.Part{_, o}, rest}:
      K.P2(K.Yes(So.Bodies.low(Oj.Obj.bs(o), 32768)), Lows(rest))

def lows(qs: Wa.Qs(), +ds: List<&2, Bk.Def>, +r: List<&2, Nb.Part>, h: All(ds, qs), l: Lows(r)) -> Lows(Wb.Items.parts(qs, r)):
  match qs:
    case Nil{}:
      l
    case Con{H.Item{+s, +k, +v}, +rest}:
      (x, a) = h
      -t1 = K.Yes(So.Bodies.low(Oj.Obj.bs(S.Seen.obj(v)), 32768))
      lows(rest, ds, Con{Nb.Part{Nt.Home.def{s, k}, S.Seen.obj(v)}, r}, a, ({\{Some: +v2 => \{Tuple: _ => i => (%Equal.sym(Ob.Obj, S.Seen.obj(v), Wa.Obj(ds, s, Cf.core(k, v2)), i) : K.Yes(So.Bodies.low(Oj.Obj.bs(_), 32768)); Lw.obj.low(Wa.Blocks(ds, s, Cf.core(k, v2)), Pb.plain.bare.with(Bw.Book.found(ds), s, Nv.Sigs.of(ds), Wa.Tab(s, ds, k, v2), Cf.core(k, v2)))); \{}}; \{None: x2 => Empty.absurd(t1, x2); \{}}} : @q2: Maybe<Bk.Term> -> @x2: Its.if(q2, ds, s, k, S.Seen.obj(v)) -> t1}(Gh.bod(El.Book.get(ds, k)), x), l))

# each home is that of a def
def defs(qs: Wa.Qs(), +r: List<&2, Nb.Part>, d: Na.Defs(r)) -> Na.Defs(Wb.Items.parts(qs, r)):
  match qs:
    case Nil{}:
      d
    case Con{H.Item{+s, +k, +v}, +rest}:
      defs(rest, Con{Nb.Part{Nt.Home.def{s, k}, S.Seen.obj(v)}, r}, ({==}, d))

# The program
# -----------

# what the parts ps have, against the nodes of the book ds
def Fit(+ds: List<&2, Bk.Def>, +ps: List<&2, Nb.Part>) -> Data:
  +n = Pg.Form.size.defs(ds)
  K.P2(K.Yes(Nat.is_le(Sz.Load(ps), Nat.mul(64n, n))), K.P2(K.Yes(Nat.is_le(Nat.mul(2n, Sz.Count(ps)), n)), K.P2(K.Yes(Nat.is_le(Nat.mul(4n, Lb.Labs(ps)), n)), K.P2(K.Yes(Nat.is_le(Na.Names(ps), Nat.mul(2n, n))), K.P2(Lows(ps), Na.Defs(ps))))))

# FACT: the parts of a walk of the book
def fit(+ds: List<&2, Bk.Def>, +qs: Wa.Qs(), +o: E.Once(qs), +a: All(ds, qs)) -> Fit(ds, Wb.Items.parts(qs, Nil{})):
  +t1: L.E = L.P{L.V{1n}, L.C{0n}}
  +n = Pg.Form.size.defs(ds)
  +ps = Wb.Items.parts(qs, Nil{})
  +t = Bd.Defs.of(ds)
  (L.le([Sz.Load(ps), Wa.Items(~De.Load, ds, qs, t), Wa.Defs(~De.Load, ds, ds), n], [L.F{L.V{0n}, t1}, L.F{L.V{1n}, L.V{2n}}, L.F{L.V{2n}, L.M{64n, L.V{3n}}}], L.V{0n}, L.M{64n, L.V{3n}}, (load(qs, ds, Nil{}, a), (Wa.book(~De.Load, ds, ds, qs, o), (De.load.all(ds, ds), {==})))),
    (L.le([Sz.Count(ps), Wa.Items(~De.Funs, ds, qs, t), Wa.Defs(~De.Funs, ds, ds), n], [L.W{2n, L.V{0n}, t1}, L.W{2n, L.V{1n}, L.V{2n}}, L.F{L.M{2n, L.V{2n}}, L.V{3n}}], L.M{2n, L.V{0n}}, L.V{3n}, (funs(qs, ds, Nil{}, a), (Wa.book(~De.Funs, ds, ds, qs, o), (De.funs.all(ds, ds), {==})))),
      (L.le([Lb.Labs(ps), Wa.Items(~De.Labs, ds, qs, t), Wa.Defs(~De.Labs, ds, ds), n], [L.W{4n, L.V{0n}, t1}, L.W{4n, L.V{1n}, L.V{2n}}, L.F{L.M{4n, L.V{2n}}, L.V{3n}}], L.M{4n, L.V{0n}}, L.V{3n}, (labs(qs, ds, Nil{}, a), (Wa.book(~De.Labs, ds, ds, qs, o), (De.labs.all(ds, ds), {==})))),
        (L.le([Na.Names(ps), Wa.Items(~De.Long, ds, qs, t), Wa.Defs(~De.Long, ds, ds), n], [L.F{L.V{0n}, t1}, L.F{L.V{1n}, L.V{2n}}, L.F{L.V{2n}, L.M{2n, L.V{3n}}}], L.V{0n}, L.M{2n, L.V{3n}}, (long(qs, ds, Nil{}, a), (Wa.book(~De.Long, ds, ds, qs, o), (De.long.all(ds, ds), {==})))),
          (lows(qs, ds, Nil{}, a, Unit{}), defs(qs, Nil{}, Unit{}))))))

# One by one
# ----------

def fit.load(+ds: List<&2, Bk.Def>, +ps: List<&2, Nb.Part>, h: Fit(ds, ps)) -> K.Yes(Nat.is_le(Sz.Load(ps), Nat.mul(64n, Pg.Form.size.defs(ds)))):
  (a, _) = h
  a

def fit.count(+ds: List<&2, Bk.Def>, +ps: List<&2, Nb.Part>, h: Fit(ds, ps)) -> K.Yes(Nat.is_le(Nat.mul(2n, Sz.Count(ps)), Pg.Form.size.defs(ds))):
  (_, r0) = h
  (a, _) = r0
  a

def fit.names(+ds: List<&2, Bk.Def>, +ps: List<&2, Nb.Part>, h: Fit(ds, ps)) -> K.Yes(Nat.is_le(Na.Names(ps), Nat.mul(2n, Pg.Form.size.defs(ds)))):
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
