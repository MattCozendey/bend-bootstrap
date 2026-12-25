import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../shelf.bend as Sh
import ../turns.bend as T
import ../solver_spec.bend as Sp
import ./heads_typed.bend as Hd
import ./heads.bend as He
import ./solver_check.bend as Ck
import ./solver_fill.bend as Fi
import ./solver_plain.bend as Pl
import ./solver_trial.bend as Tr
import ./hint_part.bend as Pr
import ./laws.bend as La
import ../rest.bend as Y
import ../../../Compiler/Names/proof.bend as Np
import ../../../Theory/proofs/weak_good.bend as Wg

# The part of a try, in the book with the bodies and in each world
# ================================================================
#
# left: the holes that have no body, and the goals. The part of the try has a head for each of them. So it is the part of
# the partial result, in each world: `heads`. `facts` reads what the core said of it.

def Has(ks: Fi.Names(), k: Fi.Name()) -> Data:
  {Th.Names.has(ks, k) == True{} : Bool}

def Not(ks: Fi.Names(), k: Fi.Name()) -> Data:
  {Th.Names.has(ks, k) == False{} : Bool}

# the heads of the part c
def Hs(+left: Fi.Names(), +c: Fi.Names()) -> Fi.Names():
  T.Names.in(left, V.Part.of(c))

def Small(+ds: Fi.Defs(), +left: Fi.Names(), +c: Fi.Names(), +plain: Bool) -> Fi.Defs():
  Sl.Defs.headed(D.Defs.keep(ds, c), Hs(left, c), plain)

def World(+ds: Fi.Defs(), +left: Fi.Names(), +c: Fi.Names(), +w: Fi.World()) -> Fi.Defs():
  D.Defs.keep(D.Defs.fill(ds, left, w), c)

# One def
# -------

def one_head(h: Bool, -plain: Bool, +k: Fi.Name(), +Q: Bk.Term, +v: Bk.Term, +u: Bk.Term, +o: Bool, -x: Fi.Defs(), -y: Fi.Defs(), eh: {h == True{} : Bool}, ih: Hd.Heads(x, y)) -> Hd.Heads(Con{Sl.Def.headed(h, plain, k, Q, v, o), x}, Con{Bk.Def{k, Q, u, o}, y}):
  match h:
    case True{}:
      Tuple{{==}, Tuple{{==}, Tuple{Hd.BodyOf.head{{==}}, ih}}}
    case False{}:
      K.ff(Hd.Heads(Con{Sl.Def.headed(False{}, plain, k, Q, v, o), x}, Con{Bk.Def{k, Q, u, o}, y}), eh)

def one_same(h: Bool, -plain: Bool, +k: Fi.Name(), +Q: Bk.Term, +v: Bk.Term, +u: Bk.Term, +o: Bool, -x: Fi.Defs(), -y: Fi.Defs(), e: {v == u : Bk.Term}, ih: Hd.Heads(x, y)) -> Hd.Heads(Con{Sl.Def.headed(h, plain, k, Q, v, o), x}, Con{Bk.Def{k, Q, u, o}, y}):
  match h:
    case True{}:
      Tuple{{==}, Tuple{{==}, Tuple{Hd.BodyOf.head{{==}}, ih}}}
    case False{}:
      Tuple{{==}, Tuple{{==}, Tuple{Hd.BodyOf.same{e}, ih}}}

def is_head(+left: Fi.Names(), +c: Fi.Names(), +k: Fi.Name(), hc: Has(c, k), hl: Has(left, k)) -> Has(Hs(left, c), k):
  Tr.in_has(left, V.Part.of(c), k, (%Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(c)), Th.Names.has(c, k), Ck.marks(c, k)) : {_ == True{} : Bool}; hc), hl)

def one(bc: Bool, bl: Bool, +left: Fi.Names(), +c: Fi.Names(), +w: Fi.World(), +plain: Bool, +k: Fi.Name(), +Q: Bk.Term, +v: Bk.Term, +u: Bk.Term, +o: Bool, +x: Fi.Defs(), +y: Fi.Defs(),
  ec: {Th.Names.has(c, k) == bc : Bool}, +el: {Th.Names.has(left, k) == bl : Bool}, e: {bl == False{} : Bool} -> {v == u : Bk.Term}, ih: Hd.Heads(Small(x, left, c, plain), World(y, left, c, w))) ->
  Hd.Heads(Sl.Defs.headed(D.Defs.keep.if(bc, Bk.Def{k, Q, v, o}, D.Defs.keep(x, c)), Hs(left, c), plain), D.Defs.keep.if(bc, Bk.Def{k, Q, D.World.body(left, w, k, u), o}, D.Defs.keep(D.Defs.fill(y, left, w), c))):
  match bc bl:
    case False{} _:
      ih
    case True{} True{}:
      one_head(Th.Names.has(Hs(left, c), k), plain, k, Q, v, D.World.body(left, w, k, u), o, Small(x, left, c, plain), World(y, left, c, w), is_head(left, c, k, ec, el), ih)
    case True{} False{}:
      one_same(Th.Names.has(Hs(left, c), k), plain, k, Q, v, D.World.body(left, w, k, u), o, Small(x, left, c, plain), World(y, left, c, w),
        Equal.trans(Bk.Term, v, u, D.World.body(left, w, k, u), e({==}), Equal.sym(Bk.Term, D.World.body(left, w, k, u), u, He.body_out(left, w, k, u, el))), ih)

# The goals
# ---------

def put_if(b: Bool, +left: Fi.Names(), +c: Fi.Names(), +w: Fi.World(), +plain: Bool, +d: Bk.Def, +x: Fi.Defs(), +y: Fi.Defs(), hl: Has(left, Sh.Def.name(d)), ih: Hd.Heads(Small(x, left, c, plain), World(y, left, c, w))) ->
  Hd.Heads(Small(Sh.News.put.if(b, d, x), left, c, plain), World(Sh.News.put.if(b, d, y), left, c, w)):
  match b d:
    case True{} Bk.Def{+k, +Q, +v, +o}:
      +hl = hl
      one(Th.Names.has(c, k), True{}, left, c, w, plain, k, Q, v, v, o, x, y, {==}, hl, e => {==}, ih)
    case False{} _:
      ih

def put(new: Fi.News(), +left: Fi.Names(), +c: Fi.Names(), +w: Fi.World(), +plain: Bool, +k: Fi.Name(), +x: Fi.Defs(), +y: Fi.Defs(), +hn: Pl.In(Sh.News.names(new), left), ih: Hd.Heads(Small(x, left, c, plain), World(y, left, c, w))) ->
  Hd.Heads(Small(Sh.News.put(new, k, x), left, c, plain), World(Sh.News.put(new, k, y), left, c, w)):
  match new:
    case Nil{}:
      ih
    case Con{Sh.New{+d, +j}, +more}:
      put_if(Sd.Name.is_eq(j, k), left, c, w, plain, d, Sh.News.put(more, k, x), Sh.News.put(more, k, y), K.and.l(Th.Names.has(left, Sh.Def.name(d)), Th.Names.within(Sh.News.names(more), left), hn),
        put(more, left, c, w, plain, k, x, y, K.and.r(Th.Names.has(left, Sh.Def.name(d)), Th.Names.within(Sh.News.names(more), left), hn), ih))

# The bodies
# ----------

def get_if(b: Bool, -u: Bk.Term, -x: Bk.Term, -y: Bk.Term, go: {b == False{} : Bool} -> {x == y : Bk.Term}) -> {D.World.body.if(b, u, x) == D.World.body.if(b, u, y) : Bk.Term}:
  match b:
    case True{}:
      {==}
    case False{}:
      go({==})

# the body of a choice does not depend on the one before
def get_any(cs: Fi.Choices(), +k: Fi.Name(), +v: Bk.Term, +u: Bk.Term, +h: Has(Sh.Choices.names(cs), k)) -> {Sh.Choice.get(cs, k, v) == Sh.Choice.get(cs, k, u) : Bk.Term}:
  match cs:
    case Nil{}:
      K.ff({v == u : Bk.Term}, h)
    case Con{Sl.Choice{+j, +b}, +rest}:
      get_if(Sd.Name.is_eq(j, k), b, Sh.Choice.get(rest, k, v), Sh.Choice.get(rest, k, u), e => get_any(rest, k, v, u, Fi.or_past(Sd.Name.is_eq(j, k), Th.Names.has(Sh.Choices.names(rest), k), e, h)))

def left_has_if(b: Bool, c: Bool, +j: Fi.Name(), +k: Fi.Name(), +rest: Fi.Names(), eb: {Sd.Name.is_eq(j, k) == b : Bool}, h: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool}, hc: {b == True{} : Bool} -> {c == False{} : Bool}, +kept: Fi.Names(), go: Has(rest, k) -> Has(kept, k)) -> Has(V.Names.left.if(c, j, kept), k):
  match b c:
    case True{} True{}:
      K.ft(Has(kept, k), hc({==}))
    case True{} False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : {Bool.or(_, Th.Names.has(kept, k)) == True{} : Bool}
      {==}
    case False{} True{}:
      go(h)
    case False{} False{}:
      Fi.later(Sd.Name.is_eq(j, k), Th.Names.has(kept, k), go(h))

def not_same(-hs: Fi.Names(), +j: Fi.Name(), +k: Fi.Name(), +hk: Not(hs, k), e: {Sd.Name.is_eq(j, k) == True{} : Bool}) -> Not(hs, j):
  %Equal.sym(Fi.Name(), j, k, Np.name.eq(j, k, e)) : Not(hs, _)
  hk

# a name that has no body is left
def left_has(open: Fi.Names(), +hs: Fi.Names(), +k: Fi.Name(), +hk: Not(hs, k), h: Has(open, k)) -> Has(V.Names.left(open, hs), k):
  match open:
    case Nil{}:
      K.ff(Has(Nil{}, k), h)
    case Con{+j, +rest}:
      left_has_if(Sd.Name.is_eq(j, k), Th.Names.has(hs, j), j, k, rest, {==}, h, e => not_same(hs, j, k, hk, e), V.Names.left(rest, hs), x => left_has(rest, hs, k, hk, x))

def body_if(a: Bool, b: Bool, +open: Fi.Names(), +w0: Fi.World(), +cs: Fi.Choices(), +left: Fi.Names(), +k: Fi.Name(), +v: Bk.Term, +ea: {Th.Names.has(Sh.Choices.names(cs), k) == a : Bool}, eb: {Th.Names.has(open, k) == b : Bool}, hl: Not(left, k),
  +hi: Pl.In(V.Names.left(open, Sh.Choices.names(cs)), left)) -> {Sh.Choice.get(cs, k, D.World.body(open, w0, k, v)) == Sh.Choice.get(cs, k, v) : Bk.Term}:
  match a b:
    case True{} _:
      get_any(cs, k, D.World.body(open, w0, k, v), v, ea)
    case False{} False{}:
      Equal.cong(Bk.Term, Bk.Term, x => Sh.Choice.get(cs, k, x), D.World.body(open, w0, k, v), v, He.body_out(open, w0, k, v, eb))
    case False{} True{}:
      Fi.not_true({Sh.Choice.get(cs, k, D.World.body(open, w0, k, v)) == Sh.Choice.get(cs, k, v) : Bk.Term}, Th.Names.has(left, k), hl, Wg.has_in(V.Names.left(open, Sh.Choices.names(cs)), left, k, hi, left_has(open, Sh.Choices.names(cs), k, ea, eb)))

# w0: the world of the try. In each world w of the partial result its part is the one that the core got
def heads(ds: Fi.Defs(), +open: Fi.Names(), +w0: Fi.World(), +cs: Fi.Choices(), +new: Fi.News(), +left: Fi.Names(), +c: Fi.Names(), +w: Fi.World(), +plain: Bool, +hi: Pl.In(V.Names.left(open, Sh.Choices.names(cs)), left), +hn: Pl.In(Sh.News.names(new), left)) ->
  Hd.Heads(Small(Sh.Defs.with(D.Defs.fill(ds, open, w0), cs, new), left, c, plain), World(Sh.Defs.with(ds, cs, new), left, c, w)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +Q, +v, +o}, +rest}:
      +x = Sh.Defs.with(D.Defs.fill(rest, open, w0), cs, new)
      +y = Sh.Defs.with(rest, cs, new)
      put(new, left, c, w, plain, k, Con{Bk.Def{k, Q, Sh.Choice.get(cs, k, D.World.body(open, w0, k, v)), o}, x}, Con{Bk.Def{k, Q, Sh.Choice.get(cs, k, v), o}, y}, hn,
        one(Th.Names.has(c, k), Th.Names.has(left, k), left, c, w, plain, k, Q, Sh.Choice.get(cs, k, D.World.body(open, w0, k, v)), Sh.Choice.get(cs, k, v), o, x, y, {==}, {==},
          e => body_if(Th.Names.has(Sh.Choices.names(cs), k), Th.Names.has(open, k), open, w0, cs, left, k, v, {==}, {==}, e, hi), heads(rest, open, w0, cs, new, left, c, w, plain, hi, hn)))

# What the core said
# ------------------

def fact_one(h: Bool, a: Bool, b: Bool, +S: Fi.Defs(), +i: Nat, el: {h == False{} : Bool} -> {a == False{} : Bool} -> {b == True{} : Bool}, x: Sp.Known.if(a, S, i), y: Sp.Found.if(b, S, i)) -> Pr.Fact(h, S, i):
  match h a b:
    case True{} _ _:
      Unit{}
    case False{} True{} _:
      Pr.of_known(S, i, x)
    case False{} False{} True{}:
      La.found_fact(S, i, y)
    case False{} False{} False{}:
      K.ff(Pr.Fact(False{}, S, i), el({==}, {==}))

def left_two(+ns: Fi.Names(), +hs: Fi.Names(), +old: Fi.Names(), +k: Fi.Name(), hk: Has(ns, k), +hh: Not(hs, k), +ho: Not(old, k)) -> Has(V.Names.left(V.Names.left(ns, hs), old), k):
  left_has(V.Names.left(ns, hs), old, k, ho, left_has(ns, hs, k, hh, hk))

# each def of the book S but the heads is good
def facts(+S: Fi.Defs(), rest: Fi.Defs(), +ns: Fi.Names(), +hs: Fi.Names(), +old: Fi.Names(), +i: Nat, +hn: Pl.In(Sl.Defs.names(rest), ns), xs: Sp.KnownsIn(S, old, i, rest), ys: Sp.Founds.in(S, V.Names.left(V.Names.left(ns, hs), old), i, rest)) -> Pr.Facts(S, hs, i, rest):
  match rest xs ys:
    case Nil{} _ _:
      Unit{}
    case Con{Bk.Def{+k, _, _, _}, +more} Sp.And{x, xs} Sp.And{y, ys}:
      Sp.And{fact_one(Th.Names.has(hs, k), Th.Names.has(old, k), Th.Names.has(V.Names.left(V.Names.left(ns, hs), old), k), S, i, +hh => +ho => left_two(ns, hs, old, k, K.and.l(Th.Names.has(ns, k), Th.Names.within(Sl.Defs.names(more), ns), hn), hh, ho), x, y),
        facts(S, more, ns, hs, old, 1n+i, K.and.r(Th.Names.has(ns, k), Th.Names.within(Sl.Defs.names(more), ns), hn), xs, ys)}
