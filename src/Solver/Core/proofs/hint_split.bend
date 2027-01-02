import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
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
import ../../../Shared/proofs/split.bend as By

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

def one(bc: Bool, bl: Bool, +left: Fi.Names(), +c: Fi.Names(), +w: Fi.World(), +plain: Bool, +k: Fi.Name(), +Q: Bk.Term, +v: Bk.Term, +u: Bk.Term, +o: Bool, +x: Fi.Defs(), +y: Fi.Defs(),
  ec: {Th.Names.has(c, k) == bc : Bool}, +el: {Th.Names.has(left, k) == bl : Bool}, e: {bl == False{} : Bool} -> {v == u : Bk.Term}, +ih: Hd.Heads(Small(x, left, c, plain), World(y, left, c, w))) ->
  Hd.Heads(Sl.Defs.headed(D.Defs.keep.if(bc, Bk.Def{k, Q, v, o}, D.Defs.keep(x, c)), Hs(left, c), plain), D.Defs.keep.if(bc, Bk.Def{k, Q, D.World.body(left, w, k, u), o}, D.Defs.keep(D.Defs.fill(y, left, w), c))):
  match bc bl:
    case False{} _:
      ih
    case True{} True{}:
      By.bool(Th.Names.has(Hs(left, c), k), h => @eh: {h == True{} : Bool} -> Hd.Heads(Con{Sl.Def.headed(h, plain, k, Q, v, o), Small(x, left, c, plain)}, Con{Bk.Def{k, Q, D.World.body(left, w, k, u), o}, World(y, left, c, w)}), eh => Tuple{{==}, Tuple{{==}, Tuple{Hd.BodyOf.head{{==}}, ih}}}, eh => K.ff(Hd.Heads(Con{Sl.Def.headed(False{}, plain, k, Q, v, o), Small(x, left, c, plain)}, Con{Bk.Def{k, Q, D.World.body(left, w, k, u), o}, World(y, left, c, w)}), eh))(Tr.in_has(left, V.Part.of(c), k, (%Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(c)), Th.Names.has(c, k), Ck.marks(c, k)) : {_ == True{} : Bool}; ec), el))
    case True{} False{}:
      By.bool(Th.Names.has(Hs(left, c), k), h2 => Hd.Heads(Con{Sl.Def.headed(h2, plain, k, Q, v, o), Small(x, left, c, plain)}, Con{Bk.Def{k, Q, D.World.body(left, w, k, u), o}, World(y, left, c, w)}), Tuple{{==}, Tuple{{==}, Tuple{Hd.BodyOf.head{{==}}, ih}}}, Tuple{{==}, Tuple{{==}, Tuple{Hd.BodyOf.same{Equal.trans(Bk.Term, v, u, D.World.body(left, w, k, u), e({==}), Equal.sym(Bk.Term, D.World.body(left, w, k, u), u, He.body_out(left, w, k, u, el)))}, ih}}})

# The goals
# ---------

def put_if(b: Bool, +left: Fi.Names(), +c: Fi.Names(), +w: Fi.World(), +plain: Bool, +d: Bk.Def, +x: Fi.Defs(), +y: Fi.Defs(), hl: Has(left, Sh.Def.name(d)), ih: Hd.Heads(Small(x, left, c, plain), World(y, left, c, w))) ->
  Hd.Heads(Small(Sh.News.put.if(b, d, x), left, c, plain), World(Sh.News.put.if(b, d, y), left, c, w)):
  match b d:
    case True{} Bk.Def{+k, +Q, +v, +o}:
      +hl = hl
      one(Th.Names.has(c, k), b, left, c, w, plain, k, Q, v, v, o, x, y, {==}, hl, e => {==}, ih)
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

# the body of a choice does not depend on the one before
def get_any(cs: Fi.Choices(), +k: Fi.Name(), +v: Bk.Term, +u: Bk.Term, +h: Has(Sh.Choices.names(cs), k)) -> {Sh.Choice.get(cs, k, v) == Sh.Choice.get(cs, k, u) : Bk.Term}:
  match cs:
    case Nil{}:
      K.ff({v == u : Bk.Term}, h)
    case Con{Sl.Choice{+j, +b}, +rest}:
      By.bool(Sd.Name.is_eq(j, k), b2 => @go: ({b2 == False{} : Bool} -> {Sh.Choice.get(rest, k, v) == Sh.Choice.get(rest, k, u) : Bk.Term}) -> {D.World.body.if(b2, b, Sh.Choice.get(rest, k, v)) == D.World.body.if(b2, b, Sh.Choice.get(rest, k, u)) : Bk.Term}, go => {==}, go => go({==}))(e => get_any(rest, k, v, u, Fi.or_past(Sd.Name.is_eq(j, k), Th.Names.has(Sh.Choices.names(rest), k), e, h)))

# a name that has no body is left
def left_has(open: Fi.Names(), +hs: Fi.Names(), +k: Fi.Name(), +hk: Not(hs, k), h: Has(open, k)) -> Has(V.Names.left(open, hs), k):
  match open:
    case Nil{}:
      K.ff(Has(open, k), h)
    case Con{+j, +rest}:
      {\{True: \{True: eb2 => h2 => hc2 => K.ft(Has(V.Names.left(rest, hs), k), hc2({==})); \{False: eb2 => h2 => hc2 => (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb2) : {Bool.or(_, Th.Names.has(V.Names.left(rest, hs), k)) == True{} : Bool}; {==}); \{}}}; \{False: \{True: eb2 => h2 => hc2 => left_has(rest, hs, k, hk, h2); \{False: eb2 => h2 => hc2 => Fi.later(Sd.Name.is_eq(j, k), Th.Names.has(V.Names.left(rest, hs), k), left_has(rest, hs, k, hk, h2)); \{}}}; \{}}} : @b2: Bool -> @c2: Bool -> @eb2: {Sd.Name.is_eq(j, k) == b2 : Bool} -> @h2: {Bool.or(b2, Th.Names.has(rest, k)) == True{} : Bool} -> @hc2: ({b2 == True{} : Bool} -> {c2 == False{} : Bool}) -> Has(V.Names.left.if(c2, j, V.Names.left(rest, hs)), k)}(Sd.Name.is_eq(j, k), Th.Names.has(hs, j), {==}, h, e => (%Equal.sym(Fi.Name(), j, k, Np.name.eq(j, k, e)) : Not(hs, _); hk))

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
          e => By.bool.of(Th.Names.has(Sh.Choices.names(cs), k), a => {Sh.Choice.get(cs, k, D.World.body(open, w0, k, v)) == Sh.Choice.get(cs, k, v) : Bk.Term}, +ea => By.bool.of(Th.Names.has(open, k), b => {Sh.Choice.get(cs, k, D.World.body(open, w0, k, v)) == Sh.Choice.get(cs, k, v) : Bk.Term}, eb => get_any(cs, k, D.World.body(open, w0, k, v), v, ea), eb => get_any(cs, k, D.World.body(open, w0, k, v), v, ea)), +ea => By.bool.of(Th.Names.has(open, k), b => {Sh.Choice.get(cs, k, D.World.body(open, w0, k, v)) == Sh.Choice.get(cs, k, v) : Bk.Term}, eb => Fi.not_true({Sh.Choice.get(cs, k, D.World.body(open, w0, k, v)) == Sh.Choice.get(cs, k, v) : Bk.Term}, Th.Names.has(left, k), e, Wg.has_in(V.Names.left(open, Sh.Choices.names(cs)), left, k, hi, left_has(open, Sh.Choices.names(cs), k, ea, eb))), eb => Equal.cong(Bk.Term, Bk.Term, x2 => Sh.Choice.get(cs, k, x2), D.World.body(open, w0, k, v), v, He.body_out(open, w0, k, v, eb)))), heads(rest, open, w0, cs, new, left, c, w, plain, hi, hn)))

# each def of the book S but the heads is good
def facts(+S: Fi.Defs(), rest: Fi.Defs(), +ns: Fi.Names(), +hs: Fi.Names(), +old: Fi.Names(), +i: Nat, +hn: Pl.In(Sl.Defs.names(rest), ns), xs: Sp.KnownsIn(S, old, i, rest), ys: Sp.Founds.in(S, V.Names.left(V.Names.left(ns, hs), old), i, rest)) -> Pr.Facts(S, hs, i, rest):
  match rest xs ys:
    case Nil{} _ _:
      Unit{}
    case Con{Bk.Def{+k, _, _, _}, +more} Sp.And{x, xs} Sp.And{y, ys}:
      Sp.And{{\{True: _ => _ => el2 => x2 => y2 => Unit{}; \{False: \{True: _ => el2 => x2 => y2 => Pr.of_known(S, i, x2); \{False: \{True: el2 => x2 => y2 => La.found_fact(S, i, y2); \{False: el2 => x2 => y2 => K.ff(Pr.Fact(False{}, S, i), el2({==}, {==})); \{}}}; \{}}}; \{}}} : @h2: Bool -> @a2: Bool -> @b2: Bool -> @el2: ({h2 == False{} : Bool} -> {a2 == False{} : Bool} -> {b2 == True{} : Bool}) -> @x2: Sp.Known.if(a2, S, i) -> @y2: Sp.Found.if(b2, S, i) -> Pr.Fact(h2, S, i)}(Th.Names.has(hs, k), Th.Names.has(old, k), Th.Names.has(V.Names.left(V.Names.left(ns, hs), old), k), +hh => +ho => left_has(V.Names.left(ns, hs), old, k, ho, left_has(ns, hs, k, hh, K.and.l(Th.Names.has(ns, k), Th.Names.within(Sl.Defs.names(more), ns), hn))), x, y),
        facts(S, more, ns, hs, old, 1n+i, K.and.r(Th.Names.has(ns, k), Th.Names.within(Sl.Defs.names(more), ns), hn), xs, ys)}
