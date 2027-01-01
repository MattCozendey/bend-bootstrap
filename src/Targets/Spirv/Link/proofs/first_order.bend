# LAW: the first turn fits exactly when the fresh program does (S6 for one turn)
# ===============================================================================
#
# The edits of the turn and those of a fresh walk may come in any order.

import Base
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/order.bend as Ord
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/backend.bend as Be
import ../../../shared/homes.bend as Hm
import ../../../shared/proofs/label_sorted.bend as S
import ../../../shared/proofs/registry.bend as G
import ../../../shared/proofs/turns.bend as Tu
import ../../Build/impl.bend as C
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./border.bend as Bo
import ./cache_homes.bend as Ch
import ./first_fits.bend as Ff
import ./fit_order.bend as Fo
import ./made_real.bend as Mr
import ./order.bend as Od
import ./pack_all.bend as Pk

def Es() -> Data:
  List<&2, Be.Edit<Od.Fns()>>

# no home of the edits is in g
def New(es: Es(), +g: Ch.Reg()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{Be.Edit{h, _, _}, rest}:
      K.P2({G.Get(Od.Fns(), g, h) == None{} : Maybe<&2, Od.Fns()>}, New(rest, g))

def new.none(es: Es()) -> New(es, Nil{}):
  match es:
    case Nil{}:
      Unit{}
    case Con{Be.Edit{_, _, _}, +rest}:
      ({==}, new.none(rest))

def flip.no(c: Cmp, h: {Cmp.is_eq(c) == False{} : Bool}) -> {Cmp.is_eq(Ord.flip(c)) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      h
    case GT{}:
      {==}

def new.put(es: Es(), +h: Nt.Home, +p: Maybe<&2, Od.Fns()>, +g: Ch.Reg(), +ig: G.Is(Od.Fns(), g), +e: {Tu.Edited(Od.Fns(), es, h) == None{} : Maybe<&2, Be.Edit<Od.Fns()>>}, n: New(es, g)) -> New(es, G.Reg.put(Od.Fns(), g, h, p)):
  match es n:
    case Nil{} _:
      Unit{}
    case Con{Be.Edit{+i, +o, +q}, +rest} Tuple{a, more}:
      +b = Cmp.is_eq(Hm.Home.cmp(h, i))
      +ne = Tu.none.l(Od.Fns(), b, Be.Edit{i, o, q}, Tu.Edited(Od.Fns(), rest, h), e)
      +c = Hm.Home.cmp(h, i)
      +ni : {Cmp.is_eq(Hm.Home.cmp(i, h)) == False{} : Bool} = (%Equal.sym(Cmp, Hm.Home.cmp(i, h), Ord.flip(c), G.flip.is(h, i, c, {==})) : {Cmp.is_eq(_) == False{} : Bool}; flip.no(c, ne))
      (K.trans3(Maybe<&2, Od.Fns()>, G.Get(Od.Fns(), G.Reg.put(Od.Fns(), g, h, p), i), S.At(Od.Fns(), Hm.Home.cmp(i, h), p, G.Get(Od.Fns(), g, i)), G.Get(Od.Fns(), g, i), None{},
        G.get.put(Od.Fns(), p, g, h, i, ig), G.at.no(Od.Fns(), Hm.Home.cmp(i, h), p, G.Get(Od.Fns(), g, i), ni), a),
        new.put(rest, h, p, g, ig, Tu.none.r(Od.Fns(), b, Be.Edit{i, o, q}, Tu.Edited(Od.Fns(), rest, h), e), more))

def first.same(es: Es(), +xs: Od.Fns(), +ys: Od.Fns(), +h: Od.Ord(xs, ys)) -> Od.Ord(Rl.Objects.first(es, xs), Rl.Objects.first(es, ys)):
  match es:
    case Nil{}:
      h
    case Con{Be.Edit{_, _, None{}}, +rest}:
      first.same(rest, xs, ys, h)
    case Con{Be.Edit{_, _, Some{+o}}, +rest}:
      first.same(rest, Od.Cat(o, xs), Od.Cat(o, ys), Od.app.l(o, xs, ys, h))

def first.next(p: Maybe<&2, Od.Fns()>, +h: Nt.Home, +o: Maybe<&2, Od.Fns()>, +rest: Es(), +x: Od.Fns()) -> {Rl.Objects.first(Con{Be.Edit{h, o, p}, rest}, x) == Rl.Objects.first(rest, Od.Cat(Pk.Of(p), x)) : Od.Fns()}:
  match p:
    case None{}:
      {==}
    case Some{_}:
      {==}

# the functions of the edits are those of the homes that they make
def first.flat(es: Es(), +g: Ch.Reg(), +r: Od.Fns(), -old: Ch.Reg(), +ig: G.Is(Od.Fns(), g), f: Tu.Fair(Od.Fns(), es, old), n: New(es, g)) ->
  Od.Ord(Rl.Objects.first(es, Od.Cat(Ch.Flat(g), r)), Od.Cat(Ch.Flat(G.Reg.edits(Od.Fns(), es, g)), r)):
  match es f n:
    case Nil{} _ _:
      Od.refl(Od.Cat(Ch.Flat(g), r))
    case Con{Be.Edit{+h, +o, +p}, +rest} Tuple{_, Tuple{_, Tuple{+e, more}}} Tuple{a, others}:
      +g1 = G.Reg.put(Od.Fns(), g, h, p)
      +x = Od.Cat(Ch.Flat(g), r)
      +y = Od.Cat(Ch.Flat(g1), r)
      +end = Od.Cat(Ch.Flat(G.Reg.edits(Od.Fns(), rest, g1)), r)
      %Equal.sym(Od.Fns(), Rl.Objects.first(Con{Be.Edit{h, o, p}, rest}, x), Rl.Objects.first(rest, Od.Cat(Pk.Of(p), x)), first.next(p, h, o, rest, x)) : Od.Ord(_, end)
      Od.then(Rl.Objects.first(rest, Od.Cat(Pk.Of(p), x)), Rl.Objects.first(rest, y), end,
        first.same(rest, Od.Cat(Pk.Of(p), x), y, Od.sym(y, Od.Cat(Pk.Of(p), x),
          Ch.behind(Nil{}, Pk.Of(p), Ch.Flat(g1), Ch.Flat(g), r, (%a : Od.Ord(Od.Cat(Pk.Of(_), Ch.Flat(g1)), Od.Cat(Pk.Of(p), Ch.Flat(g))); Ch.put.flat(p, g, h))))),
        first.flat(rest, g1, r, old, G.put.is(Od.Fns(), p, g, h, ig), more, new.put(rest, h, p, g, ig, e, others)))

# FACT: two lists of edits that make the same homes from nothing have the same functions
def first.any(+es: Es(), +fe: Es(), +r: Od.Fns(), a: Tu.Fair(Od.Fns(), es, Nil{}), b: Tu.Fair(Od.Fns(), fe, Nil{}), +e: {G.Reg.edits(Od.Fns(), fe, Nil{}) == G.Reg.edits(Od.Fns(), es, Nil{}) : Ch.Reg()}) ->
  Od.Ord(Rl.Objects.first(es, r), Rl.Objects.first(fe, r)):
  Od.then(Rl.Objects.first(es, r), Od.Cat(Ch.Flat(G.Reg.edits(Od.Fns(), es, Nil{})), r), Rl.Objects.first(fe, r), first.flat(es, Nil{}, r, Nil{}, Unit{}, a, new.none(es)),
    (%e : Od.Ord(Od.Cat(Ch.Flat(_), r), Rl.Objects.first(fe, r));
      Od.sym(Rl.Objects.first(fe, r), Od.Cat(Ch.Flat(G.Reg.edits(Od.Fns(), fe, Nil{})), r), first.flat(fe, Nil{}, r, Nil{}, Unit{}, b, new.none(fe)))))

# What a turn promises
# --------------------

def ground.real(+o: Bd.Own, t: Bo.Turn(), +us: Bo.Turns(), a: Bo.Asked(t, us, Bo.Own(o))) -> Mr.Real(Mr.Ground(Tu.Turn.runtime(Ed.Runtime, Od.Fns(), t))):
  match t a:
    case Tu.Turn{+rt, +es, _, _} Tuple{_, Tuple{_, Tuple{+fs, Tuple{e, _}}}}:
      Mr.own.real(o, rt, (fs, e))

def turn.real(+o: Bd.Own, +t: Bo.Turn(), +us: Bo.Turns(), +a: Bo.Asked(t, us, Bo.Own(o))) -> Mr.Real(Bo.Bodies(Tu.Turn.edits(Ed.Runtime, Od.Fns(), t), Tu.Turn.runtime(Ed.Runtime, Od.Fns(), t))):
  (_, (m, _)) = a
  Mr.makes.real(Tu.Turn.edits(Ed.Runtime, Od.Fns(), t), Mr.Ground(Tu.Turn.runtime(Ed.Runtime, Od.Fns(), t)), m, ground.real(o, t, us, a))

# for any runtime, so that a checker does not link to compare
def one.any(t: Bo.Turn(), +rt: Ed.Runtime) -> {Bo.Out(t, Nil{}, rt) == Ed.Linked.step(Ed.Linked.empty(Ed.Runtime.box(rt)), Tu.Turn.runtime(Ed.Runtime, Od.Fns(), t), Tu.Turn.edits(Ed.Runtime, Od.Fns(), t), C.Locals.few()) : Be.LinkOut<Ed.Linked, Ed.Patch>}:
  match t:
    case Tu.Turn{_, _, _, _}:
      {==}

def box.is(+o: Bd.Own) -> {Ed.Runtime.box(Bo.Own(o)) == Lk.Box{} : Lk.Box}:
  {==}

def one.step(+t: Bo.Turn(), +o: Bd.Own) -> {Bo.Out(t, Nil{}, Bo.Own(o)) == Ed.Linked.step(Ed.Linked.empty(Lk.Box{}), Tu.Turn.runtime(Ed.Runtime, Od.Fns(), t), Tu.Turn.edits(Ed.Runtime, Od.Fns(), t), C.Locals.few()) : Be.LinkOut<Ed.Linked, Ed.Patch>}:
  %box.is(o) : {Bo.Out(t, Nil{}, Bo.Own(o)) == Ed.Linked.step(Ed.Linked.empty(_), Tu.Turn.runtime(Ed.Runtime, Od.Fns(), t), Tu.Turn.edits(Ed.Runtime, Od.Fns(), t), C.Locals.few()) : Be.LinkOut<Ed.Linked, Ed.Patch>}
  one.any(t, Bo.Own(o))

# LAW: S6 for one turn
def one.fits(+o: Bd.Own, +t: Bo.Turn(), +fe: Es(), +a: Bo.Asked(t, Nil{}, Bo.Own(o)), f: Bo.Fresh(fe, [t])) ->
  {Tu.Out.fits(Ed.Linked, Ed.Patch, Bo.Out(t, Nil{}, Bo.Own(o))) ==
    Maybe.is_some(&2, List<&2, Word(8n)>, C.Bodies.bytes.of(Lk.Box{}, Bo.Bodies(fe, Tu.Turn.runtime(Ed.Runtime, Od.Fns(), t)), C.Locals.few())) : Bool}:
  (fair, _) = a
  (fresh, e) = f
  +r = Tu.Turn.runtime(Ed.Runtime, Od.Fns(), t)
  +es = Tu.Turn.edits(Ed.Runtime, Od.Fns(), t)
  +real = turn.real(o, t, Nil{}, a)
  %Equal.sym(Be.LinkOut<Ed.Linked, Ed.Patch>, Bo.Out(t, Nil{}, Bo.Own(o)), Ed.Linked.step(Ed.Linked.empty(Lk.Box{}), r, es, C.Locals.few()), one.step(t, o)) :
    {Ff.Fit(_) == Ff.Fresh(Bo.Bodies(fe, r), C.Locals.few()) : Bool}
  Equal.trans(Bool, Ff.Fit(Ed.Linked.step(Ed.Linked.empty(Lk.Box{}), r, es, C.Locals.few())), Ff.Fresh(Bo.Bodies(es, r), C.Locals.few()), Ff.Fresh(Bo.Bodies(fe, r), C.Locals.few()),
    Ff.first.fits(r, es, C.Locals.few(), Mr.real.sized(Bo.Bodies(es, r), real), Mr.real.full(Bo.Bodies(es, r), real)),
    Fo.fresh.order(Bo.Bodies(es, r), Bo.Bodies(fe, r), C.Locals.few(), first.any(es, fe, Mr.Ground(r), fair, fresh, e)))
