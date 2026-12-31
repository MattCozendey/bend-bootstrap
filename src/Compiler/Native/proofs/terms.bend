# One operation in two environments that are alike
# ================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/view.bend as V
import ../impl.bend as Nt
import ../calls.bend as Nc
import ./alike.bend as A
import ../../../Shared/proofs/nums.bend as Nu

# If a then b, as one Bool
# ------------------------

def Imp(a: Bool, b: Bool) -> Data:
  A.T(Bool.or(Bool.not(a), b))

def imp.of(a: Bool, -b: Bool, f: A.T(a) -> A.T(b)) -> Imp(a, b):
  match a:
    case True{}:
      f({==})
    case False{}:
      {==}

def imp.use(a: Bool, -b: Bool, h: Imp(a, b), g: A.T(a)) -> A.T(b):
  match a:
    case True{}:
      h
    case False{}:
      K.ff(A.T(b), g)

# Terms
# -----

# when g: what is a term in e is one in u
def Terms(+g: Bool, +e: Fl.Val, +u: Fl.Val) -> Data:
  A.T(A.All(Fl.Val.length(e), A.Ask.term{g, e, u}))

def May.term(m: A.MV()) -> Bool:
  Fl.Val.is_term(Maybe.default(&2, Fl.Val, m, Fl.Val.nil{}))

def terms.of(+g: Bool, +e: Fl.Val, +u: Fl.Val, f: @+i: Nat -> A.T(g) -> A.T(A.Term(e, i)) -> A.T(A.Term(u, i))) -> Terms(g, e, u):
  A.all.of(Fl.Val.length(e), A.Ask.term{g, e, u}, +i => imp.of(g, Bool.or(Bool.not(A.Term(e, i)), A.Term(u, i)),
    a => imp.of(A.Term(e, i), A.Term(u, i), b => f(i, a, b))))

def terms.at.if(b: Bool, +g: Bool, +e: Fl.Val, +u: Fl.Val, +i: Nat, l: {Nat.is_lt(i, Fl.Val.length(e)) == b : Bool}, h: Terms(g, e, u), tg: A.T(g), te: A.T(A.Term(e, i))) ->
  A.T(A.Term(u, i)):
  match b:
    case True{}:
      imp.use(A.Term(e, i), A.Term(u, i), imp.use(g, Bool.or(Bool.not(A.Term(e, i)), A.Term(u, i)), A.all.at(Fl.Val.length(e), i, A.Ask.term{g, e, u}, l, h), tg), te)
    case False{}:
      K.ff(A.T(A.Term(u, i)), (%A.out.at(e, i, l) : {May.term(_) == True{} : Bool}; te))

def terms.at(+g: Bool, +e: Fl.Val, +u: Fl.Val, +i: Nat, h: Terms(g, e, u), tg: A.T(g), te: A.T(A.Term(e, i))) -> A.T(A.Term(u, i)):
  terms.at.if(Nat.is_lt(i, Fl.Val.length(e)), g, e, u, i, {==}, h, tg, te)

def terms.refl(+g: Bool, +e: Fl.Val) -> Terms(g, e, e):
  terms.of(g, e, e, +i => _ => te => te)

# At the start: the values that came for the holes are terms
def may.term(m: A.MV(), h: A.T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, m, Fl.Val.opq{}))), g: A.T(Maybe.is_some(&2, Fl.Val, m))) -> A.T(May.term(m)):
  match m:
    case Some{+x}:
      h
    case None{}:
      g

def term.some(m: A.MV(), h: A.T(May.term(m))) -> A.T(Maybe.is_some(&2, Fl.Val, m)):
  match m:
    case Some{+x}:
      {==}
    case None{}:
      h

def held.at.if(b: Bool, +j: Nat, +i: Nat, +u: Fl.Val, -r: Bool, -t: Bool, e: {Nat.is_eq(j, i) == b : Bool}, h: A.T(Bool.or(b, r)),
  +g: A.T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, Fl.Val.at(u, j), Fl.Val.opq{})) && t),
  rest: A.T(r) -> A.T(t) -> A.T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, Fl.Val.at(u, i), Fl.Val.opq{})))) ->
  A.T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, Fl.Val.at(u, i), Fl.Val.opq{}))):
  match b:
    case True{}:
      %K.eq.nat(j, i, e) : A.T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, Fl.Val.at(u, _), Fl.Val.opq{})))
      K.and.l(Fl.Val.is_term(Maybe.default(&2, Fl.Val, Fl.Val.at(u, j), Fl.Val.opq{})), t, g)
    case False{}:
      rest(h, K.and.r(Fl.Val.is_term(Maybe.default(&2, Fl.Val, Fl.Val.at(u, j), Fl.Val.opq{})), t, g))

def held.at(hs: Nc.Holes(), +i: Nat, +u: Fl.Val, h: A.T(Nc.Holes.has(hs, i)), g: A.T(Nc.Holes.are_terms(hs, u))) ->
  A.T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, Fl.Val.at(u, i), Fl.Val.opq{}))):
  match hs:
    case Nil{}:
      K.ff(A.T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, Fl.Val.at(u, i), Fl.Val.opq{}))), h)
    case Con{+j, +rest}:
      held.at.if(Nat.is_eq(j, i), j, i, u, Nc.Holes.has(rest, i), Nc.Holes.are_terms(rest, u), {==}, h, g, h2 => g2 => held.at(rest, i, u, h2, g2))

def some.same(+e: Fl.Val, +u: Fl.Val, +i: Nat, n: {Fl.Val.length(e) == Fl.Val.length(u) : Nat}) ->
  {Maybe.is_some(&2, Fl.Val, Fl.Val.at(e, i)) == Maybe.is_some(&2, Fl.Val, Fl.Val.at(u, i)) : Bool}:
  %Equal.sym(Bool, Maybe.is_some(&2, Fl.Val, Fl.Val.at(e, i)), Nat.is_lt(i, Fl.Val.length(e)), A.at.some(e, i)) : {_ == Maybe.is_some(&2, Fl.Val, Fl.Val.at(u, i)) : Bool}
  %Equal.sym(Bool, Maybe.is_some(&2, Fl.Val, Fl.Val.at(u, i)), Nat.is_lt(i, Fl.Val.length(u)), A.at.some(u, i)) : {Nat.is_lt(i, Fl.Val.length(e)) == _ : Bool}
  Equal.cong(Nat, Bool, z => Nat.is_lt(i, z), Fl.Val.length(e), Fl.Val.length(u), n)

def start.if(b: Bool, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +i: Nat, q: {Nc.Holes.has(hs, i) == b : Bool}, +h: A.Same(hs, e, u), g: A.T(Nc.Holes.are_terms(hs, u)), t: A.T(A.Term(e, i))) ->
  A.T(A.Term(u, i)):
  match b:
    case True{}:
      may.term(Fl.Val.at(u, i), held.at(hs, i, u, q, g), (%some.same(e, u, i, A.same.length(hs, e, u, h)) : A.T(_); term.some(Fl.Val.at(e, i), t)))
    case False{}:
      %A.same.at(hs, e, u, i, h, q) : A.T(May.term(_))
      t

def terms.start(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +h: A.Same(hs, e, u)) -> Terms(Nc.Holes.are_terms(hs, u), e, u):
  terms.of(Nc.Holes.are_terms(hs, u), e, u, +i => g => t => start.if(Nc.Holes.has(hs, i), hs, e, u, i, {==}, h, g, t))

# More values
# -----------

def term.pick(b: Bool, -x: A.MV(), -y: A.MV(), -v: A.MV(), -w: A.MV(), h: A.T(May.term(Fl.Pick.val(b, x, v))), f: A.T(May.term(x)) -> A.T(May.term(y)),
  g: A.T(May.term(v)) -> A.T(May.term(w))) -> A.T(May.term(Fl.Pick.val(b, y, w))):
  match b:
    case True{}:
      f(h)
    case False{}:
      g(h)

def term.append(+g: Bool, +e: Fl.Val, +u: Fl.Val, +vs: Fl.Val, +ws: Fl.Val, +i: Nat, n: {Fl.Val.length(e) == Fl.Val.length(u) : Nat}, h: Terms(g, e, u), tg: A.T(g),
  f: @+j: Nat -> A.T(May.term(Fl.Val.at(vs, j))) -> A.T(May.term(Fl.Val.at(ws, j))), t: A.T(A.Term(Fl.Val.append(e, vs), i))) -> A.T(A.Term(Fl.Val.append(u, ws), i)):
  %Equal.sym(A.MV(), Fl.Val.at(Fl.Val.append(u, ws), i), A.Picked(u, ws, i), A.at.picked(u, ws, i)) : A.T(May.term(_))
  %n : A.T(May.term(Fl.Pick.val(Nat.is_lt(i, _), Fl.Val.at(u, i), Fl.Val.at(ws, Nat.sub(i, _)))))
  term.pick(Nat.is_lt(i, Fl.Val.length(e)), Fl.Val.at(e, i), Fl.Val.at(u, i), Fl.Val.at(vs, Nat.sub(i, Fl.Val.length(e))), Fl.Val.at(ws, Nat.sub(i, Fl.Val.length(e))),
    (%A.at.picked(e, vs, i) : A.T(May.term(_)); t), x => terms.at(g, e, u, i, h, tg, x), f(Nat.sub(i, Fl.Val.length(e))))

def terms.append(+g: Bool, +e: Fl.Val, +u: Fl.Val, +vs: Fl.Val, +n: {Fl.Val.length(e) == Fl.Val.length(u) : Nat}, +h: Terms(g, e, u)) ->
  Terms(g, Fl.Val.append(e, vs), Fl.Val.append(u, vs)):
  terms.of(g, Fl.Val.append(e, vs), Fl.Val.append(u, vs), +i => tg => t => term.append(g, e, u, vs, vs, i, n, h, tg, +j => x => x, t))

def term.one(+v: Fl.Val, +w: Fl.Val, k: Nat, h: Imp(Fl.Val.is_term(v), Fl.Val.is_term(w)), t: A.T(May.term(Fl.Val.at(A.One(v), k)))) -> A.T(May.term(Fl.Val.at(A.One(w), k))):
  match k:
    case 0n:
      imp.use(Fl.Val.is_term(v), Fl.Val.is_term(w), h, t)
    case 1n+_:
      t

def terms.cell(+g: Bool, +e: Fl.Val, +u: Fl.Val, +v: Fl.Val, +w: Fl.Val, +n: {Fl.Val.length(e) == Fl.Val.length(u) : Nat}, +h: Terms(g, e, u),
  +k: Imp(Fl.Val.is_term(v), Fl.Val.is_term(w))) -> Terms(g, Fl.Val.append(e, A.One(v)), Fl.Val.append(u, A.One(w))):
  terms.of(g, Fl.Val.append(e, A.One(v)), Fl.Val.append(u, A.One(w)), +i => tg => t => term.append(g, e, u, A.One(v), A.One(w), i, n, h, tg, +j => x => term.one(v, w, j, k, x), t))

# Atoms that are there
# --------------------

def atom.same(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, a: Fl.Atom, h: A.Same(hs, e, u), t: A.T(Nc.Atom.is_there(a, hs))) -> {Fl.Atom.val(e, a) == Fl.Atom.val(u, a) : A.MV()}:
  match a:
    case Fl.Atom.loc{+i}:
      A.same.at(hs, e, u, i, h, K.not.t(Nc.Holes.has(hs, i), t))
    case Fl.Atom.imm{+v}:
      {==}

def atoms.same(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, as: List<&2, Fl.Atom>, +h: A.Same(hs, e, u), +t: A.T(Nc.Atoms.are_there(as, hs))) ->
  {Fl.Atom.vals(e, as) == Fl.Atom.vals(u, as) : A.MV()}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.cong2(A.MV(), A.MV(), A.MV(), x => y => Fl.Atom.vals.con(x, y), Fl.Atom.val(e, a), Fl.Atom.val(u, a), Fl.Atom.vals(e, rest), Fl.Atom.vals(u, rest),
        atom.same(hs, e, u, a, h, K.and.l(Nc.Atom.is_there(a, hs), Nc.Atoms.are_there(rest, hs), t)),
        atoms.same(hs, e, u, rest, h, K.and.r(Nc.Atom.is_there(a, hs), Nc.Atoms.are_there(rest, hs), t)))

def atoms.fine(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, as: List<&2, Fl.Atom>, +h: A.Same(hs, e, u), +t: A.T(Nc.Atoms.are_there(as, hs))) ->
  {Fl.Atoms.are_terms(e, as) == Fl.Atoms.are_terms(u, as) : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.cong2(A.MV(), Bool, Bool, x => y => May.term(x) && y, Fl.Atom.val(e, a), Fl.Atom.val(u, a), Fl.Atoms.are_terms(e, rest), Fl.Atoms.are_terms(u, rest),
        atom.same(hs, e, u, a, h, K.and.l(Nc.Atom.is_there(a, hs), Nc.Atoms.are_there(rest, hs), t)),
        atoms.fine(hs, e, u, rest, h, K.and.r(Nc.Atom.is_there(a, hs), Nc.Atoms.are_there(rest, hs), t)))

# Operations that use no hole
# ---------------------------

# o does the same in both
def Op.Same(+o: Fl.Op, +e: Fl.Val, +u: Fl.Val) -> Data:
  K.P2({Fl.Op.run(o, e) == Fl.Op.run(o, u) : A.MV()}, {Fl.Op.is_fine(o, e) == Fl.Op.is_fine(o, u) : Bool})

def Second(two: Bool, m: A.MV()) -> Bool:
  match two:
    case True{}:
      Maybe.is_some(&2, Nt.Number, Fl.Val.number(Maybe.default(&2, Fl.Val, m, Fl.Val.nil{})))
    case False{}:
      True{}

def second.same(two: Bool, -e: Fl.Val, -b: Fl.Atom) -> {Second(two, Fl.Atom.val(e, b)) == Fl.Second.is_fine(two, e, b) : Bool}:
  match two:
    case True{}:
      {==}
    case False{}:
      {==}

def second.both(+two: Bool, +e: Fl.Val, +u: Fl.Val, +b: Fl.Atom, h: {Fl.Atom.val(e, b) == Fl.Atom.val(u, b) : A.MV()}) -> {Fl.Second.is_fine(two, e, b) == Fl.Second.is_fine(two, u, b) : Bool}:
  %second.same(two, e, b) : {_ == Fl.Second.is_fine(two, u, b) : Bool}
  %second.same(two, u, b) : {Second(two, Fl.Atom.val(e, b)) == _ : Bool}
  Equal.cong(A.MV(), Bool, x => Second(two, x), Fl.Atom.val(e, b), Fl.Atom.val(u, b), h)

def pick.same(m: Maybe<&2, Bool>, +e: Fl.Val, +u: Fl.Val, +x: Fl.Atom, +y: Fl.Atom, h: {Fl.Atom.val(e, x) == Fl.Atom.val(u, x) : A.MV()}, g: {Fl.Atom.val(e, y) == Fl.Atom.val(u, y) : A.MV()}) ->
  {Maybe.bind(&2, Bool, Fl.Val, m, c => Fl.Atom.val(e, Fl.Pick.atom(c, x, y))) == Maybe.bind(&2, Bool, Fl.Val, m, c => Fl.Atom.val(u, Fl.Pick.atom(c, x, y))) : A.MV()}:
  match m:
    case None{}:
      {==}
    case Some{True{}}:
      h
    case Some{False{}}:
      g

def pick.all(+r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, +x: Fl.Atom, +y: Fl.Atom, +e: Fl.Val, +u: Fl.Val, ha: {Fl.Atom.val(e, a) == Fl.Atom.val(u, a) : A.MV()}, hb: {Fl.Atom.val(e, b) == Fl.Atom.val(u, b) : A.MV()},
  hx: {Fl.Atom.val(e, x) == Fl.Atom.val(u, x) : A.MV()}, hy: {Fl.Atom.val(e, y) == Fl.Atom.val(u, y) : A.MV()}) ->
  {Fl.Op.run(Fl.Op.pick{r, a, b, x, y}, e) == Fl.Op.run(Fl.Op.pick{r, a, b, x, y}, u) : A.MV()}:
  %ha : {Fl.Op.run(Fl.Op.pick{r, a, b, x, y}, e) == Maybe.bind(&2, Bool, Fl.Val, Fl.Rel.maybe(r, _, Fl.Atom.val(u, b)), c => Fl.Atom.val(u, Fl.Pick.atom(c, x, y))) : A.MV()}
  %hb : {Fl.Op.run(Fl.Op.pick{r, a, b, x, y}, e) == Maybe.bind(&2, Bool, Fl.Val, Fl.Rel.maybe(r, Fl.Atom.val(e, a), _), c => Fl.Atom.val(u, Fl.Pick.atom(c, x, y))) : A.MV()}
  pick.same(Fl.Rel.maybe(r, Fl.Atom.val(e, a), Fl.Atom.val(e, b)), e, u, x, y, hx, hy)

def op.same(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, o: Fl.Op, +h: A.Same(hs, e, u), +t: A.T(Nc.Op.is_there(o, hs))) -> Op.Same(o, e, u):
  match o:
    case Fl.Op.tup{+q, +a, +b}:
      +ha = atom.same(hs, e, u, a, h, K.and.l(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(b, hs), t))
      +hb = atom.same(hs, e, u, b, h, K.and.r(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(b, hs), t))
      (K.cong2(A.MV(), A.MV(), A.MV(), x => y => Maybe.bind(&2, Fl.Val, Fl.Val, x, v => Maybe.bind(&2, Fl.Val, Fl.Val, y, w => Some{Fl.Val.tup{q, v, w}})),
        Fl.Atom.val(e, a), Fl.Atom.val(u, a), Fl.Atom.val(e, b), Fl.Atom.val(u, b), ha, hb),
        K.cong2(A.MV(), A.MV(), Bool, x => y => May.term(x) && May.term(y), Fl.Atom.val(e, a), Fl.Atom.val(u, a), Fl.Atom.val(e, b), Fl.Atom.val(u, b), ha, hb))
    case Fl.Op.con{+a, +b}:
      +ha = atom.same(hs, e, u, a, h, K.and.l(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(b, hs), t))
      (K.cong2(A.MV(), A.MV(), A.MV(), x => y => Maybe.bind(&2, Fl.Val, Fl.Val, x, v => Maybe.bind(&2, Fl.Val, Fl.Val, y, w => Some{Fl.Val.con{v, w}})),
        Fl.Atom.val(e, a), Fl.Atom.val(u, a), Fl.Atom.val(e, b), Fl.Atom.val(u, b), ha,
        atom.same(hs, e, u, b, h, K.and.r(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(b, hs), t))),
        Equal.cong(A.MV(), Bool, x => May.term(x), Fl.Atom.val(e, a), Fl.Atom.val(u, a), ha))
    case Fl.Op.ctor{+k, +as}:
      (Equal.cong(A.MV(), A.MV(), m => Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.pack(k, vs), m), Fl.Atom.vals(e, as), Fl.Atom.vals(u, as), atoms.same(hs, e, u, as, h, t)),
        atoms.fine(hs, e, u, as, h, t))
    case Fl.Op.fun{+f, +as}:
      (Equal.cong(A.MV(), A.MV(), m => Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.fun{f, vs}, m), Fl.Atom.vals(e, as), Fl.Atom.vals(u, as), atoms.same(hs, e, u, as, h, t)), {==})
    case Fl.Op.exp{+f, +as}:
      (Equal.cong(A.MV(), A.MV(), m => Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.exp{f, vs}, m), Fl.Atom.vals(e, as), Fl.Atom.vals(u, as), atoms.same(hs, e, u, as, h, t)), {==})
    case Fl.Op.prim{+p, +a, +b}:
      +hb = atom.same(hs, e, u, b, h, K.and.r(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(b, hs), t))
      (K.cong2(A.MV(), A.MV(), A.MV(), x => y => Maybe.bind(&2, Fl.Val, Fl.Val, x, v => Maybe.bind(&2, Fl.Val, Fl.Val, y, w => Fl.Prim.run(p, v, w))),
        Fl.Atom.val(e, a), Fl.Atom.val(u, a), Fl.Atom.val(e, b), Fl.Atom.val(u, b), atom.same(hs, e, u, a, h, K.and.l(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(b, hs), t)), hb),
        second.both(Nt.Prim.is_two(p), e, u, b, hb))
    case Fl.Op.pick{+r, +a, +b, +x, +y}:
      +A1 = Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs)
      +t1 = K.and.l(A1 && Nc.Atom.is_there(x, hs), Nc.Atom.is_there(y, hs), t)
      +t2 = K.and.l(A1, Nc.Atom.is_there(x, hs), t1)
      +hb = atom.same(hs, e, u, b, h, K.and.r(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(b, hs), t2))
      (pick.all(r, a, b, x, y, e, u, atom.same(hs, e, u, a, h, K.and.l(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(b, hs), t2)), hb,
        atom.same(hs, e, u, x, h, K.and.r(A1, Nc.Atom.is_there(x, hs), t1)), atom.same(hs, e, u, y, h, K.and.r(A1 && Nc.Atom.is_there(x, hs), Nc.Atom.is_there(y, hs), t))),
        second.both(Nt.Rel.is_two(r), e, u, b, hb))
    case Fl.Op.whole{+a}:
      +ha = atom.same(hs, e, u, a, h, t)
      (Equal.cong(A.MV(), A.MV(), m => Maybe.map(&2, Fl.Val, Fl.Val, v => Fl.Val.whole(v), m), Fl.Atom.val(e, a), Fl.Atom.val(u, a), ha),
        Equal.cong(A.MV(), Bool, x => May.term(x), Fl.Atom.val(e, a), Fl.Atom.val(u, a), ha))

# Operations that put a hole in a cell
# ------------------------------------

def Has(m: A.MV()) -> Bool:
  Maybe.is_some(&2, Fl.Val, m)

def atom.some(+e: Fl.Val, +u: Fl.Val, a: Fl.Atom, n: {Fl.Val.length(e) == Fl.Val.length(u) : Nat}) -> {Has(Fl.Atom.val(e, a)) == Has(Fl.Atom.val(u, a)) : Bool}:
  match a:
    case Fl.Atom.loc{+i}:
      some.same(e, u, i, n)
    case Fl.Atom.imm{+v}:
      {==}

def con.some(a: A.MV(), b: A.MV()) -> {Has(Fl.Atom.vals.con(a, b)) == (Has(a) && Has(b)) : Bool}:
  match a b:
    case Some{_} Some{_}:
      {==}
    case Some{_} None{}:
      {==}
    case None{} Some{_}:
      {==}
    case None{} None{}:
      {==}

def atoms.some(+e: Fl.Val, +u: Fl.Val, as: List<&2, Fl.Atom>, +n: {Fl.Val.length(e) == Fl.Val.length(u) : Nat}) -> {Has(Fl.Atom.vals(e, as)) == Has(Fl.Atom.vals(u, as)) : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      %Equal.sym(Bool, Has(Fl.Atom.vals.con(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest))), Has(Fl.Atom.val(e, a)) && Has(Fl.Atom.vals(e, rest)), con.some(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest))) :
        {_ == Has(Fl.Atom.vals.con(Fl.Atom.val(u, a), Fl.Atom.vals(u, rest))) : Bool}
      %Equal.sym(Bool, Has(Fl.Atom.vals.con(Fl.Atom.val(u, a), Fl.Atom.vals(u, rest))), Has(Fl.Atom.val(u, a)) && Has(Fl.Atom.vals(u, rest)), con.some(Fl.Atom.val(u, a), Fl.Atom.vals(u, rest))) :
        {(Has(Fl.Atom.val(e, a)) && Has(Fl.Atom.vals(e, rest))) == _ : Bool}
      K.cong2(Bool, Bool, Bool, x => y => x && y, Has(Fl.Atom.val(e, a)), Has(Fl.Atom.val(u, a)), Has(Fl.Atom.vals(e, rest)), Has(Fl.Atom.vals(u, rest)), atom.some(e, u, a, n), atoms.some(e, u, rest, n))

def Got(+m: A.MV()) -> Data:
  A.Ex(Fl.Val, w => {m == Some{w} : A.MV()})

def got(m: A.MV(), h: A.T(Has(m))) -> Got(m):
  match m:
    case Some{+x}:
      (x, {==})
    case None{}:
      K.ff(Got(None{}), h)

# an operation on two values gives something when both are there
def two.some(a: A.MV(), b: A.MV(), -f: Fl.Val -> Fl.Val -> Fl.Val) ->
  {Has(Maybe.bind(&2, Fl.Val, Fl.Val, a, x => Maybe.bind(&2, Fl.Val, Fl.Val, b, y => Some{f(x, y)}))) == (Has(a) && Has(b)) : Bool}:
  match a b:
    case Some{_} Some{_}:
      {==}
    case Some{_} None{}:
      {==}
    case None{} Some{_}:
      {==}
    case None{} None{}:
      {==}

def map.some(m: A.MV(), -f: Fl.Val -> Fl.Val) -> {Has(Maybe.map(&2, Fl.Val, Fl.Val, f, m)) == Has(m) : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

def two.same(+a: A.MV(), +b: A.MV(), +c: A.MV(), +d: A.MV(), -f: Fl.Val -> Fl.Val -> Fl.Val, ac: {Has(a) == Has(c) : Bool}, bd: {Has(b) == Has(d) : Bool}) ->
  {Has(Maybe.bind(&2, Fl.Val, Fl.Val, a, x => Maybe.bind(&2, Fl.Val, Fl.Val, b, y => Some{f(x, y)}))) ==
    Has(Maybe.bind(&2, Fl.Val, Fl.Val, c, x => Maybe.bind(&2, Fl.Val, Fl.Val, d, y => Some{f(x, y)}))) : Bool}:
  K.trans3(Bool, Has(Maybe.bind(&2, Fl.Val, Fl.Val, a, x => Maybe.bind(&2, Fl.Val, Fl.Val, b, y => Some{f(x, y)}))), Has(a) && Has(b), Has(c) && Has(d),
    Has(Maybe.bind(&2, Fl.Val, Fl.Val, c, x => Maybe.bind(&2, Fl.Val, Fl.Val, d, y => Some{f(x, y)}))),
    two.some(a, b, f), K.cong2(Bool, Bool, Bool, x => y => x && y, Has(a), Has(c), Has(b), Has(d), ac, bd),
    Equal.sym(Bool, Has(Maybe.bind(&2, Fl.Val, Fl.Val, c, x => Maybe.bind(&2, Fl.Val, Fl.Val, d, y => Some{f(x, y)}))), Has(c) && Has(d), two.some(c, d, f)))

def map.same(+m: A.MV(), +n: A.MV(), -f: Fl.Val -> Fl.Val, h: {Has(m) == Has(n) : Bool}) -> {Has(Maybe.map(&2, Fl.Val, Fl.Val, f, m)) == Has(Maybe.map(&2, Fl.Val, Fl.Val, f, n)) : Bool}:
  K.trans3(Bool, Has(Maybe.map(&2, Fl.Val, Fl.Val, f, m)), Has(m), Has(n), Has(Maybe.map(&2, Fl.Val, Fl.Val, f, n)), map.some(m, f), h,
    Equal.sym(Bool, Has(Maybe.map(&2, Fl.Val, Fl.Val, f, n)), Has(n), map.some(n, f)))

def cell.has(+e: Fl.Val, +u: Fl.Val, o: Fl.Op, +n: {Fl.Val.length(e) == Fl.Val.length(u) : Nat}, c: A.T(Nc.Op.is_cell(o))) -> {Has(Fl.Op.run(o, e)) == Has(Fl.Op.run(o, u)) : Bool}:
  match o:
    case Fl.Op.tup{+q, +a, +b}:
      two.same(Fl.Atom.val(e, a), Fl.Atom.val(e, b), Fl.Atom.val(u, a), Fl.Atom.val(u, b), x => y => Fl.Val.tup{q, x, y}, atom.some(e, u, a, n), atom.some(e, u, b, n))
    case Fl.Op.con{+a, +b}:
      two.same(Fl.Atom.val(e, a), Fl.Atom.val(e, b), Fl.Atom.val(u, a), Fl.Atom.val(u, b), x => y => Fl.Val.con{x, y}, atom.some(e, u, a, n), atom.some(e, u, b, n))
    case Fl.Op.ctor{+k, +as}:
      map.same(Fl.Atom.vals(e, as), Fl.Atom.vals(u, as), vs => Fl.Val.pack(k, vs), atoms.some(e, u, as, n))
    case Fl.Op.fun{+f, +as}:
      map.same(Fl.Atom.vals(e, as), Fl.Atom.vals(u, as), vs => Fl.Val.fun{f, vs}, atoms.some(e, u, as, n))
    case Fl.Op.exp{+f, +as}:
      map.same(Fl.Atom.vals(e, as), Fl.Atom.vals(u, as), vs => Fl.Val.exp{f, vs}, atoms.some(e, u, as, n))
    case Fl.Op.whole{+a}:
      map.same(Fl.Atom.val(e, a), Fl.Atom.val(u, a), v => Fl.Val.whole(v), atom.some(e, u, a, n))
    case Fl.Op.prim{+p, +a, +b}:
      K.ff({Has(Fl.Op.run(Fl.Op.prim{p, a, b}, e)) == Has(Fl.Op.run(Fl.Op.prim{p, a, b}, u)) : Bool}, c)
    case Fl.Op.pick{+r, +a, +b, +x, +y}:
      K.ff({Has(Fl.Op.run(Fl.Op.pick{r, a, b, x, y}, e)) == Has(Fl.Op.run(Fl.Op.pick{r, a, b, x, y}, u)) : Bool}, c)

def cell.got(+e: Fl.Val, +u: Fl.Val, +o: Fl.Op, +v: Fl.Val, +n: {Fl.Val.length(e) == Fl.Val.length(u) : Nat}, c: A.T(Nc.Op.is_cell(o)), h: {Fl.Op.run(o, e) == Some{v} : A.MV()}) -> Got(Fl.Op.run(o, u)):
  got(Fl.Op.run(o, u), (%cell.has(e, u, o, n, c) : A.T(_); %Equal.sym(A.MV(), Fl.Op.run(o, e), Some{v}, h) : A.T(Has(_)); {==}))

def atom.term(+g: Bool, +e: Fl.Val, +u: Fl.Val, a: Fl.Atom, h: Terms(g, e, u), tg: A.T(g), t: A.T(Fl.Atom.is_term(e, a))) -> A.T(Fl.Atom.is_term(u, a)):
  match a:
    case Fl.Atom.loc{+i}:
      terms.at(g, e, u, i, h, tg, t)
    case Fl.Atom.imm{+v}:
      t

def atoms.term(+g: Bool, +e: Fl.Val, +u: Fl.Val, as: List<&2, Fl.Atom>, +h: Terms(g, e, u), +tg: A.T(g), +t: A.T(Fl.Atoms.are_terms(e, as))) -> A.T(Fl.Atoms.are_terms(u, as)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.and.i(Fl.Atom.is_term(u, a), Fl.Atoms.are_terms(u, rest), atom.term(g, e, u, a, h, tg, K.and.l(Fl.Atom.is_term(e, a), Fl.Atoms.are_terms(e, rest), t)),
        atoms.term(g, e, u, rest, h, tg, K.and.r(Fl.Atom.is_term(e, a), Fl.Atoms.are_terms(e, rest), t)))

def cell.fine(+g: Bool, +e: Fl.Val, +u: Fl.Val, o: Fl.Op, +h: Terms(g, e, u), +tg: A.T(g), c: A.T(Nc.Op.is_cell(o)), +t: A.T(Fl.Op.is_fine(o, e))) -> A.T(Fl.Op.is_fine(o, u)):
  match o:
    case Fl.Op.tup{+q, +a, +b}:
      K.and.i(Fl.Atom.is_term(u, a), Fl.Atom.is_term(u, b), atom.term(g, e, u, a, h, tg, K.and.l(Fl.Atom.is_term(e, a), Fl.Atom.is_term(e, b), t)),
        atom.term(g, e, u, b, h, tg, K.and.r(Fl.Atom.is_term(e, a), Fl.Atom.is_term(e, b), t)))
    case Fl.Op.con{+a, +b}:
      atom.term(g, e, u, a, h, tg, t)
    case Fl.Op.ctor{+k, +as}:
      atoms.term(g, e, u, as, h, tg, t)
    case Fl.Op.fun{+f, +as}:
      {==}
    case Fl.Op.exp{+f, +as}:
      {==}
    case Fl.Op.whole{+a}:
      atom.term(g, e, u, a, h, tg, t)
    case Fl.Op.prim{+p, +a, +b}:
      K.ff(A.T(Fl.Op.is_fine(Fl.Op.prim{p, a, b}, u)), c)
    case Fl.Op.pick{+r, +a, +b, +x, +y}:
      K.ff(A.T(Fl.Op.is_fine(Fl.Op.pick{r, a, b, x, y}, u)), c)

# What a cell is
# --------------

def nat.term(b: Bool, -n: Nat, -k: List<&2, Word(8n)>, -vs: Fl.Val) -> A.T(Fl.Val.is_term(Fl.Pack.nat(b, n, k, vs))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def con.if.term(b: Maybe<&2, Bool>, -n: Nat, -w: Word(n), -k: List<&2, Word(8n)>, -vs: Fl.Val) -> A.T(Fl.Val.is_term(Fl.Pack.con.if(b, n, w, k, vs))):
  match b:
    case Some{_}:
      {==}
    case None{}:
      {==}

def con.term(b: Bool, +h: List<&2, Word(8n)>, +n: Nat, +w: Word(n), +k: List<&2, Word(8n)>, +vs: Fl.Val) -> A.T(Fl.Val.is_term(Fl.Pack.con(b, h, n, w, k, vs))):
  match b:
    case True{}:
      con.if.term(Pg.Program.unbit(h), n, w, k, vs)
    case False{}:
      {==}

def pack.term(+k: List<&2, Word(8n)>, +vs: Fl.Val) -> A.T(Fl.Val.is_term(Fl.Val.pack(k, vs))):
  V.pack.elim(Nt.Special.of(k), k, vs, _ => _ => r => A.T(Fl.Val.is_term(r)), {==}, n => nat.term(Nt.Nat.is_top(n), n, k, Fl.Val.con{Fl.Val.nat{n}, Fl.Val.nil{}}), {==},
    h => n => w => con.term(Nat.is_lt(n, Nu.n32()), h, n, w, k, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}),
    n => w => V.pack.u32.elim(n, w, k, m => z => Fl.Val.con{Fl.Val.word{m, z}, Fl.Val.nil{}}, _ => _ => r => A.T(Fl.Val.is_term(r)), _ => {==}, _ => _ => _ => {==}),
    _ => _ => {==})

def whole.term(v: Fl.Val, h: A.T(Fl.Val.is_term(v))) -> A.T(Fl.Val.is_term(Fl.Val.whole(v))):
  match v:
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      h
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      h
    case Fl.Val.con{_, _}:
      h

def two.term(a: A.MV(), b: A.MV(), +q: Bk.Quan, +w: Fl.Val, h: {Maybe.bind(&2, Fl.Val, Fl.Val, a, x => Maybe.bind(&2, Fl.Val, Fl.Val, b, y => Some{Fl.Val.tup{q, x, y}})) == Some{w} : A.MV()}) -> A.T(Fl.Val.is_term(w)):
  match a b:
    case Some{+x} Some{+y}:
      %K.some.inj(Fl.Val, Fl.Val.tup{q, x, y}, w, h) : A.T(Fl.Val.is_term(_))
      {==}
    case Some{+x} None{}:
      K.none.some(Fl.Val, A.T(Fl.Val.is_term(w)), w, h)
    case None{} Some{+y}:
      K.none.some(Fl.Val, A.T(Fl.Val.is_term(w)), w, h)
    case None{} None{}:
      K.none.some(Fl.Val, A.T(Fl.Val.is_term(w)), w, h)

def two.list(a: A.MV(), b: A.MV(), +w: Fl.Val, h: {Maybe.bind(&2, Fl.Val, Fl.Val, a, x => Maybe.bind(&2, Fl.Val, Fl.Val, b, y => Some{Fl.Val.con{x, y}})) == Some{w} : A.MV()}) -> A.F(Fl.Val.is_term(w)):
  match a b:
    case Some{+x} Some{+y}:
      %K.some.inj(Fl.Val, Fl.Val.con{x, y}, w, h) : A.F(Fl.Val.is_term(_))
      {==}
    case Some{+x} None{}:
      K.none.some(Fl.Val, A.F(Fl.Val.is_term(w)), w, h)
    case None{} Some{+y}:
      K.none.some(Fl.Val, A.F(Fl.Val.is_term(w)), w, h)
    case None{} None{}:
      K.none.some(Fl.Val, A.F(Fl.Val.is_term(w)), w, h)

def imp.right(a: Bool, -b: Bool, h: A.T(b)) -> Imp(a, b):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def imp.left(a: Bool, -b: Bool, h: A.F(a)) -> Imp(a, b):
  match a:
    case True{}:
      K.ft(Imp(True{}, b), h)
    case False{}:
      {==}

def pack.map(m: A.MV(), +k: List<&2, Word(8n)>, +w: Fl.Val, h: {Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.pack(k, vs), m) == Some{w} : A.MV()}) -> A.T(Fl.Val.is_term(w)):
  match m:
    case Some{+vs}:
      %K.some.inj(Fl.Val, Fl.Val.pack(k, vs), w, h) : A.T(Fl.Val.is_term(_))
      pack.term(k, vs)
    case None{}:
      K.none.some(Fl.Val, A.T(Fl.Val.is_term(w)), w, h)

def fun.map(m: A.MV(), +f: Nt.Fn, +w: Fl.Val, h: {Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.fun{f, vs}, m) == Some{w} : A.MV()}) -> A.T(Fl.Val.is_term(w)):
  match m:
    case Some{+vs}:
      %K.some.inj(Fl.Val, Fl.Val.fun{f, vs}, w, h) : A.T(Fl.Val.is_term(_))
      {==}
    case None{}:
      K.none.some(Fl.Val, A.T(Fl.Val.is_term(w)), w, h)

def exp.map(m: A.MV(), +f: Nt.Fn, +w: Fl.Val, h: {Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.exp{f, vs}, m) == Some{w} : A.MV()}) -> A.T(Fl.Val.is_term(w)):
  match m:
    case Some{+vs}:
      %K.some.inj(Fl.Val, Fl.Val.exp{f, vs}, w, h) : A.T(Fl.Val.is_term(_))
      {==}
    case None{}:
      K.none.some(Fl.Val, A.T(Fl.Val.is_term(w)), w, h)

def whole.map(m: A.MV(), +w: Fl.Val, h: {Maybe.map(&2, Fl.Val, Fl.Val, v => Fl.Val.whole(v), m) == Some{w} : A.MV()}, t: A.T(May.term(m))) -> A.T(Fl.Val.is_term(w)):
  match m:
    case Some{+v}:
      %K.some.inj(Fl.Val, Fl.Val.whole(v), w, h) : A.T(Fl.Val.is_term(_))
      whole.term(v, t)
    case None{}:
      K.none.some(Fl.Val, A.T(Fl.Val.is_term(w)), w, h)

# the cell of u is a term when that of e is one
def cell.term(+e: Fl.Val, +u: Fl.Val, o: Fl.Op, +v: Fl.Val, +w: Fl.Val, hv: {Fl.Op.run(o, e) == Some{v} : A.MV()}, hw: {Fl.Op.run(o, u) == Some{w} : A.MV()}, c: A.T(Nc.Op.is_cell(o)), t: A.T(Fl.Op.is_fine(o, u))) ->
  Imp(Fl.Val.is_term(v), Fl.Val.is_term(w)):
  match o:
    case Fl.Op.tup{+q, +a, +b}:
      imp.right(Fl.Val.is_term(v), Fl.Val.is_term(w), two.term(Fl.Atom.val(u, a), Fl.Atom.val(u, b), q, w, hw))
    case Fl.Op.con{+a, +b}:
      imp.left(Fl.Val.is_term(v), Fl.Val.is_term(w), two.list(Fl.Atom.val(e, a), Fl.Atom.val(e, b), v, hv))
    case Fl.Op.ctor{+k, +as}:
      imp.right(Fl.Val.is_term(v), Fl.Val.is_term(w), pack.map(Fl.Atom.vals(u, as), k, w, hw))
    case Fl.Op.fun{+f, +as}:
      imp.right(Fl.Val.is_term(v), Fl.Val.is_term(w), fun.map(Fl.Atom.vals(u, as), f, w, hw))
    case Fl.Op.exp{+f, +as}:
      imp.right(Fl.Val.is_term(v), Fl.Val.is_term(w), exp.map(Fl.Atom.vals(u, as), f, w, hw))
    case Fl.Op.whole{+a}:
      imp.right(Fl.Val.is_term(v), Fl.Val.is_term(w), whole.map(Fl.Atom.val(u, a), w, hw, t))
    case Fl.Op.prim{+p, +a, +b}:
      K.ff(Imp(Fl.Val.is_term(v), Fl.Val.is_term(w)), c)
    case Fl.Op.pick{+r, +a, +b, +x, +y}:
      K.ff(Imp(Fl.Val.is_term(v), Fl.Val.is_term(w)), c)
