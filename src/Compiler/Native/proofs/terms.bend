# One operation in two environments that are alike
# ================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/view.bend as V
import ../impl.bend as Nt
import ../calls.bend as Nc
import ./alike.bend as A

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
