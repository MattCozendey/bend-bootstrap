import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nat.bend as Nt
import ../../spec.bend as D
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_go.bend as Go
import ./checks_price.bend as Pc
import ./costs_work.bend as Wo
import ./solver_out.bend as O
import ./solver_part.bend as Pt
import ./solver_reach.bend as Re
import ./solver_rest.bend as R
import ./ctx.bend as Ctx
import ../../../Shared/proofs/bools.bend as Bo

# The price is fair
# =================
#
# The world of the first runs has the bodies of the book, so what a question rests on there is in each closed part of the
# book that holds it. A run costs no more than one unit for each of these defs.

# The bodies that the book gives
# ------------------------------

def kept_two(+T: Bk.Term, +v: Bk.Term, +ks: Ctx.Names(), +rest: Bool, +h: Bo.True(Bool.and(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), rest))) -> Sp.And<Bo.True(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks))), Bo.True(rest)>:
  Sp.And{K.and.l(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), rest, h), K.and.r(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), rest, h)}

# one def of the book: its terms are in ks when it is in ks, and so are the others
def head(b: Bool, +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +kept: Ctx.Defs(), +ks: Ctx.Names(), h: Bo.True(Sl.Defs.within(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, kept), ks))) -> Sp.And<Bo.True(Bool.or(Bool.not(b), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)))), Bo.True(Sl.Defs.within(kept, ks))>:
  match b:
    case True{}:
      kept_two(T, v, ks, Sl.Defs.within(kept, ks), h)
    case False{}:
      Sp.And{{==}, h}

def has_same(b: Bool, -A: Bool, h: Bo.True(Bool.or(Bool.not(b), A)), hk: Bo.True(b)) -> Bo.True(A):
  match b:
    case True{}:
      h
    case False{}:
      K.ff(Bo.True(A), hk)

def pick_if(b: Bool, +n: Ctx.Name(), +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -rest: Ctx.Defs(), +ks: Ctx.Names(), +e: {Sd.Name.is_eq(n, k) == b : Bool}, hk: Bo.True(Th.Names.has(ks, k)), h: Bo.True(Bool.or(Bool.not(Th.Names.has(ks, n)), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)))), go: Bo.True(Sl.Term.within(V.Given.body(Ev.Book.get(rest, k)), ks))) ->
  Bo.True(Sl.Term.within(V.Given.body(Ev.Book.get.if(b, Bk.Def{n, T, v, o}, Ev.Book.get(rest, k))), ks)):
  match b:
    case True{}:
      K.and.r(Sl.Term.within(T, ks), Sl.Term.within(v, ks), has_same(Th.Names.has(ks, n), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), h, (%Equal.sym(Ctx.Name(), n, k, Np.name.eq(n, k, e)) : Bo.True(Th.Names.has(ks, _)); hk)))
    case False{}:
      go

def get_two(+n: Ctx.Name(), +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -rest: Ctx.Defs(), +ks: Ctx.Names(), hk: Bo.True(Th.Names.has(ks, k)), x: Sp.And<Bo.True(Bool.or(Bool.not(Th.Names.has(ks, n)), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)))), Bo.True(Sl.Defs.within(D.Defs.keep(rest, ks), ks))>,
  go: Bo.True(Sl.Defs.within(D.Defs.keep(rest, ks), ks)) -> Bo.True(Sl.Term.within(V.Given.body(Ev.Book.get(rest, k)), ks))) -> Bo.True(Sl.Term.within(V.Given.body(Ev.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Ev.Book.get(rest, k))), ks)):
  match x:
    case Sp.And{a, b}:
      pick_if(Sd.Name.is_eq(n, k), n, k, T, v, o, rest, ks, {==}, hk, a, go(b))

def get_in(ds: Ctx.Defs(), +ks: Ctx.Names(), +k: Ctx.Name(), +hk: Bo.True(Th.Names.has(ks, k)), h: Bo.True(Sl.Defs.within(D.Defs.keep(ds, ks), ks))) -> Bo.True(Sl.Term.within(V.Given.body(Ev.Book.get(ds, k)), ks)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      get_two(n, k, T, v, o, rest, ks, hk, head(Th.Names.has(ks, n), n, T, v, o, D.Defs.keep(rest, ks), ks, h), y => get_in(rest, ks, k, hk, y))

def same_get(b: Bool, +n: Ctx.Name(), +k: Ctx.Name(), -x: Ctx.Name() -> Bk.Term, -y: Bk.Term, +ks: Ctx.Names(), e: {Sd.Name.is_eq(n, k) == b : Bool}, hx: Bo.True(Sl.Term.within(x(k), ks)), hy: Bo.True(Sl.Term.within(y, ks))) -> Bo.True(Sl.Term.within(D.World.body.if(b, x(n), y), ks)):
  match b:
    case True{}:
      %Equal.sym(Ctx.Name(), n, k, Np.name.eq(n, k, e)) : Bo.True(Sl.Term.within(x(_), ks))
      hx
    case False{}:
      hy

# the body that a hole gets is one of the book
def body_in(open: Ctx.Names(), +ds: Ctx.Defs(), +ks: Ctx.Names(), +k: Ctx.Name(), +v: Bk.Term, +hk: Bo.True(Th.Names.has(ks, k)), +h: Bo.True(Sl.Defs.within(D.Defs.keep(ds, ks), ks)), hv: Bo.True(Sl.Term.within(v, ks))) -> Bo.True(Sl.Term.within(D.World.body(open, V.World.given(open, ds), k, v), ks)):
  match open:
    case Nil{}:
      hv
    case Con{+n, +rest}:
      same_get(Sd.Name.is_eq(n, k), n, k, j => V.Given.body(Ev.Book.get(ds, j)), D.World.body(rest, V.World.given(rest, ds), k, v), ks, {==}, get_in(ds, ks, k, hk, h), body_in(rest, ds, ks, k, v, hk, h, hv))

def fill_if(b: Bool, +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +open: Ctx.Names(), +ds: Ctx.Defs(), +ks: Ctx.Names(), +e: {Th.Names.has(ks, k) == b : Bool}, +h: Bo.True(Sl.Defs.within(D.Defs.keep(ds, ks), ks)), +hd: Bo.True(Bool.or(Bool.not(b), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks))))) ->
  Bo.True(Bool.or(Bool.not(b), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(D.World.body(open, V.World.given(open, ds), k, v), ks)))):
  match b:
    case False{}:
      {==}
    case True{}:
      K.and.i(Sl.Term.within(T, ks), Sl.Term.within(D.World.body(open, V.World.given(open, ds), k, v), ks), K.and.l(Sl.Term.within(T, ks), Sl.Term.within(v, ks), hd), body_in(open, ds, ks, k, v, e, h, K.and.r(Sl.Term.within(T, ks), Sl.Term.within(v, ks), hd)))

def fill_two(+k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +rest: Ctx.Defs(), +open: Ctx.Names(), +ds: Ctx.Defs(), +ks: Ctx.Names(), +h: Bo.True(Sl.Defs.within(D.Defs.keep(ds, ks), ks)), x: Sp.And<Bo.True(Bool.or(Bool.not(Th.Names.has(ks, k)), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)))), Bo.True(Sl.Defs.within(D.Defs.keep(rest, ks), ks))>,
  go: Bo.True(Sl.Defs.within(D.Defs.keep(rest, ks), ks)) -> Bo.True(R.Closed(D.Defs.fill(rest, open, V.World.given(open, ds)), ks, ks))) -> Bo.True(Bool.and(Bool.or(Bool.not(Th.Names.has(ks, k)), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(D.World.body(open, V.World.given(open, ds), k, v), ks))), R.Closed(D.Defs.fill(rest, open, V.World.given(open, ds)), ks, ks))):
  match x:
    case Sp.And{a, b}:
      K.and.i(Bool.or(Bool.not(Th.Names.has(ks, k)), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(D.World.body(open, V.World.given(open, ds), k, v), ks))), R.Closed(D.Defs.fill(rest, open, V.World.given(open, ds)), ks, ks), fill_if(Th.Names.has(ks, k), k, T, v, open, ds, ks, {==}, h, a), go(b))

# a closed part of the book is closed in that world too
def fill_closed(xs: Ctx.Defs(), +open: Ctx.Names(), +ds: Ctx.Defs(), +ks: Ctx.Names(), +h: Bo.True(Sl.Defs.within(D.Defs.keep(ds, ks), ks)), hx: Bo.True(Sl.Defs.within(D.Defs.keep(xs, ks), ks))) -> Bo.True(R.Closed(D.Defs.fill(xs, open, V.World.given(open, ds)), ks, ks)):
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      fill_two(k, T, v, rest, open, ds, ks, h, head(Th.Names.has(ks, k), k, T, v, o, D.Defs.keep(rest, ks), ks, hx), y => fill_closed(rest, open, ds, ks, h, y))

# The price
# ---------

def low_if(sv: Bool, le: Bool, +a: Nat, +l: Nat, +own: Nat, e: {Nat.is_le(a, l) == le : Bool}, h: Go.Le(l, own)) -> Go.Le(V.Nat.if(Bool.and(sv, le), a, l), own):
  match sv le:
    case True{} True{}:
      K.le.trans(a, l, own, e, h)
    case True{} False{}:
      h
    case False{} _:
      h

def least_low(rs: List<&2, V.Run>, +step: Nat, +ks: Ctx.Names(), +c: V.Part, +open: Ctx.Names(), +own: Nat) -> Go.Le(V.Runs.least(rs, step, ks, c, open, own), own):
  match rs:
    case Nil{}:
      K.le.refl(own)
    case Con{+r, +rest}:
      +l = V.Runs.least(rest, step, ks, c, open, own)
      low_if(V.Run.serves(r, step, ks, c, open), Nat.is_le(V.Run.left(r), l), V.Run.left(r), l, own, {==}, least_low(rest, step, ks, c, open, own))

def size_low(+p: V.Part, +old: V.Part) -> Go.Le(U32.to_nat(V.Part.units(p, old)), V.Part.size(p)):
  +n = Nat.sub(V.Part.size(p), V.Part.size(old))
  K.le.trans(U32.to_nat(U32.from_nat(n)), n, V.Part.size(p), Nt.bits.le(n), Pc.sub_less(V.Part.size(p), V.Part.size(old)))

def price_low(t: V.Tried, +ks: Ctx.Names(), +open: Ctx.Names()) -> Go.Le(Wo.Price(ks, open, t), V.Part.size(V.Names.part(ks, V.Tried.x(t)))):
  match t:
    case V.Tried{_, +x, +ps, +os, _, +rs, _}:
      +c = V.Names.part(ks, x)
      K.le.trans(V.Runs.least(rs, 0n, ks, c, open, Wo.Own(x, ps, os, ks)), Wo.Own(x, ps, os, ks), V.Part.size(c), least_low(rs, 0n, ks, c, open, Wo.Own(x, ps, os, ks)), size_low(c, V.Part.known(0n, ps, os, c)))

# ks: the names that the question asks for. js: a closed part of the book that has them
def fair(+book: Ctx.Defs(), +open: Ctx.Names(), +t: V.Tried, +eg: {V.Tried.world(t) == V.World.given(open, book) : Ctx.Terms()}, sf: Sp.Shelf.For<V.Tried.x(t), D.Defs.fill(book, open, V.Tried.world(t))>, +ks: Ctx.Names(), +js: Ctx.Names(), hk: O.In(ks, js), +hc: Bo.True(Sl.Defs.within(D.Defs.keep(book, js), js))) ->
  Go.Le(Wo.Price(ks, open, t), List.length(&2, Bk.Def, D.Defs.keep(book, js))):
  +x = V.Tried.x(t)
  +w = V.World.given(open, book)
  +ds = D.Defs.fill(book, open, w)
  +sf = {(%eg : Sp.Shelf.For<x, D.Defs.fill(book, open, _)>; sf) : Sp.Shelf.For<x, ds>}
  K.le.trans(Wo.Price(ks, open, t), V.Part.size(V.Names.part(ks, x)), List.length(&2, Bk.Def, D.Defs.keep(book, js)), price_low(t, ks, open),
    Pc.part_few(book, open, w, x, sf, ks, js, Re.in_two(Pt.C(x, ks), R.Of(ds, ks), js, Pt.less(x, ds, sf, ks), R.names_least(ds, ks, js, hk, fill_closed(book, open, book, js, hc, hc)))))
