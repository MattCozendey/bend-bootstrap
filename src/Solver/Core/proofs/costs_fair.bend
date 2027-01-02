import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nat.bend as Nt
import ../../spec.bend as D
import ../ones.bend as On
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_go.bend as Go
import ./checks_price.bend as Pc
import ./costs_work.bend as Wo
import ./solver_checks.bend as Cs
import ./solver_out.bend as O
import ./solver_part.bend as Pt
import ./solver_reach.bend as Re
import ./solver_rest.bend as R
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/arith.bend as A1
import ./terms.bend as Te

# The price is fair
# =================
#
# The world of the first runs has the bodies of the book, so what a question rests on there is in each closed part of the
# book that holds it. A run costs no more than one unit for each of these defs.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

# one def of the book: its terms are in ks when it is in ks, and so are the others
def head(b: Bool, +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +kept: Defs(), +ks: Names(), +h: K.Yes(Sl.Defs.within(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, kept), ks))) -> Sp.And<K.Yes(Bool.or(Bool.not(b), Te.and.within(T, ks, v))), K.Yes(Sl.Defs.within(kept, ks))>:
  match b:
    case True{}:
      Sp.And{K.and.l(Te.and.within(T, ks, v), Sl.Defs.within(kept, ks), h), K.and.r(Te.and.within(T, ks, v), Sl.Defs.within(kept, ks), h)}
    case False{}:
      Sp.And{{==}, h}

def get_in(ds: Defs(), +ks: Names(), +k: Name(), +hk: K.Yes(Th.Names.has(ks, k)), h: K.Yes(Te.within.keep(ds, ks))) -> K.Yes(Sl.Term.within(V.Given.body(Ev.Book.get(ds, k)), ks)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      {\{Sp.And: a => b => By.bool.of(Sd.Name.is_eq(n, k), b2 => K.Yes(Sl.Term.within(V.Given.body(Ev.Book.get.if(b2, Bk.Def{n, T, v, o}, Ev.Book.get(rest, k))), ks)), +e => K.and.r(Sl.Term.within(T, ks), Sl.Term.within(v, ks), K.or_no(Th.Names.has(ks, n), Te.and.within(T, ks, v), a, (%Equal.sym(Name(), n, k, Np.name.eq(n, k, e)) : K.Yes(Th.Names.has(ks, _)); hk))), e => get_in(rest, ks, k, hk, b)); \{}} : @x2: Sp.And<K.Yes(Bool.or(Bool.not(Th.Names.has(ks, n)), Te.and.within(T, ks, v))), K.Yes(Te.within.keep(rest, ks))> -> K.Yes(Sl.Term.within(V.Given.body(Ev.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Ev.Book.get(rest, k))), ks))}(head(Th.Names.has(ks, n), n, T, v, o, D.Defs.keep(rest, ks), ks, h))

# the body that a hole gets is one of the book
def body_in(open: Names(), +ds: Defs(), +ks: Names(), +k: Name(), +v: Bk.Term, +hk: K.Yes(Th.Names.has(ks, k)), +h: K.Yes(Te.within.keep(ds, ks)), hv: K.Yes(Sl.Term.within(v, ks))) -> K.Yes(Sl.Term.within(D.World.body(open, V.World.given(open, ds), k, v), ks)):
  match open:
    case Nil{}:
      hv
    case Con{+n, +rest}:
      By.bool.of(Sd.Name.is_eq(n, k), b => K.Yes(Sl.Term.within(D.World.body.if(b, V.Given.body(Ev.Book.get(ds, n)), D.World.body(rest, V.World.given(rest, ds), k, v)), ks)), e => (%Equal.sym(Name(), n, k, Np.name.eq(n, k, e)) : K.Yes(Sl.Term.within(V.Given.body(Ev.Book.get(ds, _)), ks)); get_in(ds, ks, k, hk, h)), e => body_in(rest, ds, ks, k, v, hk, h, hv))

# a closed part of the book is closed in that world too
def fill_closed(xs: Defs(), +open: Names(), +ds: Defs(), +ks: Names(), +h: K.Yes(Te.within.keep(ds, ks)), hx: K.Yes(Te.within.keep(xs, ks))) -> K.Yes(R.Closed(D.Defs.fill(xs, open, V.World.given(open, ds)), ks, ks)):
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      -t4 = R.Closed(D.Defs.fill(rest, open, V.World.given(open, ds)), ks, ks)
      +t3 = Th.Names.has(ks, k)
      +t2 = Sl.Term.within(T, ks)
      -t1 = Sl.Term.within(D.World.body(open, V.World.given(open, ds), k, v), ks)
      {\{Sp.And: a => b => K.and.i(Bool.or(Bool.not(t3), Bool.and(t2, t1)), t4, By.bool.of(t3, b2 => @+hd: K.Yes(Bool.or(Bool.not(b2), Te.and.within(T, ks, v))) -> K.Yes(Bool.or(Bool.not(b2), Bool.and(t2, t1))), +e => +hd => K.and.i(t2, t1, K.and.l(t2, Sl.Term.within(v, ks), hd), body_in(open, ds, ks, k, v, e, h, K.and.r(t2, Sl.Term.within(v, ks), hd))), e => hd => {==})(a), fill_closed(rest, open, ds, ks, h, b)); \{}} : @x2: Sp.And<K.Yes(Bool.or(Bool.not(t3), Te.and.within(T, ks, v))), K.Yes(Te.within.keep(rest, ks))> -> K.Yes(Bool.and(Bool.or(Bool.not(t3), Bool.and(t2, t1)), t4))}(head(t3, k, T, v, o, D.Defs.keep(rest, ks), ks, hx))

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

def least_low(rs: List<&2, V.Run>, +step: Nat, +ks: Names(), +c: V.Part, +open: Names(), +own: Nat) -> Go.Le(V.Runs.least(rs, step, ks, c, open, own), own):
  match rs:
    case Nil{}:
      K.le.refl(own)
    case Con{+r, +rest}:
      +l = V.Runs.least(rest, step, ks, c, open, own)
      low_if(V.Run.serves(r, step, ks, c, open), Nat.is_le(V.Run.left(r), l), V.Run.left(r), l, own, {==}, least_low(rest, step, ks, c, open, own))

# ks: the names that the question asks for. js: a closed part of the book that has them
def fair(+book: Defs(), +open: Names(), +t: V.Tried, +eg: {V.Tried.world(t) == V.World.given(open, book) : List<&2, Bk.Term>}, sf: Sp.Shelf.For<V.Tried.x(t), D.Defs.fill(book, open, V.Tried.world(t))>, +ks: Names(), +js: Names(), hk: O.In(ks, js), +hc: K.Yes(Te.within.keep(book, js))) ->
  Go.Le(Wo.Price(ks, open, t), Te.length.of2(book, js)):
  +x = V.Tried.x(t)
  +w = V.World.given(open, book)
  +ds = D.Defs.fill(book, open, w)
  +sf = {(%eg : Sp.Shelf.For<x, D.Defs.fill(book, open, _)>; sf) : Sp.Shelf.For<x, ds>}
  K.le.trans(Wo.Price(ks, open, t), V.Part.size(V.Names.part(ks, x)), Te.length.of2(book, js), {\{V.Tried: _ => +x2 => +ps => +os => _ => +rs => _ => (+c = V.Names.part(ks, x2); K.le.trans(V.Runs.least(rs, 0n, ks, c, open, Wo.Own(x2, ps, os, ks)), Wo.Own(x2, ps, os, ks), V.Part.size(c), least_low(rs, 0n, ks, c, open, Wo.Own(x2, ps, os, ks)), (+n = Nat.sub(V.Part.size(c), V.Part.size(V.Part.known(0n, ps, os, c))); K.le.trans(U32.to_nat(U32.from_nat(n)), n, V.Part.size(c), Nt.bits.le(n), A1.sub.le(V.Part.size(c), V.Part.size(V.Part.known(0n, ps, os, c))))))); \{}} : @t2: V.Tried -> Go.Le(Wo.Price(ks, open, t2), V.Part.size(Te.part.x(ks, t2)))}(t),
    Pc.part_few(book, open, w, x, sf, ks, js, Re.in_two(Pt.C(x, ks), R.Of(ds, ks), js, Pt.less(x, ds, sf, ks), R.names_least(ds, ks, js, hk, fill_closed(book, open, book, js, hc, hc)))))
