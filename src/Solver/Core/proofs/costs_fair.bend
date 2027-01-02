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

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# one def of the book: its terms are in ks when it is in ks, and so are the others
def head(b: Bool, +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +kept: Defs(), +ks: Names(), +h: Is(Sl.Defs.within(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, kept), ks))) -> Sp.And<Is(Bool.or(Bool.not(b), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)))), Is(Sl.Defs.within(kept, ks))>:
  match b:
    case True{}:
      Sp.And{K.and.l(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(kept, ks), h), K.and.r(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(kept, ks), h)}
    case False{}:
      Sp.And{{==}, h}

def has_same(b: Bool, -A: Bool, h: Is(Bool.or(Bool.not(b), A)), hk: Is(b)) -> Is(A):
  match b:
    case True{}:
      h
    case False{}:
      K.ff(Is(A), hk)

def get_in(ds: Defs(), +ks: Names(), +k: Name(), +hk: Is(Th.Names.has(ks, k)), h: Is(Sl.Defs.within(D.Defs.keep(ds, ks), ks))) -> Is(Sl.Term.within(V.Given.body(Ev.Book.get(ds, k)), ks)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      {\{Sp.And: a => b => By.bool.of(Sd.Name.is_eq(n, k), b2 => Is(Sl.Term.within(V.Given.body(Ev.Book.get.if(b2, Bk.Def{n, T, v, o}, Ev.Book.get(rest, k))), ks)), +e => K.and.r(Sl.Term.within(T, ks), Sl.Term.within(v, ks), has_same(Th.Names.has(ks, n), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), a, (%Equal.sym(Name(), n, k, Np.name.eq(n, k, e)) : Is(Th.Names.has(ks, _)); hk))), +e => get_in(rest, ks, k, hk, b)); \{}} : @x2: Sp.And<Is(Bool.or(Bool.not(Th.Names.has(ks, n)), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)))), Is(Sl.Defs.within(D.Defs.keep(rest, ks), ks))> -> Is(Sl.Term.within(V.Given.body(Ev.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Ev.Book.get(rest, k))), ks))}(head(Th.Names.has(ks, n), n, T, v, o, D.Defs.keep(rest, ks), ks, h))

# the body that a hole gets is one of the book
def body_in(open: Names(), +ds: Defs(), +ks: Names(), +k: Name(), +v: Bk.Term, +hk: Is(Th.Names.has(ks, k)), +h: Is(Sl.Defs.within(D.Defs.keep(ds, ks), ks)), hv: Is(Sl.Term.within(v, ks))) -> Is(Sl.Term.within(D.World.body(open, V.World.given(open, ds), k, v), ks)):
  match open:
    case Nil{}:
      hv
    case Con{+n, +rest}:
      By.bool.of(Sd.Name.is_eq(n, k), b => Is(Sl.Term.within(D.World.body.if(b, V.Given.body(Ev.Book.get(ds, n)), D.World.body(rest, V.World.given(rest, ds), k, v)), ks)), e => (%Equal.sym(Name(), n, k, Np.name.eq(n, k, e)) : Is(Sl.Term.within(V.Given.body(Ev.Book.get(ds, _)), ks)); get_in(ds, ks, k, hk, h)), e => body_in(rest, ds, ks, k, v, hk, h, hv))

# a closed part of the book is closed in that world too
def fill_closed(xs: Defs(), +open: Names(), +ds: Defs(), +ks: Names(), +h: Is(Sl.Defs.within(D.Defs.keep(ds, ks), ks)), hx: Is(Sl.Defs.within(D.Defs.keep(xs, ks), ks))) -> Is(R.Closed(D.Defs.fill(xs, open, V.World.given(open, ds)), ks, ks)):
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      {\{Sp.And: a => b => K.and.i(Bool.or(Bool.not(Th.Names.has(ks, k)), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(D.World.body(open, V.World.given(open, ds), k, v), ks))), R.Closed(D.Defs.fill(rest, open, V.World.given(open, ds)), ks, ks), By.bool.of(Th.Names.has(ks, k), b2 => @+hd: Is(Bool.or(Bool.not(b2), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)))) -> Is(Bool.or(Bool.not(b2), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(D.World.body(open, V.World.given(open, ds), k, v), ks)))), +e => +hd => K.and.i(Sl.Term.within(T, ks), Sl.Term.within(D.World.body(open, V.World.given(open, ds), k, v), ks), K.and.l(Sl.Term.within(T, ks), Sl.Term.within(v, ks), hd), body_in(open, ds, ks, k, v, e, h, K.and.r(Sl.Term.within(T, ks), Sl.Term.within(v, ks), hd))), +e => +hd => {==})(a), fill_closed(rest, open, ds, ks, h, b)); \{}} : @x2: Sp.And<Is(Bool.or(Bool.not(Th.Names.has(ks, k)), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)))), Is(Sl.Defs.within(D.Defs.keep(rest, ks), ks))> -> Is(Bool.and(Bool.or(Bool.not(Th.Names.has(ks, k)), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(D.World.body(open, V.World.given(open, ds), k, v), ks))), R.Closed(D.Defs.fill(rest, open, V.World.given(open, ds)), ks, ks)))}(head(Th.Names.has(ks, k), k, T, v, o, D.Defs.keep(rest, ks), ks, hx))

def least_low(rs: List<&2, V.Run>, +step: Nat, +ks: Names(), +c: V.Part, +open: Names(), +own: Nat) -> Go.Le(V.Runs.least(rs, step, ks, c, open, own), own):
  match rs:
    case Nil{}:
      K.le.refl(own)
    case Con{+r, +rest}:
      +l = V.Runs.least(rest, step, ks, c, open, own)
      {\{True: \{True: e2 => K.le.trans(V.Run.left(r), l, own, e2, least_low(rest, step, ks, c, open, own)); \{False: e2 => least_low(rest, step, ks, c, open, own); \{}}}; \{False: _ => e2 => least_low(rest, step, ks, c, open, own); \{}}} : @sv2: Bool -> @le2: Bool -> @e2: {Nat.is_le(V.Run.left(r), l) == le2 : Bool} -> Go.Le(V.Nat.if(Bool.and(sv2, le2), V.Run.left(r), l), own)}(V.Run.serves(r, step, ks, c, open), Nat.is_le(V.Run.left(r), l), {==})

# ks: the names that the question asks for. js: a closed part of the book that has them
def fair(+book: Defs(), +open: Names(), +t: V.Tried, +eg: {V.Tried.world(t) == V.World.given(open, book) : List<&2, Bk.Term>}, sf: Sp.Shelf.For<V.Tried.x(t), D.Defs.fill(book, open, V.Tried.world(t))>, +ks: Names(), +js: Names(), hk: O.In(ks, js), +hc: Is(Sl.Defs.within(D.Defs.keep(book, js), js))) ->
  Go.Le(Wo.Price(ks, open, t), List.length(&2, Bk.Def, D.Defs.keep(book, js))):
  +x = V.Tried.x(t)
  +w = V.World.given(open, book)
  +ds = D.Defs.fill(book, open, w)
  +sf = {(%eg : Sp.Shelf.For<x, D.Defs.fill(book, open, _)>; sf) : Sp.Shelf.For<x, ds>}
  K.le.trans(Wo.Price(ks, open, t), V.Part.size(V.Names.part(ks, x)), List.length(&2, Bk.Def, D.Defs.keep(book, js)), {\{V.Tried: _ => +x2 => +ps => +os => _ => +rs => _ => (+c = V.Names.part(ks, x2); K.le.trans(V.Runs.least(rs, 0n, ks, c, open, Wo.Own(x2, ps, os, ks)), Wo.Own(x2, ps, os, ks), V.Part.size(c), least_low(rs, 0n, ks, c, open, Wo.Own(x2, ps, os, ks)), (+n = Nat.sub(V.Part.size(c), V.Part.size(V.Part.known(0n, ps, os, c))); K.le.trans(U32.to_nat(U32.from_nat(n)), n, V.Part.size(c), Nt.bits.le(n), Pc.sub_less(V.Part.size(c), V.Part.size(V.Part.known(0n, ps, os, c))))))); \{}} : @t2: V.Tried -> Go.Le(Wo.Price(ks, open, t2), V.Part.size(V.Names.part(ks, V.Tried.x(t2))))}(t),
    Pc.part_few(book, open, w, x, sf, ks, js, Re.in_two(Pt.C(x, ks), R.Of(ds, ks), js, Pt.less(x, ds, sf, ks), R.names_least(ds, ks, js, hk, fill_closed(book, open, book, js, hc, hc)))))
