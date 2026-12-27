import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../small.bend as Sb
import ./heads_typed.bend as Hd
import ./small.bend as Sm
import ./sealed.bend as Se
import ./small_made.bend as Mk
import ./ones_known.bend as Ok
import ./solver_check.bend as Ck
import ./solver_out.bend as O
import ./solver_reach.bend as Re
import ./solver_shelf.bend as Ss

# The small book that is made
# ===========================
#
# Many defs can be asked in one small book, and the 1 of each stands alone.
#
#   Law.Made     is in ./small_made.bend
#   Law.Own      the same from the shelf, for a 1 that is kept (Stood of ../solver_spec.bend). It rests on the names that
#                the def alone needs, so it stays when others that were asked with it change
#   Law.Joint    it rests on all names of the small book. This is one set for all defs that were asked

# either the def k is opaque, or no opaque def has its body
type Fair<-ds: Re.Defs(), -real: Nm.Trie<Bool>, -k: Re.Name()> is Data:
  Fair.opaque{e: {Sl.Defs.is_opaque(ds, k) == True{} : Bool}}
  Fair.plain{e: {Sb.Defs.is_open(ds, real) == False{} : Bool}}

# the core accepts the def k of the small book for the names ks: then the 1 can be kept with the names js
def Asked(+x: Sh.Shelf, +ds: Re.Defs(), +ks: Re.Names(), +real: Nm.Trie<Bool>, +k: Re.Name(), +js: Re.Names()) -> Type:
  @+j: Nat -> L.Found<Sb.Small.book(ks, real, x), j> -> {Sb.Small.at(Sb.Small.book(ks, real, x), k) == Some{j} : Maybe<&2, Nat>} -> {Sl.Defs.count(ds, k) == 1n : Nat} -> Fair<ds, real, k> ->
    Sp.Stood<ds, k, Sb.Small.marks(js, real)>

def Law.Own() -> Type:
  @+x: Sh.Shelf -> @+ds: Re.Defs() -> Sp.Shelf.For<x, ds> -> @+asked: Re.Names() -> @+real: Nm.Trie<Bool> -> @+ks: Re.Names() -> {Sb.Small.names(asked, real, x) == Some{ks} : Maybe<&2, Re.Names()>} ->
    @+k: Re.Name() -> @+js: Re.Names() -> {Sb.Small.names([k], real, x) == Some{js} : Maybe<&2, Re.Names()>} -> Asked(x, ds, ks, real, k, js)

def Law.Joint() -> Type:
  @+x: Sh.Shelf -> @+ds: Re.Defs() -> Sp.Shelf.For<x, ds> -> @+asked: Re.Names() -> @+real: Nm.Trie<Bool> -> @+ks: Re.Names() -> {Sb.Small.names(asked, real, x) == Some{ks} : Maybe<&2, Re.Names()>} ->
    @+k: Re.Name() -> Asked(x, ds, ks, real, k, ks)

# What the names of a term add
# ----------------------------

# x has the names ks to look at with new ones before them, and the set of l2: these new ones, and l
type Grow<-x: Y.Seen, -ks: Re.Names(), -l: Re.Names(), -l2: Re.Names()> is Data:
  Grow.of{new: Re.Names(), e: {x == Y.Seen{Re.Join(new, ks), V.Marks.of(l2)} : Y.Seen}, el: {l2 == Re.Join(new, l) : Re.Names()}}

def join_assoc(a: Re.Names(), -b: Re.Names(), -c: Re.Names()) -> {Re.Join(Re.Join(a, b), c) == Re.Join(a, Re.Join(b, c)) : Re.Names()}:
  match a:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      Equal.cong(Re.Names(), Re.Names(), l => Con{k, l}, Re.Join(Re.Join(rest, b), c), Re.Join(rest, Re.Join(b, c)), join_assoc(rest, b, c))

def grow_ref(b: Bool, +k: Re.Name(), -ks: Re.Names(), -l: Re.Names()) -> Grow<Y.Seen.if(b, k, Y.Seen{ks, V.Marks.of(l)}), ks, l, Re.Add(b, k, l)>:
  match b:
    case True{}:
      Grow.of{Nil{}, {==}, {==}}
    case False{}:
      Grow.of{[k], {==}, {==}}

def grow_join(-y: Y.Seen, -ks: Re.Names(), -l: Re.Names(), -l1: Re.Names(), -l2: Re.Names(), +p: Re.Names(), el: {l1 == Re.Join(p, l) : Re.Names()}, g: Grow<y, Re.Join(p, ks), l1, l2>) -> Grow<y, ks, l, l2>:
  match g:
    case Grow.of{+q, e, el2}:
      Grow.of{Re.Join(q, p),
        (%Equal.sym(Re.Names(), Re.Join(Re.Join(q, p), ks), Re.Join(q, Re.Join(p, ks)), join_assoc(q, p, ks)) : {y == Y.Seen{_, V.Marks.of(l2)} : Y.Seen}; e),
        (%Equal.sym(Re.Names(), Re.Join(Re.Join(q, p), l), Re.Join(q, Re.Join(p, l)), join_assoc(q, p, l)) : {l2 == _ : Re.Names()}; %el : {l2 == Re.Join(q, _) : Re.Names()}; el2)}

def grow_then(-f: Y.Seen -> Y.Seen, -x: Y.Seen, +ks: Re.Names(), -l: Re.Names(), -l1: Re.Names(), -l2: Re.Names(), g: Grow<x, ks, l, l1>, next: @+ks1: Re.Names() -> Grow<f(Y.Seen{ks1, V.Marks.of(l1)}), ks1, l1, l2>) -> Grow<f(x), ks, l, l2>:
  match g:
    case Grow.of{+p, e, el}:
      %Equal.sym(Y.Seen, x, Y.Seen{Re.Join(p, ks), V.Marks.of(l1)}, e) : Grow<f(_), ks, l, l2>
      grow_join(f(Y.Seen{Re.Join(p, ks), V.Marks.of(l1)}), ks, l, l1, l2, p, el, next(Re.Join(p, ks)))

def grow_two(-x: Y.Seen, +ks: Re.Names(), -l: Re.Names(), -l1: Re.Names(), -l2: Re.Names(), -t: Bk.Term, g: Grow<x, ks, l, l1>, next: @+ks1: Re.Names() -> Grow<Y.Term.seen(t, Y.Seen{ks1, V.Marks.of(l1)}), ks1, l1, l2>) -> Grow<Y.Term.seen(t, x), ks, l, l2>:
  grow_then(x => Y.Term.seen(t, x), x, ks, l, l1, l2, g, next)

def grow(t: Bk.Term, +ks: Re.Names(), +l: Re.Names()) -> Grow<Y.Term.seen(t, Y.Seen{ks, V.Marks.of(l)}), ks, l, Re.Sn(t, l)>:
  match t:
    case Bk.Term.Ref{+k}:
      %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(l)), Th.Names.has(l, k), Ck.marks(l, k)) : Grow<Y.Seen.if(_, k, Y.Seen{ks, V.Marks.of(l)}), ks, l, Re.Add(Th.Names.has(l, k), k, l)>
      grow_ref(Th.Names.has(l, k), k, ks, l)
    case Bk.Term.Ann{+x0, +T0}:
      grow_two(Y.Term.seen(T0, Y.Seen{ks, V.Marks.of(l)}), ks, l, Re.Sn(T0, l), Re.Sn(x0, Re.Sn(T0, l)), x0, grow(T0, ks, l), ks1 => grow(x0, ks1, Re.Sn(T0, l)))
    case Bk.Term.Let{_, +x0, +f0}:
      grow_two(Y.Term.seen(f0, Y.Seen{ks, V.Marks.of(l)}), ks, l, Re.Sn(f0, l), Re.Sn(x0, Re.Sn(f0, l)), x0, grow(f0, ks, l), ks1 => grow(x0, ks1, Re.Sn(f0, l)))
    case Bk.Term.Typ{+q0}:
      grow(q0, ks, l)
    case Bk.Term.Min{+a0, +b0}:
      grow_two(Y.Term.seen(b0, Y.Seen{ks, V.Marks.of(l)}), ks, l, Re.Sn(b0, l), Re.Sn(a0, Re.Sn(b0, l)), a0, grow(b0, ks, l), ks1 => grow(a0, ks1, Re.Sn(b0, l)))
    case Bk.Term.All{_, +A0, +B0}:
      grow_two(Y.Term.seen(B0, Y.Seen{ks, V.Marks.of(l)}), ks, l, Re.Sn(B0, l), Re.Sn(A0, Re.Sn(B0, l)), A0, grow(B0, ks, l), ks1 => grow(A0, ks1, Re.Sn(B0, l)))
    case Bk.Term.Lam{_, +f0}:
      grow(f0, ks, l)
    case Bk.Term.App{_, +f0, +x0}:
      grow_two(Y.Term.seen(x0, Y.Seen{ks, V.Marks.of(l)}), ks, l, Re.Sn(x0, l), Re.Sn(f0, Re.Sn(x0, l)), f0, grow(x0, ks, l), ks1 => grow(f0, ks1, Re.Sn(x0, l)))
    case Bk.Term.Sig{_, +A0, +B0}:
      grow_two(Y.Term.seen(B0, Y.Seen{ks, V.Marks.of(l)}), ks, l, Re.Sn(B0, l), Re.Sn(A0, Re.Sn(B0, l)), A0, grow(B0, ks, l), ks1 => grow(A0, ks1, Re.Sn(B0, l)))
    case Bk.Term.Tup{_, +a0, +b0}:
      grow_two(Y.Term.seen(b0, Y.Seen{ks, V.Marks.of(l)}), ks, l, Re.Sn(b0, l), Re.Sn(a0, Re.Sn(b0, l)), a0, grow(b0, ks, l), ks1 => grow(a0, ks1, Re.Sn(b0, l)))
    case Bk.Term.Prj{+h0}:
      grow(h0, ks, l)
    case Bk.Term.Mat{_, +h0, +m0}:
      grow_two(Y.Term.seen(m0, Y.Seen{ks, V.Marks.of(l)}), ks, l, Re.Sn(m0, l), Re.Sn(h0, Re.Sn(m0, l)), h0, grow(m0, ks, l), ks1 => grow(h0, ks1, Re.Sn(m0, l)))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      grow_two(Y.Term.seen(b0, Y.Term.seen(T0, Y.Seen{ks, V.Marks.of(l)})), ks, l, Re.Sn(b0, Re.Sn(T0, l)), Re.Sn(a0, Re.Sn(b0, Re.Sn(T0, l))), a0, grow_two(Y.Term.seen(T0, Y.Seen{ks, V.Marks.of(l)}), ks, l, Re.Sn(T0, l), Re.Sn(b0, Re.Sn(T0, l)), b0, grow(T0, ks, l), ks1 => grow(b0, ks1, Re.Sn(T0, l))), ks1 => grow(a0, ks1, Re.Sn(b0, Re.Sn(T0, l))))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      grow_two(Y.Term.seen(P0, Y.Term.seen(f0, Y.Seen{ks, V.Marks.of(l)})), ks, l, Re.Sn(P0, Re.Sn(f0, l)), Re.Sn(e0, Re.Sn(P0, Re.Sn(f0, l))), e0, grow_two(Y.Term.seen(f0, Y.Seen{ks, V.Marks.of(l)}), ks, l, Re.Sn(f0, l), Re.Sn(P0, Re.Sn(f0, l)), P0, grow(f0, ks, l), ks1 => grow(P0, ks1, Re.Sn(f0, l))), ks1 => grow(e0, ks1, Re.Sn(P0, Re.Sn(f0, l))))
    case Bk.Term.Var{_}:
      Grow.of{Nil{}, {==}, {==}}
    case Bk.Term.Enu{_}:
      Grow.of{Nil{}, {==}, {==}}
    case Bk.Term.Lab{_}:
      Grow.of{Nil{}, {==}, {==}}
    case Bk.Term.Efq{}:
      Grow.of{Nil{}, {==}, {==}}
    case Bk.Term.Rfl{}:
      Grow.of{Nil{}, {==}, {==}}

def add_into(b: Bool, +k: Re.Name(), +l: Re.Names(), +js: Re.Names(), w: {Th.Names.has(js, k) == True{} : Bool}, h: O.In(l, js)) -> O.In(Re.Add(b, k, l), js):
  match b:
    case True{}:
      h
    case False{}:
      K.and.i(Th.Names.has(js, k), Th.Names.within(l, js), w, h)

def sn_into(t: Bk.Term, +l: Re.Names(), +js: Re.Names(), +w: {Sl.Term.within(t, js) == True{} : Bool}, h: O.In(l, js)) -> O.In(Re.Sn(t, l), js):
  match t:
    case Bk.Term.Ref{+k}:
      add_into(Th.Names.has(l, k), k, l, js, w, h)
    case Bk.Term.Ann{+x0, +T0}:
      sn_into(x0, Re.Sn(T0, l), js, K.and.l(Sl.Term.within(x0, js), Sl.Term.within(T0, js), w), sn_into(T0, l, js, K.and.r(Sl.Term.within(x0, js), Sl.Term.within(T0, js), w), h))
    case Bk.Term.Let{_, +x0, +f0}:
      sn_into(x0, Re.Sn(f0, l), js, K.and.l(Sl.Term.within(x0, js), Sl.Term.within(f0, js), w), sn_into(f0, l, js, K.and.r(Sl.Term.within(x0, js), Sl.Term.within(f0, js), w), h))
    case Bk.Term.Typ{+q0}:
      sn_into(q0, l, js, w, h)
    case Bk.Term.Min{+a0, +b0}:
      sn_into(a0, Re.Sn(b0, l), js, K.and.l(Sl.Term.within(a0, js), Sl.Term.within(b0, js), w), sn_into(b0, l, js, K.and.r(Sl.Term.within(a0, js), Sl.Term.within(b0, js), w), h))
    case Bk.Term.All{_, +A0, +B0}:
      sn_into(A0, Re.Sn(B0, l), js, K.and.l(Sl.Term.within(A0, js), Sl.Term.within(B0, js), w), sn_into(B0, l, js, K.and.r(Sl.Term.within(A0, js), Sl.Term.within(B0, js), w), h))
    case Bk.Term.Lam{_, +f0}:
      sn_into(f0, l, js, w, h)
    case Bk.Term.App{_, +f0, +x0}:
      sn_into(f0, Re.Sn(x0, l), js, K.and.l(Sl.Term.within(f0, js), Sl.Term.within(x0, js), w), sn_into(x0, l, js, K.and.r(Sl.Term.within(f0, js), Sl.Term.within(x0, js), w), h))
    case Bk.Term.Sig{_, +A0, +B0}:
      sn_into(A0, Re.Sn(B0, l), js, K.and.l(Sl.Term.within(A0, js), Sl.Term.within(B0, js), w), sn_into(B0, l, js, K.and.r(Sl.Term.within(A0, js), Sl.Term.within(B0, js), w), h))
    case Bk.Term.Tup{_, +a0, +b0}:
      sn_into(a0, Re.Sn(b0, l), js, K.and.l(Sl.Term.within(a0, js), Sl.Term.within(b0, js), w), sn_into(b0, l, js, K.and.r(Sl.Term.within(a0, js), Sl.Term.within(b0, js), w), h))
    case Bk.Term.Prj{+h0}:
      sn_into(h0, l, js, w, h)
    case Bk.Term.Mat{_, +h0, +m0}:
      sn_into(h0, Re.Sn(m0, l), js, K.and.l(Sl.Term.within(h0, js), Sl.Term.within(m0, js), w), sn_into(m0, l, js, K.and.r(Sl.Term.within(h0, js), Sl.Term.within(m0, js), w), h))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      sn_into(a0, Re.Sn(b0, Re.Sn(T0, l)), js, K.and.l(Sl.Term.within(a0, js), Sl.Term.within(b0, js), K.and.l(Bool.and(Sl.Term.within(a0, js), Sl.Term.within(b0, js)), Sl.Term.within(T0, js), w)), sn_into(b0, Re.Sn(T0, l), js, K.and.r(Sl.Term.within(a0, js), Sl.Term.within(b0, js), K.and.l(Bool.and(Sl.Term.within(a0, js), Sl.Term.within(b0, js)), Sl.Term.within(T0, js), w)), sn_into(T0, l, js, K.and.r(Bool.and(Sl.Term.within(a0, js), Sl.Term.within(b0, js)), Sl.Term.within(T0, js), w), h)))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      sn_into(e0, Re.Sn(P0, Re.Sn(f0, l)), js, K.and.l(Sl.Term.within(e0, js), Sl.Term.within(P0, js), K.and.l(Bool.and(Sl.Term.within(e0, js), Sl.Term.within(P0, js)), Sl.Term.within(f0, js), w)), sn_into(P0, Re.Sn(f0, l), js, K.and.r(Sl.Term.within(e0, js), Sl.Term.within(P0, js), K.and.l(Bool.and(Sl.Term.within(e0, js), Sl.Term.within(P0, js)), Sl.Term.within(f0, js), w)), sn_into(f0, l, js, K.and.r(Bool.and(Sl.Term.within(e0, js), Sl.Term.within(P0, js)), Sl.Term.within(f0, js), w), h)))
    case Bk.Term.Var{_}:
      h
    case Bk.Term.Enu{_}:
      h
    case Bk.Term.Lab{_}:
      h
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Rfl{}:
      h

# What defs need
# --------------

# as Defs.seen, with the list for its set
def Dn(ds: Re.Defs(), +b: Bool, l: Re.Names()) -> Re.Names():
  match ds b:
    case Nil{} _:
      l
    case Con{Bk.Def{_, T, v, _}, rest} True{}:
      Dn(rest, True{}, Re.Sn(v, Re.Sn(T, l)))
    case Con{Bk.Def{_, T, _, _}, rest} False{}:
      Dn(rest, False{}, Re.Sn(T, l))

def grow_defs(ds: Re.Defs(), b: Bool, +ks: Re.Names(), +l: Re.Names()) -> Grow<Sb.Defs.seen(ds, b, Y.Seen{ks, V.Marks.of(l)}), ks, l, Dn(ds, b, l)>:
  match ds b:
    case Nil{} b:
      Grow.of{Nil{}, {==}, {==}}
    case Con{Bk.Def{_, +T, +v, _}, +rest} True{}:
      grow_then(x => Sb.Defs.seen(rest, True{}, x), Y.Term.seen(v, Y.Term.seen(T, Y.Seen{ks, V.Marks.of(l)})), ks, l, Re.Sn(v, Re.Sn(T, l)), Dn(rest, True{}, Re.Sn(v, Re.Sn(T, l))),
        grow_two(Y.Term.seen(T, Y.Seen{ks, V.Marks.of(l)}), ks, l, Re.Sn(T, l), Re.Sn(v, Re.Sn(T, l)), v, grow(T, ks, l), ks1 => grow(v, ks1, Re.Sn(T, l))),
        ks1 => grow_defs(rest, True{}, ks1, Re.Sn(v, Re.Sn(T, l))))
    case Con{Bk.Def{_, +T, _, _}, +rest} False{}:
      grow_then(x => Sb.Defs.seen(rest, False{}, x), Y.Term.seen(T, Y.Seen{ks, V.Marks.of(l)}), ks, l, Re.Sn(T, l), Dn(rest, False{}, Re.Sn(T, l)), grow(T, ks, l), ks1 => grow_defs(rest, False{}, ks1, Re.Sn(T, l)))

def Body.in(b: Bool, v: Bk.Term, js: Re.Names()) -> Bool:
  match b:
    case True{}:
      Sl.Term.within(v, js)
    case False{}:
      True{}

# all that the defs need is in js
def Needs(ds: Re.Defs(), +b: Bool, +js: Re.Names()) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Bk.Def{_, T, v, _}, rest}:
      Bool.and(Bool.and(Sl.Term.within(T, js), Body.in(b, v, js)), Needs(rest, b, js))

def dn_tail(ds: Re.Defs(), b: Bool, +l: Re.Names(), +js: Re.Names(), h: O.In(Dn(ds, b, l), js)) -> O.In(l, js):
  match ds b:
    case Nil{} _:
      h
    case Con{Bk.Def{_, +T, +v, _}, +rest} True{}:
      Re.sn_tail(T, l, js, Re.sn_tail(v, Re.Sn(T, l), js, dn_tail(rest, True{}, Re.Sn(v, Re.Sn(T, l)), js, h)))
    case Con{Bk.Def{_, +T, _, _}, +rest} False{}:
      Re.sn_tail(T, l, js, dn_tail(rest, False{}, Re.Sn(T, l), js, h))

def dn_needs(ds: Re.Defs(), b: Bool, +l: Re.Names(), +js: Re.Names(), +h: O.In(Dn(ds, b, l), js)) -> {Needs(ds, b, js) == True{} : Bool}:
  match ds b:
    case Nil{} _:
      {==}
    case Con{Bk.Def{_, +T, +v, _}, +rest} True{}:
      +g = {dn_tail(rest, True{}, Re.Sn(v, Re.Sn(T, l)), js, h) : O.In(Re.Sn(v, Re.Sn(T, l)), js)}
      K.and.i(Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)), Needs(rest, True{}, js),
        K.and.i(Sl.Term.within(T, js), Sl.Term.within(v, js), Re.sn_within(T, l, js, Re.sn_tail(v, Re.Sn(T, l), js, g)), Re.sn_within(v, Re.Sn(T, l), js, g)), dn_needs(rest, True{}, Re.Sn(v, Re.Sn(T, l)), js, h))
    case Con{Bk.Def{_, +T, +v, _}, +rest} False{}:
      K.and.i(Bool.and(Sl.Term.within(T, js), True{}), Needs(rest, False{}, js),
        K.and.i(Sl.Term.within(T, js), True{}, Re.sn_within(T, l, js, dn_tail(rest, False{}, Re.Sn(T, l), js, h)), {==}), dn_needs(rest, False{}, Re.Sn(T, l), js, h))

def dn_into(ds: Re.Defs(), b: Bool, +l: Re.Names(), +js: Re.Names(), +w: {Needs(ds, b, js) == True{} : Bool}, h: O.In(l, js)) -> O.In(Dn(ds, b, l), js):
  match ds b:
    case Nil{} _:
      h
    case Con{Bk.Def{_, +T, +v, _}, +rest} True{}:
      +t = {K.and.l(Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)), Needs(rest, True{}, js), w) : {Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)) == True{} : Bool}}
      dn_into(rest, True{}, Re.Sn(v, Re.Sn(T, l)), js, K.and.r(Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)), Needs(rest, True{}, js), w),
        sn_into(v, Re.Sn(T, l), js, K.and.r(Sl.Term.within(T, js), Sl.Term.within(v, js), t), sn_into(T, l, js, K.and.l(Sl.Term.within(T, js), Sl.Term.within(v, js), t), h)))
    case Con{Bk.Def{_, +T, +v, _}, +rest} False{}:
      dn_into(rest, False{}, Re.Sn(T, l), js, K.and.r(Bool.and(Sl.Term.within(T, js), True{}), Needs(rest, False{}, js), w),
        sn_into(T, l, js, K.and.l(Sl.Term.within(T, js), True{}, K.and.l(Bool.and(Sl.Term.within(T, js), True{}), Needs(rest, False{}, js), w)), h))

# Lists of names
# --------------

def in_trans(a: Re.Names(), +b: Re.Names(), +c: Re.Names(), +h: O.In(a, b), +g: O.In(b, c)) -> O.In(a, c):
  match a:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(c, k), Th.Names.within(rest, c), O.has_in(b, c, k, g, K.and.l(Th.Names.has(b, k), Th.Names.within(rest, b), h)), in_trans(rest, b, c, K.and.r(Th.Names.has(b, k), Th.Names.within(rest, b), h), g))

def in_l(+a: Re.Names(), +b: Re.Names()) -> O.In(a, Re.Join(a, b)):
  Re.join_in_l(a, b, Re.Join(a, b), O.in_self(Re.Join(a, b)))

def in_r(+a: Re.Names(), +b: Re.Names()) -> O.In(b, Re.Join(a, b)):
  Re.join_in_r(a, b, Re.Join(a, b), O.in_self(Re.Join(a, b)))

def term_more(+t: Bk.Term, +a: Re.Names(), +b: Re.Names(), +g: O.In(a, b), +w: {Sl.Term.within(t, a) == True{} : Bool}) -> {Sl.Term.within(t, b) == True{} : Bool}:
  Re.sn_within(t, Nil{}, b, in_trans(Re.Sn(t, Nil{}), a, b, sn_into(t, Nil{}, a, w, {==}), g))

def body_more(b: Bool, +v: Bk.Term, +l: Re.Names(), +js: Re.Names(), +g: O.In(l, js), w: {Body.in(b, v, l) == True{} : Bool}) -> {Body.in(b, v, js) == True{} : Bool}:
  match b:
    case True{}:
      term_more(v, l, js, g, w)
    case False{}:
      {==}

def needs_more(ds: Re.Defs(), +b: Bool, +l: Re.Names(), +js: Re.Names(), +g: O.In(l, js), +w: {Needs(ds, b, l) == True{} : Bool}) -> {Needs(ds, b, js) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, +T, +v, _}, +rest}:
      +t = {K.and.l(Bool.and(Sl.Term.within(T, l), Body.in(b, v, l)), Needs(rest, b, l), w) : {Bool.and(Sl.Term.within(T, l), Body.in(b, v, l)) == True{} : Bool}}
      K.and.i(Bool.and(Sl.Term.within(T, js), Body.in(b, v, js)), Needs(rest, b, js),
        K.and.i(Sl.Term.within(T, js), Body.in(b, v, js), term_more(T, l, js, g, K.and.l(Sl.Term.within(T, l), Body.in(b, v, l), t)), body_more(b, v, l, js, g, K.and.r(Sl.Term.within(T, l), Body.in(b, v, l), t))),
        needs_more(rest, b, l, js, g, K.and.r(Bool.and(Sl.Term.within(T, l), Body.in(b, v, l)), Needs(rest, b, l), w)))

# What the looks give
# -------------------

# all that the defs of the names out need is in js
def Done(out: Re.Names(), +ds: Re.Defs(), +real: Nm.Trie<Bool>, +js: Re.Names()) -> Bool:
  match out:
    case Nil{}:
      True{}
    case Con{+k, rest}:
      Bool.and(Needs(D.Defs.keep(ds, [k]), Y.Marks.has(k, real), js), Done(rest, ds, real, js))

def done_more(out: Re.Names(), +ds: Re.Defs(), +real: Nm.Trie<Bool>, +l: Re.Names(), +js: Re.Names(), +g: O.In(l, js), +w: {Done(out, ds, real, l) == True{} : Bool}) -> {Done(out, ds, real, js) == True{} : Bool}:
  match out:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Needs(D.Defs.keep(ds, [k]), Y.Marks.has(k, real), js), Done(rest, ds, real, js),
        needs_more(D.Defs.keep(ds, [k]), Y.Marks.has(k, real), l, js, g, K.and.l(Needs(D.Defs.keep(ds, [k]), Y.Marks.has(k, real), l), Done(rest, ds, real, l), w)),
        done_more(rest, ds, real, l, js, g, K.and.r(Needs(D.Defs.keep(ds, [k]), Y.Marks.has(k, real), l), Done(rest, ds, real, l), w)))

def done_if(b: Bool, +n: Re.Name(), +k: Re.Name(), +ds: Re.Defs(), +real: Nm.Trie<Bool>, +js: Re.Names(), -h: Bool, eb: {Sd.Name.is_eq(n, k) == b : Bool}, here: {Needs(D.Defs.keep(ds, [n]), Y.Marks.has(n, real), js) == True{} : Bool},
  later: @e: {h == True{} : Bool} -> {Needs(D.Defs.keep(ds, [k]), Y.Marks.has(k, real), js) == True{} : Bool}, e: {Bool.or(b, h) == True{} : Bool}) -> {Needs(D.Defs.keep(ds, [k]), Y.Marks.has(k, real), js) == True{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(n, k, eb) : {Needs(D.Defs.keep(ds, [_]), Y.Marks.has(_, real), js) == True{} : Bool}
      here
    case False{}:
      later(e)

def done_get(out: Re.Names(), +ds: Re.Defs(), +real: Nm.Trie<Bool>, +js: Re.Names(), +k: Re.Name(), +w: {Done(out, ds, real, js) == True{} : Bool}, h: {Th.Names.has(out, k) == True{} : Bool}) -> {Needs(D.Defs.keep(ds, [k]), Y.Marks.has(k, real), js) == True{} : Bool}:
  match out:
    case Nil{}:
      K.ff({Needs(D.Defs.keep(ds, [k]), Y.Marks.has(k, real), js) == True{} : Bool}, h)
    case Con{+n, +rest}:
      done_if(Sd.Name.is_eq(n, k), n, k, ds, real, js, Th.Names.has(rest, k), {==}, K.and.l(Needs(D.Defs.keep(ds, [n]), Y.Marks.has(n, real), js), Done(rest, ds, real, js), w),
        e => done_get(rest, ds, real, js, k, K.and.r(Needs(D.Defs.keep(ds, [n]), Y.Marks.has(n, real), js), Done(rest, ds, real, js), w), e), h)

def taken(+x: Sh.Shelf, +ds: Re.Defs(), +p: Sp.Shelf.For<x, ds>, +ks: Re.Names()) -> {Sb.Shelf.names(x, ks) == D.Defs.keep(ds, ks) : Re.Defs()}:
  %Ss.all_marks(ks) : {Sh.Shelf.take(x, ks, _) == D.Defs.keep(ds, ks) : Re.Defs()}
  Ss.take(x, ds, p, ks)

def Maybe.names(m: Maybe<&2, Re.Names()>) -> Re.Names():
  match m:
    case Some{ks}:
      ks
    case None{}:
      Nil{}

def some_eq(-a: Re.Names(), -b: Re.Names(), e: {Some{a} == Some{b} : Maybe<&2, Re.Names()>}) -> {a == b : Re.Names()}:
  Equal.cong(Maybe<&2, Re.Names()>, Re.Names(), m => Maybe.names(m), Some{a}, Some{b}, e)

def Is.none(m: Maybe<&2, Re.Names()>) -> Bool:
  match m:
    case Some{_}:
      False{}
    case None{}:
      True{}

def none_eq(-P: Data, -b: Re.Names(), e: {None{} == Some{b} : Maybe<&2, Re.Names()>}) -> P:
  K.ff(P, Equal.sym(Bool, True{}, False{}, Equal.cong(Maybe<&2, Re.Names()>, Bool, m => Is.none(m), None{}, Some{b}, e)))

type Fact<-l: Re.Names(), -ds: Re.Defs(), -real: Nm.Trie<Bool>, -js: Re.Names()> is Data:
  Fact{done: {Done(js, ds, real, js) == True{} : Bool}, all: O.In(l, js)}

def fact_tail(+d: Re.Defs(), +b: Bool, +l: Re.Names(), -ds: Re.Defs(), -real: Nm.Trie<Bool>, +js: Re.Names(), f: Fact<Dn(d, b, l), ds, real, js>) -> Fact<l, ds, real, js>:
  match f:
    case Fact{done, all}:
      Fact{done, dn_tail(d, b, l, js, all)}

# one look at k. The names seen are l, and then new and l
def look_in(+k: Re.Name(), +ks: Re.Names(), +l: Re.Names(), +out: Re.Names(), +new: Re.Names(), +hl: O.In(l, Con{k, Re.Join(ks, out)})) -> O.In(Re.Join(new, l), Re.Join(Re.Join(new, ks), Con{k, out})):
  +J = Re.Join(Re.Join(new, ks), Con{k, out})
  +a = {in_l(Re.Join(new, ks), Con{k, out}) : O.In(Re.Join(new, ks), J)}
  +b = {in_r(Re.Join(new, ks), Con{k, out}) : O.In(Con{k, out}, J)}
  Re.join_in(new, l, J, in_trans(new, Re.Join(new, ks), J, in_l(new, ks), a),
    in_trans(l, Con{k, Re.Join(ks, out)}, J, hl, K.and.i(Th.Names.has(J, k), Th.Names.within(Re.Join(ks, out), J), K.and.l(Th.Names.has(J, k), Th.Names.within(out, J), b),
      Re.join_in(ks, out, J, in_trans(ks, Re.Join(new, ks), J, in_r(new, ks), a), K.and.r(Th.Names.has(J, k), Th.Names.within(out, J), b)))))

def looked(-m: Nat, -d: Re.Defs(), -b: Bool, -l2: Re.Names(), -real: Nm.Trie<Bool>, -x: Sh.Shelf, +k: Re.Name(), +ks: Re.Names(), +l: Re.Names(), +out: Re.Names(), -ds: Re.Defs(), -js: Re.Names(), +hl: O.In(l, Con{k, Re.Join(ks, out)}), g: Grow<Sb.Defs.seen(d, b, Y.Seen{ks, V.Marks.of(l)}), ks, l, l2>,
  e: {Sb.Needs.go(m, Sb.Defs.seen(d, b, Y.Seen{ks, V.Marks.of(l)}), real, x, Con{k, out}) == Some{js} : Maybe<&2, Re.Names()>},
  next: @+todo: Re.Names() -> @h: O.In(l2, Re.Join(todo, Con{k, out})) -> @e: {Sb.Needs.go(m, Y.Seen{todo, V.Marks.of(l2)}, real, x, Con{k, out}) == Some{js} : Maybe<&2, Re.Names()>} -> Fact<l2, ds, real, js>) -> Fact<l2, ds, real, js>:
  match g:
    case Grow.of{+new, eg, el}:
      next(Re.Join(new, ks), (%Equal.sym(Re.Names(), l2, Re.Join(new, l), el) : O.In(_, Re.Join(Re.Join(new, ks), Con{k, out})); look_in(k, ks, l, out, new, hl)),
        (%eg : {Sb.Needs.go(m, _, real, x, Con{k, out}) == Some{js} : Maybe<&2, Re.Names()>}; e))

def go_fact(n: Nat, todo: Re.Names(), +l: Re.Names(), +out: Re.Names(), +real: Nm.Trie<Bool>, +x: Sh.Shelf, +ds: Re.Defs(), +p: Sp.Shelf.For<x, ds>, +js: Re.Names(), +hl: O.In(l, Re.Join(todo, out)), +hd: {Done(out, ds, real, l) == True{} : Bool},
  e: {Sb.Needs.go(n, Y.Seen{todo, V.Marks.of(l)}, real, x, out) == Some{js} : Maybe<&2, Re.Names()>}) -> Fact<l, ds, real, js>:
  match n todo:
    case 0n Nil{}:
      %some_eq(out, js, e) : Fact<l, ds, real, _>
      Fact{done_more(out, ds, real, l, out, hl, hd), hl}
    case 1n+_ Nil{}:
      %some_eq(out, js, e) : Fact<l, ds, real, _>
      Fact{done_more(out, ds, real, l, out, hl, hd), hl}
    case 0n Con{_, _}:
      none_eq(Fact<l, ds, real, js>, js, e)
    case 1n++m Con{+k, +ks}:
      +d = D.Defs.keep(ds, [k])
      +b = Y.Marks.has(k, real)
      fact_tail(d, b, l, ds, real, js,
        looked(m, d, b, Dn(d, b, l), real, x, k, ks, l, out, ds, js, hl, grow_defs(d, b, ks, l),
          (%taken(x, ds, p, [k]) : {Sb.Needs.go(m, Sb.Defs.seen(_, b, Y.Seen{ks, V.Marks.of(l)}), real, x, Con{k, out}) == Some{js} : Maybe<&2, Re.Names()>}; e),
          +todo => h => e => go_fact(m, todo, Dn(d, b, l), Con{k, out}, real, x, ds, p, js, h,
            K.and.i(Needs(d, b, Dn(d, b, l)), Done(out, ds, real, Dn(d, b, l)), dn_needs(d, b, l, Dn(d, b, l), O.in_self(Dn(d, b, l))),
              done_more(out, ds, real, l, Dn(d, b, l), dn_tail(d, b, l, Dn(d, b, l), O.in_self(Dn(d, b, l))), hd)), e)))

# all that is seen is in the names all, when these need no others
def into_look(-m: Nat, -d: Re.Defs(), -b: Bool, -real: Nm.Trie<Bool>, -x: Sh.Shelf, -k: Re.Name(), +ks: Re.Names(), +l: Re.Names(), -l2: Re.Names(), -out: Re.Names(), +all: Re.Names(), -js: Re.Names(), hk: O.In(ks, all), h2: O.In(l2, all), g: Grow<Sb.Defs.seen(d, b, Y.Seen{ks, V.Marks.of(l)}), ks, l, l2>,
  e: {Sb.Needs.go(m, Sb.Defs.seen(d, b, Y.Seen{ks, V.Marks.of(l)}), real, x, Con{k, out}) == Some{js} : Maybe<&2, Re.Names()>},
  next: @+todo: Re.Names() -> @h: O.In(todo, all) -> @e: {Sb.Needs.go(m, Y.Seen{todo, V.Marks.of(l2)}, real, x, Con{k, out}) == Some{js} : Maybe<&2, Re.Names()>} -> O.In(js, all)) -> O.In(js, all):
  match g:
    case Grow.of{+new, eg, el}:
      next(Re.Join(new, ks), Re.join_in(new, ks, all, Re.join_in_l(new, l, all, (%el : O.In(_, all); h2)), hk), (%eg : {Sb.Needs.go(m, _, real, x, Con{k, out}) == Some{js} : Maybe<&2, Re.Names()>}; e))

def go_into(n: Nat, todo: Re.Names(), +l: Re.Names(), +out: Re.Names(), +real: Nm.Trie<Bool>, +x: Sh.Shelf, +ds: Re.Defs(), +p: Sp.Shelf.For<x, ds>, +js: Re.Names(), +all: Re.Names(), +w: {Done(all, ds, real, all) == True{} : Bool},
  +ht: O.In(todo, all), +hl: O.In(l, all), +ho: O.In(out, all), e: {Sb.Needs.go(n, Y.Seen{todo, V.Marks.of(l)}, real, x, out) == Some{js} : Maybe<&2, Re.Names()>}) -> O.In(js, all):
  match n todo:
    case 0n Nil{}:
      %some_eq(out, js, e) : O.In(_, all)
      ho
    case 1n+_ Nil{}:
      %some_eq(out, js, e) : O.In(_, all)
      ho
    case 0n Con{_, _}:
      none_eq(O.In(js, all), js, e)
    case 1n++m Con{+k, +ks}:
      +d = D.Defs.keep(ds, [k])
      +b = Y.Marks.has(k, real)
      +hk = {K.and.l(Th.Names.has(all, k), Th.Names.within(ks, all), ht) : {Th.Names.has(all, k) == True{} : Bool}}
      +h2 = {dn_into(d, b, l, all, done_get(all, ds, real, all, k, w, hk), hl) : O.In(Dn(d, b, l), all)}
      into_look(m, d, b, real, x, k, ks, l, Dn(d, b, l), out, all, js, K.and.r(Th.Names.has(all, k), Th.Names.within(ks, all), ht), h2, grow_defs(d, b, ks, l),
        (%taken(x, ds, p, [k]) : {Sb.Needs.go(m, Sb.Defs.seen(_, b, Y.Seen{ks, V.Marks.of(l)}), real, x, Con{k, out}) == Some{js} : Maybe<&2, Re.Names()>}; e),
        +todo => +h => e => go_into(m, todo, Dn(d, b, l), Con{k, out}, real, x, ds, p, js, all, w, h, h2, K.and.i(Th.Names.has(all, k), Th.Names.within(out, all), hk, ho), e))

def join_nil(l: Re.Names()) -> {l == Re.Join(l, Nil{}) : Re.Names()}:
  match l:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      Equal.cong(Re.Names(), Re.Names(), l => Con{k, l}, rest, Re.Join(rest, Nil{}), join_nil(rest))

def Looks(+ks: Re.Names(), x: Sh.Shelf) -> Nat:
  Nat.add(List.length(&2, Re.Name(), ks), Sb.Index.n(Sh.Shelf.x(x)))

def start(+x: Sh.Shelf, +from: Re.Names(), +real: Nm.Trie<Bool>, -js: Re.Names(), e: {Sb.Small.names(from, real, x) == Some{js} : Maybe<&2, Re.Names()>}) -> {Sb.Needs.go(Looks(from, x), Y.Seen{from, V.Marks.of(from)}, real, x, Nil{}) == Some{js} : Maybe<&2, Re.Names()>}:
  %Equal.sym(Nm.Trie<Bool>, V.Marks.of(from), Sb.Names.all(from, Nm.Trie.empty{}), Ss.all_marks(from)) : {Sb.Needs.go(Looks(from, x), Y.Seen{from, _}, real, x, Nil{}) == Some{js} : Maybe<&2, Re.Names()>}
  e

def names_fact(+x: Sh.Shelf, +ds: Re.Defs(), +p: Sp.Shelf.For<x, ds>, +from: Re.Names(), +real: Nm.Trie<Bool>, +js: Re.Names(), e: {Sb.Small.names(from, real, x) == Some{js} : Maybe<&2, Re.Names()>}) -> Fact<from, ds, real, js>:
  go_fact(Looks(from, x), from, from, Nil{}, real, x, ds, p, js, (%join_nil(from) : O.In(from, _); O.in_self(from)), {==}, start(x, from, real, js, e))

def names_into(+x: Sh.Shelf, +ds: Re.Defs(), +p: Sp.Shelf.For<x, ds>, +from: Re.Names(), +real: Nm.Trie<Bool>, +js: Re.Names(), e: {Sb.Small.names(from, real, x) == Some{js} : Maybe<&2, Re.Names()>}, +all: Re.Names(), +w: {Done(all, ds, real, all) == True{} : Bool}, +h: O.In(from, all)) -> O.In(js, all):
  go_into(Looks(from, x), from, from, Nil{}, real, x, ds, p, js, all, w, h, h, {==}, start(x, from, real, js, e))

# What is kept
# ------------

def Mark.if(h: Bool, b: Bool) -> Maybe<&2, Bool>:
  match h:
    case True{}:
      Some{b}
    case False{}:
      None{}

def marks_put(b: Bool, +n: Re.Name(), +k: Re.Name(), +real: Nm.Trie<Bool>, +s: Nm.Trie<Bool>, -h: Bool, ih: {Nm.Trie.get(Bool, k, s) == Mark.if(h, Y.Marks.has(k, real)) : Maybe<&2, Bool>}, +e: {Sd.Name.is_eq(n, k) == b : Bool}) ->
  {Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, n, Some{Y.Marks.has(n, real)}, s)) == Mark.if(Bool.or(b, h), Y.Marks.has(k, real)) : Maybe<&2, Bool>}:
  match b:
    case True{}:
      %Np.name.eq(n, k, e) : {Nm.Trie.get(Bool, _, Nm.Trie.set(Bool, n, Some{Y.Marks.has(n, real)}, s)) == Some{Y.Marks.has(_, real)} : Maybe<&2, Bool>}
      Np.get.same(Bool, n, Some{Y.Marks.has(n, real)}, s)
    case False{}:
      Equal.trans(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, n, Some{Y.Marks.has(n, real)}, s)), Nm.Trie.get(Bool, k, s), Mark.if(h, Y.Marks.has(k, real)), Np.get.other(Bool, k, n, Some{Y.Marks.has(n, real)}, s, Np.name.sym(n, k, e)), ih)

def empty_get(k: Re.Name()) -> {Nm.Trie.get(Bool, k, Nm.Trie.empty{}) == None{} : Maybe<&2, Bool>}:
  match k:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def marks_get(ks: Re.Names(), +real: Nm.Trie<Bool>, +k: Re.Name()) -> {Nm.Trie.get(Bool, k, Sb.Small.marks(ks, real)) == Mark.if(Th.Names.has(ks, k), Y.Marks.has(k, real)) : Maybe<&2, Bool>}:
  match ks:
    case Nil{}:
      empty_get(k)
    case Con{+n, +rest}:
      marks_put(Sd.Name.is_eq(n, k), n, k, real, Sb.Small.marks(rest, real), Th.Names.has(rest, k), marks_get(rest, real, k), {==})

def kept_real(b: Bool, +k: Re.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +o2: Bool, -r: Re.Defs(), -r2: Re.Defs(), ih: Hd.Heads(r, r2)) -> Hd.Heads(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, r), Sp.Small.put(Mark.if(b, True{}), k, T, v, o2, r2)):
  match b:
    case True{}:
      ({==}, {==}, Hd.BodyOf.same{{==}}, ih)
    case False{}:
      ih

def kept_head(b: Bool, +k: Re.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -r: Re.Defs(), -r2: Re.Defs(), ih: Hd.Heads(r, r2)) -> Hd.Heads(D.Defs.keep.if(b, Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, r), Sp.Small.put(Mark.if(b, False{}), k, T, v, o, r2)):
  match b:
    case True{}:
      ({==}, {==}, Hd.BodyOf.same{{==}}, ih)
    case False{}:
      ih

def kept_two(c: Bool, +b: Bool, +plain: Bool, +k: Re.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Re.Defs(), +js: Re.Names(), -r2: Re.Defs(), +eb: {Th.Names.has(js, k) == b : Bool}, ih: Hd.Heads(D.Defs.keep(r, js), r2)) ->
  Hd.Heads(D.Defs.keep(Con{Sl.Def.headed(Bool.not(c), plain, k, T, v, o), r}, js), Sp.Small.put(Mark.if(b, c), k, T, v, o, r2)):
  match c:
    case True{}:
      %Equal.sym(Bool, Th.Names.has(js, k), b, eb) : Hd.Heads(D.Defs.keep.if(_, Bk.Def{k, T, v, Bool.and(Bool.not(plain), o)}, D.Defs.keep(r, js)), Sp.Small.put(Mark.if(b, True{}), k, T, v, o, r2))
      kept_real(b, k, T, v, Bool.and(Bool.not(plain), o), o, D.Defs.keep(r, js), r2, ih)
    case False{}:
      %Equal.sym(Bool, Th.Names.has(js, k), b, eb) : Hd.Heads(D.Defs.keep.if(_, Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, D.Defs.keep(r, js)), Sp.Small.put(Mark.if(b, False{}), k, T, v, o, r2))
      kept_head(b, k, T, v, o, D.Defs.keep(r, js), r2, ih)

def kept_if(a: Bool, b: Bool, +plain: Bool, +k: Re.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Re.Defs(), +real: Nm.Trie<Bool>, +js: Re.Names(), -r2: Re.Defs(), +eb: {Th.Names.has(js, k) == b : Bool}, hab: @h: {b == True{} : Bool} -> {a == True{} : Bool},
  ih: Hd.Heads(D.Defs.keep(Sb.Defs.small(r, real, plain), js), r2)) -> Hd.Heads(D.Defs.keep(Sb.Defs.small(D.Defs.keep.if(a, Bk.Def{k, T, v, o}, r), real, plain), js), Sp.Small.put(Mark.if(b, Y.Marks.has(k, real)), k, T, v, o, r2)):
  match a b:
    case False{} False{}:
      ih
    case False{} True{}:
      K.ff(Hd.Heads(D.Defs.keep(Sb.Defs.small(r, real, plain), js), Sp.Small.put(Some{Y.Marks.has(k, real)}, k, T, v, o, r2)), hab({==}))
    case True{} b:
      kept_two(Y.Marks.has(k, real), b, plain, k, T, v, o, Sb.Defs.small(r, real, plain), js, r2, eb, ih)

def kept_is(ds: Re.Defs(), +ks: Re.Names(), +js: Re.Names(), +real: Nm.Trie<Bool>, +plain: Bool, +h: O.In(js, ks)) -> Hd.Heads(D.Defs.keep(Sb.Defs.small(D.Defs.keep(ds, ks), real, plain), js), Sp.Small.defs(ds, Sb.Small.marks(js, real))):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, Sb.Small.marks(js, real)), Mark.if(Th.Names.has(js, k), Y.Marks.has(k, real)), marks_get(js, real, k)) : Hd.Heads(D.Defs.keep(Sb.Defs.small(D.Defs.keep.if(Th.Names.has(ks, k), Bk.Def{k, T, v, o}, D.Defs.keep(rest, ks)), real, plain), js), Sp.Small.put(_, k, T, v, o, Sp.Small.defs(rest, Sb.Small.marks(js, real))))
      kept_if(Th.Names.has(ks, k), Th.Names.has(js, k), plain, k, T, v, o, D.Defs.keep(rest, ks), real, js, Sp.Small.defs(rest, Sb.Small.marks(js, real)), {==},
        e => O.has_in(js, ks, k, h, e), kept_is(rest, ks, js, real, plain, h))

# It is closed
# ------------

def needs_tail(d: Bk.Def, -r: Re.Defs(), +b: Bool, +js: Re.Names(), w: {Needs(Con{d, r}, b, js) == True{} : Bool}) -> {Needs(r, b, js) == True{} : Bool}:
  match d:
    case Bk.Def{_, T, v, _}:
      K.and.r(Bool.and(Sl.Term.within(T, js), Body.in(b, v, js)), Needs(r, b, js), w)

def needs_rest(h: Bool, +d: Bk.Def, -r: Re.Defs(), +b: Bool, +js: Re.Names(), w: {Needs(D.Defs.keep.if(h, d, r), b, js) == True{} : Bool}) -> {Needs(r, b, js) == True{} : Bool}:
  match h:
    case True{}:
      needs_tail(d, r, b, js, w)
    case False{}:
      w

def done_rest(out: Re.Names(), +n: Re.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +ds: Re.Defs(), +real: Nm.Trie<Bool>, +js: Re.Names(), +w: {Done(out, Con{Bk.Def{n, T, v, o}, ds}, real, js) == True{} : Bool}) -> {Done(out, ds, real, js) == True{} : Bool}:
  match out:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Needs(D.Defs.keep(ds, [k]), Y.Marks.has(k, real), js), Done(rest, ds, real, js),
        needs_rest(Th.Names.has([k], n), Bk.Def{n, T, v, o}, D.Defs.keep(ds, [k]), Y.Marks.has(k, real), js, K.and.l(Needs(D.Defs.keep(Con{Bk.Def{n, T, v, o}, ds}, [k]), Y.Marks.has(k, real), js), Done(rest, Con{Bk.Def{n, T, v, o}, ds}, real, js), w)),
        done_rest(rest, n, T, v, o, ds, real, js, K.and.r(Needs(D.Defs.keep(Con{Bk.Def{n, T, v, o}, ds}, [k]), Y.Marks.has(k, real), js), Done(rest, Con{Bk.Def{n, T, v, o}, ds}, real, js), w)))

def own_name(+k: Re.Name()) -> {Th.Names.has([k], k) == True{} : Bool}:
  Equal.cong(Bool, Bool, b => Bool.or(b, False{}), Sd.Name.is_eq(k, k), True{}, Np.name.refl(k))

def own_needs(+k: Re.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Re.Defs(), +b: Bool, +js: Re.Names(), w: {Needs(D.Defs.keep.if(Th.Names.has([k], k), Bk.Def{k, T, v, o}, r), b, js) == True{} : Bool}) -> {Bool.and(Sl.Term.within(T, js), Body.in(b, v, js)) == True{} : Bool}:
  K.and.l(Bool.and(Sl.Term.within(T, js), Body.in(b, v, js)), Needs(r, b, js), (%own_name(k) : {Needs(D.Defs.keep.if(_, Bk.Def{k, T, v, o}, r), b, js) == True{} : Bool}; w))

def closed_one(b: Bool, +k: Re.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Re.Defs(), +js: Re.Names(), here: @h: {b == True{} : Bool} -> {Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)) == True{} : Bool}, ih: {Sl.Defs.within(r, js) == True{} : Bool}) -> {Sl.Defs.within(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, r), js) == True{} : Bool}:
  match b:
    case True{}:
      K.and.i(Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)), Sl.Defs.within(r, js), here({==}), ih)
    case False{}:
      ih

def closed_real(c: Bool, +plain: Bool, +k: Re.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Re.Defs(), +js: Re.Names(), here: @h: {Th.Names.has(js, k) == True{} : Bool} -> {Bool.and(Sl.Term.within(T, js), Body.in(c, v, js)) == True{} : Bool}, ih: {Sl.Defs.within(D.Defs.keep(r, js), js) == True{} : Bool}) ->
  {Sl.Defs.within(D.Defs.keep(Con{Sl.Def.headed(Bool.not(c), plain, k, T, v, o), r}, js), js) == True{} : Bool}:
  match c:
    case True{}:
      closed_one(Th.Names.has(js, k), k, T, v, Bool.and(Bool.not(plain), o), D.Defs.keep(r, js), js, here, ih)
    case False{}:
      closed_one(Th.Names.has(js, k), k, T, Bk.Term.Ref{k}, True{}, D.Defs.keep(r, js), js, +h => K.and.i(Sl.Term.within(T, js), Th.Names.has(js, k), K.and.l(Sl.Term.within(T, js), True{}, here(h)), h), ih)

def closed_if(a: Bool, +k: Re.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Re.Defs(), +real: Nm.Trie<Bool>, +plain: Bool, +js: Re.Names(), here: @h: {Th.Names.has(js, k) == True{} : Bool} -> {Bool.and(Sl.Term.within(T, js), Body.in(Y.Marks.has(k, real), v, js)) == True{} : Bool},
  ih: {Sl.Defs.within(D.Defs.keep(Sb.Defs.small(r, real, plain), js), js) == True{} : Bool}) -> {Sl.Defs.within(D.Defs.keep(Sb.Defs.small(D.Defs.keep.if(a, Bk.Def{k, T, v, o}, r), real, plain), js), js) == True{} : Bool}:
  match a:
    case False{}:
      ih
    case True{}:
      closed_real(Y.Marks.has(k, real), plain, k, T, v, o, Sb.Defs.small(r, real, plain), js, here, ih)

def kept_closed(ds: Re.Defs(), +ks: Re.Names(), +js: Re.Names(), +real: Nm.Trie<Bool>, +plain: Bool, +w: {Done(js, ds, real, js) == True{} : Bool}) -> {Sl.Defs.within(D.Defs.keep(Sb.Defs.small(D.Defs.keep(ds, ks), real, plain), js), js) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      closed_if(Th.Names.has(ks, k), k, T, v, o, D.Defs.keep(rest, ks), real, plain, js,
        h => own_needs(k, T, v, o, D.Defs.keep(rest, [k]), Y.Marks.has(k, real), js, done_get(js, Con{Bk.Def{k, T, v, o}, rest}, real, js, k, w, h)),
        kept_closed(rest, ks, js, real, plain, done_rest(js, k, T, v, o, rest, real, js, w)))

# The def that was asked
# ----------------------

def index_next(-d: Bk.Def, -rest: Re.Defs(), -i: Nat, -k: Re.Name(), a: Sp.Def.At<rest, i, k>) -> Sp.Def.At<Con{d, rest}, 1n+i, k>:
  match a:
    case Sp.Def.At{x, get, name}:
      Sp.Def.At{x, get, name}

def index_at_if(b: Bool, m: Maybe<&2, Nat>, +n: Re.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Re.Defs(), +k: Re.Name(), +j: Nat, eb: {Sd.Name.is_eq(n, k) == b : Bool}, +em: {Lv.Book.index(rest, k) == m : Maybe<&2, Nat>}, e: {Lv.Book.index.if(b, m) == Some{j} : Maybe<&2, Nat>},
  later: @+i: Nat -> @e: {Lv.Book.index(rest, k) == Some{i} : Maybe<&2, Nat>} -> Sp.Def.At<rest, i, k>) -> Sp.Def.At<Con{Bk.Def{n, T, v, o}, rest}, j, k>:
  match b m:
    case True{} _:
      %Equal.cong(Maybe<&2, Nat>, Nat, m => Sm.Maybe.or0(m), Some{0n}, Some{j}, e) : Sp.Def.At<Con{Bk.Def{n, T, v, o}, rest}, _, k>
      Sp.Def.At{Bk.Def{n, T, v, o}, {==}, Np.name.eq(n, k, eb)}
    case False{} Some{+i}:
      %Equal.cong(Maybe<&2, Nat>, Nat, m => Sm.Maybe.or0(m), Some{1n+i}, Some{j}, e) : Sp.Def.At<Con{Bk.Def{n, T, v, o}, rest}, _, k>
      index_next(Bk.Def{n, T, v, o}, rest, i, k, later(i, em))
    case False{} None{}:
      K.ff(Sp.Def.At<Con{Bk.Def{n, T, v, o}, rest}, j, k>, Equal.cong(Maybe<&2, Nat>, Bool, m => Sm.Maybe.is(m), None{}, Some{j}, e))

def index_at(ds: Re.Defs(), +j: Nat, +k: Re.Name(), e: {Lv.Book.index(ds, k) == Some{j} : Maybe<&2, Nat>}) -> Sp.Def.At<ds, j, k>:
  match ds:
    case Nil{}:
      K.ff(Sp.Def.At<Nil{}, j, k>, Equal.cong(Maybe<&2, Nat>, Bool, m => Sm.Maybe.is(m), None{}, Some{j}, e))
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      index_at_if(Sd.Name.is_eq(n, k), Lv.Book.index(rest, k), n, T, v, o, rest, k, j, {==}, {==}, e, +i => e => index_at(rest, i, k, e))

def asked_has(+ds: Re.Defs(), +ks: Re.Names(), +real: Nm.Trie<Bool>, +plain: Bool, +k: Re.Name(), +j: Nat, e: {Lv.Book.index(Sb.Defs.small(D.Defs.keep(ds, ks), real, plain), k) == Some{j} : Maybe<&2, Nat>}) -> {Th.Names.has(ks, k) == True{} : Bool}:
  Sm.index_has(ds, ks, k, (%Sm.heads_index(Sb.Defs.small(D.Defs.keep(ds, ks), real, plain), D.Defs.keep(ds, ks), k, Mk.made_heads(D.Defs.keep(ds, ks), real, plain)) : {Sm.Maybe.is(_) == True{} : Bool};
    Equal.cong(Maybe<&2, Nat>, Bool, m => Sm.Maybe.is(m), Lv.Book.index(Sb.Defs.small(D.Defs.keep(ds, ks), real, plain), k), Some{j}, e)))

# No opaque body
# --------------

def opaque_put(m: Maybe<&2, Bool>, b: Bool, +o: Bool, +k: Re.Name(), +n: Re.Name(), +T: Bk.Term, +v: Bk.Term, +small: Re.Defs(), +r: Re.Defs(), +eb: {Th.Names.has([k], n) == b : Bool}, hm: {b == True{} : Bool} -> {Maybe.is_some(&2, Bool, m) == True{} : Bool},
  h: {Bool.or(Bool.and(b, o), Sl.Defs.is_opaque(r, k)) == True{} : Bool}, go: {Sl.Defs.is_opaque(r, k) == True{} : Bool} -> {Sl.Defs.is_opaque(small, k) == True{} : Bool}) -> {Sl.Defs.is_opaque(Sp.Small.put(m, n, T, v, o, small), k) == True{} : Bool}:
  match m b:
    case None{} True{}:
      K.ff({Sl.Defs.is_opaque(small, k) == True{} : Bool}, hm({==}))
    case None{} False{}:
      go(h)
    case Some{True{}} True{}:
      %Equal.sym(Bool, Th.Names.has([k], n), True{}, eb) : {Bool.or(Bool.and(_, o), Sl.Defs.is_opaque(small, k)) == True{} : Bool}
      Ok.or_map(o, Sl.Defs.is_opaque(r, k), Sl.Defs.is_opaque(small, k), h, go)
    case Some{True{}} False{}:
      %Equal.sym(Bool, Th.Names.has([k], n), False{}, eb) : {Bool.or(Bool.and(_, o), Sl.Defs.is_opaque(small, k)) == True{} : Bool}
      go(h)
    case Some{False{}} True{}:
      %Equal.sym(Bool, Th.Names.has([k], n), True{}, eb) : {Bool.or(Bool.and(_, True{}), Sl.Defs.is_opaque(small, k)) == True{} : Bool}
      {==}
    case Some{False{}} False{}:
      %Equal.sym(Bool, Th.Names.has([k], n), False{}, eb) : {Bool.or(Bool.and(_, True{}), Sl.Defs.is_opaque(small, k)) == True{} : Bool}
      go(h)

# an opaque def is one in the small book
def opaque_small(ds: Re.Defs(), +k: Re.Name(), +s: Nm.Trie<Bool>, +hs: {Maybe.is_some(&2, Bool, Nm.Trie.get(Bool, k, s)) == True{} : Bool}, h: {Sl.Defs.is_opaque(ds, k) == True{} : Bool}) -> {Sl.Defs.is_opaque(Sp.Small.defs(ds, s), k) == True{} : Bool}:
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      opaque_put(Nm.Trie.get(Bool, n, s), Th.Names.has([k], n), o, k, n, T, v, Sp.Small.defs(r, s), r, {==},
        e => (%Np.name.eq(k, n, Ok.is_mine(Sd.Name.is_eq(k, n), True{}, K.and.i(Th.Names.has([k], n), True{}, e, {==}))) : {Maybe.is_some(&2, Bool, Nm.Trie.get(Bool, _, s)) == True{} : Bool}; hs), h, x => opaque_small(r, k, s, hs, x))

def plain_put(b: Bool, c: Bool, +k: Re.Name(), +T: Bk.Term, +v: Bk.Term, -a: Re.Defs(), o: Bool, h: {Bool.and(o, c) == False{} : Bool}, ih: {a == Se.Sealed(a) : Re.Defs()}) ->
  {Sp.Small.put(Mark.if(b, c), k, T, v, o, a) == Se.Sealed(Sp.Small.put(Mark.if(b, c), k, T, v, o, a)) : Re.Defs()}:
  match b c o:
    case False{} _ _:
      ih
    case True{} True{} True{}:
      K.ft({Con{Bk.Def{k, T, v, True{}}, a} == Con{Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, Se.Sealed(a)} : Re.Defs()}, h)
    case True{} True{} False{}:
      Equal.cong(Re.Defs(), Re.Defs(), x => Con{Bk.Def{k, T, v, False{}}, x}, a, Se.Sealed(a), ih)
    case True{} False{} _:
      Equal.cong(Re.Defs(), Re.Defs(), x => Con{Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, x}, a, Se.Sealed(a), ih)

type Shut<-o: Bool, -c: Bool, -r: Re.Defs(), -real: Nm.Trie<Bool>> is Data:
  Shut{h: {Bool.and(o, c) == False{} : Bool}, more: {Sb.Defs.is_open(r, real) == False{} : Bool}}

def shut_or(c: Bool, -r: Re.Defs(), -real: Nm.Trie<Bool>, h: {Bool.or(c, Sb.Defs.is_open(r, real)) == False{} : Bool}) -> Shut<True{}, c, r, real>:
  match c:
    case True{}:
      K.ft(Shut<True{}, True{}, r, real>, h)
    case False{}:
      Shut{{==}, h}

def shut_open(o: Bool, +k: Re.Name(), +T: Bk.Term, +v: Bk.Term, +r: Re.Defs(), +real: Nm.Trie<Bool>, h: {Sb.Defs.is_open(Con{Bk.Def{k, T, v, o}, r}, real) == False{} : Bool}) -> Shut<o, Y.Marks.has(k, real), r, real>:
  match o:
    case True{}:
      shut_or(Y.Marks.has(k, real), r, real, h)
    case False{}:
      Shut{{==}, h}

def plain_go(+o: Bool, +k: Re.Name(), +T: Bk.Term, +v: Bk.Term, +r: Re.Defs(), +js: Re.Names(), +real: Nm.Trie<Bool>, x: Shut<o, Y.Marks.has(k, real), r, real>, ih: {Sb.Defs.is_open(r, real) == False{} : Bool} -> {Sp.Small.defs(r, Sb.Small.marks(js, real)) == Se.Sealed(Sp.Small.defs(r, Sb.Small.marks(js, real))) : Re.Defs()}) ->
  {Sp.Small.defs(Con{Bk.Def{k, T, v, o}, r}, Sb.Small.marks(js, real)) == Se.Sealed(Sp.Small.defs(Con{Bk.Def{k, T, v, o}, r}, Sb.Small.marks(js, real))) : Re.Defs()}:
  match x:
    case Shut{h, more}:
      +a = Sp.Small.defs(r, Sb.Small.marks(js, real))
      %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, Sb.Small.marks(js, real)), Mark.if(Th.Names.has(js, k), Y.Marks.has(k, real)), marks_get(js, real, k)) : {Sp.Small.put(_, k, T, v, o, a) == Se.Sealed(Sp.Small.put(_, k, T, v, o, a)) : Re.Defs()}
      plain_put(Th.Names.has(js, k), Y.Marks.has(k, real), k, T, v, a, o, h, ih(more))

# when no opaque def has its body, each opaque def of the small book is a head
def plain_small(ds: Re.Defs(), +js: Re.Names(), +real: Nm.Trie<Bool>, h: {Sb.Defs.is_open(ds, real) == False{} : Bool}) -> {Sp.Small.defs(ds, Sb.Small.marks(js, real)) == Se.Sealed(Sp.Small.defs(ds, Sb.Small.marks(js, real))) : Re.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      plain_go(o, k, T, v, r, js, real, shut_open(o, k, T, v, r, real, h), x => plain_small(r, js, real, x))

def marked(+js: Re.Names(), +real: Nm.Trie<Bool>, +k: Re.Name(), hk: {Th.Names.has(js, k) == True{} : Bool}) -> {Maybe.is_some(&2, Bool, Nm.Trie.get(Bool, k, Sb.Small.marks(js, real))) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, Sb.Small.marks(js, real)), Mark.if(Th.Names.has(js, k), Y.Marks.has(k, real)), marks_get(js, real, k)) : {Maybe.is_some(&2, Bool, _) == True{} : Bool}
  %Equal.sym(Bool, Th.Names.has(js, k), True{}, hk) : {Maybe.is_some(&2, Bool, Mark.if(_, Y.Marks.has(k, real))) == True{} : Bool}
  {==}

def seal_of(-bs: Re.Defs(), -j: Nat, -S: Re.Defs(), +ds: Re.Defs(), +js: Re.Names(), +real: Nm.Trie<Bool>, +k: Re.Name(), hk: {Th.Names.has(js, k) == True{} : Bool}, small: Hd.Heads(S, Sp.Small.defs(ds, Sb.Small.marks(js, real))), x: Fair<ds, real, k>) ->
  Se.Seal<bs, j, S, Sp.Small.defs(ds, Sb.Small.marks(js, real)), Sl.Defs.is_opaque(Sp.Small.defs(ds, Sb.Small.marks(js, real)), k)>:
  match x:
    case Fair.opaque{e}:
      Se.Seal.opaque{opaque_small(ds, k, Sb.Small.marks(js, real), marked(js, real, k, hk), e)}
    case Fair.plain{e}:
      Se.Seal.whole{(%plain_small(ds, js, real, e) : Hd.Heads(S, _); small)}

# Law.Own and Law.Joint
# ---------------------

def stood_of(+S: Re.Defs(), +ds: Re.Defs(), +ks: Re.Names(), +real: Nm.Trie<Bool>, +plain: Bool, +k: Re.Name(), +js: Re.Names(), +es: {S == Sb.Defs.small(D.Defs.keep(ds, ks), real, plain) : Re.Defs()}, +h: O.In(js, ks), +w: {Done(js, ds, real, js) == True{} : Bool}, +hk: {Th.Names.has(js, k) == True{} : Bool},
  +j: Nat, f: L.Found<S, j>, at: {Sb.Small.at(S, k) == Some{j} : Maybe<&2, Nat>}, once: {Sl.Defs.count(ds, k) == 1n : Nat}, fair: Fair<ds, real, k>) -> Sp.Stood<ds, k, Sb.Small.marks(js, real)>:
  Sp.Stood{S, j, js, f, index_at(S, j, k, at), hk,
    (%Equal.sym(Re.Defs(), S, Sb.Defs.small(D.Defs.keep(ds, ks), real, plain), es) : Hd.Heads(D.Defs.keep(_, js), Sp.Small.defs(ds, Sb.Small.marks(js, real))); kept_is(ds, ks, js, real, plain, h)),
    (%Equal.sym(Re.Defs(), S, Sb.Defs.small(D.Defs.keep(ds, ks), real, plain), es) : {Sl.Defs.within(D.Defs.keep(_, js), js) == True{} : Bool}; kept_closed(ds, ks, js, real, plain, w)), once,
    seal_of(S, j, D.Defs.keep(S, js), ds, js, real, k, hk, (%Equal.sym(Re.Defs(), S, Sb.Defs.small(D.Defs.keep(ds, ks), real, plain), es) : Hd.Heads(D.Defs.keep(_, js), Sp.Small.defs(ds, Sb.Small.marks(js, real))); kept_is(ds, ks, js, real, plain, h)), fair)}

def book_is(+x: Sh.Shelf, +ds: Re.Defs(), +p: Sp.Shelf.For<x, ds>, +ks: Re.Names(), +real: Nm.Trie<Bool>) -> {Sb.Small.book(ks, real, x) == Sb.Defs.made(D.Defs.keep(ds, ks), real) : Re.Defs()}:
  Equal.cong(Re.Defs(), Re.Defs(), d => Sb.Defs.made(d, real), Sb.Shelf.names(x, ks), D.Defs.keep(ds, ks), taken(x, ds, p, ks))

def book_has(+x: Sh.Shelf, +ds: Re.Defs(), +p: Sp.Shelf.For<x, ds>, +ks: Re.Names(), +real: Nm.Trie<Bool>, +k: Re.Name(), +j: Nat, at: {Sb.Small.at(Sb.Small.book(ks, real, x), k) == Some{j} : Maybe<&2, Nat>}) -> {Th.Names.has(ks, k) == True{} : Bool}:
  asked_has(ds, ks, real, Sb.Defs.is_open(D.Defs.keep(ds, ks), real), k, j, (%book_is(x, ds, p, ks, real) : {Lv.Book.index(_, k) == Some{j} : Maybe<&2, Nat>}; at))

def own_go(+x: Sh.Shelf, +ds: Re.Defs(), +p: Sp.Shelf.For<x, ds>, +real: Nm.Trie<Bool>, +ks: Re.Names(), +k: Re.Name(), +js: Re.Names(), +ej: {Sb.Small.names([k], real, x) == Some{js} : Maybe<&2, Re.Names()>}, -asked: Re.Names(), fk: Fact<asked, ds, real, ks>, fj: Fact<[k], ds, real, js>,
  +j: Nat, f: L.Found<Sb.Small.book(ks, real, x), j>, +at: {Sb.Small.at(Sb.Small.book(ks, real, x), k) == Some{j} : Maybe<&2, Nat>}, once: {Sl.Defs.count(ds, k) == 1n : Nat}, fair: Fair<ds, real, k>) -> Sp.Stood<ds, k, Sb.Small.marks(js, real)>:
  match fk fj:
    case Fact{dk, _} Fact{dj, hj}:
      stood_of(Sb.Small.book(ks, real, x), ds, ks, real, Sb.Defs.is_open(D.Defs.keep(ds, ks), real), k, js, book_is(x, ds, p, ks, real),
        names_into(x, ds, p, [k], real, js, ej, ks, dk, K.and.i(Th.Names.has(ks, k), True{}, book_has(x, ds, p, ks, real, k, j, at), {==})), dj, K.and.l(Th.Names.has(js, k), True{}, hj), j, f, at, once, fair)

def law_own() -> Law.Own():
  +x => +ds => +p => +asked => +real => +ks => ek => +k => +js => +ej => +j => f => +at => once => fair =>
    own_go(x, ds, p, real, ks, k, js, ej, asked, names_fact(x, ds, p, asked, real, ks, ek), names_fact(x, ds, p, [k], real, js, ej), j, f, at, once, fair)

def joint_go(+x: Sh.Shelf, +ds: Re.Defs(), +p: Sp.Shelf.For<x, ds>, +real: Nm.Trie<Bool>, +ks: Re.Names(), +k: Re.Name(), -asked: Re.Names(), fk: Fact<asked, ds, real, ks>,
  +j: Nat, f: L.Found<Sb.Small.book(ks, real, x), j>, +at: {Sb.Small.at(Sb.Small.book(ks, real, x), k) == Some{j} : Maybe<&2, Nat>}, once: {Sl.Defs.count(ds, k) == 1n : Nat}, fair: Fair<ds, real, k>) -> Sp.Stood<ds, k, Sb.Small.marks(ks, real)>:
  match fk:
    case Fact{dk, _}:
      stood_of(Sb.Small.book(ks, real, x), ds, ks, real, Sb.Defs.is_open(D.Defs.keep(ds, ks), real), k, ks, book_is(x, ds, p, ks, real), O.in_self(ks), dk, book_has(x, ds, p, ks, real, k, j, at), j, f, at, once, fair)

def law_joint() -> Law.Joint():
  +x => +ds => +p => +asked => +real => +ks => ek => +k => +j => f => +at => once => fair => joint_go(x, ds, p, real, ks, k, asked, names_fact(x, ds, p, asked, real, ks, ek), j, f, at, once, fair)
