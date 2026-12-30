import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../impl.bend as C
import ../laws.bend as L
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../small.bend as Q
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./edit_left.bend as Lf
import ./ones_known.bend as Ok
import ./small_book.bend as Sb
import ./solver_check.bend as Ck
import ./ctx.bend as Ctx

# Small books for opaque defs, and for the others
# ===============================================
#
# The solver asks for opaque defs in small books of their own, and in the others no opaque def has its body.

def Real() -> Data:
  Ctx.Marks()

# each of the names is of an opaque def
def Opaques(+ds: Ctx.Defs(), ks: Ctx.Names()) -> Bool:
  match ks:
    case Nil{}: True{}
    case Con{k, rest}: Bool.and(Sl.Defs.is_opaque(ds, k), Opaques(ds, rest))

type Fairs<-sealed: Bool, -ds: Ctx.Defs(), -ks: Ctx.Names(), -real: Real()> is Data:
  Fairs.opaque{e: Bo.True(sealed), h: Bo.True(Opaques(ds, ks))}
  Fairs.plain{e: Bo.False(sealed), h: Bo.False(Q.Defs.is_open(ds, real))}

def opaque_get_if(b: Bool, +ds: Ctx.Defs(), +j: Ctx.Name(), -rest: Ctx.Names(), +k: Ctx.Name(), eb: {Sd.Name.is_eq(j, k) == b : Bool}, +h: Bo.True(Bool.and(Sl.Defs.is_opaque(ds, j), Opaques(ds, rest))), hk: Bo.True(Bool.or(b, Th.Names.has(rest, k))), go: Bo.True(Opaques(ds, rest)) -> Bo.True(Th.Names.has(rest, k)) -> Bo.True(Sl.Defs.is_opaque(ds, k))) -> Bo.True(Sl.Defs.is_opaque(ds, k)):
  match b:
    case True{}: %Np.name.eq(j, k, eb) : Bo.True(Sl.Defs.is_opaque(ds, _)); K.and.l(Sl.Defs.is_opaque(ds, j), Opaques(ds, rest), h)
    case False{}: go(K.and.r(Sl.Defs.is_opaque(ds, j), Opaques(ds, rest), h), hk)

def opaque_get(ks: Ctx.Names(), +ds: Ctx.Defs(), +k: Ctx.Name(), h: Bo.True(Opaques(ds, ks)), hk: Bo.True(Th.Names.has(ks, k))) -> Bo.True(Sl.Defs.is_opaque(ds, k)):
  match ks:
    case Nil{}: K.ff(Bo.True(Sl.Defs.is_opaque(ds, k)), hk)
    case Con{+j, +rest}: opaque_get_if(Sd.Name.is_eq(j, k), ds, j, rest, k, {==}, h, hk, a => b => opaque_get(rest, ds, k, a, b))

# each 1 of such a small book is one of the two kinds
def fair_of(-sealed: Bool, +ds: Ctx.Defs(), +ks: Ctx.Names(), -real: Real(), +k: Ctx.Name(), hk: Bo.True(Th.Names.has(ks, k)), x: Fairs<sealed, ds, ks, real>) -> Sb.Fair<ds, real, k>:
  match x:
    case Fairs.opaque{_, h}: Sb.Fair.opaque{opaque_get(ks, ds, k, h, hk)}
    case Fairs.plain{_, h}: Sb.Fair.plain{h}

# The names of the opaque defs
# ----------------------------

def more_opaque(ks: Ctx.Names(), +d: Bk.Def, +r: Ctx.Defs(), h: Bo.True(Opaques(r, ks))) -> Bo.True(Opaques(Con{d, r}, ks)):
  match ks d:
    case Nil{} _: {==}
    case Con{+k, +rest} Bk.Def{+n, +T, +v, +o}:
      +h = h
      K.and.i(Sl.Defs.is_opaque(Con{Bk.Def{n, T, v, o}, r}, k), Opaques(Con{Bk.Def{n, T, v, o}, r}, rest), Bo.or.r(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(r, k), K.and.l(Sl.Defs.is_opaque(r, k), Opaques(r, rest), h)), more_opaque(rest, Bk.Def{n, T, v, o}, r, K.and.r(Sl.Defs.is_opaque(r, k), Opaques(r, rest), h)))

def part_if(o: Bool, +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +r: Ctx.Defs(), +ks: Ctx.Names(), +h: Bo.True(Opaques(r, ks))) -> Bo.True(Opaques(Con{Bk.Def{k, T, v, o}, r}, V.Names.left.if(Bool.not(o), k, ks))):
  match o:
    case True{}: K.and.i(Sl.Defs.is_opaque(Con{Bk.Def{k, T, v, True{}}, r}, k), Opaques(Con{Bk.Def{k, T, v, True{}}, r}, ks), (%Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : Bo.True(Bool.or(Bool.and(Bool.or(_, False{}), True{}), Sl.Defs.is_opaque(r, k))); {==}), more_opaque(ks, Bk.Def{k, T, v, True{}}, r, h))
    case False{}: more_opaque(ks, Bk.Def{k, T, v, False{}}, r, h)

def part_opaque(ds: Ctx.Defs()) -> Bo.True(Opaques(ds, V.Defs.part(ds, True{}))):
  match ds:
    case Nil{}: {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}: part_if(o, k, T, v, r, V.Defs.part(r, True{}), part_opaque(r))

def opaque_keep_if(b: Bool, +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +a: Ctx.Defs(), +r: Ctx.Defs(), +k: Ctx.Name(), h: Bo.True(Sl.Defs.is_opaque(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, a), k)), go: Bo.True(Sl.Defs.is_opaque(a, k)) -> Bo.True(Sl.Defs.is_opaque(r, k))) -> Bo.True(Sl.Defs.is_opaque(Con{Bk.Def{n, T, v, o}, r}, k)):
  match b:
    case True{}: Bo.or.map.r(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(a, k), Sl.Defs.is_opaque(r, k), h, go)
    case False{}: Bo.or.r(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(r, k), go(h))

def opaque_keep(ds: Ctx.Defs(), +js: Ctx.Names(), +k: Ctx.Name(), h: Bo.True(Sl.Defs.is_opaque(D.Defs.keep(ds, js), k))) -> Bo.True(Sl.Defs.is_opaque(ds, k)):
  match ds:
    case Nil{}: h
    case Con{Bk.Def{+n, +T, +v, +o}, +r}: opaque_keep_if(Th.Names.has(js, n), n, T, v, o, D.Defs.keep(r, js), r, k, h, x => opaque_keep(r, js, k, x))

def opaques_keep(ks: Ctx.Names(), +ds: Ctx.Defs(), +js: Ctx.Names(), h: Bo.True(Opaques(D.Defs.keep(ds, js), ks))) -> Bo.True(Opaques(ds, ks)):
  match ks:
    case Nil{}: {==}
    case Con{+k, +rest}:
      +h = h
      K.and.i(Sl.Defs.is_opaque(ds, k), Opaques(ds, rest), opaque_keep(ds, js, k, K.and.l(Sl.Defs.is_opaque(D.Defs.keep(ds, js), k), Opaques(D.Defs.keep(ds, js), rest), h)), opaques_keep(rest, ds, js, K.and.r(Sl.Defs.is_opaque(D.Defs.keep(ds, js), k), Opaques(D.Defs.keep(ds, js), rest), h)))

def first_opaque(n: Nat, ks: Ctx.Names(), +ds: Ctx.Defs(), h: Bo.True(Opaques(ds, ks))) -> Bo.True(Opaques(ds, V.Names.first(n, ks))):
  match n ks:
    case 1n+m Con{+k, +rest}:
      +h = h
      K.and.i(Sl.Defs.is_opaque(ds, k), Opaques(ds, V.Names.first(m, rest)), K.and.l(Sl.Defs.is_opaque(ds, k), Opaques(ds, rest), h), first_opaque(m, rest, ds, K.and.r(Sl.Defs.is_opaque(ds, k), Opaques(ds, rest), h)))
    case 1n+m Nil{}: {==}
    case 0n _: {==}

def after_opaque(n: Nat, ks: Ctx.Names(), +ds: Ctx.Defs(), h: Bo.True(Opaques(ds, ks))) -> Bo.True(Opaques(ds, V.Names.after(n, ks))):
  match n ks:
    case 1n+m Con{+k, +rest}: after_opaque(m, rest, ds, K.and.r(Sl.Defs.is_opaque(ds, k), Opaques(ds, rest), h))
    case 1n+m Nil{}: h
    case 0n _: h

# No opaque def has its body
# --------------------------

def Seals(+ds: Ctx.Defs(), +k: Ctx.Name()) -> Bool:
  V.Defs.are_sealed(D.Defs.keep(ds, [k]))

def seals_more(b: Bool, +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -a: Ctx.Defs(), h: Bo.False(V.Defs.are_sealed(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, a)))) -> Bo.False(V.Defs.are_sealed(a)):
  match b o:
    case True{} True{}: K.ft(Bo.False(V.Defs.are_sealed(a)), h)
    case True{} False{}: h
    case False{} _: h

def seals_here(b: Bool, +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, -a: Ctx.Defs(), eb: Bo.True(Bool.or(b, False{})), h: Bo.False(V.Defs.are_sealed(D.Defs.keep.if(Bool.or(b, False{}), Bk.Def{n, T, v, True{}}, a)))) -> Empty:
  match b:
    case True{}: K.ft(Empty, h)
    case False{}: K.ff(Empty, eb)

type Two<-a: Bool, -b: Bool> is Data:
  Two{a: Bo.False(a), b: Bo.False(b)}

def open_go_true(r: Ctx.Defs(), -real: Real()) -> Bo.True(Q.Defs.is_open.go(r, True{}, real)):
  match r:
    case Nil{}: {==}
    case Con{Bk.Def{_, _, _, False{}}, _}: {==}
    case Con{Bk.Def{_, _, _, True{}}, _}: {==}

def two_open(a: Bool, r: Ctx.Defs(), -real: Real(), h: Bo.False(Q.Defs.is_open.go(r, a, real))) -> Two<a, Q.Defs.is_open(r, real)>:
  match a:
    case True{}: K.ft(Two<True{}, Q.Defs.is_open(r, real)>, Equal.trans(Bool, True{}, Q.Defs.is_open.go(r, True{}, real), False{}, Equal.sym(Bool, Q.Defs.is_open.go(r, True{}, real), True{}, open_go_true(r, real)), h))
    case False{}: Two{{==}, h}

def open_go_not(-a: Bool, -r: Ctx.Defs(), -real: Real(), x: Bo.False(a), y: Bo.False(Q.Defs.is_open(r, real))) -> Bo.False(Q.Defs.is_open.go(r, a, real)):
  %Equal.sym(Bool, a, False{}, x) : Bo.False(Q.Defs.is_open.go(r, _, real))
  y

def open_put_if(b: Bool, +n: Ctx.Name(), +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +r: Ctx.Defs(), +real: Real(), eb: {Sd.Name.is_eq(k, n) == b : Bool}, h: Two<Y.Marks.has(n, real), Q.Defs.is_open(r, real)>, +hk: Bo.False(Seals(Con{Bk.Def{n, T, v, True{}}, r}, k)), go: Bo.False(Q.Defs.is_open(r, real)) -> Bo.False(Q.Defs.is_open(r, Y.Marks.put(k, real)))) -> Bo.False(Q.Defs.is_open.go(r, Y.Marks.has(n, Y.Marks.put(k, real)), Y.Marks.put(k, real))):
  match b h:
    case True{} _: Empty.absurd(Bo.False(Q.Defs.is_open.go(r, Y.Marks.has(n, Y.Marks.put(k, real)), Y.Marks.put(k, real))), seals_here(True{}, n, T, v, D.Defs.keep(r, [k]), {==}, (%eb : Bo.False(V.Defs.are_sealed(D.Defs.keep.if(Bool.or(_, False{}), Bk.Def{n, T, v, True{}}, D.Defs.keep(r, [k])))); hk)))
    case False{} Two{a, c}: open_go_not(Y.Marks.has(n, Y.Marks.put(k, real)), r, Y.Marks.put(k, real), (%Equal.sym(Bool, Y.Marks.has(n, Y.Marks.put(k, real)), Bool.or(Sd.Name.is_eq(k, n), Y.Marks.has(n, real)), Lf.put_is(k, real, n)) : Bo.False(_); Bo.or.f.i(Sd.Name.is_eq(k, n), Y.Marks.has(n, real), eb, a)), go(c))

def open_put_flag(o: Bool, +n: Ctx.Name(), +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +r: Ctx.Defs(), +real: Real(), h: Bo.False(Q.Defs.is_open(Con{Bk.Def{n, T, v, o}, r}, real)), +hk: Bo.False(Seals(Con{Bk.Def{n, T, v, o}, r}, k)), go: Bo.False(Q.Defs.is_open(r, real)) -> Bo.False(Q.Defs.is_open(r, Y.Marks.put(k, real)))) -> Bo.False(Q.Defs.is_open(Con{Bk.Def{n, T, v, o}, r}, Y.Marks.put(k, real))):
  match o:
    case True{}: open_put_if(Sd.Name.is_eq(k, n), n, k, T, v, r, real, {==}, two_open(Y.Marks.has(n, real), r, real, h), hk, go)
    case False{}: go(h)

# one more body, of a def that is not opaque
def open_put(ds: Ctx.Defs(), +k: Ctx.Name(), +real: Real(), h: Bo.False(Q.Defs.is_open(ds, real)), +hk: Bo.False(Seals(ds, k))) -> Bo.False(Q.Defs.is_open(ds, Y.Marks.put(k, real))):
  match ds:
    case Nil{}: {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}: open_put_flag(o, n, k, T, v, r, real, h, hk, x => open_put(r, k, real, x, seals_more(Th.Names.has([k], n), n, T, v, o, D.Defs.keep(r, [k]), hk)))

def names_if(b: Bool, +k: Ctx.Name(), +ks: Ctx.Names(), +ds: Ctx.Defs(), +real: Real(), eb: {Seals(ds, k) == b : Bool}, ih: Bo.False(Q.Defs.is_open(ds, Q.Names.all(ks, real)))) -> Bo.False(Q.Defs.is_open(ds, Q.Names.all(V.Names.left.if(b, k, ks), real))):
  match b:
    case True{}: ih
    case False{}: open_put(ds, k, Q.Names.all(ks, real), ih, eb)

# the bodies that the next small book gets
def names_open(ks: Ctx.Names(), +x: Sh.Shelf, +ds: Ctx.Defs(), +p: Sp.Shelf.For<x, ds>, +real: Real(), +h: Bo.False(Q.Defs.is_open(ds, real))) -> Bo.False(Q.Defs.is_open(ds, Q.Names.all(V.Names.open(False{}, ks, x), real))):
  match ks:
    case Nil{}: h
    case Con{+k, +rest}: names_if(V.Defs.are_sealed(Q.Shelf.names(x, [k])), k, V.Names.open(False{}, rest, x), ds, real, (%Sb.taken(x, ds, p, [k]) : {V.Defs.are_sealed(_) == V.Defs.are_sealed(Q.Shelf.names(x, [k])) : Bool}; {==}), names_open(rest, x, ds, p, real, h))

def put_open(js: Ctx.Names(), +k: Ctx.Name(), y: V.Miss, +ds: Ctx.Defs(), hj: @+r: Real() -> Bo.False(Q.Defs.is_open(ds, r)) -> Bo.False(Q.Defs.is_open(ds, Q.Names.all(js, r))), h: Bo.False(Q.Defs.is_open(ds, V.Miss.real(y)))) -> Bo.False(Q.Defs.is_open(ds, V.Miss.real(V.Miss.put(js, k, y)))):
  match js y:
    case Nil{} _: h
    case Con{+j, +js} V.Miss{ks, +real}: hj(real, h)

def miss_open(xs: List<&2, V.Shown>, +real: Real(), +x: Sh.Shelf, +ds: Ctx.Defs(), +p: Sp.Shelf.For<x, ds>, +h: Bo.False(Q.Defs.is_open(ds, real))) -> Bo.False(Q.Defs.is_open(ds, V.Miss.real(V.Miss.of(xs, False{}, real, x)))):
  match xs:
    case Nil{}: h
    case Con{V.Shown{True{}, _, _}, +rest}: miss_open(rest, real, x, ds, p, h)
    case Con{V.Shown{False{}, +k, +js}, +rest}: put_open(V.Names.open(False{}, V.Names.out(js, real), x), k, V.Miss.of(rest, False{}, real, x), ds, +r => a => names_open(V.Names.out(js, real), x, ds, p, r, a), miss_open(rest, real, x, ds, p, h))

# The first bodies
# ----------------

def no_if(b: Bool, -m: Bool, h: Bo.True(b)) -> Bo.False(Maybe.is_some(&2, Bool, Bool.pick(Maybe<&2, Bool>, b, None{}, Some{m}))):
  match b:
    case True{}: {==}
    case False{}: K.ff(Bo.False(True{}), h)

def no_at(m: Maybe<&2, Bool>, +j: Ctx.Name(), +k: Ctx.Name(), +x: Sh.Shelf, +ej: {j == k : Ctx.Name()}, h: Bo.True(V.Defs.are_sealed(Q.Shelf.names(x, [k])))) -> Bo.False(Maybe.is_some(&2, Bool, V.Real.open.at(m, j, x))):
  match m:
    case Some{b}: no_if(V.Defs.are_sealed(Q.Shelf.names(x, [j])), b, (%Equal.sym(Ctx.Name(), j, k, ej) : Bo.True(V.Defs.are_sealed(Q.Shelf.names(x, [_]))); h))
    case None{}: {==}

def no_step(has: Bool, zero: Bool, +i: U32, +j: Ctx.Name(), +m: Maybe<&2, Bool>, -lo: Unit -> Maybe<&2, Bool>, -hi: Unit -> Maybe<&2, Bool>, +h: U32, +k: Ctx.Name(), +x: Sh.Shelf, eh: {Nm.Node.has(i, j, h, k) == has : Bool}, hk: Bo.True(V.Defs.are_sealed(Q.Shelf.names(x, [k]))), l: Bo.False(Maybe.is_some(&2, Bool, lo(Unit{}))), r: Bo.False(Maybe.is_some(&2, Bool, hi(Unit{})))) -> Bo.False(Maybe.is_some(&2, Bool, Nm.Find.if(Bool, has, zero, V.Real.open.at(m, j, x), lo, hi))):
  match has zero:
    case True{} _: no_at(m, j, k, x, Np.name.eq(j, k, Ok.node_same(U32.is_eq(i, h), j, k, eh)), hk)
    case False{} True{}: l
    case False{} False{}: r

def no_find(real: Real(), +b: U32, +h: U32, +k: Ctx.Name(), +x: Sh.Shelf, +hk: Bo.True(V.Defs.are_sealed(Q.Shelf.names(x, [k])))) -> Bo.False(Maybe.is_some(&2, Bool, Nm.Trie.find(Bool, V.Real.open(False{}, real, x), b, h, k))):
  match real:
    case Nm.Trie.empty{}: {==}
    case Nm.Trie.node{+i, +j, +m, +lo, +hi}: no_step(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, m, u => Nm.Trie.find(Bool, V.Real.open(False{}, lo, x), U32.shr(b), h, k), u => Nm.Trie.find(Bool, V.Real.open(False{}, hi, x), U32.shr(b), h, k), h, k, x, {==}, hk, no_find(lo, U32.shr(b), h, k, x, hk), no_find(hi, U32.shr(b), h, k, x, hk))

def no_get(+real: Real(), +k: Ctx.Name(), +x: Sh.Shelf, hk: Bo.True(V.Defs.are_sealed(Q.Shelf.names(x, [k])))) -> Bo.False(Y.Marks.has(k, V.Real.open(False{}, real, x))):
  Np.to.get(Bool, m => Bo.False(Maybe.is_some(&2, Bool, m)), k, V.Real.open(False{}, real, x), no_find(real, Nm.Name.hash(k), Nm.Name.hash(k), k, x, hk))

# each opaque def of rest is one of ds
def SealsIn(rest: Ctx.Defs(), +ds: Ctx.Defs()) -> Bool:
  match rest:
    case Nil{}: True{}
    case Con{Bk.Def{k, _, _, o}, r}: Bool.and(Bool.or(Bool.not(o), Seals(ds, k)), SealsIn(r, ds))

def open_no_flag(o: Bool, +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +r: Ctx.Defs(), +ds: Ctx.Defs(), +real: Real(), h: Bo.True(Bool.or(Bool.not(o), Seals(ds, n))), no: Bo.True(Seals(ds, n)) -> Bo.False(Y.Marks.has(n, real)), ih: Bo.False(Q.Defs.is_open(r, real))) -> Bo.False(Q.Defs.is_open(Con{Bk.Def{n, T, v, o}, r}, real)):
  match o:
    case True{}: open_go_not(Y.Marks.has(n, real), r, real, no(h), ih)
    case False{}: ih

def open_no(rest: Ctx.Defs(), +ds: Ctx.Defs(), +x: Sh.Shelf, +p: Sp.Shelf.For<x, ds>, +real: Real(), +h: Bo.True(SealsIn(rest, ds))) -> Bo.False(Q.Defs.is_open(rest, V.Real.open(False{}, real, x))):
  match rest:
    case Nil{}: {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}: open_no_flag(o, n, T, v, r, ds, V.Real.open(False{}, real, x), K.and.l(Bool.or(Bool.not(o), Seals(ds, n)), SealsIn(r, ds), h), a => no_get(real, n, x, (%Equal.sym(Ctx.Defs(), Q.Shelf.names(x, [n]), D.Defs.keep(ds, [n]), Sb.taken(x, ds, p, [n])) : Bo.True(V.Defs.are_sealed(_)); a)), open_no(r, ds, x, p, real, K.and.r(Bool.or(Bool.not(o), Seals(ds, n)), SealsIn(r, ds), h)))

def seals_con(b: Bool, +d: Bk.Def, -a: Ctx.Defs(), h: Bo.True(V.Defs.are_sealed(a))) -> Bo.True(V.Defs.are_sealed(D.Defs.keep.if(b, d, a))):
  match b d:
    case True{} Bk.Def{k, T, v, o}: Bo.or.r(o, V.Defs.are_sealed(a), h)
    case False{} _: h

def seals_or(o: Bool, -b: Bool, -c: Bool, h: Bo.True(Bool.or(Bool.not(o), b)), f: Bo.True(b) -> Bo.True(c)) -> Bo.True(Bool.or(Bool.not(o), c)):
  match o:
    case True{}: f(h)
    case False{}: {==}

def seals_weak(rest: Ctx.Defs(), +d: Bk.Def, +ds: Ctx.Defs(), h: Bo.True(SealsIn(rest, ds))) -> Bo.True(SealsIn(rest, Con{d, ds})):
  match rest d:
    case Nil{} _: {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r} Bk.Def{+m, +U, +w, +o2}:
      +h = h
      +d = {Bk.Def{m, U, w, o2} : Bk.Def}
      K.and.i(Bool.or(Bool.not(o), Seals(Con{d, ds}, n)), SealsIn(r, Con{d, ds}), seals_or(o, Seals(ds, n), Seals(Con{d, ds}, n), K.and.l(Bool.or(Bool.not(o), Seals(ds, n)), SealsIn(r, ds), h), a => seals_con(Th.Names.has([n], m), d, D.Defs.keep(ds, [n]), a)), seals_weak(r, d, ds, K.and.r(Bool.or(Bool.not(o), Seals(ds, n)), SealsIn(r, ds), h)))

def seals_first(o: Bool, +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +r: Ctx.Defs()) -> Bo.True(Bool.or(Bool.not(o), Seals(Con{Bk.Def{n, T, v, o}, r}, n))):
  match o:
    case True{}: %Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : Bo.True(V.Defs.are_sealed(D.Defs.keep.if(Bool.or(_, False{}), Bk.Def{n, T, v, True{}}, D.Defs.keep(r, [n])))); {==}
    case False{}: {==}

def seals_self(ds: Ctx.Defs()) -> Bo.True(SealsIn(ds, ds)):
  match ds:
    case Nil{}: {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}: K.and.i(Bool.or(Bool.not(o), Seals(Con{Bk.Def{n, T, v, o}, r}, n)), SealsIn(r, Con{Bk.Def{n, T, v, o}, r}), seals_first(o, n, T, v, r), seals_weak(r, Bk.Def{n, T, v, o}, r, seals_self(r)))

def real_open(+ds: Ctx.Defs(), +x: Sh.Shelf, +p: Sp.Shelf.For<x, ds>, +real: Real()) -> Bo.False(Q.Defs.is_open(ds, V.Real.open(False{}, real, x))):
  open_no(ds, ds, x, p, real, seals_self(ds))

# What is asked again was asked
# -----------------------------

# each name that a check was asked for is of an opaque def
def Shows(+ds: Ctx.Defs(), xs: List<&2, V.Shown>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{V.Shown{_, k, _}, rest}: Bool.and(Sl.Defs.is_opaque(ds, k), Shows(ds, rest))

def put_opaque(js: Ctx.Names(), +k: Ctx.Name(), y: V.Miss, +ds: Ctx.Defs(), hk: Bo.True(Sl.Defs.is_opaque(ds, k)), h: Bo.True(Opaques(ds, V.Miss.ks(y)))) -> Bo.True(Opaques(ds, V.Miss.ks(V.Miss.put(js, k, y)))):
  match js y:
    case Nil{} _: h
    case Con{j, js} V.Miss{+ks, real}: K.and.i(Sl.Defs.is_opaque(ds, k), Opaques(ds, ks), hk, h)

def miss_opaque(xs: List<&2, V.Shown>, +sealed: Bool, +real: Real(), +x: Sh.Shelf, +ds: Ctx.Defs(), +h: Bo.True(Shows(ds, xs))) -> Bo.True(Opaques(ds, V.Miss.ks(V.Miss.of(xs, sealed, real, x)))):
  match xs:
    case Nil{}: {==}
    case Con{V.Shown{True{}, +k, _}, +rest}: miss_opaque(rest, sealed, real, x, ds, K.and.r(Sl.Defs.is_opaque(ds, k), Shows(ds, rest), h))
    case Con{V.Shown{False{}, +k, +js}, +rest}: put_opaque(V.Names.open(sealed, V.Names.out(js, real), x), k, V.Miss.of(rest, sealed, real, x), ds, K.and.l(Sl.Defs.is_opaque(ds, k), Shows(ds, rest), h), miss_opaque(rest, sealed, real, x, ds, K.and.r(Sl.Defs.is_opaque(ds, k), Shows(ds, rest), h)))

# each def of S that is not in skip is opaque
def Covers(S: Ctx.Defs(), +ds: Ctx.Defs(), +skip: Real()) -> Bool:
  match S:
    case Nil{}: True{}
    case Con{d, r}:
      +k = L.Def.name(d)
      Bool.and(Bool.or(Y.Marks.has(k, skip), Sl.Defs.is_opaque(ds, k)), Covers(r, ds, skip))

def read_shows(r: C.Reply, +one: Bool, +k: Ctx.Name(), +at: V.Tells, -rest: C.Core -> List<&2, V.Shown>, +ds: Ctx.Defs(), hk: Bo.True(Sl.Defs.is_opaque(ds, k)), go: @c: C.Core -> Bo.True(Shows(ds, rest(c)))) -> Bo.True(Shows(ds, V.Shown.read(r, one, k, at, rest))):
  match r:
    case C.Reply{bs, c}: K.and.i(Sl.Defs.is_opaque(ds, k), Shows(ds, rest(c)), hk, go(c))

def asked_shows(r: C.Reply, +k: Ctx.Name(), +at: V.Tells, -rest: C.Core -> List<&2, V.Shown>, +ds: Ctx.Defs(), hk: Bo.True(Sl.Defs.is_opaque(ds, k)), go: @c: C.Core -> Bo.True(Shows(ds, rest(c)))) -> Bo.True(Shows(ds, V.Shown.asked(r, k, at, rest))):
  match r:
    case C.Reply{+bs, c}: read_shows(C.Core.run([Sd.Byte.from_u32(82)], c), V.Letter.is_one(L.Bytes.at(bs, 12n)), k, at, rest, ds, hk, go)

def next_shows(b: Bool, +k: Ctx.Name(), +j: U32, c: C.Core, +at: V.Tells, -rest: C.Core -> List<&2, V.Shown>, +ds: Ctx.Defs(), hk: Bo.True(Bool.or(b, Sl.Defs.is_opaque(ds, k))), go: @c: C.Core -> Bo.True(Shows(ds, rest(c)))) -> Bo.True(Shows(ds, V.Shown.next(b, k, j, c, at, rest))):
  match b:
    case True{}: go(c)
    case False{}: asked_shows(C.Core.run(L.Command.ask(j, 1), c), k, at, rest, ds, hk, go)

def core_shows(S: Ctx.Defs(), +ds: Ctx.Defs(), +skip: Real(), +at: V.Tells, +j: U32, c: C.Core, +h: Bo.True(Covers(S, ds, skip))) -> Bo.True(Shows(ds, V.Core.shown(S, skip, at, j, c))):
  match S:
    case Nil{}: {==}
    case Con{+d, +rest}:
      +k = L.Def.name(d)
      next_shows(Y.Marks.has(k, skip), k, j, c, at, c => V.Core.shown(rest, skip, at, U32.add(j, 1), c), ds, K.and.l(Bool.or(Y.Marks.has(k, skip), Sl.Defs.is_opaque(ds, k)), Covers(rest, ds, skip), h), c => core_shows(rest, ds, skip, at, U32.add(j, 1), c, K.and.r(Bool.or(Y.Marks.has(k, skip), Sl.Defs.is_opaque(ds, k)), Covers(rest, ds, skip), h)))

def Told.shown(x: V.Told) -> List<&2, V.Shown>:
  match x:
    case V.Told{_, shown}: shown

# what the run x shows is of opaque defs
type Showing<-x: V.Ran, -ds: Ctx.Defs()> is Data:
  Showing{-bs: Ctx.Name(), -shown: List<&2, V.Shown>, e: {x == V.Ran{bs, shown} : V.Ran}, h: Bo.True(Shows(ds, shown))}

def put_shows(b: Maybe<&2, Word(8n)>, -x: V.Ran, -ds: Ctx.Defs(), s: Showing<x, ds>) -> Showing<V.Ran.put(b, x), ds>:
  match b s:
    case Some{+b} Showing{bs, shown, e, h}: Showing{Con{b, bs}, shown, (%Equal.sym(V.Ran, x, V.Ran{bs, shown}, e) : {V.Ran.put(Some{b}, _) == V.Ran{Con{b, bs}, shown} : V.Ran}; {==}), h}
    case None{} Showing{bs, shown, e, h}: Showing{Nil{}, shown, (%Equal.sym(V.Ran, x, V.Ran{bs, shown}, e) : {V.Ran.put(None{}, _) == V.Ran{Nil{}, shown} : V.Ran}; {==}), h}

def nextr_shows(r: Maybe<&2, Word(8n)> & C.Core, +k: Ctx.Name(), +skip: Real(), -rest: Real() -> C.Core -> V.Ran, -ds: Ctx.Defs(), go: @+s: Real() -> @c: C.Core -> Showing<rest(s, c), ds>) -> Showing<V.Ran.next(r, k, skip, rest), ds>:
  match r:
    case (+b, c): put_shows(b, rest(V.Skip.put(b, k, skip), c), ds, go(V.Skip.put(b, k, skip), c))

def each_shows(S: Ctx.Defs(), +all: Ctx.Defs(), +old: Real(), +skip: Real(), +j: U32, c: C.Core, +ds: Ctx.Defs(), +h: Bo.True(Covers(all, ds, old))) -> Showing<V.Ran.each(S, True{}, all, old, skip, j, c), ds>:
  match S:
    case Nil{}: Showing{Nil{}, V.Core.shown(all, old, V.Tells.of(True{}, all), 0, c), {==}, core_shows(all, ds, old, V.Tells.of(True{}, all), 0, c, h)}
    case Con{+d, +rest}:
      +k = L.Def.name(d)
      nextr_shows(V.Core.next(Y.Marks.has(k, old), j, c), k, skip, s => c => V.Ran.each(rest, True{}, all, old, s, U32.add(j, 1), c), ds, +s => c => each_shows(rest, all, old, s, U32.add(j, 1), c, ds, h))

def all_shows(r: C.Reply, +S: Ctx.Defs(), +ds: Ctx.Defs(), +h: Bo.True(Covers(S, ds, Nm.Trie.empty{}))) -> Showing<V.Ran.all(r, True{}, S), ds>:
  match r:
    case C.Reply{+bs, c}: Showing{V.Bytes.drop(12n, bs), V.Core.shown(S, Nm.Trie.empty{}, V.Tells.of(True{}, S), 0, c), {==}, core_shows(S, ds, Nm.Trie.empty{}, V.Tells.of(True{}, S), 0, c, h)}

def ran_shows(old: Ctx.Names(), +n: Sl.Sizes, +S: Ctx.Defs(), +ds: Ctx.Defs(), +h: Bo.True(Covers(S, ds, V.Marks.of(old)))) -> Showing<V.Part.ran(True{}, n, S, V.Part.of(old)), ds>:
  match old:
    case Nil{}: all_shows(C.Core.run(L.Command.ask(0, V.Defs.count(S)), V.Core.book(n, S, C.Core.first())), S, ds, h)
    case Con{+k, +ks}: each_shows(S, S, V.Marks.of(Con{k, ks}), V.Marks.of(Con{k, ks}), 0, V.Core.book(n, S, C.Core.first()), ds, h)

def told_shown(+x: V.Ran, +S: Ctx.Defs(), +ds: Ctx.Defs(), s: Showing<x, ds>) -> Bo.True(Shows(ds, Told.shown(V.Told.ran(x, S)))):
  match s:
    case Showing{bs, shown, e, h}: %Equal.sym(V.Ran, x, V.Ran{bs, shown}, e) : Bo.True(Shows(ds, Told.shown(V.Told.ran(_, S)))); h

def out_step(a: Bool, b: Bool, +j: Ctx.Name(), +r: Ctx.Names(), +s: Real(), +k: Ctx.Name(), +ea: {Y.Marks.has(j, s) == a : Bool}, +eb: {Sd.Name.is_eq(j, k) == b : Bool}, h: Bo.True(Bool.or(b, Th.Names.has(r, k))), go: Bo.True(Th.Names.has(r, k)) -> Bo.True(Bool.or(Th.Names.has(V.Names.out(r, s), k), Y.Marks.has(k, s)))) -> Bo.True(Bool.or(Th.Names.has(V.Names.left.if(a, j, V.Names.out(r, s)), k), Y.Marks.has(k, s))):
  match a b:
    case True{} True{}: Bo.or.r(Th.Names.has(V.Names.out(r, s), k), Y.Marks.has(k, s), (%Np.name.eq(j, k, eb) : Bo.True(Y.Marks.has(_, s)); ea))
    case True{} False{}: go(h)
    case False{} True{}: %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : Bo.True(Bool.or(Bool.or(_, Th.Names.has(V.Names.out(r, s), k)), Y.Marks.has(k, s))); {==}
    case False{} False{}: %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eb) : Bo.True(Bool.or(Bool.or(_, Th.Names.has(V.Names.out(r, s), k)), Y.Marks.has(k, s))); go(h)

def out_or(js: Ctx.Names(), +s: Real(), +k: Ctx.Name(), h: Bo.True(Th.Names.has(js, k))) -> Bo.True(Bool.or(Th.Names.has(V.Names.out(js, s), k), Y.Marks.has(k, s))):
  match js:
    case Nil{}: K.ff(Bo.True(Y.Marks.has(k, s)), h)
    case Con{+j, +r}: out_step(Y.Marks.has(j, s), Sd.Name.is_eq(j, k), j, r, s, k, {==}, {==}, h, x => out_or(r, s, k, x))

def cover_one(+ds: Ctx.Defs(), +ks: Ctx.Names(), +js: Ctx.Names(), +k: Ctx.Name(), +h: Bo.True(Opaques(ds, ks)), hj: Bo.True(Th.Names.has(js, k))) -> Bo.True(Bool.or(Y.Marks.has(k, V.Marks.of(V.Names.out(js, V.Marks.of(ks)))), Sl.Defs.is_opaque(ds, k))):
  %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(V.Names.out(js, V.Marks.of(ks)))), Th.Names.has(V.Names.out(js, V.Marks.of(ks)), k), Ck.marks(V.Names.out(js, V.Marks.of(ks)), k)) : Bo.True(Bool.or(_, Sl.Defs.is_opaque(ds, k)))
  Bo.or.map.r(Th.Names.has(V.Names.out(js, V.Marks.of(ks)), k), Y.Marks.has(k, V.Marks.of(ks)), Sl.Defs.is_opaque(ds, k), out_or(js, V.Marks.of(ks), k, hj), m => opaque_get(ks, ds, k, h, (%Ck.marks(ks, k) : Bo.True(_); m)))

def cover_head(b: Bool, +plain: Bool, +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Ctx.Defs(), +ds: Ctx.Defs(), +skip: Real(), h: Bo.True(Bool.or(Y.Marks.has(n, skip), Sl.Defs.is_opaque(ds, n))), ih: Bo.True(Covers(r, ds, skip))) -> Bo.True(Covers(Con{Sl.Def.headed(b, plain, n, T, v, o), r}, ds, skip)):
  match b:
    case True{}: K.and.i(Bool.or(Y.Marks.has(n, skip), Sl.Defs.is_opaque(ds, n)), Covers(r, ds, skip), h, ih)
    case False{}: K.and.i(Bool.or(Y.Marks.has(n, skip), Sl.Defs.is_opaque(ds, n)), Covers(r, ds, skip), h, ih)

def cover_if(b: Bool, +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Ctx.Defs(), +real: Real(), +plain: Bool, +ds: Ctx.Defs(), +skip: Real(), h: Bo.True(b) -> Bo.True(Bool.or(Y.Marks.has(n, skip), Sl.Defs.is_opaque(ds, n))), ih: Bo.True(Covers(Q.Defs.small(r, real, plain), ds, skip))) -> Bo.True(Covers(Q.Defs.small(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, r), real, plain), ds, skip)):
  match b:
    case True{}: cover_head(Bool.not(Y.Marks.has(n, real)), plain, n, T, v, o, Q.Defs.small(r, real, plain), ds, skip, h({==}), ih)
    case False{}: ih

def covers(rest: Ctx.Defs(), +ds: Ctx.Defs(), +ks: Ctx.Names(), +js: Ctx.Names(), +real: Real(), +plain: Bool, +h: Bo.True(Opaques(ds, ks))) -> Bo.True(Covers(Q.Defs.small(D.Defs.keep(rest, js), real, plain), ds, V.Marks.of(V.Names.out(js, V.Marks.of(ks))))):
  match rest:
    case Nil{}: {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}: cover_if(Th.Names.has(js, n), n, T, v, o, D.Defs.keep(r, js), real, plain, ds, V.Marks.of(V.Names.out(js, V.Marks.of(ks))), e => cover_one(ds, ks, js, n, h, e), covers(r, ds, ks, js, real, plain, h))

def told_shows(m: Maybe<&2, Ctx.Names()>, +ks: Ctx.Names(), +real: Real(), +x: Sh.Shelf, +ds: Ctx.Defs(), +p: Sp.Shelf.For<x, ds>, +h: Bo.True(Opaques(ds, ks))) -> Bo.True(Shows(ds, Told.shown(V.Small.told(m, ks, real, x)))):
  match m:
    case None{}: {==}
    case Some{+js}:
      +S = Q.Small.book(js, real, x)
      +o = V.Names.out(js, V.Marks.of(ks))
      told_shown(V.Part.ran(True{}, V.Small.sizes(S), S, V.Part.of(o)), S, ds, ran_shows(o, V.Small.sizes(S), S, ds, (%Equal.sym(Ctx.Defs(), S, Q.Defs.made(D.Defs.keep(ds, js), real), Sb.book_is(x, ds, p, js, real)) : Bo.True(Covers(_, ds, V.Marks.of(o))); covers(ds, ds, ks, js, real, Q.Defs.is_open(D.Defs.keep(ds, js), real), h))))

# The next small book
# -------------------

def next_is(y: V.Told, -sealed: Bool, +s: Bool, es: {sealed == s : Bool}, +real: Real(), +x: Sh.Shelf) -> {V.Told.miss(y, sealed, real, x) == V.Miss.of(Told.shown(y), s, real, x) : V.Miss}:
  match y:
    case V.Told{+h, +shown}: Equal.cong(Bool, V.Miss, b => V.Miss.of(shown, b, real, x), sealed, s, es)

def next_fair(+y: V.Told, +sealed: Bool, +ks: Ctx.Names(), +real: Real(), +x: Sh.Shelf, +ds: Ctx.Defs(), +p: Sp.Shelf.For<x, ds>, sh: Bo.True(Opaques(ds, ks)) -> Bo.True(Shows(ds, Told.shown(y))), f: Fairs<sealed, ds, ks, real>) -> Fairs<sealed, ds, V.Miss.ks(V.Told.miss(y, sealed, real, x)), V.Miss.real(V.Told.miss(y, sealed, real, x))>:
  match f:
    case Fairs.opaque{+e, h}: %Equal.sym(V.Miss, V.Told.miss(y, sealed, real, x), V.Miss.of(Told.shown(y), True{}, real, x), next_is(y, sealed, True{}, e, real, x)) : Fairs<sealed, ds, V.Miss.ks(_), V.Miss.real(_)>; Fairs.opaque{e, miss_opaque(Told.shown(y), True{}, real, x, ds, sh(h))}
    case Fairs.plain{+e, h}: %Equal.sym(V.Miss, V.Told.miss(y, sealed, real, x), V.Miss.of(Told.shown(y), False{}, real, x), next_is(y, sealed, False{}, e, real, x)) : Fairs<sealed, ds, V.Miss.ks(_), V.Miss.real(_)>; Fairs.plain{e, miss_open(Told.shown(y), real, x, ds, p, h)}

# a group begins with one of the two
def Kinds(sealed: Bool, +ds: Ctx.Defs(), +ks: Ctx.Names()) -> Bool:
  Bool.or(Bool.not(sealed), Opaques(ds, ks))

def first_kinds(sealed: Bool, +n: Nat, +ks: Ctx.Names(), +ds: Ctx.Defs(), h: Bo.True(Kinds(sealed, ds, ks))) -> Bo.True(Kinds(sealed, ds, V.Names.first(n, ks))):
  match sealed:
    case True{}: first_opaque(n, ks, ds, h)
    case False{}: {==}

def after_kinds(sealed: Bool, +n: Nat, +ks: Ctx.Names(), +ds: Ctx.Defs(), h: Bo.True(Kinds(sealed, ds, ks))) -> Bo.True(Kinds(sealed, ds, V.Names.after(n, ks))):
  match sealed:
    case True{}: after_opaque(n, ks, ds, h)
    case False{}: {==}

def open_true(real: Real(), +x: Sh.Shelf) -> {V.Real.open(True{}, real, x) == real : Real()}:
  match real:
    case Nm.Trie.empty{}: {==}
    case Nm.Trie.node{i, j, m, lo, hi}: {==}

def group_fair(sealed: Bool, +ks: Ctx.Names(), +real: Real(), +x: Sh.Shelf, +ds: Ctx.Defs(), +p: Sp.Shelf.For<x, ds>, h: Bo.True(Kinds(sealed, ds, ks))) -> Fairs<sealed, ds, ks, V.Real.open(sealed, real, x)>:
  match sealed:
    case True{}: Fairs.opaque{{==}, h}
    case False{}: Fairs.plain{{==}, real_open(ds, x, p, real)}

# the names of a part are those of one kind
def part_kinds(sealed: Bool, +as: Ctx.Defs(), +ds: Ctx.Defs(), +js: Ctx.Names(), +ea: {as == D.Defs.keep(ds, js) : Ctx.Defs()}) -> Bo.True(Kinds(sealed, ds, V.Defs.part(as, sealed))):
  match sealed:
    case True{}: opaques_keep(V.Defs.part(as, True{}), ds, js, (%ea : Bo.True(Opaques(_, V.Defs.part(as, True{}))); part_opaque(as)))
    case False{}: {==}
