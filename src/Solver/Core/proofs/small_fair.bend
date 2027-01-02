import Base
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
import ../../../Shared/proofs/split.bend as By

# Small books for opaque defs, and for the others
# ===============================================
#
# The solver asks for opaque defs in small books of their own, and in the others no opaque def has its body.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Real() -> Data:
  Nm.Trie<Bool>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def Not(b: Bool) -> Data:
  {b == False{} : Bool}

# each of the names is of an opaque def
def Opaques(+ds: Defs(), ks: Names()) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Bool.and(Sl.Defs.is_opaque(ds, k), Opaques(ds, rest))

type Fairs<-sealed: Bool, -ds: Defs(), -ks: Names(), -real: Real()> is Data:
  Fairs.opaque{e: Is(sealed), h: Is(Opaques(ds, ks))}
  Fairs.plain{e: Not(sealed), h: Not(Q.Defs.is_open(ds, real))}

def opaque_get(ks: Names(), +ds: Defs(), +k: Name(), +h: Is(Opaques(ds, ks)), hk: Is(Th.Names.has(ks, k))) -> Is(Sl.Defs.is_opaque(ds, k)):
  match ks:
    case Nil{}:
      K.ff(Is(Sl.Defs.is_opaque(ds, k)), hk)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b2 => @hk2: Is(Bool.or(b2, Th.Names.has(rest, k))) -> Is(Sl.Defs.is_opaque(ds, k)), eb => hk2 => (%Np.name.eq(j, k, eb) : Is(Sl.Defs.is_opaque(ds, _)); K.and.l(Sl.Defs.is_opaque(ds, j), Opaques(ds, rest), h)), eb => hk2 => opaque_get(rest, ds, k, K.and.r(Sl.Defs.is_opaque(ds, j), Opaques(ds, rest), h), hk2))(hk)

# each 1 of such a small book is one of the two kinds
def fair_of(-sealed: Bool, +ds: Defs(), +ks: Names(), -real: Real(), +k: Name(), hk: Is(Th.Names.has(ks, k)), x: Fairs<sealed, ds, ks, real>) -> Sb.Fair<ds, real, k>:
  match x:
    case Fairs.opaque{_, h}:
      Sb.Fair.opaque{opaque_get(ks, ds, k, h, hk)}
    case Fairs.plain{_, h}:
      Sb.Fair.plain{h}

# The names of the opaque defs
# ----------------------------

def more_opaque(ks: Names(), +d: Bk.Def, +r: Defs(), h: Is(Opaques(r, ks))) -> Is(Opaques(Con{d, r}, ks)):
  match ks d:
    case Nil{} _:
      {==}
    case Con{+k, +rest} Bk.Def{+n, +T, +v, +o}:
      +h = h
      K.and.i(Sl.Defs.is_opaque(Con{d, r}, k), Opaques(Con{d, r}, rest), Ok.or_right(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(r, k), K.and.l(Sl.Defs.is_opaque(r, k), Opaques(r, rest), h)),
        more_opaque(rest, d, r, K.and.r(Sl.Defs.is_opaque(r, k), Opaques(r, rest), h)))

def part_opaque(ds: Defs()) -> Is(Opaques(ds, V.Defs.part(ds, True{}))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      By.bool(o, o2 => Is(Opaques(Con{Bk.Def{k, T, v, o2}, r}, V.Names.left.if(Bool.not(o2), k, V.Defs.part(r, True{})))), K.and.i(Sl.Defs.is_opaque(Con{Bk.Def{k, T, v, True{}}, r}, k), Opaques(Con{Bk.Def{k, T, v, True{}}, r}, V.Defs.part(r, True{})), (%Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : Is(Bool.or(Bool.and(Bool.or(_, False{}), True{}), Sl.Defs.is_opaque(r, k))); {==}), more_opaque(V.Defs.part(r, True{}), Bk.Def{k, T, v, True{}}, r, part_opaque(r))), more_opaque(V.Defs.part(r, True{}), Bk.Def{k, T, v, False{}}, r, part_opaque(r)))

def opaque_keep(ds: Defs(), +js: Names(), +k: Name(), h: Is(Sl.Defs.is_opaque(D.Defs.keep(ds, js), k))) -> Is(Sl.Defs.is_opaque(ds, k)):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      By.bool(Th.Names.has(js, n), b => @h2: Is(Sl.Defs.is_opaque(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, D.Defs.keep(r, js)), k)) -> Is(Sl.Defs.is_opaque(Con{Bk.Def{n, T, v, o}, r}, k)), h2 => Ok.or_map(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(D.Defs.keep(r, js), k), Sl.Defs.is_opaque(r, k), h2, x => opaque_keep(r, js, k, x)), h2 => Ok.or_right(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(r, k), opaque_keep(r, js, k, h2)))(h)

def opaques_keep(ks: Names(), +ds: Defs(), +js: Names(), h: Is(Opaques(D.Defs.keep(ds, js), ks))) -> Is(Opaques(ds, ks)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +h = h
      K.and.i(Sl.Defs.is_opaque(ds, k), Opaques(ds, rest), opaque_keep(ds, js, k, K.and.l(Sl.Defs.is_opaque(D.Defs.keep(ds, js), k), Opaques(D.Defs.keep(ds, js), rest), h)),
        opaques_keep(rest, ds, js, K.and.r(Sl.Defs.is_opaque(D.Defs.keep(ds, js), k), Opaques(D.Defs.keep(ds, js), rest), h)))

def first_opaque(n: Nat, ks: Names(), +ds: Defs(), h: Is(Opaques(ds, ks))) -> Is(Opaques(ds, V.Names.first(n, ks))):
  match n ks:
    case 1n+m Con{+k, +rest}:
      +h = h
      K.and.i(Sl.Defs.is_opaque(ds, k), Opaques(ds, V.Names.first(m, rest)), K.and.l(Sl.Defs.is_opaque(ds, k), Opaques(ds, rest), h), first_opaque(m, rest, ds, K.and.r(Sl.Defs.is_opaque(ds, k), Opaques(ds, rest), h)))
    case 1n+m Nil{}:
      {==}
    case 0n _:
      {==}

def after_opaque(n: Nat, ks: Names(), +ds: Defs(), h: Is(Opaques(ds, ks))) -> Is(Opaques(ds, V.Names.after(n, ks))):
  match n ks:
    case 1n+m Con{+k, +rest}:
      after_opaque(m, rest, ds, K.and.r(Sl.Defs.is_opaque(ds, k), Opaques(ds, rest), h))
    case 1n+m Nil{}:
      h
    case 0n _:
      h

# No opaque def has its body
# --------------------------

def Seals(+ds: Defs(), +k: Name()) -> Bool:
  V.Defs.are_sealed(D.Defs.keep(ds, [k]))

def seals_more(b: Bool, +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -a: Defs(), h: Not(V.Defs.are_sealed(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, a)))) -> Not(V.Defs.are_sealed(a)):
  match b o:
    case True{} True{}:
      K.ft(Not(V.Defs.are_sealed(a)), h)
    case True{} False{}:
      h
    case False{} _:
      h

type Two<-a: Bool, -b: Bool> is Data:
  Two{a: Not(a), b: Not(b)}

def or_not(-a: Bool, -b: Bool, x: Not(a), y: Not(b)) -> Not(Bool.or(a, b)):
  %Equal.sym(Bool, a, False{}, x) : Not(Bool.or(_, b))
  y

# one more body, of a def that is not opaque
def open_put(ds: Defs(), +k: Name(), +real: Real(), h: Not(Q.Defs.is_open(ds, real)), +hk: Not(Seals(ds, k))) -> Not(Q.Defs.is_open(ds, Y.Marks.put(k, real))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      By.bool(o, o2 => @h3: Not(Q.Defs.is_open(Con{Bk.Def{n, T, v, o2}, r}, real)) -> @+hk2: Not(Seals(Con{Bk.Def{n, T, v, o2}, r}, k)) -> Not(Q.Defs.is_open(Con{Bk.Def{n, T, v, o2}, r}, Y.Marks.put(k, real))), h3 => +hk2 => {\{True: eb3 => _ => Empty.absurd(Not(Bool.or(Y.Marks.has(n, Y.Marks.put(k, real)), Q.Defs.is_open(r, Y.Marks.put(k, real)))), By.bool(True{}, b2 => @eb2: {Bool.or(b2, False{}) == True{} : Bool} -> @h22: Not(V.Defs.are_sealed(D.Defs.keep.if(Bool.or(b2, False{}), Bk.Def{n, T, v, True{}}, D.Defs.keep(r, [k])))) -> Empty, eb2 => h22 => K.ft(Empty, h22), eb2 => h22 => K.ff(Empty, eb2))({==})((%eb3 : Not(V.Defs.are_sealed(D.Defs.keep.if(Bool.or(_, False{}), Bk.Def{n, T, v, True{}}, D.Defs.keep(r, [k])))); hk2))); \{False: eb3 => \{Two: a2 => c => or_not(Y.Marks.has(n, Y.Marks.put(k, real)), Q.Defs.is_open(r, Y.Marks.put(k, real)), (%Equal.sym(Bool, Y.Marks.has(n, Y.Marks.put(k, real)), Bool.or(Sd.Name.is_eq(k, n), Y.Marks.has(n, real)), Lf.put_is(k, real, n)) : Not(_); or_not(Sd.Name.is_eq(k, n), Y.Marks.has(n, real), eb3, a2)), open_put(r, k, real, c, seals_more(Th.Names.has([k], n), n, T, v, o, D.Defs.keep(r, [k]), hk))); \{}}; \{}}} : @+b3: Bool -> @eb3: {Sd.Name.is_eq(k, n) == b3 : Bool} -> @h4: Two<Y.Marks.has(n, real), Q.Defs.is_open(r, real)> -> Not(Bool.or(Y.Marks.has(n, Y.Marks.put(k, real)), Q.Defs.is_open(r, Y.Marks.put(k, real))))}(Sd.Name.is_eq(k, n), {==}, By.bool(Y.Marks.has(n, real), a => @h2: Not(Bool.or(a, Q.Defs.is_open(r, real))) -> Two<a, Q.Defs.is_open(r, real)>, h2 => K.ft(Two<True{}, Q.Defs.is_open(r, real)>, h2), h2 => Two{{==}, h2})(h3)), h3 => +hk2 => open_put(r, k, real, h3, seals_more(Th.Names.has([k], n), n, T, v, o, D.Defs.keep(r, [k]), hk)))(h)(hk)

# the bodies that the next small book gets
def names_open(ks: Names(), +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +real: Real(), +h: Not(Q.Defs.is_open(ds, real))) -> Not(Q.Defs.is_open(ds, Q.Names.all(V.Names.open(False{}, ks, x), real))):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      By.bool(V.Defs.are_sealed(Q.Shelf.names(x, [k])), b => @eb: {Seals(ds, k) == b : Bool} -> Not(Q.Defs.is_open(ds, Q.Names.all(V.Names.left.if(b, k, V.Names.open(False{}, rest, x)), real))), eb => names_open(rest, x, ds, p, real, h), eb => open_put(ds, k, Q.Names.all(V.Names.open(False{}, rest, x), real), names_open(rest, x, ds, p, real, h), eb))((%Sb.taken(x, ds, p, [k]) : {V.Defs.are_sealed(_) == V.Defs.are_sealed(Q.Shelf.names(x, [k])) : Bool}; {==}))

def miss_open(xs: List<&2, V.Shown>, +real: Real(), +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +h: Not(Q.Defs.is_open(ds, real))) -> Not(Q.Defs.is_open(ds, V.Miss.real(V.Miss.of(xs, False{}, real, x)))):
  match xs:
    case Nil{}:
      h
    case Con{V.Shown{True{}, _, _}, +rest}:
      miss_open(rest, real, x, ds, p, h)
    case Con{V.Shown{False{}, +k, +js}, +rest}:
      {\{Nil: _ => hj2 => h2 => h2; \{Con: _ => _ => \{V.Miss: _ => +real2 => hj2 => h2 => hj2(real2, h2); \{}}; \{}}} : @js2: Names() -> @y2: V.Miss -> @hj2: (@+r2: Real() -> Not(Q.Defs.is_open(ds, r2)) -> Not(Q.Defs.is_open(ds, Q.Names.all(js2, r2)))) -> @h2: Not(Q.Defs.is_open(ds, V.Miss.real(y2))) -> Not(Q.Defs.is_open(ds, V.Miss.real(V.Miss.put(js2, k, y2))))}(V.Names.open(False{}, V.Names.out(js, real), x), V.Miss.of(rest, False{}, real, x), +r => a => names_open(V.Names.out(js, real), x, ds, p, r, a), miss_open(rest, real, x, ds, p, h))

def no_find(real: Real(), +b: U32, +h: U32, +k: Name(), +x: Sh.Shelf, +hk: Is(V.Defs.are_sealed(Q.Shelf.names(x, [k])))) -> Not(Maybe.is_some(&2, Bool, Nm.Trie.find(Bool, V.Real.open(False{}, real, x), b, h, k))):
  match real:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +m, +lo, +hi}:
      {\{True: _ => eh2 => By.maybe(Bool, m, m2 => Not(Maybe.is_some(&2, Bool, V.Real.open.at(m2, j, x))), {==}, b3 => By.bool(V.Defs.are_sealed(Q.Shelf.names(x, [j])), b2 => @h2: Is(b2) -> Not(Maybe.is_some(&2, Bool, Bool.pick(Maybe<&2, Bool>, b2, None{}, Some{b3}))), h2 => {==}, h2 => K.ff(Not(True{}), h2))((%Equal.sym(Name(), j, k, Np.same.eq(j, k, Ok.node_same(U32.is_eq(i, h), j, k, eh2))) : Is(V.Defs.are_sealed(Q.Shelf.names(x, [_]))); hk))); \{False: \{True: eh2 => no_find(lo, U32.shr(b), h, k, x, hk); \{False: eh2 => no_find(hi, U32.shr(b), h, k, x, hk); \{}}}; \{}}} : @has2: Bool -> @zero2: Bool -> @eh2: {Nm.Node.has(i, j, h, k) == has2 : Bool} -> Not(Maybe.is_some(&2, Bool, Nm.Find.if(Bool, has2, zero2, V.Real.open.at(m, j, x), u => Nm.Trie.find(Bool, V.Real.open(False{}, lo, x), U32.shr(b), h, k), u => Nm.Trie.find(Bool, V.Real.open(False{}, hi, x), U32.shr(b), h, k))))}(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), {==})

# each opaque def of rest is one of ds
def SealsIn(rest: Defs(), +ds: Defs()) -> Bool:
  match rest:
    case Nil{}:
      True{}
    case Con{Bk.Def{k, _, _, o}, r}:
      Bool.and(Bool.or(Bool.not(o), Seals(ds, k)), SealsIn(r, ds))

def open_no(rest: Defs(), +ds: Defs(), +x: Sh.Shelf, +p: Sp.Shelf.For<x, ds>, +real: Real(), +h: Is(SealsIn(rest, ds))) -> Not(Q.Defs.is_open(rest, V.Real.open(False{}, real, x))):
  match rest:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      By.bool(o, o2 => @h2: Is(Bool.or(Bool.not(o2), Seals(ds, n))) -> Not(Q.Defs.is_open(Con{Bk.Def{n, T, v, o2}, r}, V.Real.open(False{}, real, x))), h2 => or_not(Y.Marks.has(n, V.Real.open(False{}, real, x)), Q.Defs.is_open(r, V.Real.open(False{}, real, x)), Np.to.get(Bool, m => Not(Maybe.is_some(&2, Bool, m)), n, V.Real.open(False{}, real, x), no_find(real, Nm.Name.hash(n), Nm.Name.hash(n), n, x, (%Equal.sym(Defs(), Q.Shelf.names(x, [n]), D.Defs.keep(ds, [n]), Sb.taken(x, ds, p, [n])) : Is(V.Defs.are_sealed(_)); h2))), open_no(r, ds, x, p, real, K.and.r(Bool.or(Bool.not(o), Seals(ds, n)), SealsIn(r, ds), h))), h2 => open_no(r, ds, x, p, real, K.and.r(Bool.or(Bool.not(o), Seals(ds, n)), SealsIn(r, ds), h)))(K.and.l(Bool.or(Bool.not(o), Seals(ds, n)), SealsIn(r, ds), h))

def seals_con(b: Bool, +d: Bk.Def, -a: Defs(), h: Is(V.Defs.are_sealed(a))) -> Is(V.Defs.are_sealed(D.Defs.keep.if(b, d, a))):
  match b d:
    case True{} Bk.Def{_, T, _, o}:
      Ok.or_right(o, V.Defs.are_sealed(a), h)
    case False{} _:
      h

def seals_weak(rest: Defs(), +d: Bk.Def, +ds: Defs(), h: Is(SealsIn(rest, ds))) -> Is(SealsIn(rest, Con{d, ds})):
  match rest d:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+n, +T, _, +o}, +r} Bk.Def{+m, +U, +w, +o2}:
      +h = h
      +d = {Bk.Def{m, U, w, o2} : Bk.Def}
      K.and.i(Bool.or(Bool.not(o), Seals(Con{d, ds}, n)), SealsIn(r, Con{d, ds}),
        By.bool(o, o3 => @h2: Is(Bool.or(Bool.not(o3), Seals(ds, n))) -> Is(Bool.or(Bool.not(o3), Seals(Con{d, ds}, n))), h2 => seals_con(Th.Names.has([n], m), d, D.Defs.keep(ds, [n]), h2), h2 => {==})(K.and.l(Bool.or(Bool.not(o), Seals(ds, n)), SealsIn(r, ds), h)),
        seals_weak(r, d, ds, K.and.r(Bool.or(Bool.not(o), Seals(ds, n)), SealsIn(r, ds), h)))

def seals_self(ds: Defs()) -> Is(SealsIn(ds, ds)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      K.and.i(Bool.or(Bool.not(o), Seals(ds, n)), SealsIn(r, ds), By.bool(o, o2 => Is(Bool.or(Bool.not(o2), Seals(Con{Bk.Def{n, T, v, o2}, r}, n))), (%Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : Is(V.Defs.are_sealed(D.Defs.keep.if(Bool.or(_, False{}), Bk.Def{n, T, v, True{}}, D.Defs.keep(r, [n])))); {==}), {==}), seals_weak(r, Bk.Def{n, T, v, o}, r, seals_self(r)))

# What is asked again was asked
# -----------------------------

# each name that a check was asked for is of an opaque def
def Shows(+ds: Defs(), xs: List<&2, V.Shown>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{V.Shown{_, k, _}, rest}:
      Bool.and(Sl.Defs.is_opaque(ds, k), Shows(ds, rest))

def miss_opaque(xs: List<&2, V.Shown>, +sealed: Bool, +real: Real(), +x: Sh.Shelf, +ds: Defs(), +h: Is(Shows(ds, xs))) -> Is(Opaques(ds, V.Miss.ks(V.Miss.of(xs, sealed, real, x)))):
  match xs:
    case Nil{}:
      {==}
    case Con{V.Shown{True{}, +k, _}, +rest}:
      miss_opaque(rest, sealed, real, x, ds, K.and.r(Sl.Defs.is_opaque(ds, k), Shows(ds, rest), h))
    case Con{V.Shown{False{}, +k, +js}, +rest}:
      {\{Nil: _ => h2 => h2; \{Con: _ => _ => \{V.Miss: +ks => _ => h2 => K.and.i(Sl.Defs.is_opaque(ds, k), Opaques(ds, ks), K.and.l(Sl.Defs.is_opaque(ds, k), Shows(ds, rest), h), h2); \{}}; \{}}} : @js2: Names() -> @y2: V.Miss -> @h2: Is(Opaques(ds, V.Miss.ks(y2))) -> Is(Opaques(ds, V.Miss.ks(V.Miss.put(js2, k, y2))))}(V.Names.open(sealed, V.Names.out(js, real), x), V.Miss.of(rest, sealed, real, x), miss_opaque(rest, sealed, real, x, ds, K.and.r(Sl.Defs.is_opaque(ds, k), Shows(ds, rest), h)))

# each def of S that is not in skip is opaque
def Covers(S: Defs(), +ds: Defs(), +skip: Real()) -> Bool:
  match S:
    case Nil{}:
      True{}
    case Con{d, r}:
      +k = L.Def.name(d)
      Bool.and(Bool.or(Y.Marks.has(k, skip), Sl.Defs.is_opaque(ds, k)), Covers(r, ds, skip))

def read_shows(r: C.Reply, +one: Bool, +k: Name(), +at: V.Tells, -rest: C.Core -> List<&2, V.Shown>, +ds: Defs(), hk: Is(Sl.Defs.is_opaque(ds, k)), go: @c: C.Core -> Is(Shows(ds, rest(c)))) -> Is(Shows(ds, V.Shown.read(r, one, k, at, rest))):
  match r:
    case C.Reply{_, c}:
      K.and.i(Sl.Defs.is_opaque(ds, k), Shows(ds, rest(c)), hk, go(c))

def asked_shows(r: C.Reply, +k: Name(), +at: V.Tells, -rest: C.Core -> List<&2, V.Shown>, +ds: Defs(), hk: Is(Sl.Defs.is_opaque(ds, k)), go: @c: C.Core -> Is(Shows(ds, rest(c)))) -> Is(Shows(ds, V.Shown.asked(r, k, at, rest))):
  match r:
    case C.Reply{+bs, c}:
      read_shows(C.Core.run([Sd.Byte.from_u32(82)], c), V.Letter.is_one(L.Bytes.at(bs, 12n)), k, at, rest, ds, hk, go)

def core_shows(S: Defs(), +ds: Defs(), +skip: Real(), +at: V.Tells, +j: U32, c: C.Core, +h: Is(Covers(S, ds, skip))) -> Is(Shows(ds, V.Core.shown(S, skip, at, j, c))):
  match S:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      +k = L.Def.name(d)
      {\{True: hk2 => core_shows(rest, ds, skip, at, U32.add(j, 1), c, K.and.r(Bool.or(Y.Marks.has(k, skip), Sl.Defs.is_opaque(ds, k)), Covers(rest, ds, skip), h)); \{False: hk2 => asked_shows(C.Core.run(L.Command.ask(j, 1), c), k, at, c => V.Core.shown(rest, skip, at, U32.add(j, 1), c), ds, hk2, c => core_shows(rest, ds, skip, at, U32.add(j, 1), c, K.and.r(Bool.or(Y.Marks.has(k, skip), Sl.Defs.is_opaque(ds, k)), Covers(rest, ds, skip), h))); \{}}} : @b2: Bool -> @hk2: Is(Bool.or(b2, Sl.Defs.is_opaque(ds, k))) -> Is(Shows(ds, V.Shown.next(b2, k, j, c, at, c => V.Core.shown(rest, skip, at, U32.add(j, 1), c))))}(Y.Marks.has(k, skip), K.and.l(Bool.or(Y.Marks.has(k, skip), Sl.Defs.is_opaque(ds, k)), Covers(rest, ds, skip), h))

def Told.shown(x: V.Told) -> List<&2, V.Shown>:
  match x:
    case V.Told{_, shown}:
      shown

# what the run x shows is of opaque defs
type Showing<-x: V.Ran, -ds: Defs()> is Data:
  Showing{-bs: List<&2, Word(8n)>, -shown: List<&2, V.Shown>, e: {x == V.Ran{bs, shown} : V.Ran}, h: Is(Shows(ds, shown))}

def put_shows(b: Maybe<&2, Word(8n)>, -x: V.Ran, -ds: Defs(), s: Showing<x, ds>) -> Showing<V.Ran.put(b, x), ds>:
  match b s:
    case Some{+b} Showing{bs, shown, e, h}:
      Showing{Con{b, bs}, shown, (%Equal.sym(V.Ran, x, V.Ran{bs, shown}, e) : {V.Ran.put(Some{b}, _) == V.Ran{Con{b, bs}, shown} : V.Ran}; {==}), h}
    case None{} Showing{bs, shown, e, h}:
      Showing{Nil{}, shown, (%Equal.sym(V.Ran, x, V.Ran{bs, shown}, e) : {V.Ran.put(b, _) == V.Ran{Nil{}, shown} : V.Ran}; {==}), h}

def nextr_shows(r: Maybe<&2, Word(8n)> & C.Core, +k: Name(), +skip: Real(), -rest: Real() -> C.Core -> V.Ran, -ds: Defs(), go: @+s: Real() -> @c: C.Core -> Showing<rest(s, c), ds>) -> Showing<V.Ran.next(r, k, skip, rest), ds>:
  match r:
    case (+b, c):
      put_shows(b, rest(V.Skip.put(b, k, skip), c), ds, go(V.Skip.put(b, k, skip), c))

def each_shows(S: Defs(), +all: Defs(), +old: Real(), +skip: Real(), +j: U32, c: C.Core, +ds: Defs(), +h: Is(Covers(all, ds, old))) -> Showing<V.Ran.each(S, True{}, all, old, skip, j, c), ds>:
  match S:
    case Nil{}:
      Showing{S, V.Core.shown(all, old, V.Tells.of(True{}, all), 0, c), {==}, core_shows(all, ds, old, V.Tells.of(True{}, all), 0, c, h)}
    case Con{+d, +rest}:
      +k = L.Def.name(d)
      nextr_shows(V.Core.next(Y.Marks.has(k, old), j, c), k, skip, s => c => V.Ran.each(rest, True{}, all, old, s, U32.add(j, 1), c), ds, +s => c => each_shows(rest, all, old, s, U32.add(j, 1), c, ds, h))

def all_shows(r: C.Reply, +S: Defs(), +ds: Defs(), +h: Is(Covers(S, ds, Nm.Trie.empty{}))) -> Showing<V.Ran.all(r, True{}, S), ds>:
  match r:
    case C.Reply{+bs, c}:
      Showing{V.Bytes.drop(12n, bs), V.Core.shown(S, Nm.Trie.empty{}, V.Tells.of(True{}, S), 0, c), {==}, core_shows(S, ds, Nm.Trie.empty{}, V.Tells.of(True{}, S), 0, c, h)}

def ran_shows(old: Names(), +n: Sl.Sizes, +S: Defs(), +ds: Defs(), +h: Is(Covers(S, ds, V.Marks.of(old)))) -> Showing<V.Part.ran(True{}, n, S, V.Part.of(old)), ds>:
  match old:
    case Nil{}:
      all_shows(C.Core.run(L.Command.ask(0, V.Defs.count(S)), V.Core.book(n, S, C.Core.first())), S, ds, h)
    case Con{+k, +ks}:
      each_shows(S, S, V.Marks.of(old), V.Marks.of(old), 0, V.Core.book(n, S, C.Core.first()), ds, h)

def told_shown(+x: V.Ran, +S: Defs(), +ds: Defs(), s: Showing<x, ds>) -> Is(Shows(ds, Told.shown(V.Told.ran(x, S)))):
  match s:
    case Showing{bs, shown, e, h}:
      %Equal.sym(V.Ran, x, V.Ran{bs, shown}, e) : Is(Shows(ds, Told.shown(V.Told.ran(_, S))))
      h

def out_or(js: Names(), +s: Real(), +k: Name(), h: Is(Th.Names.has(js, k))) -> Is(Bool.or(Th.Names.has(V.Names.out(js, s), k), Y.Marks.has(k, s))):
  match js:
    case Nil{}:
      K.ff(Is(Y.Marks.has(k, s)), h)
    case Con{+j, +r}:
      {\{True: \{True: +ea2 => +eb2 => h2 => Ok.or_right(Th.Names.has(V.Names.out(r, s), k), Y.Marks.has(k, s), (%Np.name.eq(j, k, eb2) : Is(Y.Marks.has(_, s)); ea2)); \{False: +ea2 => +eb2 => h2 => out_or(r, s, k, h2); \{}}}; \{False: \{True: +ea2 => +eb2 => h2 => (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb2) : Is(Bool.or(Bool.or(_, Th.Names.has(V.Names.out(r, s), k)), Y.Marks.has(k, s))); {==}); \{False: +ea2 => +eb2 => h2 => (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eb2) : Is(Bool.or(Bool.or(_, Th.Names.has(V.Names.out(r, s), k)), Y.Marks.has(k, s))); out_or(r, s, k, h2)); \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @+ea2: {Y.Marks.has(j, s) == a2 : Bool} -> @+eb2: {Sd.Name.is_eq(j, k) == b2 : Bool} -> @h2: Is(Bool.or(b2, Th.Names.has(r, k))) -> Is(Bool.or(Th.Names.has(V.Names.left.if(a2, j, V.Names.out(r, s)), k), Y.Marks.has(k, s)))}(Y.Marks.has(j, s), Sd.Name.is_eq(j, k), {==}, {==}, h)

def cover_one(+ds: Defs(), +ks: Names(), +js: Names(), +k: Name(), +h: Is(Opaques(ds, ks)), hj: Is(Th.Names.has(js, k))) -> Is(Bool.or(Y.Marks.has(k, V.Marks.of(V.Names.out(js, V.Marks.of(ks)))), Sl.Defs.is_opaque(ds, k))):
  %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(V.Names.out(js, V.Marks.of(ks)))), Th.Names.has(V.Names.out(js, V.Marks.of(ks)), k), Ck.marks(V.Names.out(js, V.Marks.of(ks)), k)) : Is(Bool.or(_, Sl.Defs.is_opaque(ds, k)))
  Ok.or_map(Th.Names.has(V.Names.out(js, V.Marks.of(ks)), k), Y.Marks.has(k, V.Marks.of(ks)), Sl.Defs.is_opaque(ds, k), out_or(js, V.Marks.of(ks), k, hj),
    m => opaque_get(ks, ds, k, h, (%Ck.marks(ks, k) : Is(_); m)))

def cover_if(b: Bool, +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Defs(), +real: Real(), +plain: Bool, +ds: Defs(), +skip: Real(), h: Is(b) -> Is(Bool.or(Y.Marks.has(n, skip), Sl.Defs.is_opaque(ds, n))), ih: Is(Covers(Q.Defs.small(r, real, plain), ds, skip))) ->
  Is(Covers(Q.Defs.small(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, r), real, plain), ds, skip)):
  match b:
    case True{}:
      {\{True: K.and.i(Bool.or(Y.Marks.has(n, skip), Sl.Defs.is_opaque(ds, n)), Covers(Q.Defs.small(r, real, plain), ds, skip), h({==}), ih); \{False: K.and.i(Bool.or(Y.Marks.has(n, skip), Sl.Defs.is_opaque(ds, n)), Covers(Q.Defs.small(r, real, plain), ds, skip), h({==}), ih); \{}}} : @b2: Bool -> Is(Covers(Con{Sl.Def.headed(b2, plain, n, T, v, o), Q.Defs.small(r, real, plain)}, ds, skip))}(Bool.not(Y.Marks.has(n, real)))
    case False{}:
      ih

def covers(rest: Defs(), +ds: Defs(), +ks: Names(), +js: Names(), +real: Real(), +plain: Bool, +h: Is(Opaques(ds, ks))) -> Is(Covers(Q.Defs.small(D.Defs.keep(rest, js), real, plain), ds, V.Marks.of(V.Names.out(js, V.Marks.of(ks))))):
  match rest:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      cover_if(Th.Names.has(js, n), n, T, v, o, D.Defs.keep(r, js), real, plain, ds, V.Marks.of(V.Names.out(js, V.Marks.of(ks))), e => cover_one(ds, ks, js, n, h, e), covers(r, ds, ks, js, real, plain, h))

def told_shows(m: Maybe<&2, Names()>, +ks: Names(), +real: Real(), +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +h: Is(Opaques(ds, ks))) -> Is(Shows(ds, Told.shown(V.Small.told(m, ks, real, x)))):
  match m:
    case None{}:
      {==}
    case Some{+js}:
      +S = Q.Small.book(js, real, x)
      +o = V.Names.out(js, V.Marks.of(ks))
      told_shown(V.Part.ran(True{}, V.Small.sizes(S), S, V.Part.of(o)), S, ds, ran_shows(o, V.Small.sizes(S), S, ds,
        (%Equal.sym(Defs(), S, Q.Defs.made(D.Defs.keep(ds, js), real), Sb.book_is(x, ds, p, js, real)) : Is(Covers(_, ds, V.Marks.of(o))); covers(ds, ds, ks, js, real, Q.Defs.is_open(D.Defs.keep(ds, js), real), h))))

# The next small book
# -------------------

def next_is(y: V.Told, -sealed: Bool, +s: Bool, es: {sealed == s : Bool}, +real: Real(), +x: Sh.Shelf) -> {V.Told.miss(y, sealed, real, x) == V.Miss.of(Told.shown(y), s, real, x) : V.Miss}:
  match y:
    case V.Told{_, +shown}:
      Equal.cong(Bool, V.Miss, b => V.Miss.of(shown, b, real, x), sealed, s, es)

def next_fair(+y: V.Told, +sealed: Bool, +ks: Names(), +real: Real(), +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, sh: Is(Opaques(ds, ks)) -> Is(Shows(ds, Told.shown(y))), f: Fairs<sealed, ds, ks, real>) ->
  Fairs<sealed, ds, V.Miss.ks(V.Told.miss(y, sealed, real, x)), V.Miss.real(V.Told.miss(y, sealed, real, x))>:
  match f:
    case Fairs.opaque{+e, h}:
      %Equal.sym(V.Miss, V.Told.miss(y, sealed, real, x), V.Miss.of(Told.shown(y), True{}, real, x), next_is(y, sealed, True{}, e, real, x)) : Fairs<sealed, ds, V.Miss.ks(_), V.Miss.real(_)>
      Fairs.opaque{e, miss_opaque(Told.shown(y), True{}, real, x, ds, sh(h))}
    case Fairs.plain{+e, h}:
      %Equal.sym(V.Miss, V.Told.miss(y, sealed, real, x), V.Miss.of(Told.shown(y), False{}, real, x), next_is(y, sealed, False{}, e, real, x)) : Fairs<sealed, ds, V.Miss.ks(_), V.Miss.real(_)>
      Fairs.plain{e, miss_open(Told.shown(y), real, x, ds, p, h)}

# a group begins with one of the two
def Kinds(sealed: Bool, +ds: Defs(), +ks: Names()) -> Bool:
  Bool.or(Bool.not(sealed), Opaques(ds, ks))

def first_kinds(sealed: Bool, +n: Nat, +ks: Names(), +ds: Defs(), h: Is(Kinds(sealed, ds, ks))) -> Is(Kinds(sealed, ds, V.Names.first(n, ks))):
  match sealed:
    case True{}:
      first_opaque(n, ks, ds, h)
    case False{}:
      {==}

def after_kinds(sealed: Bool, +n: Nat, +ks: Names(), +ds: Defs(), h: Is(Kinds(sealed, ds, ks))) -> Is(Kinds(sealed, ds, V.Names.after(n, ks))):
  match sealed:
    case True{}:
      after_opaque(n, ks, ds, h)
    case False{}:
      {==}

def group_fair(sealed: Bool, +ks: Names(), +real: Real(), +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, h: Is(Kinds(sealed, ds, ks))) -> Fairs<sealed, ds, ks, V.Real.open(sealed, real, x)>:
  match sealed:
    case True{}:
      Fairs.opaque{{==}, h}
    case False{}:
      Fairs.plain{{==}, open_no(ds, ds, x, p, real, seals_self(ds))}

# the names of a part are those of one kind
def part_kinds(sealed: Bool, +as: Defs(), +ds: Defs(), +js: Names(), +ea: {as == D.Defs.keep(ds, js) : Defs()}) -> Is(Kinds(sealed, ds, V.Defs.part(as, sealed))):
  match sealed:
    case True{}:
      opaques_keep(V.Defs.part(as, True{}), ds, js, (%ea : Is(Opaques(_, V.Defs.part(as, True{}))); part_opaque(as)))
    case False{}:
      {==}
