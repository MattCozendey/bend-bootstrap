import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_keep.bend as Sk




import ./read_rel.bend as Rr
import ./read_freeze.bend as Fz
import ./store_is.bend as Si
import ./store_bits.bend as B

import ./store_raw.bend as Rw
import ../../../Shared/proofs/u32.bend as U3
import ./terms.bend as Te

# A new store
# ===========

def Fill.fixed(rows: Nat) -> Ar.Tree<(S.Weak)>:
  Ar.Fill(S.Weak, C.Places.fixed(rows, 21n), S.Weak{0, 0, 0})

def Ent.zero() -> Mg.Ent:
  Mg.Ent{6, B.Mask.of(1, 0, 13), S.Lab.zero(), S.Lab.unit(), 0}

def Ent.of3() -> Mg.Ent:
  Mg.Ent{5, B.Mask.of(0, 0, 24), 1, S.Ref.leaf(24, 4), 0}

def Ent.of2() -> Mg.Ent:
  Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}

def Ent.leaf() -> Mg.Ent:
  Mg.Ent{4, B.Mask.of(0, 0, 24), 2, S.Ref.leaf(24, 3), 0}

def Ent.Q2() -> Mg.Ent:
  Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}

def Ent.of() -> Mg.Ent:
  Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}

def new_is(-T: Data, d: Nat, +x: T) -> {Array.new(T, d, x) == Ar.arr(T, Ar.Fill(T, d, x)) : Array<T>}:
  match d:
    case 0n:
      {==}
    case 1n++p:
      %new_is(T, p, x) : {ANode{Array.new(T, p, x), Array.new(T, p, x)} == ANode{_, _} : Array<T>}
      {==}

def fill_full(-T: Data, d: Nat, +x: T) -> P.Full(T, d, Ar.Fill(T, d, x)):
  match d:
    case 0n:
      Unit{}
    case 1n++p:
      Ar.Both{fill_full(T, p, x), fill_full(T, p, x)}

# the finder of the book is not as small as that of a check
def mask_no(b: Nat, h: K.Yes(Nat.is_le(b, 24n)), hs: K.No(Nat.is_eq(b, 12n))) -> K.No(U32.is_eq(U32.sub(U32.shln(1, b), 1), S.Mask.small())):
  match b:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      K.ff(K.No(U32.is_eq(U32.sub(U32.shln(1, 12n), 1), S.Mask.small())), Equal.sym(Bool, True{}, False{}, hs))
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n:
      {==}
    case 25n+j:
      K.ff(K.No(U32.is_eq(U32.sub(U32.shln(1, 25n+j), 1), S.Mask.small())), h)

def shln_pow(d: Nat) -> {U32.shln(1, d) == U.U(P.Pow(d)) : U32}:
  match d:
    case 0n:
      {==}
    case 1n++p:
      %U3.shl(P.Pow(p)) : {U32.shl(U32.shln(1, p)) == _ : U32}
      %shln_pow(p) : {U32.shl(U32.shln(1, p)) == U32.shl(_) : U32}
      {==}

def M0x(+rows: Nat, +book: Nat, +names: Nat, left: U32, wk: Ar.Tree<S.Weak>, sm: Ar.Tree<S.Same>) -> St.M:
  St.M{Ar.Fill(S.Row, rows, S.Row{0, 0, 0, 0, 0}), Ar.Fill(S.Head, book, S.Head{0, 0}), U32.sub(U32.shln(1, book), 1), wk, 1, 1, 0, left, St.World{Ar.Fill(S.Head, C.Places.near(rows, 20n), S.Head{0, 0}), U32.sub(U32.shln(1, book), 1), Ar.Fill(S.Def, names, S.Def{0, 0, 0, 0}), sm, Ar.Fill(U32, 1n+names, 0), Ar.Fill(U32, 1n+names, 0), 0, 0, 0, 0, 0, False{}}}

# the arrays of facts are left whole only here: a check of a closed array of 2^21 cells would read them all
def M0(+rows: Nat, +book: Nat, +names: Nat, left: U32) -> St.M:
  M0x(rows, book, names, left, Fill.fixed(rows), Ar.Fill(S.Same, C.Places.fixed(rows, 20n), S.Same{0, 0, 0, 0}))

def defs0(n: Nat, -N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +t: Ar.Tree<S.Def>, +a: Ar.All<S.Def, x => {x == S.Def{0, 0, 0, 0} : S.Def}, t>) -> St.DefsOk(N, ds, w, t, n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      Ar.Both{St.DefOk.none{P.at_all(S.Def, x => {x == S.Def{0, 0, 0, 0} : S.Def}, t, U.U(p), a)}, defs0(p, N, ds, w, t, a)}

def min_same(+n: Nat) -> {Nat.min(n, n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %min_same(p) : {1n+Nat.min(p, p) == 1n+_ : Nat}
      {==}

# the tables of facts have their own size, whatever the store
def fixed_n(+r: Nat, +n: Nat) -> {C.Places.fixed(r, n) == n : Nat}:
  match r n:
    case 0n _:
      min_same(n)
    case 1n+a 0n:
      {==}
    case 1n+a 1n+b:
      %fixed_n(a, b) : {1n+Nat.min(Nat.max(a, b), b) == 1n+_ : Nat}
      {==}
# The first terms
# ---------------

def Lacks(w: Mg.Rows, +m: U32, +a: U32, +b: U32) -> Bool:
  match w:
    case Nil{}:
      True{}
    case Con{Mg.Ent{_, m2, a2, b2, c2}, rest}:
      Bool.and(Bool.not(Bool.and(U32.is_eq(m2, m), Bool.and(U32.is_eq(a2, a), Bool.and(U32.is_eq(b2, b), U32.is_eq(c2, 0))))), Lacks(rest, m, a, b))

def both_not(a: Bool, b: Bool, c: Bool, ha: K.Yes(a), hb: K.Yes(b), hc: K.Yes(c)) -> K.No(Bool.not(Bool.and(a, Bool.and(b, Bool.and(c, True{}))))):
  match a b c:
    case True{} True{} True{}:
      {==}
    case False{} _ _:
      Equal.sym(Bool, a, True{}, ha)
    case True{} False{} _:
      Equal.sym(Bool, b, a, hb)
    case True{} True{} False{}:
      Equal.sym(Bool, c, a, hc)

def lacks_no(-G: Data, -w: Mg.Rows, -i: U32, +m: U32, +a: U32, +b: U32, p: Mg.In<w, Mg.Ent{i, m, a, b, 0}>, +h: K.Yes(Lacks(w, m, a, b))) -> G:
  match p:
    case Mg.In.here{+t, eq}:
      +e = both_not(U32.is_eq(m, m), U32.is_eq(a, a), U32.is_eq(b, b), Q.eq.same(m), Q.eq.same(a), Q.eq.same(b))
      +h2 : K.Yes(Lacks(Con{Mg.Ent{i, m, a, b, 0}, t}, m, a, b)) = (%eq : K.Yes(Lacks(_, m, a, b)); h)
      K.ff(G, (%e : {_ == True{} : Bool}; K.and.l(Bool.not(Bool.and(U32.is_eq(m, m), Bool.and(U32.is_eq(a, a), Bool.and(U32.is_eq(b, b), True{})))), Lacks(t, m, a, b), h2)))
    case Mg.In.there{Mg.Ent{_, +m2, +a2, +b2, +c2}, +t, p, eq}:
      lacks_no(G, t, i, m, a, b, p,
        K.and.r(Bool.not(Bool.and(U32.is_eq(m2, m), Bool.and(U32.is_eq(a2, a), Bool.and(U32.is_eq(b2, b), U32.is_eq(c2, 0))))), Lacks(t, m, a, b), (%eq : K.Yes(Lacks(_, m, a, b)); h)))

# the rows are W, or no step is left
type Run<-d: Nat, -dn: Nat, -r: S.St & U32, -W: Mg.Rows> is Data:
  Run{
    -w: Mg.Rows, m: St.M, t: U32, e: {r == (St.st(m), t) : S.St & U32}, ok: St.Ok<Rr.Cx(Rr.N0(), Nil{}, d), w, m>, go: St.May<m, {w == W : Mg.Rows}>,
    pl: Rr.Plain(m), fd: P.Full(S.Def, dn, St.World.defs(St.M.w(m)))}

def More(+W: Mg.Rows, m: U32, a: U32, b: U32) -> Mg.Rows:
  Con{Mg.Ent{U.U(1n+St.Nb(W)), m, a, b, 0}, W}

def go_more(-M: Nat, -w: Mg.Rows, -W: Mg.Rows, -w2: Mg.Rows, -m2: St.M, -t: U32, +m: U32, -k: U32, -l: U32, +a: U32, +b: U32, +h: K.Yes(Lacks(W, m, a, b)), +e: {w == W : Mg.Rows}, g: Rw.Gave<w2, m2, t, m, k, l, a, b, 0>, gr: Rw.Grew<False{}, M, w, w2, m, a, b, 0>) ->
  St.May<m2, {w2 == More(W, m, a, b) : Mg.Rows}>:
  match g gr:
    case Rw.Gave.dead{_, el} _:
      St.May.dead{el}
    case Rw.Gave.yes{_, in, _, _, _} Rw.Grew.same{e2}:
      lacks_no(St.May<m2, {w2 == More(W, m, a, b) : Mg.Rows}>, W, Mg.Idx(t), m, a, b, (%e : Mg.In<_, Mg.Ent{Mg.Idx(t), m, a, b, 0}>; (%e2 : Mg.In<_, Mg.Ent{Mg.Idx(t), m, a, b, 0}>; in)), h)
    case Rw.Gave.yes{_, _, _, _, _} Rw.Grew.more{+i, e2, ep, nk}:
      +ni : K.No(Mg.Ref.is_new(i)) = K.not.t(Mg.Ref.is_new(i), nk)
      +ei : {i == U.U(1n+St.Nb(w)) : U32} = (%ni : {i == St.Place(M, _, w) : U32}; ep)
      St.May.yes{(%e : {w2 == More(_, m, a, b) : Mg.Rows}; %ei : {w2 == Con{Mg.Ent{_, m, a, b, 0}, w} : Mg.Rows}; e2)}

def next(
  -d: Nat, -dn: Nat, -r: S.St & U32, -W: Mg.Rows, u: Run<d, dn, r, W>, +k: U32, +q: U32, +a: U32, +b: U32, hq: {S.Mask.keep(q) == q : U32}, fk: K.Yes(B.Fits(5n, k)),
  hn: K.Yes(Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, 0))))), hk: K.Yes(Bool.or(Bool.not(U32.is_eq(k, 24)), S.Ref.is_closed(b))), h: K.Yes(Lacks(W, B.Mask.of(q, 0, k), a, b))
) -> Run<d, dn, C.Mk.next(r, k, q, a, b), More(W, B.Mask.of(q, 0, k), a, b)>:
  match u:
    case Run{w, +m, t, e, ok, go, pl, fd}:
      -t1 = More(W, B.Mask.of(q, 0, k), a, b)
      %Equal.sym(S.St & U32, r, (St.st(m), t), e) : Run<d, dn, C.Mk.next(_, k, q, a, b), t1>
      {\{Rw.Raw: w2 => +m2 => +t2 => e3 => ok2 => +la => _ => g => gr => (-t3 = St.World.defs(St.M.w(m2)); Run{w2, m2, t2, e3, ok2, {\{St.May.dead: w3260 => Si.may(w, m, w2, m2, {w2 == t1 : Mg.Rows}, la, St.May.dead{w3260}); \{St.May.yes: e2 => go_more(St.Mark(m), w, W, w2, m2, t2, B.Mask.of(q, 0, k), k, 0, a, b, h, e2, g, gr); \{}}} : @go2: St.May<m, {w == W : Mg.Rows}> -> St.May<m2, {w2 == t1 : Mg.Rows}>}(go), {\{St.Later: x => _ => _ => _ => ed => (%Equal.sym(Ar.Tree<S.Def>, t3, St.World.defs(St.M.w(m)), ed) : Ar.All<S.Def, x => {Rr.Def.rule(x) == 0 : U32}, _>; pl); \{}} : @la2: St.Later<w, m, w2, m2> -> Rr.Plain(m2)}(la), {\{St.Later: _ => _ => _ => _ => ed2 => (%Equal.sym(Ar.Tree<S.Def>, t3, St.World.defs(St.M.w(m)), ed2) : P.Full(S.Def, dn, _); fd); \{}} : @la3: St.Later<w, m, w2, m2> -> P.Full(S.Def, dn, t3)}(la)}); \{}} : @q2: Rw.Raw<Rr.Cx(Rr.N0(), Nil{}, d), w, m, S.Mk(St.st(m), k, q, a, b, 0, 0), B.Mask.of(q, 0, k), k, 0, a, b, 0> -> Run<d, dn, S.Mk(St.st(m), k, q, a, b, 0, 0), t1>}(Rw.raw(Rr.Cx(Rr.N0(), Nil{}, d), w, m, ok, q, a, b, 0, k, 0, hq, fk, {==}, hn, hk))
# The six of them
# ---------------

def W6() -> Mg.Rows:
  Con{Ent.zero(), Con{Ent.of3(), Con{Ent.leaf(), Con{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}}}}}

def begin(
  +rows: Nat, +book: Nat, +names: Nat, +hr: K.Yes(Nat.is_le(rows, 24n)), hb: K.Yes(Nat.is_le(book, 24n)), hs: K.No(Nat.is_eq(book, 12n)),
  hn: K.Yes(Nat.is_le(names, 24n)), +h4: K.Yes(Nat.is_le(5n, names))
) -> Rr.Begun<rows, names, Te.first.new(rows, book, names)>:
  +t20: S.Row = S.Row{0, 0, 0, 0, 0}
  +t16: S.Weak = S.Weak{0, 0, 0}
  -t12 = Array.new(S.Weak, C.Places.fixed(rows, 21n), t16)
  -t11 = Ar.arr(S.Weak, Fill.fixed(rows))
  +t10: S.Same = S.Same{0, 0, 0, 0}
  +t14 = Ar.Fill(S.Same, C.Places.fixed(rows, 20n), t10)
  -t9 = Array.new(S.Head, C.Places.near(rows, 20n), S.Head{0, 0})
  +t8: S.Def = S.Def{0, 0, 0, 0}
  -t15 = Ar.arr(S.Def, Ar.Fill(S.Def, names, t8))
  -t13 = Array.new(S.Def, names, t8)
  -t7 = Ar.Fill(S.Head, C.Places.near(rows, 20n), S.Head{0, 0})
  -t19 = Ar.arr(S.Head, t7)
  -t6 = Ar.arr(S.Head, Ar.Fill(S.Head, book, S.Head{0, 0}))
  -t4 = Array.new(U32, 1n+names, 0)
  -t3 = Array.new(S.Same, C.Places.fixed(rows, 20n), t10)
  -t2 = Ar.arr(S.Row, Ar.Fill(S.Row, rows, t20))
  -t1 = U32.sub(U32.shln(1, book), 1)
  +left = U32.sub(U32.shln(1, rows), 1)
  -t5 = St.st(M0(rows, book, names, left))
  %Equal.sym(S.St, C.St.new(rows, book, names, left), t5, (%Equal.sym(Array<S.Row>, Array.new(S.Row, rows, t20), t2, new_is(S.Row, rows, t20)) : {S.St{_, left, S.Stay{Array.new(S.Head, book, S.Head{0, 0}), t1, t12, 1, 1, 0, S.World{t9, t1, t13, t3, t4, t4, 0, 0, 0, 0, 0, False{}}}} == t5 : S.St}; %Equal.sym(Array<S.Head>, Array.new(S.Head, book, S.Head{0, 0}), t6, new_is(S.Head, book, S.Head{0, 0})) : {S.St{t2, left, S.Stay{_, t1, t12, 1, 1, 0, S.World{t9, t1, t13, t3, t4, t4, 0, 0, 0, 0, 0, False{}}}} == t5 : S.St}; %Equal.sym(Array<S.Weak>, t12, t11, new_is(S.Weak, C.Places.fixed(rows, 21n), t16)) : {S.St{t2, left, S.Stay{t6, t1, _, 1, 1, 0, S.World{t9, t1, t13, t3, t4, t4, 0, 0, 0, 0, 0, False{}}}} == t5 : S.St}; %Equal.sym(Array<S.Head>, t9, t19, new_is(S.Head, C.Places.near(rows, 20n), S.Head{0, 0})) : {S.St{t2, left, S.Stay{t6, t1, t11, 1, 1, 0, S.World{_, t1, t13, t3, t4, t4, 0, 0, 0, 0, 0, False{}}}} == t5 : S.St}; %Equal.sym(Array<S.Def>, t13, t15, new_is(S.Def, names, t8)) : {S.St{t2, left, S.Stay{t6, t1, t11, 1, 1, 0, S.World{t19, t1, _, t3, t4, t4, 0, 0, 0, 0, 0, False{}}}} == t5 : S.St}; %Equal.sym(Array<S.Same>, t3, Ar.arr(S.Same, t14), new_is(S.Same, C.Places.fixed(rows, 20n), t10)) : {S.St{t2, left, S.Stay{t6, t1, t11, 1, 1, 0, S.World{t19, t1, t15, _, t4, t4, 0, 0, 0, 0, 0, False{}}}} == t5 : S.St}; %Equal.sym(Array<U32>, t4, Ar.arr(U32, Ar.Fill(U32, 1n+names, 0)), new_is(U32, 1n+names, 0)) : {S.St{t2, left, S.Stay{t6, t1, t11, 1, 1, 0, S.World{t19, t1, t15, Ar.arr(S.Same, t14), _, _, 0, 0, 0, 0, 0, False{}}}} == t5 : S.St}; {==})) : Rr.Begun<rows, names, C.St.first(_)>
  {\{Run: w => m2 => t => e => ok => \{St.May.dead: el => pl => fd => Rr.Begun{w, m2, t, e, ok, St.May.dead{el}, pl, fd}; \{St.May.yes: ew => pl => fd => Rr.Begun{w, m2, t, e, ok, St.May.yes{(%Equal.sym(Mg.Rows, w, W6(), ew) : Rr.Firsts<Rr.N0(), _>; Rr.Firsts{ Mg.Is.a{B.Mask.of(0, 0, 19), S.Q1(), 0, 0, Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q1{})}, {==}, Mg.Rowed{Mg.In.there{Ent.zero(), Con{Ent.of3(), Con{Ent.leaf(), Con{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}}}}, Mg.In.there{Ent.of3(), Con{Ent.leaf(), Con{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}}}, Mg.In.there{Ent.leaf(), Con{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}}, Mg.In.there{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}, Mg.In.there{Ent.Q2(), Con{Ent.of(), Nil{}}, Mg.In.here{Nil{}, {==}}, {==}}, {==}}, {==}}, {==}}, {==}}, {==}, {==}, {==}, {==}}, Mg.Is.leaf{{==}, {==}, {==}, {==}}, {==}}, Mg.Is.a{B.Mask.of(0, 0, 19), S.Q2(), 0, 0, Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q2{})}, {==}, Mg.Rowed{Mg.In.there{Ent.zero(), Con{Ent.of3(), Con{Ent.leaf(), Con{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}}}}, Mg.In.there{Ent.of3(), Con{Ent.leaf(), Con{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}}}, Mg.In.there{Ent.leaf(), Con{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}}, Mg.In.there{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}, Mg.In.here{Con{Ent.of(), Nil{}}, {==}}, {==}}, {==}}, {==}}, {==}}, {==}, {==}, {==}, {==}}, Mg.Is.leaf{{==}, {==}, {==}, {==}}, {==}}, Mg.Is.labs{Th.Names.quans(), {==}, {==}, Mg.Labs.more{B.Mask.of(0, 0, 24), 1, S.Ref.leaf(24, 4), 0, [Mg.Names.get(Rr.N0(), 2), Mg.Names.get(Rr.N0(), 3)], Mg.In.there{Ent.zero(), Con{Ent.of3(), Con{Ent.leaf(), Con{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}}}}, Mg.In.here{Con{Ent.leaf(), Con{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}}}, {==}}, {==}}, {==}, {==}, {==}, Mg.Labs.more{B.Mask.of(0, 0, 24), 2, S.Ref.leaf(24, 3), 0, [Mg.Names.get(Rr.N0(), 3)], Mg.In.there{Ent.zero(), Con{Ent.of3(), Con{Ent.leaf(), Con{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}}}}, Mg.In.there{Ent.of3(), Con{Ent.leaf(), Con{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}}}, Mg.In.here{Con{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}}, {==}}, {==}}, {==}}, {==}, {==}, {==}, Mg.Labs.more{B.Mask.of(0, 0, 24), 3, 0, 0, [], Mg.In.there{Ent.zero(), Con{Ent.of3(), Con{Ent.leaf(), Con{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}}}}, Mg.In.there{Ent.of3(), Con{Ent.leaf(), Con{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}}}, Mg.In.there{Ent.leaf(), Con{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}}, Mg.In.here{Con{Ent.Q2(), Con{Ent.of(), Nil{}}}, {==}}, {==}}, {==}}, {==}}, {==}, {==}, {==}, Mg.Labs.none{{==}, {==}}, {==}}, {==}}, {==}}, {==}}, Mg.Is.ab{B.Mask.of(1, 0, 13), S.Lab.zero(), S.Lab.unit(), 0, Bk.Term.Lab{Mg.Names.get(Rr.N0(), 6)}, Bk.Term.Lab{Mg.Names.get(Rr.N0(), 4)}, {==}, Mg.Rowed{Mg.In.here{Con{Ent.of3(), Con{Ent.leaf(), Con{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}}}}, {==}}, {==}, {==}, {==}, {==}}, Mg.Is.leaf{{==}, {==}, {==}, {==}}, Mg.Is.leaf{{==}, {==}, {==}, {==}}, {==}, {==}}})}, pl, fd}; \{}}}; \{}} : @u2: Run<rows, names, C.St.first(t5), W6()> -> Rr.Begun<rows, names, C.St.first(t5)>}((+t2 = M0x(rows, book, names, left, Fill.fixed(rows), t14); -t4 = C.Mk.next((St.st(t2), 0), 19, 0, S.Q1(), 0); -t12 = C.Mk.next(t4, 19, 0, S.Q2(), 0); -t3 = C.Mk.next(C.Mk.next(t12, 24, 0, 3, 0), 24, 0, 2, S.Ref.leaf(24, 3)); next(rows, names, C.Mk.next(t3, 24, 0, 1, S.Ref.leaf(24, 4)), Con{Ent.of3(), Con{Ent.leaf(), Con{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}}}}, next(rows, names, t3, Con{Ent.leaf(), Con{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}}}, next(rows, names, C.Mk.next(t12, 24, 0, 3, 0), Con{Ent.of2(), Con{Ent.Q2(), Con{Ent.of(), Nil{}}}}, next(rows, names, t12, Con{Ent.Q2(), Con{Ent.of(), Nil{}}}, next(rows, names, t4, Con{Ent.of(), Nil{}}, next(rows, names, (St.st(t2), 0), Nil{}, Run{Nil{}, t2, 0, {==}, (+m = {M0(rows, book, names, left) : St.M}; +ms = mask_no(book, hb, hs); +fr = fill_full(S.Row, rows, t20); +zh = Ar.new_all(S.Head, h => {h == S.Head{0, 0} : S.Head}, book, S.Head{0, 0}, {==}); +zb = Ar.new_all(S.Head, h => {h == S.Head{0, 0} : S.Head}, C.Places.near(rows, 20n), S.Head{0, 0}, {==}); +zw = Ar.new_all(S.Weak, h => {h == t16 : S.Weak}, C.Places.fixed(rows, 21n), t16, {==}); +zs = Ar.new_all(S.Same, h => {h == t10 : S.Same}, C.Places.fixed(rows, 20n), t10, {==}); St.Ok{St.NamesOk{Nil{}, Nil{}, {==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Unit{}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}}, Mg.Ext.same{{==}}, rows, St.Room{hr, {==}}, fr, St.Rows.Held{Nil{}, {==}, Unit{}}, {==}, (%Equal.sym(U32, U32.shln(1, rows), U.U(P.Pow(rows)), shln_pow(rows)) : K.Yes(Nat.is_le(Nat.add(1n, U32.to_nat(U32.sub(_, 1))), P.Pow(rows))); Fz.fill_room.if(False{}, 1n, P.Pow(rows), K.lt.le(0n, P.Pow(rows), P.pow_pos(rows)), Sk.pow_fits(rows, hr))), Fz.heads_zero(False{}, Nil{}, 1, {==}, Ar.Fill(S.Head, book, S.Head{0, 0}), zh), (+z = {t16 : S.Weak}; +xs = Ar.Fill(S.Weak, 20n, z); +t18 = P.full_size(S.Weak, 20n, xs, fill_full(S.Weak, 20n, z)); St.Weaks{xs, xs, Equal.cong(Nat, Ar.Tree<S.Weak>, d => Ar.Fill(S.Weak, d, z), C.Places.fixed(rows, 21n), 21n, fixed_n(rows, 21n)), t18, t18, Fz.weaks_zero(Rr.N0(), Nil{}, Nil{}, 1, {==}, m, xs, Ar.new_all(S.Weak, h2 => {h2 == t16 : S.Weak}, 20n, z, {==})), Fz.factws_zero(Rr.N0(), Nil{}, Nil{}, xs, Ar.new_all(S.Weak, h2 => {h2 == t16 : S.Weak}, 20n, z, {==}))}), {==}, (%Equal.sym(Bool, U32.is_eq(t1, S.Mask.small()), False{}, ms) : K.Yes(Bool.or(Bool.not(_), St.Lt(1, 4294967290))); {==}), (%Equal.sym(Bool, U32.is_eq(t1, S.Mask.small()), False{}, ms) : K.Yes(Bool.or(Bool.not(_), False{})); {==}), St.Based.read{{==}, fr, {==}, zw, zs, zb, {==}, {==}, {==}, {==}}, St.WorldOk{Fz.heads_zero(False{}, Nil{}, 1, {==}, t7, zb), names, fill_full(S.Def, names, t8), hn, K.le.trans(26n, P.Pow(5n), P.Pow(names), {==}, Sk.pow_le(5n, names, h4)), defs0(P.Pow(names), Rr.N0(), Nil{}, Nil{}, Ar.Fill(S.Def, names, t8), Ar.new_all(S.Def, h => {h == t8 : S.Def}, names, t8, {==})), (+z2 = {t10 : S.Same}; +xs2 = Ar.Fill(S.Same, 19n, z2); +t17 = P.full_size(S.Same, 19n, xs2, fill_full(S.Same, 19n, z2)); St.Sames{xs2, xs2, (%fixed_n(rows, 20n) : {St.World.same(St.M.w(m)) == Ar.Fill(S.Same, _, z2) : Ar.Tree<S.Same>}; {==}), t17, t17, Fz.sames_zero(Rr.N0(), Nil{}, Nil{}, 1, {==}, m, xs2, Ar.new_all(S.Same, h3 => {h3 == t10 : S.Same}, 19n, z2, {==})), Fz.factss_zero(Rr.N0(), Nil{}, Nil{}, xs2, Ar.new_all(S.Same, h3 => {h3 == t10 : S.Same}, 19n, z2, {==})), St.Facts.off{{==}}}), {==}}}), St.May.yes{{==}}, Ar.new_all(S.Def, x => {Rr.Def.rule(x) == 0 : U32}, names, t8, {==}), fill_full(S.Def, names, t8)}, 19, 0, S.Q1(), 0, {==}, {==}, {==}, {==}, {==}), 19, 0, S.Q2(), 0, {==}, {==}, {==}, {==}, {==}), 24, 0, 3, 0, {==}, {==}, {==}, {==}, {==}), 24, 0, 2, S.Ref.leaf(24, 3), {==}, {==}, {==}, {==}, {==}), 24, 0, 1, S.Ref.leaf(24, 4), {==}, {==}, {==}, {==}, {==}), 13, 1, S.Lab.zero(), S.Lab.unit(), {==}, {==}, {==}, {==}, {==})))
