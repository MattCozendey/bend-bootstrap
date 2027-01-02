# The host: the numbers of a program
# ==================================
#
# The parts of a program follow each other from 0 on, so each number has one slot. A free
# number has no function (not.free), and the slot of a function is at the number that the
# linker finds for it (parts.where).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Shared/proofs/nat.bend as T
import ../../../Compiler/Wasm/Link/proofs/num_func.bend as F
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Wasm/Link/proofs/num_state.bend as St
import ../../../Compiler/Wasm/Link/proofs/num_cells.bend as C
import ../../../Compiler/Wasm/Link/proofs/num_slots.bend as N
import ../../../Compiler/Wasm/Link/proofs/num_parts.bend as P
import ../../../Compiler/Wasm/Link/proofs/num_at.bend as Pl
import ../../../Compiler/Wasm/Link/proofs/num_rel.bend as Re
import ../../../Compiler/Wasm/Link/proofs/num_sorted.bend as So
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_tree.bend as R
import ../../../Compiler/Wasm/Link/proofs/num_known.bend as Kn
import ../../../Compiler/Wasm/Link/proofs/num_whole.bend as W
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as Nu
import ./host_looks.bend as L
import ./host_sent.bend as S
import ./host_fns.bend as Fn
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/sums.bend as Su
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/arith.bend as A
import ../../../Shared/proofs/bools.bend as Bo

def Ns() -> Data:
  List<&2, Nb.Slot>

def At(ns: Ns(), k: Nat) -> Maybe<&2, Nb.Slot>:
  List.get(&2, Nb.Slot, ns, k)

# x is the number of one of the t slots ns, which is s. n: the number of the first one
def Spot(+x: U32, +n: Nat, +t: Nat, +ns: Ns(), +s: Nb.Slot) -> Data:
  Sigma<&2, &2, Nat, k => K.P2({x == Su.U(Nat.add(n, k)) : U32}, K.P2(K.Yes(Nat.is_lt(k, t)), {At(ns, k) == Some{s} : Maybe<&2, Nb.Slot>}))>

def spot.skip(-x: U32, +n: Nat, -t: Nat, -ns: Ns(), -s: Nb.Slot, -s0: Nb.Slot, h: Spot(x, 1n+n, t, ns, s)) -> Spot(x, n, 1n+t, Con{s0, ns}, s):
  match h:
    case Tuple{+k, Tuple{e, w}}:
      (1n+k, ((%Equal.sym(Nat, Nat.add(n, 1n+k), 1n+Nat.add(n, k), K.add.succ(n, k)) : {x == Su.U(_) : U32}; e), w))

def slots.free(ss: L.Slots(), +n: Nat, +r: Ns(), +x: U32, h: K.Yes(S.Frees(ss, Su.U(n), x))) -> Spot(x, n, N.Len(ss), Nb.Slots.of(ss, r), Nb.Slot.empty{}):
  match ss:
    case Nil{}:
      K.ff(Spot(x, n, 0n, r, Nb.Slot.empty{}), h)
    case Con{Lk.Slot.free{}, +rest}:
      By.bool.of(U32.is_eq(x, Su.U(n)), b2 => @h2: K.Yes(Bool.or(b2, S.Frees(rest, Su.U(1n+n), x))) -> Spot(x, n, 1n+N.Len(rest), Con{Nb.Slot.empty{}, Nb.Slots.of(rest, r)}, Nb.Slot.empty{}), eb => h2 => (0n, ((%Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {x == Su.U(_) : U32}; Q.eq.of(x, Su.U(n), eb)), ({==}, {==}))), eb => h2 => spot.skip(x, n, N.Len(rest), Nb.Slots.of(rest, r), Nb.Slot.empty{}, Nb.Slot.empty{}, slots.free(rest, 1n+n, r, x, h2)))(h)
    case Con{Lk.Slot.fn{Lk.Func{_, +h0, +u, _, _, _, _, +b}}, +rest}:
      spot.skip(x, n, N.Len(rest), Nb.Slots.of(rest, r), Nb.Slot.empty{}, Nb.Slot.fn{h0, u, b}, slots.free(rest, 1n+n, r, x, h))

def spot.more(-x: U32, -n: Nat, +t: Nat, +u: Nat, -ns: Ns(), -s: Nb.Slot, h: Spot(x, n, t, ns, s)) -> Spot(x, n, Nat.add(t, u), ns, s):
  match h:
    case Tuple{+k, Tuple{e, Tuple{lt, g}}}:
      (k, (e, (K.lt.le.lt(k, t, Nat.add(t, u), lt, K.le.add(t, u)), g)))

def spot.past(+x: U32, +n: Nat, +ss: L.Slots(), +u: Nat, +r: Ns(), +s: Nb.Slot, h: Spot(x, Nat.add(n, N.Len(ss)), u, r, s)) -> Spot(x, n, Nat.add(N.Len(ss), u), Nb.Slots.of(ss, r), s):
  match h:
    case Tuple{+k, Tuple{e, Tuple{lt, g}}}:
      +m = N.Len(ss)
      (Nat.add(m, k), ((%K.add.assoc(n, m, k) : {x == Su.U(_) : U32}; e), ((%Equal.sym(Cmp, Nat.cmp(Nat.add(m, k), Nat.add(m, u)), Nat.cmp(k, u), T.cmp.add(m, k, u)) : K.Yes(Cmp.is_lt(_)); lt),
        (%g : {At(Nb.Slots.of(ss, r), Nat.add(m, k)) == _ : Maybe<&2, Nb.Slot>}; Pl.of.get(ss, r, k)))))

def parts.free(ps: L.Parts(), +n: Nat, +x: U32, +p: Lk.Part, i: L.In(ps, p), c: P.Chain(ps, n), +h: K.Yes(S.Part.frees(p, x))) -> Spot(x, n, P.Total(ps), Nb.Parts.slots(ps), Nb.Slot.empty{}):
  match ps i:
    case Nil{} +e:
      K.ff(Spot(x, n, 0n, ps, Nb.Slot.empty{}), e)
    case Con{Lk.Part{+j, +y, +ss}, +rest} Inl{e}:
      (ey, _) = c
      +g = {(%ey : K.Yes(S.Frees(ss, _, x)); (%Equal.sym(Lk.Part, Lk.Part{j, y, ss}, p, e) : K.Yes(S.Part.frees(_, x)); h)) : K.Yes(S.Frees(ss, Su.U(n), x))}
      spot.more(x, n, N.Len(ss), P.Total(rest), Nb.Slots.of(ss, Nb.Parts.slots(rest)), Nb.Slot.empty{}, slots.free(ss, n, Nb.Parts.slots(rest), x, g))
    case Con{Lk.Part{_, _, +ss}, +rest} Inr{k}:
      (_, c2) = c
      spot.past(x, n, ss, P.Total(rest), Nb.Parts.slots(rest), Nb.Slot.empty{}, parts.free(rest, Nat.add(n, N.Len(ss)), x, p, k, c2, h))

# The slot of a function
# ----------------------

def Fun(+h: Nt.Home, +u: Nat, +b: Ob.Body) -> Maybe<&2, Nb.Slot>:
  Some{Nb.Slot.fn{h, u, b}}

def Slot.h(m: Maybe<&2, Nb.Slot>) -> Nt.Home:
  match m:
    case Some{Nb.Slot.fn{h, _, _}}:
      h
    case _:
      Nt.Home.rt{}

def Slot.u(m: Maybe<&2, Nb.Slot>) -> Nat:
  match m:
    case Some{Nb.Slot.fn{_, u, _}}:
      u
    case _:
      0n

def Slot.b(m: Maybe<&2, Nb.Slot>) -> Ob.Body:
  match m:
    case Some{Nb.Slot.fn{_, _, b}}:
      b
    case _:
      Ob.Body.filler()

def Slot.is_fn(m: Maybe<&2, Nb.Slot>) -> Bool:
  match m:
    case Some{Nb.Slot.fn{_, _, _}}:
      True{}
    case _:
      False{}

# no function is at a free slot, and none after the last one
def empty.not(-G: Type, -h: Nt.Home, -u: Nat, -b: Ob.Body, e: {Some{Nb.Slot.empty{}} == Some{Nb.Slot.fn{h, u, b}} : Maybe<&2, Nb.Slot>}) -> G:
  K.ff(G, (%e : {Slot.is_fn(Some{Nb.Slot.empty{}}) == Slot.is_fn(_) : Bool}; {==}))

def none.not(-G: Type, -h: Nt.Home, -u: Nat, -b: Ob.Body, e: {None{} == Some{Nb.Slot.fn{h, u, b}} : Maybe<&2, Nb.Slot>}) -> G:
  K.ff(G, (%e : {Slot.is_fn(None{}) == Slot.is_fn(_) : Bool}; {==}))

# the function f, which is u of h, is z = Fn(h, u, c) in the order
def nil.at(k: Nat) -> {None{} == At(Nil{}, k) : Maybe<&2, Nb.Slot>}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def is.same(f: Lk.Func, +h: Nt.Home, +u: Nat, +b: Ob.Body, +c: Ob.Body, o: F.Own(f), e: {Some{Nb.Slot.of(Lk.Slot.fn{f})} == Some{Nb.Slot.fn{h, u, b}} : Maybe<&2, Nb.Slot>}) -> K.Yes(St.Slot.is(Lk.Slot.fn{f}, F.Fn(h, u, c))):
  match f:
    case Lk.Func{+x, +i, +v, +a, +ds, +m, +w, +d}:
      +e0 = e
      +q = {Equal.cong(Maybe<&2, Nb.Slot>, Nt.Home, s => Slot.h(s), Some{Nb.Slot.fn{i, v, d}}, Some{Nb.Slot.fn{h, u, b}}, e0) : {i == h : Nt.Home}}
      +p = {Equal.cong(Maybe<&2, Nb.Slot>, Nat, s => Slot.u(s), Some{Nb.Slot.fn{i, v, d}}, Some{Nb.Slot.fn{h, u, b}}, e0) : {v == u : Nat}}
      %Equal.sym(Lk.Func, f, F.Fn(i, v, d), o) : K.Yes(Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, c), _)))
      %q : K.Yes(Cmp.is_eq(Lk.Func.cmp(F.Fn(_, u, c), F.Fn(i, v, d))))
      %p : K.Yes(Cmp.is_eq(Lk.Func.cmp(F.Fn(i, _, c), F.Fn(i, v, d))))
      %Equal.sym(Cmp, Lk.Func.cmp(F.Fn(i, v, c), F.Fn(i, v, d)), EQ{}, F.fn.refl(i, v, c, d)) : K.Yes(Cmp.is_eq(_))
      {==}

# a function that is there is there once or more
def slots.some(ss: L.Slots(), k: Nat, +r: Ns(), +h: Nt.Home, +u: Nat, +b: Ob.Body, +c: Ob.Body, o: N.Owned(ss), lt: K.Yes(Nat.is_lt(k, N.Len(ss))), g: {At(Nb.Slots.of(ss, r), k) == Fun(h, u, b) : Maybe<&2, Nb.Slot>}) -> K.Yes(Nat.is_le(1n, C.Slots.times(ss, F.Fn(h, u, c)))):
  match ss k:
    case Nil{} +j:
      K.lt.zero(K.Yes(Nat.is_le(1n, 0n)), j, lt)
    case Con{Lk.Slot.free{}, +rest} 0n:
      empty.not(K.Yes(Nat.is_le(1n, C.Slots.times(rest, F.Fn(h, u, c)))), h, u, b, g)
    case Con{Lk.Slot.fn{+f}, +rest} 0n:
      (a, _) = o
      By.bool(St.Slot.is(Lk.Slot.fn{f}, F.Fn(h, u, c)), b3 => @h2: K.Yes(b3) -> K.Yes(Nat.is_le(1n, Sd.Nat.inc_if(b3, C.Slots.times(rest, F.Fn(h, u, c))))), h2 => K.le.of_zero(C.Slots.times(rest, F.Fn(h, u, c))), h2 => K.ff(K.Yes(Nat.is_le(1n, C.Slots.times(rest, F.Fn(h, u, c)))), h2))(is.same(f, h, u, b, c, a, g))
    case Con{+s, +rest} 1n++j:
      (_, o2) = o
      By.bool(St.Slot.is(s, F.Fn(h, u, c)), b2 => K.Yes(Nat.is_le(1n, Sd.Nat.inc_if(b2, C.Slots.times(rest, F.Fn(h, u, c))))), K.le.of_zero(C.Slots.times(rest, F.Fn(h, u, c))), slots.some(rest, j, r, h, u, b, c, o2, lt, g))

# not twice
def twice.not(-G: Type, b: Bool, +n: Nat, h: K.Yes(Nat.is_le(Sd.Nat.inc_if(b, n), 1n)), g: K.Yes(Nat.is_le(1n, n)), e: K.Yes(b)) -> G:
  match b n:
    case True{} 0n:
      K.ff(G, g)
    case True{} 1n+_:
      K.ff(G, h)
    case False{} _:
      K.ff(G, e)

# FACT: a function that is there once has the number of its slot
def slots.where(ss: L.Slots(), k: Nat, +n: Nat, +r: Ns(), +h: Nt.Home, +u: Nat, +b: Ob.Body, +c: Ob.Body, o: N.Owned(ss), +le: K.Yes(Nat.is_le(C.Slots.times(ss, F.Fn(h, u, c)), 1n)), +lt: K.Yes(Nat.is_lt(k, N.Len(ss))), +g: {At(Nb.Slots.of(ss, r), k) == Fun(h, u, b) : Maybe<&2, Nb.Slot>}) ->
  {St.Slots.where(ss, Su.U(n), F.Fn(h, u, c)) == Some{Su.U(Nat.add(n, k))} : Maybe<&2, U32>}:
  match ss k:
    case Nil{} +j:
      K.lt.zero({None{} == Some{Su.U(Nat.add(n, j))} : Maybe<&2, U32>}, j, lt)
    case Con{Lk.Slot.free{}, +rest} 0n:
      empty.not({St.Slots.where(rest, Su.U(1n+n), F.Fn(h, u, c)) == Some{Su.U(Nat.add(n, 0n))} : Maybe<&2, U32>}, h, u, b, g)
    case Con{Lk.Slot.fn{+f}, +rest} 0n:
      (a, _) = o
      %Equal.sym(Bool, St.Slot.is(Lk.Slot.fn{f}, F.Fn(h, u, c)), True{}, is.same(f, h, u, b, c, a, g)) : {St.Where.if(_, Su.U(n), St.Slots.where(rest, Su.U(1n+n), F.Fn(h, u, c))) == Some{Su.U(Nat.add(n, 0n))} : Maybe<&2, U32>}
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {Some{Su.U(n)} == Some{Su.U(_)} : Maybe<&2, U32>}
      {==}
    case Con{+s, +rest} 1n++j:
      (_, +o2) = o
      -t1 = St.Slots.where(rest, Su.U(1n+n), F.Fn(h, u, c))
      By.bool(St.Slot.is(s, F.Fn(h, u, c)), b2 => @h2: K.Yes(Nat.is_le(Sd.Nat.inc_if(b2, C.Slots.times(rest, F.Fn(h, u, c))), 1n)) -> {St.Where.if(b2, Su.U(n), t1) == Some{Su.U(Nat.add(n, 1n+j))} : Maybe<&2, U32>}, h2 => twice.not({Some{Su.U(n)} == Some{Su.U(Nat.add(n, 1n+j))} : Maybe<&2, U32>}, True{}, C.Slots.times(rest, F.Fn(h, u, c)), h2, slots.some(rest, j, r, h, u, b, c, o2, lt, g), {==}), h2 => (%Equal.sym(Nat, Nat.add(n, 1n+j), 1n+Nat.add(n, j), K.add.succ(n, j)) : {t1 == Some{Su.U(_)} : Maybe<&2, U32>}; slots.where(rest, j, 1n+n, r, h, u, b, c, o2, h2, lt, g)))(le)

# Parts
# -----

# a number of the slots of ss and those of r after them: k of ss, or j of r
def cut(b: Bool, +k: Nat, +m: Nat, e: {Nat.is_lt(k, m) == b : Bool}) -> Either<&2, &2, K.Yes(Nat.is_lt(k, m)), {Nat.add(m, Nat.sub(k, m)) == k : Nat}>:
  match b:
    case True{}:
      Inl{e}
    case False{}:
      Inr{K.le.sub(m, k, K.lt.not(k, m, e))}

def past.get(+ss: L.Slots(), +r: Ns(), +k: Nat, +h: Nt.Home, +u: Nat, +b: Ob.Body, e: {Nat.add(N.Len(ss), Nat.sub(k, N.Len(ss))) == k : Nat}, g: {At(Nb.Slots.of(ss, r), k) == Fun(h, u, b) : Maybe<&2, Nb.Slot>}) -> {At(r, Nat.sub(k, N.Len(ss))) == Fun(h, u, b) : Maybe<&2, Nb.Slot>}:
  %Pl.of.get(ss, r, Nat.sub(k, N.Len(ss))) : {_ == Fun(h, u, b) : Maybe<&2, Nb.Slot>}
  (%Equal.sym(Nat, Nat.add(N.Len(ss), Nat.sub(k, N.Len(ss))), k, e) : {At(Nb.Slots.of(ss, r), _) == Fun(h, u, b) : Maybe<&2, Nb.Slot>}; g)

def le.more(+a: Nat, +b: Nat, h: K.Yes(Nat.is_le(1n, b))) -> K.Yes(Nat.is_le(1n, Nat.add(a, b))):
  %K.add.comm(b, a) : K.Yes(Nat.is_le(1n, _))
  K.le.trans(1n, b, Nat.add(b, a), h, K.le.add(b, a))

def parts.some(ps: L.Parts(), +k: Nat, +h: Nt.Home, +u: Nat, +b: Ob.Body, +c: Ob.Body, o: P.Owned(ps), g: {At(Nb.Parts.slots(ps), k) == Fun(h, u, b) : Maybe<&2, Nb.Slot>}) -> K.Yes(Nat.is_le(1n, Pl.Times(ps, F.Fn(h, u, c)))):
  match ps:
    case Nil{}:
      none.not(K.Yes(Nat.is_le(1n, 0n)), h, u, b, (%nil.at(k) : {_ == Fun(h, u, b) : Maybe<&2, Nb.Slot>}; g))
    case Con{Lk.Part{_, _, +ss}, +rest}:
      (o1, o2) = o
      {\{Inl: lt => K.le.trans(1n, C.Slots.times(ss, F.Fn(h, u, c)), Nat.add(C.Slots.times(ss, F.Fn(h, u, c)), Pl.Times(rest, F.Fn(h, u, c))), slots.some(ss, k, Nb.Parts.slots(rest), h, u, b, c, o1, lt, g), K.le.add(C.Slots.times(ss, F.Fn(h, u, c)), Pl.Times(rest, F.Fn(h, u, c)))); \{Inr: e => le.more(C.Slots.times(ss, F.Fn(h, u, c)), Pl.Times(rest, F.Fn(h, u, c)), parts.some(rest, Nat.sub(k, N.Len(ss)), h, u, b, c, o2, past.get(ss, Nb.Parts.slots(rest), k, h, u, b, e, g))); \{}}} : @d2: Either<&2, &2, K.Yes(Nat.is_lt(k, N.Len(ss))), {Nat.add(N.Len(ss), Nat.sub(k, N.Len(ss))) == k : Nat}> -> K.Yes(Nat.is_le(1n, Nat.add(C.Slots.times(ss, F.Fn(h, u, c)), Pl.Times(rest, F.Fn(h, u, c)))))}(cut(Nat.is_lt(k, N.Len(ss)), k, N.Len(ss), {==}))

def sum.zero(a: Nat, +b: Nat, h: K.Yes(Nat.is_le(Nat.add(a, b), 1n)), g: K.Yes(Nat.is_le(1n, b))) -> {a == 0n : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n++p 0n:
      K.ff({1n+p == 0n : Nat}, g)
    case 1n++p 1n++q:
      K.ff({1n+p == 0n : Nat}, (%K.add.succ(p, q) : K.Yes(Nat.is_le(1n+_, 1n)); h))

def first.none(-w: Maybe<&2, U32>, +v: Maybe<&2, U32>, e: {w == None{} : Maybe<&2, U32>}) -> {E.First(U32, w, v) == v : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, w, None{}, e) : {E.First(U32, _, v) == v : Maybe<&2, U32>}
  {==}

# FACT: the same for parts that follow each other from the number n on
def parts.where(ps: L.Parts(), +n: Nat, +k: Nat, +h: Nt.Home, +u: Nat, +b: Ob.Body, +c: Ob.Body, ch: P.Chain(ps, n), o: P.Owned(ps), +le: K.Yes(Nat.is_le(Pl.Times(ps, F.Fn(h, u, c)), 1n)), +g: {At(Nb.Parts.slots(ps), k) == Fun(h, u, b) : Maybe<&2, Nb.Slot>}) ->
  {St.Parts.where(ps, F.Fn(h, u, c)) == Some{Su.U(Nat.add(n, k))} : Maybe<&2, U32>}:
  match ps:
    case Nil{}:
      none.not({None{} == Some{Su.U(Nat.add(n, k))} : Maybe<&2, U32>}, h, u, b, (%nil.at(k) : {_ == Fun(h, u, b) : Maybe<&2, Nb.Slot>}; g))
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      (e, c2) = ch
      (o1, +o2) = o
      -t5 = Nat.add(Nat.add(n, N.Len(ss)), Nat.sub(k, N.Len(ss)))
      -t4 = Nat.add(N.Len(ss), Nat.sub(k, N.Len(ss)))
      -t3 = Su.U(Nat.add(n, k))
      -t2 = St.Slots.where(ss, Su.U(n), F.Fn(h, u, c))
      +t1 = St.Parts.where(rest, F.Fn(h, u, c))
      %Equal.sym(U32, i, Su.U(n), e) : {E.First(U32, St.Slots.where(ss, _, F.Fn(h, u, c)), t1) == Some{t3} : Maybe<&2, U32>}
      {\{Inl: lt => (%Equal.sym(Maybe<&2, U32>, t2, Some{t3}, slots.where(ss, k, n, Nb.Parts.slots(rest), h, u, b, c, o1, K.le.trans(C.Slots.times(ss, F.Fn(h, u, c)), Nat.add(C.Slots.times(ss, F.Fn(h, u, c)), Pl.Times(rest, F.Fn(h, u, c))), 1n, K.le.add(C.Slots.times(ss, F.Fn(h, u, c)), Pl.Times(rest, F.Fn(h, u, c))), le), lt, g)) : {E.First(U32, _, t1) == Some{t3} : Maybe<&2, U32>}; {==}); \{Inr: +e2 => (+g2 = {past.get(ss, Nb.Parts.slots(rest), k, h, u, b, e2, g) : {At(Nb.Parts.slots(rest), Nat.sub(k, N.Len(ss))) == Fun(h, u, b) : Maybe<&2, Nb.Slot>}}; (%Equal.trans(Maybe<&2, U32>, t1, Some{Su.U(t5)}, Some{t3}, parts.where(rest, Nat.add(n, N.Len(ss)), Nat.sub(k, N.Len(ss)), h, u, b, c, c2, o2, A.le.back(C.Slots.times(ss, F.Fn(h, u, c)), Pl.Times(rest, F.Fn(h, u, c)), 1n, le), g2), (%Equal.sym(Nat, t5, Nat.add(n, t4), K.add.assoc(n, N.Len(ss), Nat.sub(k, N.Len(ss)))) : {Some{Su.U(_)} == Some{t3} : Maybe<&2, U32>}; %Equal.sym(Nat, t4, k, e2) : {Some{Su.U(Nat.add(n, _))} == Some{t3} : Maybe<&2, U32>}; {==})) : {E.First(U32, t2, t1) == _ : Maybe<&2, U32>}; first.none(t2, t1, Re.at.none(ss, Su.U(n), F.Fn(h, u, c), sum.zero(C.Slots.times(ss, F.Fn(h, u, c)), Pl.Times(rest, F.Fn(h, u, c)), le, parts.some(rest, Nat.sub(k, N.Len(ss)), h, u, b, c, o2, g2)))))); \{}}} : @d2: Either<&2, &2, K.Yes(Nat.is_lt(k, N.Len(ss))), {t4 == k : Nat}> -> {E.First(U32, t2, t1) == Some{t3} : Maybe<&2, U32>}}(cut(Nat.is_lt(k, N.Len(ss)), k, N.Len(ss), {==}))

# What is at a number
# -------------------

# f is a function of the homes g
def Mine(+g: G.Reg(), +f: Lk.Func) -> Data:
  K.P2(F.Own(f), {St.Fun(g, F.H(f), F.U(f)) == Some{f} : E.One()})

def fns.mine(fs: R.Fns(), -deep: Nat, -g: G.Reg(), -b: U32, -p: Nat, h: So.All(Lk.Func, fs, f => St.Its(deep, g, b, p, f))) -> So.All(Lk.Func, fs, f => Mine(g, f)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+f, +rest}:
      (a, r) = h
      ({\{Tuple: a2 => \{Tuple: _ => c => (a2, c); \{}}; \{}} : @h2: St.Its(deep, g, b, p, f) -> Mine(g, f)}(a), fns.mine(rest, deep, g, b, p, r))

def tree.mine(d: Nat, t: Lk.Pages, +n: Nat, +a: Nat, +z: Nat, +y: Lk.Layout, +deep: Nat, +b: U32, -g: G.Reg(), good: R.Good(d, n, a, y, deep, t), sound: St.Sound(d, deep, g, b, z, t)) -> Kn.Tree.All(d, t, f => Mine(g, f)):
  match d t:
    case 0n +t0:
      (_, h) = sound
      Kn.leaf.all(n, t0, U32.from_nat(a), y, deep, f => Mine(g, f), good, fns.mine(Lk.Pages.funcs(t0), deep, g, b, z, h))
    case 1n++e Lk.Pages.none{}:
      Unit{}
    case 1n++e Lk.Pages.page{+s, +q}:
      (e1, _) = good
      K.ft(Kn.Tree.All(1n+e, t, f => Mine(g, f)), (%e1 : {Kn.Pages.is_page(t) == Kn.Pages.is_page(_) : Bool}; {==}))
    case 1n++e Lk.Pages.node{+s, +lo, +hi}:
      (_, (gl, gh)) = good
      (sl, sh) = sound
      (tree.mine(e, lo, n, a, z, y, deep, b, g, gl, sl), tree.mine(e, hi, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, R.Two(e)), Nat.add(z, R.Two(e)), y, deep, b, g, gh, sh))

# a function that p holds of is u of h, with the body b
def Holds(-p: Lk.Func -> Data, +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  Sigma<&2, &2, Lk.Func, f => K.P2(p(f), K.P2({F.H(f) == h : Nt.Home}, K.P2({F.U(f) == u : Nat}, {F.B(f) == b : Ob.Body})))>

def slots.holds(ss: L.Slots(), k: Nat, +r: Ns(), -p: Lk.Func -> Data, +h: Nt.Home, +u: Nat, +b: Ob.Body, a: C.Slots.All(ss, p), lt: K.Yes(Nat.is_lt(k, N.Len(ss))), g: {At(Nb.Slots.of(ss, r), k) == Fun(h, u, b) : Maybe<&2, Nb.Slot>}) -> Holds(p, h, u, b):
  match ss k:
    case Nil{} +j:
      K.lt.zero(Holds(p, h, u, b), j, lt)
    case Con{Lk.Slot.free{}, _} 0n:
      empty.not(Holds(p, h, u, b), h, u, b, g)
    case Con{Lk.Slot.fn{+f}, _} 0n:
      (a1, _) = a
      {\{Lk.Func: x => +i => +v => y => ds => m => w => +d => a3 => e2 => (+e0 = e2; (Lk.Func{x, i, v, y, ds, m, w, d}, (a3, (Equal.cong(Maybe<&2, Nb.Slot>, Nt.Home, s => Slot.h(s), Some{Nb.Slot.fn{i, v, d}}, Some{Nb.Slot.fn{h, u, b}}, e0), (Equal.cong(Maybe<&2, Nb.Slot>, Nat, s => Slot.u(s), Some{Nb.Slot.fn{i, v, d}}, Some{Nb.Slot.fn{h, u, b}}, e0), (%e0 : {Slot.b(Some{Nb.Slot.fn{i, v, d}}) == Slot.b(_) : Ob.Body}; {==})))))); \{}} : @f2: Lk.Func -> @a3: p(f2) -> @e2: {Some{Nb.Slot.of(Lk.Slot.fn{f2})} == Some{Nb.Slot.fn{h, u, b}} : Maybe<&2, Nb.Slot>} -> Holds(p, h, u, b)}(f, a1, g)
    case Con{_, +rest} 1n++j:
      (_, a2) = a
      slots.holds(rest, j, r, p, h, u, b, a2, lt, g)

def parts.holds(ps: L.Parts(), +k: Nat, -p: Lk.Func -> Data, +h: Nt.Home, +u: Nat, +b: Ob.Body, a: Kn.Parts.All(ps, p), g: {At(Nb.Parts.slots(ps), k) == Fun(h, u, b) : Maybe<&2, Nb.Slot>}) -> Holds(p, h, u, b):
  match ps:
    case Nil{}:
      none.not(Holds(p, h, u, b), h, u, b, (%nil.at(k) : {_ == Fun(h, u, b) : Maybe<&2, Nb.Slot>}; g))
    case Con{Lk.Part{_, _, +ss}, +rest}:
      (a1, a2) = a
      {\{Inl: lt => slots.holds(ss, k, Nb.Parts.slots(rest), p, h, u, b, a1, lt, g); \{Inr: e => parts.holds(rest, Nat.sub(k, N.Len(ss)), p, h, u, b, a2, past.get(ss, Nb.Parts.slots(rest), k, h, u, b, e, g)); \{}}} : @d2: Either<&2, &2, K.Yes(Nat.is_lt(k, N.Len(ss))), {Nat.add(N.Len(ss), Nat.sub(k, N.Len(ss))) == k : Nat}> -> Holds(p, h, u, b)}(cut(Nat.is_lt(k, N.Len(ss)), k, N.Len(ss), {==}))

# the home h has the function u, which is b
def Has(+g: G.Reg(), +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  Sigma<&2, &2, Ob.Obj, o => K.P2({G.Get(g, h) == Some{o} : G.Obj()}, {Fn.At(Lk.Obj.bodies(o), u) == Some{b} : Maybe<&2, Ob.Body>})>

def mine.has(+g: G.Reg(), -h: Nt.Home, -u: Nat, -b: Ob.Body, h0: Holds(f => Mine(g, f), h, u, b)) -> Has(g, h, u, b):
  match h0:
    case Tuple{+f, Tuple{Tuple{_, e}, Tuple{eh, Tuple{eu, eb}}}}:
      %eh : Has(g, _, u, b)
      %eu : Has(g, F.H(f), _, b)
      %eb : Has(g, F.H(f), F.U(f), _)
      {\{Some: +o => em2 => e2 => (o, (em2, Kn.its.get(Fn.At(Lk.Obj.bodies(o), F.U(f)), F.H(f), F.U(f), f, e2))); \{None: em2 => e2 => Kn.some.no(Has(g, F.H(f), F.U(f), F.B(f)), Lk.Func, f, e2); \{}}} : @m2: G.Obj() -> @em2: {G.Get(g, F.H(f)) == m2 : G.Obj()} -> @e2: {E.Of(m2, F.H(f), F.U(f)) == Some{f} : E.One()} -> Has(g, F.H(f), F.U(f), F.B(f))}(G.Get(g, F.H(f)), {==}, e)

# The runtime
# -----------

def free.slot(m: Nat, j: Nat, +r: Ns(), lt: K.Yes(Nat.is_lt(j, N.Len(Lk.Slots.free(m, Nil{}))))) -> {At(Nb.Slots.of(Lk.Slots.free(m, Nil{}), r), j) == Some{Nb.Slot.empty{}} : Maybe<&2, Nb.Slot>}:
  match m j:
    case 0n +i:
      K.lt.zero({At(r, i) == Some{Nb.Slot.empty{}} : Maybe<&2, Nb.Slot>}, i, lt)
    case 1n++p 0n:
      {==}
    case 1n++p 1n++i:
      free.slot(p, i, r, lt)

# the slots of the runtime with the functions bs from the number n on, and m free ones
def Row(bs: Fn.Bodies(), +n: Nat, m: Nat) -> L.Slots():
  Lk.Funcs.slots(F.Fns.of(bs, Nt.Home.rt{}, n, Nil{}), Lk.Slots.free(m, Nil{}))

def Runs(+bs: Fn.Bodies(), +n: Nat, +k: Nat, +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  K.P2({Nt.Home.rt{} == h : Nt.Home}, K.P2({Nat.add(n, k) == u : Nat}, {Fn.At(bs, k) == Some{b} : Maybe<&2, Ob.Body>}))

# FACT: a function in the part of the runtime has its own number
def runs.at(bs: Fn.Bodies(), k: Nat, +n: Nat, +m: Nat, +r: Ns(), +h: Nt.Home, +u: Nat, +b: Ob.Body, lt: K.Yes(Nat.is_lt(k, N.Len(Row(bs, n, m)))), g: {At(Nb.Slots.of(Row(bs, n, m), r), k) == Fun(h, u, b) : Maybe<&2, Nb.Slot>}) -> Runs(bs, n, k, h, u, b):
  match bs k:
    case Nil{} +j:
      empty.not(Runs(bs, n, j, h, u, b), h, u, b, (%free.slot(m, j, r, lt) : {_ == Fun(h, u, b) : Maybe<&2, Nb.Slot>}; g))
    case Con{+b0, _} 0n:
      +g0 = g
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : K.P2({Nt.Home.rt{} == h : Nt.Home}, K.P2({_ == u : Nat}, {Some{b0} == Some{b} : Maybe<&2, Ob.Body>}))
      (Equal.cong(Maybe<&2, Nb.Slot>, Nt.Home, s => Slot.h(s), Some{Nb.Slot.fn{Nt.Home.rt{}, n, b0}}, Some{Nb.Slot.fn{h, u, b}}, g0),
        (Equal.cong(Maybe<&2, Nb.Slot>, Nat, s => Slot.u(s), Some{Nb.Slot.fn{Nt.Home.rt{}, n, b0}}, Some{Nb.Slot.fn{h, u, b}}, g0),
          (%g0 : {Some{b0} == Some{Slot.b(_)} : Maybe<&2, Ob.Body>}; {==})))
    case Con{_, +rest} 1n++j:
      %Equal.sym(Nat, Nat.add(n, 1n+j), 1n+Nat.add(n, j), K.add.succ(n, j)) : K.P2({Nt.Home.rt{} == h : Nt.Home}, K.P2({_ == u : Nat}, {Fn.At(rest, j) == Some{b} : Maybe<&2, Ob.Body>}))
      runs.at(rest, j, 1n+n, m, r, h, u, b, lt, g)

# Free slots
# ----------

def slots.frees(ss: L.Slots(), k: Nat, +n: Nat, +r: Ns(), lt: K.Yes(Nat.is_lt(k, N.Len(ss))), g: {At(Nb.Slots.of(ss, r), k) == Some{Nb.Slot.empty{}} : Maybe<&2, Nb.Slot>}) -> K.Yes(S.Frees(ss, Su.U(n), Su.U(Nat.add(n, k)))):
  match ss k:
    case Nil{} +j:
      K.lt.zero(K.Yes(False{}), j, lt)
    case Con{Lk.Slot.free{}, +rest} 0n:
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : K.Yes(Bool.or(U32.is_eq(Su.U(_), Su.U(n)), S.Frees(rest, Su.U(1n+n), Su.U(_))))
      %Equal.sym(Bool, U32.is_eq(Su.U(n), Su.U(n)), True{}, Q.eq.same(Su.U(n))) : K.Yes(Bool.or(_, S.Frees(rest, Su.U(1n+n), Su.U(n))))
      {==}
    case Con{Lk.Slot.fn{Lk.Func{_, +i, +v, _, _, _, _, +d}}, +rest} 0n:
      empty.not(K.Yes(S.Frees(rest, Su.U(1n+n), Su.U(Nat.add(n, 0n)))), i, v, d, Equal.sym(Maybe<&2, Nb.Slot>, Some{Nb.Slot.fn{i, v, d}}, Some{Nb.Slot.empty{}}, g))
    case Con{+s, +rest} 1n++j:
      Bo.or.r(S.Slot.frees(s, Su.U(n), Su.U(Nat.add(n, 1n+j))), S.Frees(rest, Su.U(1n+n), Su.U(Nat.add(n, 1n+j))), (%Equal.sym(Nat, Nat.add(n, 1n+j), 1n+Nat.add(n, j), K.add.succ(n, j)) : K.Yes(S.Frees(rest, Su.U(1n+n), Su.U(_))); slots.frees(rest, j, 1n+n, r, lt, g)))

# x is a free number of a part of ps
def FreeIn(+ps: L.Parts(), +x: U32) -> Data:
  S.WasFree(ps, x)

# FACT: a slot without a function has a free number
def parts.frees(ps: L.Parts(), +n: Nat, +k: Nat, ch: P.Chain(ps, n), +g: {At(Nb.Parts.slots(ps), k) == Some{Nb.Slot.empty{}} : Maybe<&2, Nb.Slot>}) -> FreeIn(ps, Su.U(Nat.add(n, k))):
  match ps:
    case Nil{}:
      K.none.some(Nb.Slot, FreeIn(ps, Su.U(Nat.add(n, k))), Nb.Slot.empty{}, (%nil.at(k) : {_ == Some{Nb.Slot.empty{}} : Maybe<&2, Nb.Slot>}; g))
    case Con{Lk.Part{+j, +i, +ss}, +rest}:
      (e, c2) = ch
      -t2 = FreeIn(Con{Lk.Part{j, i, ss}, rest}, Su.U(Nat.add(n, k)))
      +t1 = Nb.Parts.slots(rest)
      {\{Inl: lt => (Lk.Part{j, i, ss}, (Inl{{==}}, (%Equal.sym(U32, i, Su.U(n), e) : K.Yes(S.Frees(ss, _, Su.U(Nat.add(n, k)))); slots.frees(ss, k, n, t1, lt, g)))); \{Inr: +e3 => (+m = Nat.sub(k, N.Len(ss)); -t3 = At(Nb.Slots.of(ss, t1), Nat.add(N.Len(ss), m)); +q3 = {Equal.trans(Maybe<&2, Nb.Slot>, At(t1, m), t3, Some{Nb.Slot.empty{}}, Equal.sym(Maybe<&2, Nb.Slot>, t3, At(t1, m), Pl.of.get(ss, t1, m)), (%Equal.sym(Nat, Nat.add(N.Len(ss), m), k, e3) : {At(Nb.Slots.of(ss, t1), _) == Some{Nb.Slot.empty{}} : Maybe<&2, Nb.Slot>}; g)) : {At(t1, m) == Some{Nb.Slot.empty{}} : Maybe<&2, Nb.Slot>}}; {\{Tuple: q2 => \{Tuple: i2 => e2 => (q2, (Inr{i2}, e2)); \{}}; \{}} : @h2: FreeIn(rest, Su.U(Nat.add(n, k))) -> t2}((%e3 : FreeIn(rest, Su.U(Nat.add(n, _))); (%K.add.assoc(n, N.Len(ss), m) : FreeIn(rest, Su.U(_)); parts.frees(rest, Nat.add(n, N.Len(ss)), Nat.sub(k, N.Len(ss)), c2, q3))))); \{}}} : @d2: Either<&2, &2, K.Yes(Nat.is_lt(k, N.Len(ss))), {Nat.add(N.Len(ss), Nat.sub(k, N.Len(ss))) == k : Nat}> -> t2}(cut(Nat.is_lt(k, N.Len(ss)), k, N.Len(ss), {==}))

# each of qs is one of ps
def Subs(qs: L.Parts(), +ps: L.Parts()) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{+q, rest}:
      K.P2(L.In(ps, q), Subs(rest, ps))

def subs.more(qs: L.Parts(), +ps: L.Parts(), +p: Lk.Part, h: Subs(qs, ps)) -> Subs(qs, Con{p, ps}):
  match qs:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      (a, b) = h
      (Inr{a}, subs.more(rest, ps, p, b))

def subs.refl(ps: L.Parts()) -> Subs(ps, ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{+p, +rest}:
      (Inl{{==}}, subs.more(rest, rest, p, subs.refl(rest)))

def not.free.all(qs: L.Parts(), +ps: L.Parts(), +x: U32, +h: Nt.Home, +u: Nat, +b: Ob.Body, s: Subs(qs, ps), +c: P.Chain(ps, 0n), +fits: K.Yes(Nu.fits(32n, P.Total(ps))), +g: {At(Nb.Parts.slots(ps), U32.to_nat(x)) == Fun(h, u, b) : Maybe<&2, Nb.Slot>}) -> S.NotFree(qs, x):
  match qs:
    case Nil{}:
      Unit{}
    case Con{+q, +rest}:
      (i, r) = s
      -t1 = Nb.Parts.slots(ps)
      (By.bool.of(S.Part.frees(q, x), b2 => K.No(b2), eb => empty.not(K.No(True{}), h, u, b, (%{{\{Tuple: +k => \{Tuple: e => \{Tuple: lt => g2 => (%Equal.sym(U32, x, Su.U(k), e) : {At(t1, U32.to_nat(_)) == Some{Nb.Slot.empty{}} : Maybe<&2, Nb.Slot>}; %Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), k, U321.to.from(k, Nu.fits.le(32n, k, P.Total(ps), K.lt.weak(k, P.Total(ps), lt), fits))) : {At(t1, _) == Some{Nb.Slot.empty{}} : Maybe<&2, Nb.Slot>}; g2); \{}}; \{}}; \{}} : @h2: Spot(x, 0n, P.Total(ps), t1, Nb.Slot.empty{}) -> {At(t1, U32.to_nat(x)) == Some{Nb.Slot.empty{}} : Maybe<&2, Nb.Slot>}}(parts.free(ps, 0n, x, q, i, c, eb)) : {At(t1, U32.to_nat(x)) == Some{Nb.Slot.empty{}} : Maybe<&2, Nb.Slot>}} : {_ == Fun(h, u, b) : Maybe<&2, Nb.Slot>}; g)), eb => {==}), not.free.all(rest, ps, x, h, u, b, r, c, fits, g))
