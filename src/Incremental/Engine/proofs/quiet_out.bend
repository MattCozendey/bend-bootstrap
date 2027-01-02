# The host: which homes go out
# ============================
#
# A home that does not go out (En.Step.homes) has no edit and is not odd. And no function
# that it can name has moved: none of its own, and none that is not hidden and whose users
# have the name of the home.

import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_order.bend as O
import ../../../Compiler/Wasm/Link/proofs/num_sorted.bend as S
import ../../../Compiler/Wasm/Link/proofs/num_func.bend as F
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./sets.bend as St
import ./turns.bend as Tn
import ./prog_looked.bend as Pl
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/word.bend as W
import ./prog_one.bend as Sprog_o
import ../../../Compiler/Spirv/Build/proofs/terms.bend as Te
import ./terms.bend as Te2

def Name() -> Data:
  List<&2, Word(8n)>

def Homes() -> Data:
  List<&2, Nt.Home>

# Moves
# -----

# whether the home i of the side s of the def k goes out for the moves m
def Has(m: En.Moves, +s: Nt.Side, +k: Name()) -> Bool:
  match m:
    case En.Moves{ks, hs}:
      Bool.or(Te2.has.names(ks, k), En.Homes.are_in(hs, Nt.Home.def{s, k}))

def Good(m: En.Moves) -> Data:
  match m:
    case En.Moves{ks, _}:
      St.Good(ks)

# whether the side s of k can name the function w of the home j
def Near(+j: Nt.Home, +w: Nat, +us: Tn.Users(), +s: Nt.Side, +k: Name()) -> Bool:
  Bool.or(En.Home.is_eq(j, Nt.Home.def{s, k}), Bool.and(Bool.not(Lk.Home.hides(j, w)), Sd.Names.has(En.Home.users(j, us), k)))

def or.case(a: Bool, -b: Bool, -G: Data, e: K.Yes(Bool.or(a, b)), f: K.Yes(a) -> G, g: K.Yes(b) -> G) -> G:
  match a:
    case True{}:
      f({==})
    case False{}:
      g(e)

def move.good(f: Lk.Func, +us: Tn.Users(), +m: En.Moves, g: Good(m)) -> Good(En.Func.move(f, us, m)):
  match f:
    case Lk.Func{_, +h, u, _, _, _, _, _}:
      {\{False: \{En.Moves: ks => _ => g2 => St.adds.good(En.Home.users(h, us), ks, g2); \{}}; \{True: \{En.Moves: _ => _ => g2 => g2; \{}}; \{}}} : @hidden2: Bool -> @m2: En.Moves -> @g2: Good(m2) -> Good(En.Moves.add(hidden2, h, us, m2))}(Lk.Home.hides(h, u), m, g)

def move.keep(f: Lk.Func, +us: Tn.Users(), +m: En.Moves, +s: Nt.Side, +k: Name(), e: K.Yes(Has(m, s, k))) -> K.Yes(Has(En.Func.move(f, us, m), s, k)):
  match f:
    case Lk.Func{_, +h, u, _, _, _, _, _}:
      +t1: Nt.Home = Nt.Home.def{s, k}
      {\{True: \{En.Moves: +ks => +hs => e2 => or.case(Te2.has.names(ks, k), En.Homes.are_in(hs, t1), K.Yes(Has(En.Moves{ks, Con{h, hs}}, s, k)), e2, a => Bo.or.l(Te2.has.names(ks, k), En.Homes.are_in(Con{h, hs}, t1), a), b => Bo.or.r(Te2.has.names(ks, k), En.Homes.are_in(Con{h, hs}, t1), Bo.or.r(En.Home.is_eq(h, t1), En.Homes.are_in(hs, t1), b))); \{}}; \{False: \{En.Moves: +ks => +hs => e2 => (+qs = En.Picked.adds(En.Home.users(h, us), ks); or.case(Te2.has.names(ks, k), En.Homes.are_in(hs, t1), K.Yes(Has(En.Moves{qs, Con{h, hs}}, s, k)), e2, a => Bo.or.l(Te2.has.names(qs, k), En.Homes.are_in(Con{h, hs}, t1), St.adds.keep(En.Home.users(h, us), ks, k, a)), b => Bo.or.r(Te2.has.names(qs, k), En.Homes.are_in(Con{h, hs}, t1), Bo.or.r(En.Home.is_eq(h, t1), En.Homes.are_in(hs, t1), b)))); \{}}; \{}}} : @hidden2: Bool -> @m2: En.Moves -> @e2: K.Yes(Has(m2, s, k)) -> K.Yes(Has(En.Moves.add(hidden2, h, us, m2), s, k))}(Lk.Home.hides(h, u), m, e)

def move.here(f: Lk.Func, +us: Tn.Users(), +m: En.Moves, +s: Nt.Side, +k: Name(), +g: Good(m), e: K.Yes(Near(F.H(f), F.U(f), us, s, k))) -> K.Yes(Has(En.Func.move(f, us, m), s, k)):
  match f:
    case Lk.Func{_, +h, u, _, _, _, _, _}:
      +t3 = En.Home.users(h, us)
      +t2: Nt.Home = Nt.Home.def{s, k}
      +t1 = En.Home.is_eq(h, t2)
      {\{True: \{En.Moves: +ks => +hs => g2 => e2 => (-t4 = K.Yes(Has(En.Moves{ks, Con{h, hs}}, s, k)); or.case(t1, False{}, t4, e2, a => Bo.or.r(Te2.has.names(ks, k), En.Homes.are_in(Con{h, hs}, t2), Bo.or.l(t1, En.Homes.are_in(hs, t2), a)), b => K.ff(t4, b))); \{}}; \{False: \{En.Moves: +ks => +hs => g2 => e2 => (+qs = En.Picked.adds(t3, ks); or.case(t1, Sd.Names.has(t3, k), K.Yes(Has(En.Moves{qs, Con{h, hs}}, s, k)), e2, a => Bo.or.r(Te2.has.names(qs, k), En.Homes.are_in(Con{h, hs}, t2), Bo.or.l(t1, En.Homes.are_in(hs, t2), a)), b => Bo.or.l(Te2.has.names(qs, k), En.Homes.are_in(Con{h, hs}, t2), St.adds.here(t3, ks, k, g2, b)))); \{}}; \{}}} : @hidden2: Bool -> @m2: En.Moves -> @+g2: Good(m2) -> @e2: K.Yes(Bool.or(t1, Bool.and(Bool.not(hidden2), Sd.Names.has(t3, k)))) -> K.Yes(Has(En.Moves.add(hidden2, h, us, m2), s, k))}(Lk.Home.hides(h, u), m, g, e)

def funcs.good(fs: List<&2, Lk.Func>, +us: Tn.Users(), +m: En.Moves, g: Good(m)) -> Good(En.Funcs.moves(fs, us, m)):
  match fs:
    case Nil{}:
      g
    case Con{+f, +rest}:
      funcs.good(rest, us, En.Func.move(f, us, m), move.good(f, us, m, g))

def funcs.keep(fs: List<&2, Lk.Func>, +us: Tn.Users(), +m: En.Moves, +s: Nt.Side, +k: Name(), e: K.Yes(Has(m, s, k))) -> K.Yes(Has(En.Funcs.moves(fs, us, m), s, k)):
  match fs:
    case Nil{}:
      e
    case Con{+f, +rest}:
      funcs.keep(rest, us, En.Func.move(f, us, m), s, k, move.keep(f, us, m, s, k, e))

def puts.keep(ps: List<&2, Lk.Put>, +us: Tn.Users(), +m: En.Moves, +s: Nt.Side, +k: Name(), e: K.Yes(Has(m, s, k))) -> K.Yes(Has(En.Puts.moves(ps, us, m), s, k)):
  match ps:
    case Nil{}:
      e
    case Con{Lk.Put{+f, _}, +rest}:
      puts.keep(rest, us, En.Func.move(f, us, m), s, k, move.keep(f, us, m, s, k, e))

# f is the function w of the home j
def near.eq(+f: Lk.Func, +j: Nt.Home, +w: Nat, +c: Ob.Body, +us: Tn.Users(), +s: Nt.Side, +k: Name(), n: K.Yes(Near(j, w, us, s, k)), +e: {Lk.Func.cmp(F.Fn(j, w, c), f) == EQ{} : Cmp}) -> K.Yes(Near(F.H(f), F.U(f), us, s, k)):
  %F.same.h(F.Fn(j, w, c), f, e) : K.Yes(Near(_, F.U(f), us, s, k))
  %F.same.u(F.Fn(j, w, c), f, e) : K.Yes(Near(j, _, us, s, k))
  n

# FACT: a home that can name a function that is cut goes out
def funcs.in(fs: List<&2, Lk.Func>, +us: Tn.Users(), +m: En.Moves, +s: Nt.Side, +k: Name(), +j: Nt.Home, +w: Nat, +c: Ob.Body, +g: Good(m), +n: K.Yes(Near(j, w, us, s, k)), i: K.Yes(Maybe.is_some(&2, Lk.Func, E.In(fs, F.Fn(j, w, c))))) -> K.Yes(Has(En.Funcs.moves(fs, us, m), s, k)):
  match fs:
    case Nil{}:
      K.ff(K.Yes(Has(m, s, k)), i)
    case Con{+f, +rest}:
      +m2 = En.Func.move(f, us, m)
      -t1 = K.Yes(Has(En.Funcs.moves(rest, us, m2), s, k))
      {\{Some: _ => _ => e2 => a2 => b2 => a2({==}); \{None: \{EQ: e2 => a2 => b2 => b2({==}); \{LT: e2 => a2 => b2 => K.ff(t1, e2); \{GT: e2 => a2 => b2 => K.ff(t1, e2); \{}}}}; \{}}} : @m3: Maybe<&2, Lk.Func> -> @c2: Cmp -> @e2: K.Yes(Maybe.is_some(&2, Lk.Func, E.First(Lk.Func, m3, S.At(Lk.Func, c2, Some{f}, None{})))) -> @a2: (K.Yes(Maybe.is_some(&2, Lk.Func, m3)) -> t1) -> @b2: ({c2 == EQ{} : Cmp} -> t1) -> t1}(E.In(rest, F.Fn(j, w, c)), Lk.Func.cmp(F.Fn(j, w, c), f), i, a => funcs.in(rest, us, m2, s, k, j, w, c, move.good(f, us, m, g), n, a), b => funcs.keep(rest, us, m2, s, k, move.here(f, us, m, s, k, g, near.eq(f, j, w, c, us, s, k, n, b))))

def last.case(m: Maybe<&2, U32>, b: Bool, +i: U32, -G: Data, e: K.Yes(Maybe.is_some(&2, U32, E.First(U32, m, Me.At(b, i)))), a: K.Yes(Maybe.is_some(&2, U32, m)) -> G, h: K.Yes(b) -> G) -> G:
  match m b:
    case Some{_} _:
      a({==})
    case None{} True{}:
      h({==})
    case None{} False{}:
      K.ff(G, e)

# FACT: and one that can name a function with a new number
def puts.in(ps: List<&2, Lk.Put>, +us: Tn.Users(), +m: En.Moves, +s: Nt.Side, +k: Name(), +j: Nt.Home, +w: Nat, +c: Ob.Body, +g: Good(m), +n: K.Yes(Near(j, w, us, s, k)), i: K.Yes(Maybe.is_some(&2, U32, Me.Last(ps, F.Fn(j, w, c))))) -> K.Yes(Has(En.Puts.moves(ps, us, m), s, k)):
  match ps:
    case Nil{}:
      K.ff(K.Yes(Has(m, s, k)), i)
    case Con{Lk.Put{+f, +x}, +rest}:
      +m2 = En.Func.move(f, us, m)
      last.case(Me.Last(rest, F.Fn(j, w, c)), Cmp.is_eq(Lk.Func.cmp(F.Fn(j, w, c), f)), x, K.Yes(Has(En.Puts.moves(rest, us, m2), s, k)), i,
        a => puts.in(rest, us, m2, s, k, j, w, c, move.good(f, us, m, g), n, a),
        b => puts.keep(rest, us, m2, s, k, move.here(f, us, m, s, k, g, near.eq(f, j, w, c, us, s, k, n, W.is_eq.cmp(Lk.Func.cmp(F.Fn(j, w, c), f), b)))))

# What the choice says of a home that stays
# -----------------------------------------

def in.l(xs: Homes(), +ys: Homes(), +h: Nt.Home, e: K.Yes(En.Homes.are_in(xs, h))) -> K.Yes(En.Homes.are_in(Te.append.of2(xs, ys), h)):
  match xs:
    case Nil{}:
      K.ff(K.Yes(En.Homes.are_in(ys, h)), e)
    case Con{+i, +rest}:
      -t1 = Te.append.of2(rest, ys)
      or.case(En.Home.is_eq(i, h), En.Homes.are_in(rest, h), K.Yes(En.Homes.are_in(Con{i, t1}, h)), e,
        a => Bo.or.l(En.Home.is_eq(i, h), En.Homes.are_in(t1, h), a),
        b => Bo.or.r(En.Home.is_eq(i, h), En.Homes.are_in(t1, h), in.l(rest, ys, h, b)))

def in.r(xs: Homes(), +ys: Homes(), +h: Nt.Home, e: K.Yes(En.Homes.are_in(ys, h))) -> K.Yes(En.Homes.are_in(Te.append.of2(xs, ys), h)):
  match xs:
    case Nil{}:
      e
    case Con{+i, +rest}:
      Bo.or.r(En.Home.is_eq(i, h), En.Homes.are_in(Te.append.of2(rest, ys), h), in.r(rest, ys, h, e))

def homes.in(m: En.Moves, +r: Homes(), +s: Nt.Side, +k: Name(), e: K.Yes(Bool.or(Has(m, s, k), En.Homes.are_in(r, Nt.Home.def{s, k})))) -> K.Yes(En.Homes.are_in(En.Moves.homes(m, r), Nt.Home.def{s, k})):
  match m:
    case En.Moves{+ks, +hs}:
      +t1 = Te2.has.names(ks, k)
      +h = {Nt.Home.def{s, k} : Nt.Home}
      +js = Te.append.of2(hs, r)
      -t2 = En.Homes.are_in(js, h)
      Pl.once.has(En.Names.homes(En.Picked.names(ks), js), h, {==}, Pl.names.homes(En.Picked.names(ks), js, s, k,
        or.case(Has(m, s, k), En.Homes.are_in(r, h), K.Yes(Bool.or(t1, t2)), e,
          a => or.case(t1, En.Homes.are_in(hs, h), K.Yes(Bool.or(t1, t2)), a,
            x => Bo.or.l(t1, t2, x),
            y => Bo.or.r(t1, t2, in.l(hs, r, h, y))),
          b => Bo.or.r(t1, t2, in.r(hs, r, h, b)))))

def edits.keep(es: List<&2, Lk.Edit>, +r: Homes(), +h: Nt.Home, e: K.Yes(En.Homes.are_in(r, h))) -> K.Yes(En.Homes.are_in(En.Edits.homes(es, r), h)):
  match es:
    case Nil{}:
      e
    case Con{Lk.Edit{+i, _, _}, +rest}:
      edits.keep(rest, Con{i, r}, h, Bo.or.r(En.Home.is_eq(i, h), En.Homes.are_in(r, h), e))

def edits.in(es: List<&2, Lk.Edit>, +r: Homes(), +h: Nt.Home, e: K.Yes(Maybe.is_some(&2, Lk.Edit, E.Edited(es, h)))) -> K.Yes(En.Homes.are_in(En.Edits.homes(es, r), h)):
  match es:
    case Nil{}:
      K.ff(K.Yes(En.Homes.are_in(r, h)), e)
    case Con{Lk.Edit{+i, +o, +p}, +rest}:
      By.bool.of(Cmp.is_eq(Lk.Home.cmp(h, i)), b => @e2: K.Yes(Maybe.is_some(&2, Lk.Edit, E.Edited.if(b, Lk.Edit{i, o, p}, E.Edited(rest, h)))) -> K.Yes(En.Homes.are_in(En.Edits.homes(rest, Con{i, r}), h)), eb => e2 => edits.keep(rest, Con{i, r}, h, Bo.or.l(En.Home.is_eq(i, h), En.Homes.are_in(r, h), (%O.eq.cmp(h, i, eb) : K.Yes(En.Home.is_eq(_, h)); Sprog_o.home.same(h)))), eb => e2 => edits.in(rest, Con{i, r}, h, e2))(e)

def none.of(-A: Data, m: Maybe<&2, A>, h: K.No(Maybe.is_some(&2, A, m))) -> {m == None{} : Maybe<&2, A>}:
  match m:
    case None{}:
      {==}
    case Some{_}:
      K.ft({m == None{} : Maybe<&2, A>}, h)

# a home that is there and is not there
def clash(-hs: Homes(), -h: Nt.Home, a: K.Yes(En.Homes.are_in(hs, h)), n: K.No(En.Homes.are_in(hs, h))) -> K.No(True{}):
  %a : K.No(_)
  n

# the homes that go out when no label has another number. ps, fs: the new numbers and the cuts
def Out(+es: List<&2, Lk.Edit>, +ps: List<&2, Lk.Put>, +us: Tn.Users(), +os: Homes()) -> Homes():
  En.Moves.homes(En.Puts.moves(ps, us, En.Funcs.moves(Lk.Edits.cuts(es), us, En.Moves{En.Picked.empty(), Nil{}})), En.Edits.homes(es, os))

def start.good() -> Good(En.Moves{En.Picked.empty(), Nil{}}):
  St.good.empty()

# FACT: a function that it can name was not cut
def quiet.cut(+es: List<&2, Lk.Edit>, +ps: List<&2, Lk.Put>, +us: Tn.Users(), +os: Homes(), +s: Nt.Side, +k: Name(), n: K.No(En.Homes.are_in(Out(es, ps, us, os), Nt.Home.def{s, k})), +j: Nt.Home, +w: Nat, +c: Ob.Body, +a: K.Yes(Near(j, w, us, s, k))) ->
  {E.in.cuts(es, j, w, c) == None{} : E.One()}:
  +h = {Nt.Home.def{s, k} : Nt.Home}
  +m0 = {En.Moves{En.Picked.empty(), Nil{}} : En.Moves}
  +m1 = En.Funcs.moves(Lk.Edits.cuts(es), us, m0)
  +m = En.Puts.moves(ps, us, m1)
  none.of(Lk.Func, E.in.cuts(es, j, w, c), E.not.by(Maybe.is_some(&2, Lk.Func, E.in.cuts(es, j, w, c)), e => clash(Out(es, ps, us, os), h, homes.in(m, En.Edits.homes(es, os), s, k, Bo.or.l(Has(m, s, k), En.Homes.are_in(En.Edits.homes(es, os), h), puts.keep(ps, us, m1, s, k, funcs.in(Lk.Edits.cuts(es), us, m0, s, k, j, w, c, start.good(), a, e)))), n)))

# FACT: and it got no new number
def quiet.put(+es: List<&2, Lk.Edit>, +ps: List<&2, Lk.Put>, +us: Tn.Users(), +os: Homes(), +s: Nt.Side, +k: Name(), n: K.No(En.Homes.are_in(Out(es, ps, us, os), Nt.Home.def{s, k})), +j: Nt.Home, +w: Nat, +c: Ob.Body, +a: K.Yes(Near(j, w, us, s, k))) ->
  {Me.Last(ps, F.Fn(j, w, c)) == None{} : Maybe<&2, U32>}:
  +h = {Nt.Home.def{s, k} : Nt.Home}
  +m0 = {En.Moves{En.Picked.empty(), Nil{}} : En.Moves}
  +m1 = En.Funcs.moves(Lk.Edits.cuts(es), us, m0)
  +m = En.Puts.moves(ps, us, m1)
  none.of(U32, Me.Last(ps, F.Fn(j, w, c)), E.not.by(Maybe.is_some(&2, U32, Me.Last(ps, F.Fn(j, w, c))), e => clash(Out(es, ps, us, os), h, homes.in(m, En.Edits.homes(es, os), s, k, Bo.or.l(Has(m, s, k), En.Homes.are_in(En.Edits.homes(es, os), h), puts.in(ps, us, m1, s, k, j, w, c, funcs.good(Lk.Edits.cuts(es), us, m0, start.good()), a, e))), n)))
