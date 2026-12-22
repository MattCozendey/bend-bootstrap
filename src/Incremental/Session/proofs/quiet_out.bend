# The host: which homes go out
# ============================
#
# A home that does not go out (En.Step.homes) has no edit and is not odd. And no function
# that it can name has moved: none of its own, and none that is not hidden and whose users
# have the name of the home.

import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Object/impl.bend as Ob
import ../../../Compiler/Link/impl.bend as Lk
import ../../../Compiler/Link/proofs/num_order.bend as O
import ../../../Compiler/Link/proofs/num_sorted.bend as S
import ../../../Compiler/Link/proofs/num_func.bend as F
import ../../../Compiler/Link/proofs/num_edit.bend as E
import ../../../Compiler/Link/proofs/num_mem.bend as Me
import ../../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as En
import ./sets.bend as St
import ./turns.bend as Tn
import ./prog_looked.bend as Pl

def Name() -> Data:
  List<&2, Word(8n)>

def Homes() -> Data:
  List<&2, Nt.Home>

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# Moves
# -----

# whether the home i of the side s of the def k goes out for the moves m
def Has(m: En.Moves, +s: Nt.Side, +k: Name()) -> Bool:
  match m:
    case En.Moves{ks, hs}:
      Bool.or(En.Names.has(En.Picked.names(ks), k), En.Homes.are_in(hs, Nt.Home.def{s, k}))

def Good(m: En.Moves) -> Data:
  match m:
    case En.Moves{ks, _}:
      St.Good(ks)

# whether the side s of k can name the function w of the home j
def Near(+j: Nt.Home, +w: Nat, +us: Tn.Users(), +s: Nt.Side, +k: Name()) -> Bool:
  Bool.or(En.Home.is_eq(j, Nt.Home.def{s, k}), Bool.and(Bool.not(Lk.Home.hides(j, w)), En.Names.has(En.Home.users(j, us), k)))

def or.case(a: Bool, -b: Bool, -G: Data, e: T(Bool.or(a, b)), f: T(a) -> G, g: T(b) -> G) -> G:
  match a:
    case True{}:
      f({==})
    case False{}:
      g(e)

def add.good(hidden: Bool, +j: Nt.Home, +us: Tn.Users(), m: En.Moves, g: Good(m)) -> Good(En.Moves.add(hidden, j, us, m)):
  match hidden m:
    case False{} En.Moves{+ks, _}:
      St.adds.good(En.Home.users(j, us), ks, g)
    case True{} En.Moves{_, _}:
      g

def add.keep(hidden: Bool, +j: Nt.Home, +us: Tn.Users(), m: En.Moves, +s: Nt.Side, +k: Name(), e: T(Has(m, s, k))) -> T(Has(En.Moves.add(hidden, j, us, m), s, k)):
  match hidden m:
    case True{} En.Moves{+ks, +hs}:
      or.case(En.Names.has(En.Picked.names(ks), k), En.Homes.are_in(hs, Nt.Home.def{s, k}), T(Has(En.Moves{ks, Con{j, hs}}, s, k)), e,
        a => St.or.l(En.Names.has(En.Picked.names(ks), k), En.Homes.are_in(Con{j, hs}, Nt.Home.def{s, k}), a),
        b => St.or.r(En.Names.has(En.Picked.names(ks), k), En.Homes.are_in(Con{j, hs}, Nt.Home.def{s, k}), St.or.r(En.Home.is_eq(j, Nt.Home.def{s, k}), En.Homes.are_in(hs, Nt.Home.def{s, k}), b)))
    case False{} En.Moves{+ks, +hs}:
      +qs = En.Picked.adds(En.Home.users(j, us), ks)
      or.case(En.Names.has(En.Picked.names(ks), k), En.Homes.are_in(hs, Nt.Home.def{s, k}), T(Has(En.Moves{qs, Con{j, hs}}, s, k)), e,
        a => St.or.l(En.Names.has(En.Picked.names(qs), k), En.Homes.are_in(Con{j, hs}, Nt.Home.def{s, k}), St.adds.keep(En.Home.users(j, us), ks, k, a)),
        b => St.or.r(En.Names.has(En.Picked.names(qs), k), En.Homes.are_in(Con{j, hs}, Nt.Home.def{s, k}), St.or.r(En.Home.is_eq(j, Nt.Home.def{s, k}), En.Homes.are_in(hs, Nt.Home.def{s, k}), b)))

def add.here(hidden: Bool, +j: Nt.Home, +us: Tn.Users(), m: En.Moves, +s: Nt.Side, +k: Name(), +g: Good(m), e: T(Bool.or(En.Home.is_eq(j, Nt.Home.def{s, k}), Bool.and(Bool.not(hidden), En.Names.has(En.Home.users(j, us), k))))) -> T(Has(En.Moves.add(hidden, j, us, m), s, k)):
  match hidden m:
    case True{} En.Moves{+ks, +hs}:
      or.case(En.Home.is_eq(j, Nt.Home.def{s, k}), False{}, T(Has(En.Moves{ks, Con{j, hs}}, s, k)), e,
        a => St.or.r(En.Names.has(En.Picked.names(ks), k), En.Homes.are_in(Con{j, hs}, Nt.Home.def{s, k}), St.or.l(En.Home.is_eq(j, Nt.Home.def{s, k}), En.Homes.are_in(hs, Nt.Home.def{s, k}), a)),
        b => K.ff(T(Has(En.Moves{ks, Con{j, hs}}, s, k)), b))
    case False{} En.Moves{+ks, +hs}:
      +qs = En.Picked.adds(En.Home.users(j, us), ks)
      or.case(En.Home.is_eq(j, Nt.Home.def{s, k}), En.Names.has(En.Home.users(j, us), k), T(Has(En.Moves{qs, Con{j, hs}}, s, k)), e,
        a => St.or.r(En.Names.has(En.Picked.names(qs), k), En.Homes.are_in(Con{j, hs}, Nt.Home.def{s, k}), St.or.l(En.Home.is_eq(j, Nt.Home.def{s, k}), En.Homes.are_in(hs, Nt.Home.def{s, k}), a)),
        b => St.or.l(En.Names.has(En.Picked.names(qs), k), En.Homes.are_in(Con{j, hs}, Nt.Home.def{s, k}), St.adds.here(En.Home.users(j, us), ks, k, g, b)))

def move.good(f: Lk.Func, +us: Tn.Users(), +m: En.Moves, g: Good(m)) -> Good(En.Func.move(f, us, m)):
  match f:
    case Lk.Func{_, +h, u, _, _, _, _, _}:
      add.good(Lk.Home.hides(h, u), h, us, m, g)

def move.keep(f: Lk.Func, +us: Tn.Users(), +m: En.Moves, +s: Nt.Side, +k: Name(), e: T(Has(m, s, k))) -> T(Has(En.Func.move(f, us, m), s, k)):
  match f:
    case Lk.Func{_, +h, u, _, _, _, _, _}:
      add.keep(Lk.Home.hides(h, u), h, us, m, s, k, e)

def move.here(f: Lk.Func, +us: Tn.Users(), +m: En.Moves, +s: Nt.Side, +k: Name(), +g: Good(m), e: T(Near(F.H(f), F.U(f), us, s, k))) -> T(Has(En.Func.move(f, us, m), s, k)):
  match f:
    case Lk.Func{_, +h, u, _, _, _, _, _}:
      add.here(Lk.Home.hides(h, u), h, us, m, s, k, g, e)

def funcs.good(fs: List<&2, Lk.Func>, +us: Tn.Users(), +m: En.Moves, g: Good(m)) -> Good(En.Funcs.moves(fs, us, m)):
  match fs:
    case Nil{}:
      g
    case Con{+f, +rest}:
      funcs.good(rest, us, En.Func.move(f, us, m), move.good(f, us, m, g))

def funcs.keep(fs: List<&2, Lk.Func>, +us: Tn.Users(), +m: En.Moves, +s: Nt.Side, +k: Name(), e: T(Has(m, s, k))) -> T(Has(En.Funcs.moves(fs, us, m), s, k)):
  match fs:
    case Nil{}:
      e
    case Con{+f, +rest}:
      funcs.keep(rest, us, En.Func.move(f, us, m), s, k, move.keep(f, us, m, s, k, e))

def puts.good(ps: List<&2, Lk.Put>, +us: Tn.Users(), +m: En.Moves, g: Good(m)) -> Good(En.Puts.moves(ps, us, m)):
  match ps:
    case Nil{}:
      g
    case Con{Lk.Put{+f, _}, +rest}:
      puts.good(rest, us, En.Func.move(f, us, m), move.good(f, us, m, g))

def puts.keep(ps: List<&2, Lk.Put>, +us: Tn.Users(), +m: En.Moves, +s: Nt.Side, +k: Name(), e: T(Has(m, s, k))) -> T(Has(En.Puts.moves(ps, us, m), s, k)):
  match ps:
    case Nil{}:
      e
    case Con{Lk.Put{+f, _}, +rest}:
      puts.keep(rest, us, En.Func.move(f, us, m), s, k, move.keep(f, us, m, s, k, e))

# A function that is among the cuts or the puts
# ---------------------------------------------

# m: what one finds in the rest; c: how the function compares with the first one, f
def some.case(-A: Data, m: Maybe<&2, A>, c: Cmp, +f: A, -G: Data, e: T(Maybe.is_some(&2, A, E.First(A, m, S.At(A, c, Some{f}, None{})))), a: T(Maybe.is_some(&2, A, m)) -> G, b: {c == EQ{} : Cmp} -> G) -> G:
  match m c:
    case Some{_} _:
      a({==})
    case None{} EQ{}:
      b({==})
    case None{} LT{}:
      K.ff(G, e)
    case None{} GT{}:
      K.ff(G, e)

# f is the function w of the home j
def near.eq(+f: Lk.Func, +j: Nt.Home, +w: Nat, +c: Ob.Body, +us: Tn.Users(), +s: Nt.Side, +k: Name(), n: T(Near(j, w, us, s, k)), +e: {Lk.Func.cmp(F.Fn(j, w, c), f) == EQ{} : Cmp}) -> T(Near(F.H(f), F.U(f), us, s, k)):
  %F.same.h(F.Fn(j, w, c), f, e) : T(Near(_, F.U(f), us, s, k))
  %F.same.u(F.Fn(j, w, c), f, e) : T(Near(j, _, us, s, k))
  n

# FACT: a home that can name a function that is cut goes out
def funcs.in(fs: List<&2, Lk.Func>, +us: Tn.Users(), +m: En.Moves, +s: Nt.Side, +k: Name(), +j: Nt.Home, +w: Nat, +c: Ob.Body, +g: Good(m), +n: T(Near(j, w, us, s, k)), i: T(Maybe.is_some(&2, Lk.Func, E.In(fs, F.Fn(j, w, c))))) -> T(Has(En.Funcs.moves(fs, us, m), s, k)):
  match fs:
    case Nil{}:
      K.ff(T(Has(m, s, k)), i)
    case Con{+f, +rest}:
      +m2 = En.Func.move(f, us, m)
      some.case(Lk.Func, E.In(rest, F.Fn(j, w, c)), Lk.Func.cmp(F.Fn(j, w, c), f), f, T(Has(En.Funcs.moves(rest, us, m2), s, k)), i,
        a => funcs.in(rest, us, m2, s, k, j, w, c, move.good(f, us, m, g), n, a),
        b => funcs.keep(rest, us, m2, s, k, move.here(f, us, m, s, k, g, near.eq(f, j, w, c, us, s, k, n, b))))

def last.case(m: Maybe<&2, U32>, b: Bool, +i: U32, -G: Data, e: T(Maybe.is_some(&2, U32, E.First(U32, m, Me.At(b, i)))), a: T(Maybe.is_some(&2, U32, m)) -> G, h: T(b) -> G) -> G:
  match m b:
    case Some{_} _:
      a({==})
    case None{} True{}:
      h({==})
    case None{} False{}:
      K.ff(G, e)

# FACT: and one that can name a function with a new number
def puts.in(ps: List<&2, Lk.Put>, +us: Tn.Users(), +m: En.Moves, +s: Nt.Side, +k: Name(), +j: Nt.Home, +w: Nat, +c: Ob.Body, +g: Good(m), +n: T(Near(j, w, us, s, k)), i: T(Maybe.is_some(&2, U32, Me.Last(ps, F.Fn(j, w, c))))) -> T(Has(En.Puts.moves(ps, us, m), s, k)):
  match ps:
    case Nil{}:
      K.ff(T(Has(m, s, k)), i)
    case Con{Lk.Put{+f, +x}, +rest}:
      +m2 = En.Func.move(f, us, m)
      last.case(Me.Last(rest, F.Fn(j, w, c)), Cmp.is_eq(Lk.Func.cmp(F.Fn(j, w, c), f)), x, T(Has(En.Puts.moves(rest, us, m2), s, k)), i,
        a => puts.in(rest, us, m2, s, k, j, w, c, move.good(f, us, m, g), n, a),
        b => puts.keep(rest, us, m2, s, k, move.here(f, us, m, s, k, g, near.eq(f, j, w, c, us, s, k, n, E.is.eq(Lk.Func.cmp(F.Fn(j, w, c), f), b)))))

# What the choice says of a home that stays
# -----------------------------------------

def in.l(xs: Homes(), +ys: Homes(), +h: Nt.Home, e: T(En.Homes.are_in(xs, h))) -> T(En.Homes.are_in(List.append(&2, Nt.Home, xs, ys), h)):
  match xs:
    case Nil{}:
      K.ff(T(En.Homes.are_in(ys, h)), e)
    case Con{+i, +rest}:
      or.case(En.Home.is_eq(i, h), En.Homes.are_in(rest, h), T(En.Homes.are_in(Con{i, List.append(&2, Nt.Home, rest, ys)}, h)), e,
        a => St.or.l(En.Home.is_eq(i, h), En.Homes.are_in(List.append(&2, Nt.Home, rest, ys), h), a),
        b => St.or.r(En.Home.is_eq(i, h), En.Homes.are_in(List.append(&2, Nt.Home, rest, ys), h), in.l(rest, ys, h, b)))

def in.r(xs: Homes(), +ys: Homes(), +h: Nt.Home, e: T(En.Homes.are_in(ys, h))) -> T(En.Homes.are_in(List.append(&2, Nt.Home, xs, ys), h)):
  match xs:
    case Nil{}:
      e
    case Con{+i, +rest}:
      St.or.r(En.Home.is_eq(i, h), En.Homes.are_in(List.append(&2, Nt.Home, rest, ys), h), in.r(rest, ys, h, e))

def homes.in(m: En.Moves, +r: Homes(), +s: Nt.Side, +k: Name(), e: T(Bool.or(Has(m, s, k), En.Homes.are_in(r, Nt.Home.def{s, k})))) -> T(En.Homes.are_in(En.Moves.homes(m, r), Nt.Home.def{s, k})):
  match m:
    case En.Moves{+ks, +hs}:
      +h = {Nt.Home.def{s, k} : Nt.Home}
      +js = List.append(&2, Nt.Home, hs, r)
      Pl.once.has(En.Names.homes(En.Picked.names(ks), js), h, {==}, Pl.names.homes(En.Picked.names(ks), js, s, k,
        or.case(Has(En.Moves{ks, hs}, s, k), En.Homes.are_in(r, h), T(Bool.or(En.Names.has(En.Picked.names(ks), k), En.Homes.are_in(js, h))), e,
          a => or.case(En.Names.has(En.Picked.names(ks), k), En.Homes.are_in(hs, h), T(Bool.or(En.Names.has(En.Picked.names(ks), k), En.Homes.are_in(js, h))), a,
            x => St.or.l(En.Names.has(En.Picked.names(ks), k), En.Homes.are_in(js, h), x),
            y => St.or.r(En.Names.has(En.Picked.names(ks), k), En.Homes.are_in(js, h), in.l(hs, r, h, y))),
          b => St.or.r(En.Names.has(En.Picked.names(ks), k), En.Homes.are_in(js, h), in.r(hs, r, h, b)))))

def edits.keep(es: List<&2, Lk.Edit>, +r: Homes(), +h: Nt.Home, e: T(En.Homes.are_in(r, h))) -> T(En.Homes.are_in(En.Edits.homes(es, r), h)):
  match es:
    case Nil{}:
      e
    case Con{Lk.Edit{+i, _, _}, +rest}:
      edits.keep(rest, Con{i, r}, h, St.or.r(En.Home.is_eq(i, h), En.Homes.are_in(r, h), e))

def self.is(+h: Nt.Home) -> T(En.Home.is_eq(h, h)):
  %Equal.sym(Cmp, Lk.Home.cmp(h, h), EQ{}, O.home.refl(h)) : T(Cmp.is_eq(_))
  {==}

def edits.in.if(b: Bool, +i: Nt.Home, +o: Maybe<&2, Ob.Obj>, +p: Maybe<&2, Ob.Obj>, +rest: List<&2, Lk.Edit>, +r: Homes(), +h: Nt.Home, eb: {Cmp.is_eq(Lk.Home.cmp(h, i)) == b : Bool}, e: T(Maybe.is_some(&2, Lk.Edit, E.Edited.if(b, Lk.Edit{i, o, p}, E.Edited(rest, h)))),
  ih: T(Maybe.is_some(&2, Lk.Edit, E.Edited(rest, h))) -> T(En.Homes.are_in(En.Edits.homes(rest, Con{i, r}), h))) -> T(En.Homes.are_in(En.Edits.homes(rest, Con{i, r}), h)):
  match b:
    case True{}:
      edits.keep(rest, Con{i, r}, h, St.or.l(En.Home.is_eq(i, h), En.Homes.are_in(r, h), (%O.home.eq(h, i, E.is.eq(Lk.Home.cmp(h, i), eb)) : T(En.Home.is_eq(_, h)); self.is(h))))
    case False{}:
      ih(e)

def edits.in(es: List<&2, Lk.Edit>, +r: Homes(), +h: Nt.Home, e: T(Maybe.is_some(&2, Lk.Edit, E.Edited(es, h)))) -> T(En.Homes.are_in(En.Edits.homes(es, r), h)):
  match es:
    case Nil{}:
      K.ff(T(En.Homes.are_in(r, h)), e)
    case Con{Lk.Edit{+i, +o, +p}, +rest}:
      edits.in.if(Cmp.is_eq(Lk.Home.cmp(h, i)), i, o, p, rest, r, h, {==}, e, x => edits.in(rest, Con{i, r}, h, x))

def none.of(-A: Data, m: Maybe<&2, A>, h: {Maybe.is_some(&2, A, m) == False{} : Bool}) -> {m == None{} : Maybe<&2, A>}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      K.ft({Some{x} == None{} : Maybe<&2, A>}, h)

# a home that is there and is not there
def clash(-hs: Homes(), -h: Nt.Home, a: T(En.Homes.are_in(hs, h)), n: {En.Homes.are_in(hs, h) == False{} : Bool}) -> {True{} == False{} : Bool}:
  %a : {_ == False{} : Bool}
  n

# the homes that go out when no label has another number. ps, fs: the new numbers and the cuts
def Out(+es: List<&2, Lk.Edit>, +ps: List<&2, Lk.Put>, +us: Tn.Users(), +os: Homes()) -> Homes():
  En.Moves.homes(En.Puts.moves(ps, us, En.Funcs.moves(Lk.Edits.cuts(es), us, En.Moves{En.Picked.empty(), Nil{}})), En.Edits.homes(es, os))

def start.good() -> Good(En.Moves{En.Picked.empty(), Nil{}}):
  St.good.empty()

# FACT: a home that stays has no edit
def quiet.edit(+es: List<&2, Lk.Edit>, +ps: List<&2, Lk.Put>, +us: Tn.Users(), +os: Homes(), +s: Nt.Side, +k: Name(), n: {En.Homes.are_in(Out(es, ps, us, os), Nt.Home.def{s, k}) == False{} : Bool}) -> {E.Edited(es, Nt.Home.def{s, k}) == None{} : E.Edit()}:
  +h = {Nt.Home.def{s, k} : Nt.Home}
  +m = En.Puts.moves(ps, us, En.Funcs.moves(Lk.Edits.cuts(es), us, En.Moves{En.Picked.empty(), Nil{}}))
  none.of(Lk.Edit, E.Edited(es, h), E.not.by(Maybe.is_some(&2, Lk.Edit, E.Edited(es, h)), e => clash(Out(es, ps, us, os), h, homes.in(m, En.Edits.homes(es, os), s, k, St.or.r(Has(m, s, k), En.Homes.are_in(En.Edits.homes(es, os), h), edits.in(es, os, h, e))), n)))

# FACT: and it is not odd
def quiet.odd(+es: List<&2, Lk.Edit>, +ps: List<&2, Lk.Put>, +us: Tn.Users(), +os: Homes(), +s: Nt.Side, +k: Name(), n: {En.Homes.are_in(Out(es, ps, us, os), Nt.Home.def{s, k}) == False{} : Bool}) -> {En.Homes.are_in(os, Nt.Home.def{s, k}) == False{} : Bool}:
  +h = {Nt.Home.def{s, k} : Nt.Home}
  +m = En.Puts.moves(ps, us, En.Funcs.moves(Lk.Edits.cuts(es), us, En.Moves{En.Picked.empty(), Nil{}}))
  E.not.by(En.Homes.are_in(os, h), e => clash(Out(es, ps, us, os), h, homes.in(m, En.Edits.homes(es, os), s, k, St.or.r(Has(m, s, k), En.Homes.are_in(En.Edits.homes(es, os), h), edits.keep(es, os, h, e))), n))

# FACT: a function that it can name was not cut
def quiet.cut(+es: List<&2, Lk.Edit>, +ps: List<&2, Lk.Put>, +us: Tn.Users(), +os: Homes(), +s: Nt.Side, +k: Name(), n: {En.Homes.are_in(Out(es, ps, us, os), Nt.Home.def{s, k}) == False{} : Bool}, +j: Nt.Home, +w: Nat, +c: Ob.Body, +a: T(Near(j, w, us, s, k))) ->
  {E.In(Lk.Edits.cuts(es), F.Fn(j, w, c)) == None{} : E.One()}:
  +h = {Nt.Home.def{s, k} : Nt.Home}
  +m0 = {En.Moves{En.Picked.empty(), Nil{}} : En.Moves}
  +m1 = En.Funcs.moves(Lk.Edits.cuts(es), us, m0)
  +m = En.Puts.moves(ps, us, m1)
  none.of(Lk.Func, E.In(Lk.Edits.cuts(es), F.Fn(j, w, c)), E.not.by(Maybe.is_some(&2, Lk.Func, E.In(Lk.Edits.cuts(es), F.Fn(j, w, c))), e => clash(Out(es, ps, us, os), h, homes.in(m, En.Edits.homes(es, os), s, k, St.or.l(Has(m, s, k), En.Homes.are_in(En.Edits.homes(es, os), h),
    puts.keep(ps, us, m1, s, k, funcs.in(Lk.Edits.cuts(es), us, m0, s, k, j, w, c, start.good(), a, e)))), n)))

# FACT: and it got no new number
def quiet.put(+es: List<&2, Lk.Edit>, +ps: List<&2, Lk.Put>, +us: Tn.Users(), +os: Homes(), +s: Nt.Side, +k: Name(), n: {En.Homes.are_in(Out(es, ps, us, os), Nt.Home.def{s, k}) == False{} : Bool}, +j: Nt.Home, +w: Nat, +c: Ob.Body, +a: T(Near(j, w, us, s, k))) ->
  {Me.Last(ps, F.Fn(j, w, c)) == None{} : Maybe<&2, U32>}:
  +h = {Nt.Home.def{s, k} : Nt.Home}
  +m0 = {En.Moves{En.Picked.empty(), Nil{}} : En.Moves}
  +m1 = En.Funcs.moves(Lk.Edits.cuts(es), us, m0)
  +m = En.Puts.moves(ps, us, m1)
  none.of(U32, Me.Last(ps, F.Fn(j, w, c)), E.not.by(Maybe.is_some(&2, U32, Me.Last(ps, F.Fn(j, w, c))), e => clash(Out(es, ps, us, os), h, homes.in(m, En.Edits.homes(es, os), s, k, St.or.l(Has(m, s, k), En.Homes.are_in(En.Edits.homes(es, os), h),
    puts.in(ps, us, m1, s, k, j, w, c, funcs.good(Lk.Edits.cuts(es), us, m0, start.good()), a, e))), n)))
