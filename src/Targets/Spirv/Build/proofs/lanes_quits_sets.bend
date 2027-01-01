# The variables that a failing pass changes
# =========================================
#
# Clean of ./lanes_fail_writes.bend says which variables stay (Kept). So all others are set: the variables after the pass are those before it with these put in (LEMMA sets), as ./lanes_stays.bend takes it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nf
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Op
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/floats/numbers.bend as Fn
import ./lanes_places.bend as Pc
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as St
import ./lanes_fail_writes.bend as Fw
import ./lanes_quits_wide.bend as Wi

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# Two lists with the same word at each place
# ------------------------------------------

# at the places from j on, n of them, when the list begins at i
def Sames(n: Nat, +j: Nat, +i: U32, +as: Vs(), +bs: Vs()) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And({Me.At(U32, as, Gr.U(j), i) == Me.At(U32, bs, Gr.U(j), i) : Mu()}, Sames(p, 1n+j, i, as, bs))

def tail(+a: U32, +b: U32, +r: Vs(), +s: Vs(), +j: U32, +i: U32, e: {U32.is_eq(i, j) == False{} : Bool}, h: {Me.At(U32, Con{a, r}, j, i) == Me.At(U32, Con{b, s}, j, i) : Mu()}) -> {Me.At(U32, r, j, U32.inc(i)) == Me.At(U32, s, j, U32.inc(i)) : Mu()}:
  %e : {Bool.pick(Mu(), _, Some{a}, Me.At(U32, r, j, U32.inc(i))) == Bool.pick(Mu(), _, Some{b}, Me.At(U32, s, j, U32.inc(i))) : Mu()}
  h

def head(+a: U32, +b: U32, +r: Vs(), +s: Vs(), +j: U32, +i: U32, e: {U32.is_eq(i, j) == True{} : Bool}, h: {Me.At(U32, Con{a, r}, j, i) == Me.At(U32, Con{b, s}, j, i) : Mu()}) -> {a == b : U32}:
  K.some.inj(U32, a, b, (%e : {Bool.pick(Mu(), _, Some{a}, Me.At(U32, r, j, U32.inc(i))) == Bool.pick(Mu(), _, Some{b}, Me.At(U32, s, j, U32.inc(i))) : Mu()}; h))

def before(i: Nat, j: Nat, h: Gc.Le(1n+i, j)) -> {Nat.is_eq(i, j) == False{} : Bool}:
  match i j h:
    case 0n 0n h:
      Empty.absurd({True{} == False{} : Bool}, K.ff(Empty, h))
    case 0n 1n+_ _:
      {==}
    case 1n+_ 0n h:
      Empty.absurd({False{} == False{} : Bool}, K.ff(Empty, h))
    case 1n+a 1n+b h:
      before(a, b, h)

def low(+i: Nat, +j: Nat, +lt: Gc.Le(1n+i, j), +f: Fn.Fits(j)) -> {U32.is_eq(Gr.U(i), Gr.U(j)) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(Gr.U(i), Gr.U(j)), Nat.is_eq(i, j), False{}, Fn.eq(i, j, Nf.fits.le(Nu.n32(), i, j, K.le.trans(i, 1n+i, j, K.le.succ(i, i, K.le.refl(i)), lt), f), f), before(i, j, lt))

def shift(n: Nat, +j: Nat, +i: Nat, +a: U32, +b: U32, +r: Vs(), +s: Vs(), +lt: Gc.Le(1n+i, j), +f: Fn.Fits(Nat.add(n, j)), h: Sames(n, j, Gr.U(i), Con{a, r}, Con{b, s})) -> Sames(n, j, Gr.U(1n+i), r, s):
  match n f h:
    case 0n _ _:
      Unit{}
    case 1n+(+p) +f1 Tuple{x, y}:
      +fj = {Nf.fits.le(Nu.n32(), j, 1n+Nat.add(p, j), K.le.trans(j, Nat.add(p, j), 1n+Nat.add(p, j), K.le.right(p, j), K.le.succ(Nat.add(p, j), Nat.add(p, j), K.le.refl(Nat.add(p, j)))), f1) : Fn.Fits(j)}
      ((%Pc.inc(i) : {Me.At(U32, r, Gr.U(j), _) == Me.At(U32, s, Gr.U(j), _) : Mu()}; tail(a, b, r, s, Gr.U(j), Gr.U(i), low(i, j, lt, fj), x)),
        shift(p, 1n+j, i, a, b, r, s, K.le.trans(1n+i, j, 1n+j, lt, K.le.succ(j, j, K.le.refl(j))), (%Equal.sym(Nat, Nat.add(p, 1n+j), 1n+Nat.add(p, j), K.add.succ(p, j)) : Fn.Fits(_); f1), y))

def ext(as: Vs(), bs: Vs(), +i: Nat, +f: Fn.Fits(Nat.add(List.length(&2, U32, as), i)), l: {List.length(&2, U32, bs) == List.length(&2, U32, as) : Nat}, h: Sames(List.length(&2, U32, as), i, Gr.U(i), as, bs)) -> {as == bs : Vs()}:
  match as bs f l h:
    case Nil{} Nil{} _ _ _:
      {==}
    case Nil{} Con{+b, +s} _ l _:
      Empty.absurd({Nil{} == Con{b, s} : Vs()}, K.ff(Empty, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 1n+List.length(&2, U32, s), 0n, l)))
    case Con{+a, +r} Nil{} _ l _:
      Empty.absurd({Con{a, r} == Nil{} : Vs()}, K.ft(Empty, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 0n, 1n+List.length(&2, U32, r), l)))
    case Con{+a, +r} Con{+b, +s} +f1 +l1 Tuple{x, y}:
      +n = {List.length(&2, U32, r) : Nat}
      +f2 = {(%Equal.sym(Nat, Nat.add(n, 1n+i), 1n+Nat.add(n, i), K.add.succ(n, i)) : Fn.Fits(_); f1) : Fn.Fits(Nat.add(n, 1n+i))}
      +e = {ext(r, s, 1n+i, f2, K.succ.inj(List.length(&2, U32, s), n, l1), shift(n, 1n+i, i, a, b, r, s, K.le.refl(1n+i), f2, y)) : {r == s : Vs()}}
      +e0 = {head(a, b, r, s, Gr.U(i), Gr.U(i), Op.eq.same(Gr.U(i)), x) : {a == b : U32}}
      %e : {Con{a, r} == Con{b, _} : Vs()}
      %e0 : {Con{a, r} == Con{_, r} : Vs()}
      {==}

# The words that are put in
# -------------------------

def Val(m: Mu()) -> U32:
  match m:
    case Some{x}:
      x
    case None{}:
      0

def val.of(m: Mu(), h: Le.Yes(Maybe.is_some(&2, U32, m))) -> {m == Some{Val(m)} : Mu()}:
  match m h:
    case Some{x} _:
      {==}
    case None{} h:
      Empty.absurd({None{} == Some{0} : Mu()}, K.ff(Empty, h))

def Make(js: Vs(), +ws: Vs()) -> Le.Sets():
  match js:
    case Nil{}:
      Nil{}
    case Con{+j, rest}:
      Con{Le.Known{j, Val(Me.At(U32, ws, j, 0))}, Make(rest, ws)}

def Oks(js: Vs()) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{+j, rest}:
      Le.Ok(j) && Oks(rest)

def oks(js: Vs(), +ws: Vs(), +h: Le.Yes(Oks(js))) -> Le.Yes(Le.Sets.ok(Make(js, ws))):
  match js h:
    case Nil{} _:
      {==}
    case Con{+j, +rest} +h1:
      K.and.i(Le.Ok(j), Le.Sets.ok(Make(rest, ws)), K.and.l(Le.Ok(j), Oks(rest), h1), oks(rest, ws, K.and.r(Le.Ok(j), Oks(rest), h1)))

def ofs(js: Vs(), +ks: Vs(), +ws: Vs(), +h: Le.Yes(Le.Among(js, ks))) -> Le.Yes(Le.Sets.of(Make(js, ws), ks)):
  match js h:
    case Nil{} _:
      {==}
    case Con{+j, +rest} +h1:
      K.and.i(Bt.Numbers.has(ks, j), Le.Sets.of(Make(rest, ws), ks), K.and.l(Bt.Numbers.has(ks, j), Le.Among(rest, ks), h1), ofs(rest, ks, ws, K.and.r(Bt.Numbers.has(ks, j), Le.Among(rest, ks), h1)))

def look.if(b: Bool, +j: U32, +rest: Vs(), +vs: Vs(), +ws: Vs(), +i: U32, +e: {U32.is_eq(j, i) == b : Bool}, +t: Le.There(ws, j), +h: Le.Yes(Bool.or(b, Bt.Numbers.has(rest, i))), next: @_: Le.Yes(Bt.Numbers.has(rest, i)) -> {Le.Look(Make(rest, ws), vs, i) == Me.At(U32, ws, i, 0) : Mu()}) ->
  {Bool.pick(Mu(), b, Some{Val(Me.At(U32, ws, j, 0))}, Le.Look(Make(rest, ws), vs, i)) == Me.At(U32, ws, i, 0) : Mu()}:
  match b:
    case True{}:
      %Op.eq.of(j, i, e) : {Some{Val(Me.At(U32, ws, j, 0))} == Me.At(U32, ws, _, 0) : Mu()}
      Equal.sym(Mu(), Me.At(U32, ws, j, 0), Some{Val(Me.At(U32, ws, j, 0))}, val.of(Me.At(U32, ws, j, 0), t))
    case False{}:
      next(h)

def look.in(js: Vs(), +vs: Vs(), +ws: Vs(), +i: U32, +r: Le.Room(ws), +o: Le.Yes(Oks(js)), +h: Le.Yes(Bt.Numbers.has(js, i))) -> {Le.Look(Make(js, ws), vs, i) == Me.At(U32, ws, i, 0) : Mu()}:
  match js o h:
    case Nil{} _ +h0:
      Empty.absurd({Me.At(U32, vs, i, 0) == Me.At(U32, ws, i, 0) : Mu()}, K.ff(Empty, h0))
    case Con{+j, +rest} +o1 +h1:
      look.if(U32.is_eq(j, i), j, rest, vs, ws, i, {==}, Le.there(ws, j, r, K.and.l(Le.Ok(j), Oks(rest), o1)), h1, q => look.in(rest, vs, ws, i, r, K.and.r(Le.Ok(j), Oks(rest), o1), q))

def stay.if(b: Bool, +j: U32, +rest: Vs(), +vs: Vs(), +ws: Vs(), +i: U32, +e: {U32.is_eq(j, i) == b : Bool}, +a: {Me.At(U32, ws, j, 0) == Me.At(U32, vs, j, 0) : Mu()}, +h: Le.Yes(Bool.or(b, Bt.Numbers.has(rest, i))), next: @_: Le.Yes(Bt.Numbers.has(rest, i)) -> {Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Mu()}) ->
  {Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Mu()}:
  match b:
    case True{}:
      %Op.eq.of(j, i, e) : {Me.At(U32, ws, _, 0) == Me.At(U32, vs, _, 0) : Mu()}
      a
    case False{}:
      next(h)

def stay.at(ks: Vs(), +vs: Vs(), +ws: Vs(), +i: U32, +s: Fw.Stay(ks, vs, ws), +h: Le.Yes(Bt.Numbers.has(ks, i))) -> {Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Mu()}:
  match ks s h:
    case Nil{} _ +h0:
      Empty.absurd({Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Mu()}, K.ff(Empty, h0))
    case Con{+j, +rest} Tuple{+a, +s1} +h1:
      stay.if(U32.is_eq(j, i), j, rest, vs, ws, i, {==}, a, h1, q => stay.at(rest, vs, ws, i, s1, q))

# LEMMA
# -----

# all variables that are not in Kept
def Rest() -> Vs():
  [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85]

def Each(n: Nat, +j: Nat, +js: Vs(), +ks: Vs()) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      Bool.or(Bt.Numbers.has(js, Gr.U(j)), Bt.Numbers.has(ks, Gr.U(j))) && Each(p, 1n+j, js, ks)

def one.if(b: Bool, +js: Vs(), +ks: Vs(), +vs: Vs(), +ws: Vs(), +i: U32, +e: {Bt.Numbers.has(js, i) == b : Bool}, +r: Le.Room(ws), +o: Le.Yes(Oks(js)), +am: Le.Yes(Le.Among(js, js)), +s: Fw.Stay(ks, vs, ws), +h: Le.Yes(Bool.or(b, Bt.Numbers.has(ks, i)))) ->
  {Le.Look(Make(js, ws), vs, i) == Me.At(U32, ws, i, 0) : Mu()}:
  match b:
    case True{}:
      look.in(js, vs, ws, i, r, o, e)
    case False{}:
      Equal.trans(Mu(), Le.Look(Make(js, ws), vs, i), Me.At(U32, vs, i, 0), Me.At(U32, ws, i, 0), Le.look.but(Make(js, ws), js, vs, i, ofs(js, js, ws, am), e), Equal.sym(Mu(), Me.At(U32, ws, i, 0), Me.At(U32, vs, i, 0), stay.at(ks, vs, ws, i, s, h)))

def one(b: Bool, +js: Vs(), +ks: Vs(), +vs: Vs(), +ws: Vs(), +i: U32, +e: {Bt.Numbers.has(js, i) == b : Bool}, +rv: Le.Room(vs), +r: Le.Room(ws), +o: Le.Yes(Oks(js)), +am: Le.Yes(Le.Among(js, js)), +s: Fw.Stay(ks, vs, ws), +h: Le.Yes(Bool.or(b, Bt.Numbers.has(ks, i)))) ->
  {Me.At(U32, Le.Puts(Make(js, ws), vs), i, 0) == Me.At(U32, ws, i, 0) : Mu()}:
  +lk = {Le.look(Make(js, ws), vs, i, rv, oks(js, ws, o)) : {Me.At(U32, Le.Puts(Make(js, ws), vs), i, 0) == Le.Look(Make(js, ws), vs, i) : Mu()}}
  Equal.trans(Mu(), Me.At(U32, Le.Puts(Make(js, ws), vs), i, 0), Le.Look(Make(js, ws), vs, i), Me.At(U32, ws, i, 0), lk, one.if(b, js, ks, vs, ws, i, e, r, o, am, s, h))

def all(n: Nat, +j: Nat, +js: Vs(), +ks: Vs(), +vs: Vs(), +ws: Vs(), +rv: Le.Room(vs), +r: Le.Room(ws), +o: Le.Yes(Oks(js)), +am: Le.Yes(Le.Among(js, js)), +s: Fw.Stay(ks, vs, ws), +h: Le.Yes(Each(n, j, js, ks))) -> Sames(n, j, 0, Le.Puts(Make(js, ws), vs), ws):
  match n h:
    case 0n _:
      Unit{}
    case 1n+p +h1:
      +a = Bool.or(Bt.Numbers.has(js, Gr.U(j)), Bt.Numbers.has(ks, Gr.U(j)))
      (one(Bt.Numbers.has(js, Gr.U(j)), js, ks, vs, ws, Gr.U(j), {==}, rv, r, o, am, s, K.and.l(a, Each(p, 1n+j, js, ks), h1)), all(p, 1n+j, js, ks, vs, ws, rv, r, o, am, s, K.and.r(a, Each(p, 1n+j, js, ks), h1)))

def Long() -> Nat:
  Nat.add(U32.to_nat(G.Vars()), 2n)

def sets(+vs: Vs(), +ws: Vs(), +rv: Le.Room(vs), +r: Le.Room(ws), +lv: {List.length(&2, U32, vs) == Long() : Nat}, +lw: {List.length(&2, U32, ws) == Long() : Nat}, +s: Fw.Stay(Wi.Kept(), vs, ws)) -> J.Sets(vs, ws, Rest()):
  +us = {Make(Rest(), ws) : Le.Sets()}
  +lp = {Equal.trans(Nat, List.length(&2, U32, Le.Puts(us, vs)), List.length(&2, U32, vs), Long(), St.puts.len(us, vs), lv) : {List.length(&2, U32, Le.Puts(us, vs)) == Long() : Nat}}
  +pl = {Equal.sym(Nat, List.length(&2, U32, Le.Puts(us, vs)), Long(), lp) : {Long() == List.length(&2, U32, Le.Puts(us, vs)) : Nat}}
  +h = {all(Long(), 0n, Rest(), Wi.Kept(), vs, ws, rv, r, {==}, {==}, s, {==}) : Sames(Long(), 0n, 0, Le.Puts(us, vs), ws)}
  +e = {ext(Le.Puts(us, vs), ws, 0n, (%pl : Fn.Fits(Nat.add(_, 0n)); {==}), Equal.trans(Nat, List.length(&2, U32, ws), Long(), List.length(&2, U32, Le.Puts(us, vs)), lw, pl), (%pl : Sames(_, 0n, 0, Le.Puts(us, vs), ws); h)) : {Le.Puts(us, vs) == ws : Vs()}}
  (us, (Equal.sym(Vs(), Le.Puts(us, vs), ws, e), (oks(Rest(), ws, {==}), ofs(Rest(), Rest(), ws, {==}))))
