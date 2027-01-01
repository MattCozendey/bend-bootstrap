# The most turns of a call
# ========================
#
# The state says how many turns the first lane did since the start of its call (N.Lane.goes.far), and Left of lanes_went.bend counts them down from a number that no call exceeds. FACTS since and steps: that is Most. A walk that comes two
# times to one state could go on for ever, as each step may be done again. So when all walks from the start end, no walk sees a state two times, and it has at most as many steps as there are states. Most knows nothing of the program: no
# buffer has more words than a U32 can say. It is a bound and no more: no real call comes near it.
#
#   Stops      each walk from here has fewer than h steps, whatever the host answers. This is what the owner of the calls shows, once for the start of a call
#   short      then no walk has more steps than there are states
#   since, steps    N.Since and N.Steps, which the state has, are such walks: Most(t), for any t that no size exceeds

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/count_states.bend as Co
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/picture.bend as P
import ../../Shader/proofs/state_key.bend as Sk
import ../../Machine/proofs/writes.bend as Wr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_turn_steps.bend as St

def Vs() -> Data:
  List<&2, U32>

# Walks that end
# --------------

def Stops(h: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers) -> Type:
  match h:
    case 0n:
      Empty
    case 1n+k:
      @+ws: Vs() -> @+u: Mm.Buffers -> St.Step(two, vs, v, ws, u) -> Stops(k, two, ws, u)

# LEMMA: so do those from buffers with the same words
def stops.of(+k: Nat, +two: Nat, +vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, m: St.Moves(two, vs, w, ws, u), f: @+xs: Vs() -> @+t: Mm.Buffers -> St.Step(two, vs, w, xs, t) -> Stops(k, two, xs, t), ih: @+t: Mm.Buffers -> St.Same(t, u) -> Stops(k, two, ws, t) -> Stops(k, two, ws, u)) -> Stops(k, two, ws, u):
  (+t, (s, +e)) = m
  ih(t)(Equal.sym(P.Pics, P.Pics.of(u), P.Pics.of(t), e))(f(ws)(t)(s))

def stops.same(h: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, +e: St.Same(v, w), f: Stops(h, two, vs, v)) -> Stops(h, two, vs, w):
  match h f:
    case 0n f:
      f
    case 1n+(+k) f:
      +ws => +u => s => stops.of(k, two, vs, v, ws, u, St.move(two, vs, w, v, ws, u, Equal.sym(P.Pics, P.Pics.of(v), P.Pics.of(w), e), s), f, +t => +q => g => stops.same(k, two, ws, t, u, q, g))

# LEMMA: a greater number will do
def stops.up(h: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, f: Stops(h, two, vs, v)) -> Stops(1n+h, two, vs, v):
  match h f:
    case 0n f:
      Empty.absurd(Stops(1n, two, vs, v), f)
    case 1n+(+k) f:
      +ws => +u => s => stops.up(k, two, ws, u, f(ws)(u)(s))

# A walk
# ------

# no buffer has more than t words
def Wides(+t: Nat, +u: Mm.Buffers) -> Data:
  Gc.And(Co.Le(Sk.Len(P.MU(), Sk.At(u, 0)), t), Gc.And(Co.Le(Sk.Len(P.MU(), Sk.At(u, 1)), t), Gc.And(Co.Le(Sk.Len(P.MU(), Sk.At(u, 2)), t), Co.Le(Sk.Len(P.MU(), Sk.At(u, 3)), t))))

# ks: the numbers of the states after each step
def Way(ks: Co.Ns(), +t: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{+k, rest}:
      Hp.Ex(Vs(), ws => Hp.Ex(Mm.Buffers, u => Gc.And({k == Sk.Key(t, ws, u) : Nat}, Gc.And(Wides(t, u), Gc.And(St.Step(two, vs, v, ws, u), Way(rest, t, two, ws, u))))))

# A state that comes again
# ------------------------

# the walk ks comes to the state xs and x, or to one with the same words, and it has a step
def Comes(ks: Co.Ns(), +two: Nat, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +x: Mm.Buffers) -> Data:
  match ks:
    case Nil{}:
      Gc.And({vs == xs : Vs()}, St.Same(v, x))
    case Con{_, rest}:
      Hp.Ex(Vs(), ws => Hp.Ex(Mm.Buffers, u => Gc.And(St.Step(two, vs, v, ws, u), Comes(rest, two, ws, u, xs, x))))

def after(ks: Co.Ns(), +h: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +x: Mm.Buffers, c: Comes(ks, two, vs, v, xs, x), f: Stops(h, two, vs, v)) -> Stops(h, two, xs, x):
  match ks h c f:
    case Nil{} +h Tuple{ev, e} f:
      %ev : Stops(h, two, _, x)
      stops.same(h, two, vs, v, x, e, f)
    case Con{_, +rest} 0n _ f:
      Empty.absurd(Stops(0n, two, xs, x), f)
    case Con{_, +rest} 1n+(+k) Tuple{+ws, Tuple{+u, Tuple{s, more}}} f:
      stops.up(k, two, xs, x, after(rest, k, two, ws, u, xs, x, more, f(ws)(u)(s)))

# LEMMA: a walk that comes back to where it began has no end
def round(h: Nat, +rest: Co.Ns(), +two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +s: St.Step(two, vs, v, ws, u), +c: Comes(rest, two, ws, u, vs, v), f: Stops(h, two, vs, v)) -> Empty:
  match h f:
    case 0n f:
      f
    case 1n+(+k) f:
      round(k, rest, two, vs, v, ws, u, s, c, after(rest, k, two, ws, u, vs, v, c, f(ws)(u)(s)))

# the same, when the way back is not known
def Loops(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +x: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), ws => Hp.Ex(Mm.Buffers, u => Gc.And(St.Step(two, vs, v, ws, u), Hp.Ex(Co.Ns(), ds => Comes(ds, two, ws, u, xs, x)))))

def rounds(+h: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, l: Loops(two, vs, v, vs, v), f: Stops(h, two, vs, v)) -> Empty:
  (+ws, (+u, (s, (+ds, c)))) = l
  round(h, ds, two, vs, v, ws, u, s, c, f)

# No state comes two times
# ------------------------

def on(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +x: Mm.Buffers, l: Loops(two, vs, v, xs, x)) -> Hp.Ex(Co.Ns(), ds => Comes(ds, two, vs, v, xs, x)):
  (+ws, (+u, (s, (+ds, c)))) = l
  (Con{0n, ds}, (ws, (u, (s, c))))

# the number k is that of the state xs and x. A walk that has it comes there
def find.if(b: Bool, +k: Nat, +j: Nat, +rest: Co.Ns(), +t: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +xs: Vs(), +x: Mm.Buffers, q: {Nat.is_eq(k, j) == b : Bool}, h: {Bool.or(b, Co.Has(rest, k)) == True{} : Bool}, s: St.Step(two, vs, v, ws, u),
  here: {k == j : Nat} -> Gc.And({ws == xs : Vs()}, St.Same(u, x)), next: {Co.Has(rest, k) == True{} : Bool} -> Loops(two, ws, u, xs, x)) -> Loops(two, vs, v, xs, x):
  match b:
    case True{}:
      (ws, (u, (s, (Nil{}, here(K.eq.nat(k, j, q))))))
    case False{}:
      (ws, (u, (s, on(two, ws, u, xs, x, next(h)))))

def same.key(+t: Nat, +xs: Vs(), +x: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, l: {Sk.Len(U32, ws) == Sk.Len(U32, xs) : Nat}, w: Wides(t, u), e: {Sk.Key(t, ws, u) == Sk.Key(t, xs, x) : Nat}) -> Gc.And({ws == xs : Vs()}, St.Same(u, x)):
  (w0, (w1, (w2, w3))) = w
  Sk.same(t, xs, x, ws, u, l, w0, w1, w2, w3, e)

def find(ks: Co.Ns(), +k: Nat, +t: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +x: Mm.Buffers, +l: {Sk.Len(U32, vs) == Sk.Len(U32, xs) : Nat}, +ek: {k == Sk.Key(t, xs, x) : Nat}, h: {Co.Has(ks, k) == True{} : Bool}, y: Way(ks, t, two, vs, v)) -> Loops(two, vs, v, xs, x):
  match ks h y:
    case Nil{} h _:
      K.ff(Loops(two, vs, v, xs, x), h)
    case Con{+j, +rest} h Tuple{+ws, Tuple{+u, Tuple{+e, Tuple{w, Tuple{+s, more}}}}}:
      +m = {Equal.trans(Nat, Sk.Len(U32, ws), Sk.Len(U32, vs), Sk.Len(U32, xs), St.shape(two, vs, v, ws, u, s), l) : {Sk.Len(U32, ws) == Sk.Len(U32, xs) : Nat}}
      find.if(Nat.is_eq(k, j), k, j, rest, t, two, vs, v, ws, u, xs, x, {==}, h, s, g => same.key(t, xs, x, ws, u, m, w, K.trans3(Nat, Sk.Key(t, ws, u), j, k, Sk.Key(t, xs, x), Equal.sym(Nat, j, Sk.Key(t, ws, u), e), Equal.sym(Nat, k, j, g), ek)),
        g => find(rest, k, t, two, ws, u, xs, x, m, ek, g, more))

# whether a number is there two times
def Twice(ks: Co.Ns()) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{+k, +rest}:
      Bool.or(Co.Has(rest, k), Twice(rest))

def once.of(ks: Co.Ns(), h: {Twice(ks) == False{} : Bool}) -> Co.Once(ks):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      +a = Co.or.no(Co.Has(rest, k), Twice(rest), h)
      (K.p2.fst({Co.Has(rest, k) == False{} : Bool}, {Twice(rest) == False{} : Bool}, a), once.of(rest, K.p2.snd({Co.Has(rest, k) == False{} : Bool}, {Twice(rest) == False{} : Bool}, a)))

def twice.if(b: Bool, +c: Bool, h: {Bool.or(b, c) == True{} : Bool}, q: Unit) -> Gc.Alt({b == True{} : Bool}, {c == True{} : Bool}):
  match b:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{h}

# LEMMA: when all walks end, no walk has a number two times
def never.of(+k: Nat, +rest: Co.Ns(), +h: Nat, +t: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, b: Gc.Alt({Co.Has(rest, k) == True{} : Bool}, {Twice(rest) == True{} : Bool}), +e: {k == Sk.Key(t, ws, u) : Nat}, y: Way(rest, t, two, ws, u), f: Stops(h, two, ws, u),
  ih: {Twice(rest) == True{} : Bool} -> Way(rest, t, two, ws, u) -> Stops(h, two, ws, u) -> Empty) -> Empty:
  match b:
    case Inl{g}:
      rounds(h, two, ws, u, find(rest, k, t, two, ws, u, ws, u, {==}, e, g, y), f)
    case Inr{g}:
      ih(g)(y)(f)

def never(ks: Co.Ns(), h: Nat, +t: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, g: {Twice(ks) == True{} : Bool}, y: Way(ks, t, two, vs, v), f: Stops(h, two, vs, v)) -> Empty:
  match ks h g y f:
    case Nil{} _ g _ _:
      K.ff(Empty, g)
    case Con{_, _} 0n _ _ f:
      f
    case Con{+k, +rest} 1n+(+p) g Tuple{+ws, Tuple{+u, Tuple{+e, Tuple{_, Tuple{s, more}}}}} f:
      never.of(k, rest, p, t, two, vs, v, ws, u, twice.if(Co.Has(rest, k), Twice(rest), g, Unit{}), e, more, f(ws)(u)(s), a => b => c => never(rest, p, t, two, ws, u, a, b, c))

# How long it is
# --------------

def below(ks: Co.Ns(), +t: Nat, +n: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +l: {Sk.Len(U32, vs) == n : Nat}, y: Way(ks, t, two, vs, v)) -> Co.Digits(ks, Sk.Most(t, n)):
  match ks y:
    case Nil{} _:
      Unit{}
    case Con{+k, +rest} Tuple{+ws, Tuple{+u, Tuple{+e, Tuple{_, Tuple{+s, more}}}}}:
      +m = {Equal.trans(Nat, Sk.Len(U32, ws), Sk.Len(U32, vs), n, St.shape(two, vs, v, ws, u, s), l) : {Sk.Len(U32, ws) == n : Nat}}
      ((%Equal.sym(Nat, k, Sk.Key(t, ws, u), e) : Co.Le(1n+_, Sk.Most(t, n)); %m : Co.Le(1n+Sk.Key(t, ws, u), Sk.Most(t, _)); Sk.small(t, ws, u)), below(rest, t, n, two, ws, u, m, more))

def short.if(b: Bool, +ks: Co.Ns(), +h: Nat, +t: Nat, +n: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +q: {Twice(ks) == b : Bool}, +l: {Sk.Len(U32, vs) == n : Nat}, +y: Way(ks, t, two, vs, v), f: Stops(h, two, vs, v)) -> Co.Le(Co.Len(ks), Sk.Most(t, n)):
  match b:
    case True{}:
      Empty.absurd(Co.Le(Co.Len(ks), Sk.Most(t, n)), never(ks, h, t, two, vs, v, q, y, f))
    case False{}:
      Co.pigeon(Sk.Most(t, n), ks, below(ks, t, n, two, vs, v, l, y), once.of(ks, q))

# LEMMA
def short(+ks: Co.Ns(), +h: Nat, +t: Nat, +n: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, l: {Sk.Len(U32, vs) == n : Nat}, y: Way(ks, t, two, vs, v), f: Stops(h, two, vs, v)) -> Co.Le(Co.Len(ks), Sk.Most(t, n)):
  short.if(Twice(ks), ks, h, t, n, two, vs, v, {==}, l, y, f)

# The walks of the state
# ----------------------

# No buffer has more than t words: a size is a U32. The number t is not written out, since nobody can
def Big(+t: Nat) -> Data:
  Co.Le(Sk.Two(32n), t)

def big() -> Hp.Ex(Nat, t => Big(t)):
  (Sk.Two(32n), K.le.refl(Sk.Two(32n)))

def size.le(m: Maybe<&2, U32>, +t: Nat, h: Big(t)) -> Co.Le(Sk.Size.nat(m), t):
  match m:
    case None{}:
      K.le.of_zero(t)
    case Some{+n}:
      K.le.trans(U32.to_nat(n), 1n+U32.to_nat(n), t, K.le.right(1n, U32.to_nat(n)), K.le.trans(1n+U32.to_nat(n), Sk.Two(32n), t, Sk.nat.small(n), h))

def wide(+t: Nat, +u: Mm.Buffers, +b: U32, h: Big(t)) -> Co.Le(Sk.Len(P.MU(), Sk.At(u, b)), t):
  %Equal.sym(Nat, Sk.Len(P.MU(), Sk.At(u, b)), Sk.Size.nat(Wr.Size(u, b)), Sk.at.len(u, b)) : Co.Le(_, t)
  size.le(Wr.Size(u, b), t, h)

def wides(+t: Nat, +u: Mm.Buffers, +h: Big(t)) -> Wides(t, u):
  (wide(t, u, 0, h), (wide(t, u, 1, h), (wide(t, u, 2, h), wide(t, u, 3, h))))

# a walk of j steps
def Walks(+t: Nat, +j: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers) -> Data:
  Hp.Ex(Co.Ns(), ks => Gc.And({Co.Len(ks) == j : Nat}, Way(ks, t, two, vs, v)))

def none(+t: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers) -> Walks(t, 0n, two, vs, v):
  (Nil{}, ({==}, Unit{}))

def up(+t: Nat, +bt: Big(t), +j: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, s: St.Step(two, vs, v, ws, u), h: Walks(t, j, two, ws, u)) -> Walks(t, 1n+j, two, vs, v):
  (+ks, (e, y)) = h
  (Con{Sk.Key(t, ws, u), ks}, (Equal.cong(Nat, Nat, z => 1n+z, Co.Len(ks), j, e), (ws, (u, ({==}, (wides(t, u, bt), (s, y)))))))

def answered(+a: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +b: Bool, h: Gc.And(N.Break.puts(v, u, two), N.Break.next(a, v, u, b))) -> St.Answered(two, v, u):
  match h:
    case Tuple{Tuple{p, _}, Inl{Tuple{o, _}}}:
      (p, Inl{o})
    case Tuple{Tuple{p, _}, Inr{Tuple{g, _}}}:
      (p, Inr{g})

def steps.go(+t: Nat, +bt: Big(t), j: Nat, +a: Bool, +la: Bool, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, h: N.Steps.go(j, a, la, two, vs, v, d, w)) -> Walks(t, j, two, vs, v):
  match j h:
    case 0n _:
      none(t, two, vs, v)
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u, Tuple{r, rest}}}}:
      up(t, bt, k, two, vs, v, ws, u, Inl{r}, steps.go(t, bt, k, False{}, la, two, ws, u, d, w, rest))
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{b, rest}}}}}:
      up(t, bt, k, two, vs, v, ws, u, Inr{Inl{b}}, steps.go(t, bt, k, False{}, la, two, ws, u, d, w, rest))
    case 1n+(+k) Inr{Inr{Tuple{+u, Tuple{+b, Tuple{p, rest}}}}}:
      up(t, bt, k, two, vs, v, vs, u, Inr{Inr{({==}, answered(a, two, v, u, b, p))}}, steps.go(t, bt, k, b, la, two, vs, u, d, w, rest))

def within.go(+t: Nat, +bt: Big(t), j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: N.Within.go(j, a, la, l, g, vs, v, d, w, hs)) -> Walks(t, j, N.Prog.two(g), vs, v):
  match j h:
    case 0n _:
      none(t, N.Prog.two(g), vs, v)
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u, Tuple{+gs, Tuple{Tuple{r, _}, Tuple{_, rest}}}}}}:
      up(t, bt, k, N.Prog.two(g), vs, v, ws, u, Inl{r}, within.go(t, bt, k, False{}, la, l, g, ws, u, d, w, gs, rest))
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{b, _}, rest}}}}}:
      up(t, bt, k, N.Prog.two(g), vs, v, ws, u, Inr{Inl{b}}, within.go(t, bt, k, False{}, la, l, g, ws, u, d, w, hs, rest))
    case 1n+(+k) Inr{Inr{Tuple{+u, Tuple{+b, Tuple{Tuple{p, Tuple{e, _}}, rest}}}}}:
      up(t, bt, k, N.Prog.two(g), vs, v, vs, u, Inr{Inr{({==}, answered(a, N.Prog.two(g), v, u, b, (p, e)))}}, within.go(t, bt, k, b, la, l, g, vs, u, d, w, hs, rest))

def since.go(+t: Nat, +bt: Big(t), j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: N.Since.go(j, a, la, l, g, vs, v, d, w, hs)) -> Walks(t, j, N.Prog.two(g), vs, v):
  match j h:
    case 0n _:
      none(t, N.Prog.two(g), vs, v)
    case 1n+(+k) Inl{x}:
      within.go(t, bt, 1n+k, a, la, l, g, vs, v, d, w, hs, x)
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{r, _}, rest}}}}}:
      up(t, bt, k, N.Prog.two(g), vs, v, ws, u, Inl{r}, since.go(t, bt, k, False{}, la, l, g, ws, u, d, w, hs, rest))
    case 1n+(+k) Inr{Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{b, _}, rest}}}}}}:
      up(t, bt, k, N.Prog.two(g), vs, v, ws, u, Inr{Inl{b}}, since.go(t, bt, k, False{}, la, l, g, ws, u, d, w, hs, rest))
    case 1n+(+k) Inr{Inr{Inr{Tuple{+u, Tuple{+b, Tuple{Tuple{p, Tuple{e, _}}, rest}}}}}}:
      up(t, bt, k, N.Prog.two(g), vs, v, vs, u, Inr{Inr{({==}, answered(a, N.Prog.two(g), v, u, b, (p, e)))}}, since.go(t, bt, k, b, la, l, g, vs, u, d, w, hs, rest))

# the variables of the machine
def Count() -> Nat:
  Sk.Len(U32, S.Cpu.vars(S.Cpu{0, 0, 0, 0, 0}, 0))

def vars.len(x: S.Cpu, +two: U32) -> {Sk.Len(U32, S.Cpu.vars(x, two)) == Count() : Nat}:
  match x:
    case S.Cpu{_, _, _, _, _}:
      {==}

# NO WALK FROM THE START OF A CALL HAS MORE STEPS, for any program
def Most(+t: Nat) -> Nat:
  Sk.Most(t, Count())

def walks.of(+t: Nat, +n: Nat, +j: Nat, +h: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, l: {Sk.Len(U32, vs) == n : Nat}, y: Walks(t, j, two, vs, v), f: Stops(h, two, vs, v)) -> Gc.Le(j, Sk.Most(t, n)):
  (+ks, (e, z)) = y
  %e : Gc.Le(_, Sk.Most(t, n))
  short(ks, h, t, n, two, vs, v, l, z, f)

def walks(+t: Nat, +j: Nat, +h: Nat, +two: Nat, +x: S.Cpu, +v: Mm.Buffers, y: Walks(t, j, two, S.Cpu.vars(x, Gr.U(two)), v), f: Stops(h, two, S.Cpu.vars(x, Gr.U(two)), v)) -> Gc.Le(j, Most(t)):
  walks.of(t, Count(), j, h, two, S.Cpu.vars(x, Gr.U(two)), v, vars.len(x, Gr.U(two)), y, f)

# FACT: the turns since the start of a call (N.Lane.goes), and those of a stop (N.Halts.at)
def since(+t: Nat, +bt: Big(t), +j: Nat, +h: Nat, +l: Nat, +g: N.Prog, +x: S.Cpu, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +la: Bool, +hs: N.Halfs(), y: N.Since(j, l, g, x, v, d, w, la, hs), f: Stops(h, N.Prog.two(g), S.Cpu.vars(x, Gr.U(N.Prog.two(g))), v)) -> Gc.Le(j, Most(t)):
  walks(t, j, h, N.Prog.two(g), x, v, since.go(t, bt, j, False{}, la, l, g, S.Cpu.vars(x, Gr.U(N.Prog.two(g))), v, d, w, hs, y), f)

def steps(+t: Nat, +bt: Big(t), +j: Nat, +h: Nat, +two: Nat, +x: S.Cpu, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, y: N.Steps(j, two, x, v, d, w), f: Stops(h, two, S.Cpu.vars(x, Gr.U(two)), v)) -> Gc.Le(j, Most(t)):
  (+la, z) = y
  walks(t, j, h, two, x, v, steps.go(t, bt, j, False{}, la, two, S.Cpu.vars(x, Gr.U(two)), v, d, w, z), f)

# the walk of a collection (N.Lane.gathers) is such a one
def steps.of(j: Nat, +a: Bool, +la: Bool, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, h: N.Collects.go(j, a, la, two, vs, v, d, w)) -> N.Steps.go(j, a, la, two, vs, v, d, w):
  match j h:
    case 0n h:
      h
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{r, _}, rest}}}}:
      Inl{(ws, (u, (r, steps.of(k, False{}, la, two, ws, u, d, w, rest))))}
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{b, _}, rest}}}}}:
      Inr{Inl{(ws, (u, (b, steps.of(k, False{}, la, two, ws, u, d, w, rest))))}}
    case 1n+(+k) Inr{Inr{Tuple{+u, Tuple{+b, Tuple{Tuple{p, Tuple{q, _}}, rest}}}}}:
      Inr{Inr{(u, (b, ((p, q), steps.of(k, b, la, two, vs, u, d, w, rest))))}}

# FACT
def collects(+j: Nat, +two: Nat, +x: S.Cpu, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +la: Bool, h: N.Collects.on(j, two, x, v, d, w, la)) -> N.Steps.on(j, two, x, v, d, w, la):
  steps.of(j, False{}, la, two, S.Cpu.vars(x, Gr.U(two)), v, d, w, h)
