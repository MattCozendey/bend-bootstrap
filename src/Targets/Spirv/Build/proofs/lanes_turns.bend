# The most turns of a call
# ========================
#
# Since of lanes_went.bend says that the first lane has r turns left up to its next call. Rank (lanes_rank.bend) needs one number that no call exceeds. FACT bound: a way to the next call that comes two times to one state has a shorter
# one, so there is a way with no state two times, and it has at most as many turns as there are states. This number, Most, knows only the sizes of the buffers and how many variables the machine has. It is a bound and no more: no
# real call comes near it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bits.bend as B
import ../../../../Shared/proofs/count_states.bend as Co
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/picture.bend as P
import ../../Shader/proofs/state_key.bend as Sk
import ../../Machine/group.bend as G
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/group.bend as Sl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_went.bend as W
import ./lanes_turn_steps.bend as St

def Vs() -> Data:
  List<&2, U32>

# The way
# -------

# ks: the numbers of the states after each step
def Way(ks: Co.Ns(), +two: Nat, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers) -> Data:
  match ks:
    case Nil{}:
      Gc.And({w == v : Mm.Buffers}, S.Vars.cpu(vs, d))
    case Con{+k, rest}:
      Hp.Ex(Vs(), ws => Hp.Ex(Mm.Buffers, u => Gc.And({k == Sk.Key(ws, u) : Nat}, Gc.And(St.Step(two, vs, v, ws, u), Way(rest, two, ws, u, d, w)))))

def Ways(+r: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(Co.Ns(), ks => Gc.And({Co.Len(ks) == r : Nat}, Way(ks, two, vs, v, d, w)))

def ways.up(+r: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, s: St.Step(two, vs, v, ws, u), h: Ways(r, two, ws, u, d, w)) -> Ways(1n+r, two, vs, v, d, w):
  (+ks, (e, y)) = h
  (Con{Sk.Key(ws, u), ks}, (Equal.cong(Nat, Nat, z => 1n+z, Co.Len(ks), r, e), (ws, (u, ({==}, (s, y))))))

def ways(r: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, h: W.Turns.go(r, two, vs, v, d, w)) -> Ways(r, two, vs, v, d, w):
  match r h:
    case 0n +h0:
      (Nil{}, ({==}, h0))
    case 1n+(+k) Inl{x}:
      (+ws, (+u, (s, y))) = x
      ways.up(k, two, vs, v, ws, u, d, w, Inl{s}, ways(k, two, ws, u, d, w, y))
    case 1n+(+k) Inr{x}:
      (+u, (s, y)) = x
      ways.up(k, two, vs, v, vs, u, d, w, Inr{({==}, s)}, ways(k, two, vs, u, d, w, y))

def turns.con(+k: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, s: St.Step(two, vs, v, ws, u), y: W.Turns.go(k, two, ws, u, d, w)) -> W.Turns.go(1n+k, two, vs, v, d, w):
  match s:
    case Inl{x}:
      Inl{(ws, (u, (x, y)))}
    case Inr{x}:
      (e, r) = x
      Inr{(u, (r, (%e : W.Turns.go(k, two, _, u, d, w); y)))}

def turns(ks: Co.Ns(), +two: Nat, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, h: Way(ks, two, vs, v, d, w)) -> W.Turns.go(Co.Len(ks), two, vs, v, d, w):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      (+ws, (+u, (_, (s, y)))) = h
      turns.con(Co.Len(rest), two, vs, v, ws, u, d, w, s, turns(rest, two, ws, u, d, w, y))

# From the same words
# -------------------

def at.ws(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, e: St.Same(v, w), +k: {P.Known(b) == True{} : Bool}) -> {Sk.At(v, b) == Sk.At(w, b) : P.Ws()}:
  Equal.cong(P.Pic, P.Ws(), z => Sk.Pic.ws(z), P.Pic.of(Mm.Buffers.at(v, b)), P.Pic.of(Mm.Buffers.at(w, b)), St.pic.at(v, w, b, e, k))

def key(+vs: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, +e: St.Same(v, w)) -> {Sk.Key(vs, v) == Sk.Key(vs, w) : Nat}:
  %at.ws(v, w, 0, e, {==}) : {Sk.Key(vs, v) == Co.Code(Sk.Digits(Sk.Some.all(vs), Sk.Digits(_, Sk.Digits(Sk.At(w, 1), Sk.Digits(Sk.At(w, 2), Sk.Digits(Sk.At(w, 3), Nil{}))))), Sk.Base()) : Nat}
  %at.ws(v, w, 1, e, {==}) : {Sk.Key(vs, v) == Co.Code(Sk.Digits(Sk.Some.all(vs), Sk.Digits(Sk.At(v, 0), Sk.Digits(_, Sk.Digits(Sk.At(w, 2), Sk.Digits(Sk.At(w, 3), Nil{}))))), Sk.Base()) : Nat}
  %at.ws(v, w, 2, e, {==}) : {Sk.Key(vs, v) == Co.Code(Sk.Digits(Sk.Some.all(vs), Sk.Digits(Sk.At(v, 0), Sk.Digits(Sk.At(v, 1), Sk.Digits(_, Sk.Digits(Sk.At(w, 3), Nil{}))))), Sk.Base()) : Nat}
  %at.ws(v, w, 3, e, {==}) : {Sk.Key(vs, v) == Co.Code(Sk.Digits(Sk.Some.all(vs), Sk.Digits(Sk.At(v, 0), Sk.Digits(Sk.At(v, 1), Sk.Digits(Sk.At(v, 2), Sk.Digits(_, Nil{}))))), Sk.Base()) : Nat}
  {==}

# the way from v to an end with the words of w
def Ends(+ks: Co.Ns(), +two: Nat, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, t => Gc.And(Way(ks, two, vs, v, d, t), St.Same(w, t)))

def ends.up(+k: Nat, +ks: Co.Ns(), +two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, e: {k == Sk.Key(ws, u) : Nat}, s: St.Step(two, vs, v, ws, u), h: Ends(ks, two, ws, u, d, w)) -> Ends(Con{k, ks}, two, vs, v, d, w):
  (+t, (y, q)) = h
  (t, ((ws, (u, (e, (s, y)))), q))

def move.con(+k: Nat, +rest: Co.Ns(), +two: Nat, +vs: Vs(), +v2: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, e: {k == Sk.Key(ws, u) : Nat}, m: St.Moves(two, vs, v2, ws, u), ih: @+t: Mm.Buffers -> St.Same(u, t) -> Ends(rest, two, ws, t, d, w)) -> Ends(Con{k, rest}, two, vs, v2, d, w):
  (+t, (s, +q)) = m
  ends.up(k, rest, two, vs, v2, ws, t, d, w, Equal.trans(Nat, k, Sk.Key(ws, u), Sk.Key(ws, t), e, key(ws, u, t, q)), s, ih(t)(q))

# LEMMA
def way.move(ks: Co.Ns(), +two: Nat, +vs: Vs(), +v: Mm.Buffers, +v2: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +e: St.Same(v, v2), h: Way(ks, two, vs, v, d, w)) -> Ends(ks, two, vs, v2, d, w):
  match ks:
    case Nil{}:
      (a, c) = h
      (v2, (({==}, c), (%Equal.sym(Mm.Buffers, w, v, a) : St.Same(_, v2); e)))
    case Con{+k, +rest}:
      (+ws, (+u, (a, (s, y)))) = h
      move.con(k, rest, two, vs, v2, ws, u, d, w, a, St.move(two, vs, v, v2, ws, u, e, s), +t => q => way.move(rest, two, ws, u, t, d, w, q, y))

# Without a state two times
# -------------------------

# the way goes on from a state with the number k, which it does not see again
def From(+k: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(Co.Ns(), ks => Hp.Ex(Vs(), ws => Hp.Ex(Mm.Buffers, u => Gc.And({k == Sk.Key(ws, u) : Nat}, Gc.And(Sk.Shape(vs, v, ws, u), Gc.And(Way(ks, two, ws, u, d, w), Gc.And({Co.Has(ks, k) == False{} : Bool}, Co.Once(ks))))))))

def from.up(+k: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, s: Sk.Shape(vs, v, ws, u), h: From(k, two, ws, u, d, w)) -> From(k, two, vs, v, d, w):
  (+ks, (+xs, (+t, (a, (b, c))))) = h
  (ks, (xs, (t, (a, (Sk.shape.then(vs, v, ws, u, xs, t, s, b), c)))))

def from.if(b: Bool, +k: Nat, +j: Nat, +rest: Co.Ns(), +two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, q: {Nat.is_eq(k, j) == b : Bool}, h: {Bool.or(b, Co.Has(rest, k)) == True{} : Bool}, e: {j == Sk.Key(ws, u) : Nat}, s: Sk.Shape(vs, v, ws, u),
  y: Way(rest, two, ws, u, d, w), n: {Co.Has(rest, j) == False{} : Bool}, o: Co.Once(rest), ih: {Co.Has(rest, k) == True{} : Bool} -> Way(rest, two, ws, u, d, w) -> Co.Once(rest) -> From(k, two, ws, u, d, w)) -> From(k, two, vs, v, d, w):
  match b:
    case True{}:
      +g = {K.eq.nat(k, j, q) : {k == j : Nat}}
      (rest, (ws, (u, (Equal.trans(Nat, k, j, Sk.Key(ws, u), g, e), (s, (y, ((%Equal.sym(Nat, k, j, g) : {Co.Has(rest, _) == False{} : Bool}; n), o)))))))
    case False{}:
      from.up(k, two, vs, v, ws, u, d, w, s, ih(h)(y)(o))

def from(ks: Co.Ns(), +k: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, h: {Co.Has(ks, k) == True{} : Bool}, y: Way(ks, two, vs, v, d, w), o: Co.Once(ks)) -> From(k, two, vs, v, d, w):
  match ks:
    case Nil{}:
      K.ff(From(k, two, vs, v, d, w), h)
    case Con{+j, +rest}:
      (+ws, (+u, (e, (+s, z)))) = y
      (n, c) = o
      from.if(Nat.is_eq(k, j), k, j, rest, two, vs, v, ws, u, d, w, {==}, h, e, St.shape(two, vs, v, ws, u, s), z, n, c, a => b => m => from(rest, k, two, ws, u, d, w, a, b, m))

# a way with no state two times
def Clean(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(Co.Ns(), ks => Gc.And(Co.Once(ks), Ends(ks, two, vs, v, d, w)))

# and one step or more
def Cleaner(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(Nat, k => Hp.Ex(Co.Ns(), ks => Gc.And(Co.Once(Con{k, ks}), Ends(Con{k, ks}, two, vs, v, d, w))))

def same.end(+ks: Co.Ns(), +two: Nat, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, e: St.Same(w, t), h: Ends(ks, two, vs, v, d, t)) -> Ends(ks, two, vs, v, d, w):
  (+x, (y, q)) = h
  (x, (y, Equal.trans(P.Pics, P.Pics.of(w), P.Pics.of(t), P.Pics.of(x), e, q)))

def back.of(+ks: Co.Ns(), +two: Nat, +ws: Vs(), +u: Mm.Buffers, +xs: Vs(), +t: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, h: K.P2({xs == ws : Vs()}, {P.Pics.of(t) == P.Pics.of(u) : P.Pics}), y: Way(ks, two, xs, t, d, w)) -> Ends(ks, two, ws, u, d, w):
  (a, b) = h
  way.move(ks, two, ws, t, u, d, w, b, (%a : Way(ks, two, _, t, d, w); y))

def clean.back(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, s: St.Step(two, vs, v, ws, u), q: St.Same(w, t), h: From(Sk.Key(ws, u), two, ws, u, d, t)) -> Cleaner(two, vs, v, d, w):
  (+ks, (+xs, (+x, (e, (sh, (y, (n, o))))))) = h
  (Sk.Key(ws, u), (ks, ((n, o), ends.up(Sk.Key(ws, u), ks, two, vs, v, ws, u, d, w, {==}, s, same.end(ks, two, ws, u, d, w, t, q, back.of(ks, two, ws, u, xs, x, d, t, Sk.same(ws, u, xs, x, sh, Equal.sym(Nat, Sk.Key(ws, u), Sk.Key(xs, x), e)), y))))))

def clean.if(b: Bool, +ks: Co.Ns(), +two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, h: {Co.Has(ks, Sk.Key(ws, u)) == b : Bool}, s: St.Step(two, vs, v, ws, u), o: Co.Once(ks), y: Way(ks, two, ws, u, d, t), +q: St.Same(w, t)) -> Cleaner(two, vs, v, d, w):
  match b:
    case True{}:
      clean.back(two, vs, v, ws, u, d, w, t, s, q, from(ks, Sk.Key(ws, u), two, ws, u, d, t, h, y, o))
    case False{}:
      (Sk.Key(ws, u), (ks, ((h, o), (t, ((ws, (u, ({==}, (s, y)))), q)))))

def clean.con(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, s: St.Step(two, vs, v, ws, u), h: Clean(two, ws, u, d, w)) -> Cleaner(two, vs, v, d, w):
  (+ks, (o, (+t, (y, q)))) = h
  clean.if(Co.Has(ks, Sk.Key(ws, u)), ks, two, vs, v, ws, u, d, w, t, {==}, s, o, y, q)

def clean.of(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, h: Cleaner(two, vs, v, d, w)) -> Clean(two, vs, v, d, w):
  (+k, (+ks, x)) = h
  (Con{k, ks}, x)

def clean(ks: Co.Ns(), +two: Nat, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, h: Way(ks, two, vs, v, d, w)) -> Clean(two, vs, v, d, w):
  match ks:
    case Nil{}:
      (Nil{}, (Unit{}, (w, (h, {==}))))
    case Con{+k, +rest}:
      (+ws, (+u, (_, (s, y)))) = h
      clean.of(two, vs, v, d, w, clean.con(two, vs, v, ws, u, d, w, s, clean(rest, two, ws, u, d, w, y)))

# How many
# --------

# all numbers of the states on a way are below this
def Below(+vs: Vs(), +v: Mm.Buffers) -> Nat:
  Co.Pow(Sk.Base(), Sk.Room(vs, v))

def below(ks: Co.Ns(), +two: Nat, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, h: Way(ks, two, vs, v, d, w)) -> Co.Digits(ks, Below(vs, v)):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      (+ws, (+u, (+e, (s, y)))) = h
      +r = {Sk.room(vs, v, ws, u, St.shape(two, vs, v, ws, u, s)) : {Sk.Room(ws, u) == Sk.Room(vs, v) : Nat}}
      ((%Equal.sym(Nat, k, Sk.Key(ws, u), e) : Co.Le(1n+_, Below(vs, v)); %r : Co.Le(1n+Sk.Key(ws, u), Co.Pow(Sk.Base(), _)); Sk.small(ws, u)), (%r : Co.Digits(rest, Co.Pow(Sk.Base(), _)); below(rest, two, ws, u, d, w, y)))

# r turns or fewer than Below, and one or more, to an end with the words of w
def Short(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(Nat, r => Hp.Ex(Mm.Buffers, t => Gc.And(Gc.And(Gc.Le(1n, r), Gc.Le(r, Below(vs, v))), Gc.And(W.Turns.go(r, two, vs, v, d, t), St.Same(w, t)))))

def short.of(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, h: Cleaner(two, vs, v, d, w)) -> Short(two, vs, v, d, w):
  (+k, (+ks, (+o, (+t, (+y, q))))) = h
  (1n+Co.Len(ks), (t, ((K.le.of_zero(Co.Len(ks)), Co.pigeon(Below(vs, v), Con{k, ks}, below(Con{k, ks}, two, vs, v, d, t, y), o)), (turns(Con{k, ks}, two, vs, v, d, t, y), q))))

def short.ways(ks: Co.Ns(), +two: Nat, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, l: Gc.Le(1n, Co.Len(ks)), h: Way(ks, two, vs, v, d, w)) -> Short(two, vs, v, d, w):
  match ks:
    case Nil{}:
      K.ff(Short(two, vs, v, d, w), l)
    case Con{+k, +rest}:
      (+ws, (+u, (_, (s, y)))) = h
      short.of(two, vs, v, d, w, clean.con(two, vs, v, ws, u, d, w, s, clean(rest, two, ws, u, d, w, y)))

def short.at(+r: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, l: Gc.Le(1n, r), h: Ways(r, two, vs, v, d, w)) -> Short(two, vs, v, d, w):
  (+ks, (e, y)) = h
  short.ways(ks, two, vs, v, d, w, (%Equal.sym(Nat, Co.Len(ks), r, e) : Gc.Le(1n, _); l), y)

# FACT
def bound(+r: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, l: Gc.Le(1n, r), h: W.Turns.go(r, two, vs, v, d, w)) -> Short(two, vs, v, d, w):
  short.at(r, two, vs, v, d, w, l, ways(r, two, vs, v, d, w, h))

# The bound from the sizes
# ------------------------

def Cpu.count() -> Nat:
  Sk.Len(U32, S.Cpu.vars(S.Cpu{0, 0, 0, 0, 0}, 0))

def vars.len(x: S.Cpu, +two: U32) -> {Sk.Len(U32, S.Cpu.vars(x, two)) == Cpu.count() : Nat}:
  match x:
    case S.Cpu{_, _, _, _, _}:
      {==}

# THE MOST TURNS OF A CALL, for a slice with the links of two, and buffers of memory, arrays and code with at most n1, n2 and n3 words
def Most(+two: Nat, +n1: Nat, +n2: Nat, +n3: Nat) -> Nat:
  Co.Pow(Sk.Base(), Nat.add(Cpu.count(), Nat.add(U32.to_nat(Gr.U(Sl.Slice.size(two))), Nat.add(n1, Nat.add(n2, Nat.add(n3, 0n))))))

def Words(+bs: Mm.Buffers, +b: U32) -> Nat:
  Sk.Size.nat(Wr.Size(bs, b))

def Most.of(+two: Nat, +bs: Mm.Buffers) -> Nat:
  Most(two, Words(bs, 1), Words(bs, 2), Words(bs, 3))

def view.size(+v: Mm.Buffers, +bs: Mm.Buffers, +b: U32, e: St.At.same(v, bs, b)) -> {Words(v, b) == Words(bs, b) : Nat}:
  Equal.cong(Maybe<&2, U32>, Nat, z => Sk.Size.nat(z), Wr.Size(v, b), Wr.Size(bs, b), St.at.size(v, bs, b, e))

def view.below(+two: Nat, +x: S.Cpu, +v: Mm.Buffers, +bs: Mm.Buffers, h: S.View.of(bs, 0n, two, v)) -> {Below(S.Cpu.vars(x, Gr.U(two)), v) == Most.of(two, bs) : Nat}:
  (_, (s0, (s1, (s2, s3)))) = h
  +a = {vars.len(x, Gr.U(two)) : {Sk.Len(U32, S.Cpu.vars(x, Gr.U(two))) == Cpu.count() : Nat}}
  +b = {Equal.cong(Maybe<&2, U32>, Nat, z => Sk.Size.nat(z), Wr.Size(v, 0), Some{Gr.U(Sl.Slice.size(two))}, s0) : {Words(v, 0) == U32.to_nat(Gr.U(Sl.Slice.size(two))) : Nat}}
  +B = Below(S.Cpu.vars(x, Gr.U(two)), v)
  +n0 = Words(v, 0)
  +n1 = Words(v, 1)
  +n2 = Words(v, 2)
  %a : {B == Co.Pow(Sk.Base(), Nat.add(_, Nat.add(U32.to_nat(Gr.U(Sl.Slice.size(two))), Nat.add(Words(bs, 1), Nat.add(Words(bs, 2), Nat.add(Words(bs, 3), 0n)))))) : Nat}
  %b : {B == Co.Pow(Sk.Base(), Nat.add(Sk.Len(U32, S.Cpu.vars(x, Gr.U(two))), Nat.add(_, Nat.add(Words(bs, 1), Nat.add(Words(bs, 2), Nat.add(Words(bs, 3), 0n)))))) : Nat}
  %view.size(v, bs, 1, s1) : {B == Co.Pow(Sk.Base(), Nat.add(Sk.Len(U32, S.Cpu.vars(x, Gr.U(two))), Nat.add(n0, Nat.add(_, Nat.add(Words(bs, 2), Nat.add(Words(bs, 3), 0n)))))) : Nat}
  %view.size(v, bs, 2, s2) : {B == Co.Pow(Sk.Base(), Nat.add(Sk.Len(U32, S.Cpu.vars(x, Gr.U(two))), Nat.add(n0, Nat.add(n1, Nat.add(_, Nat.add(Words(bs, 3), 0n)))))) : Nat}
  %view.size(v, bs, 3, s3) : {B == Co.Pow(Sk.Base(), Nat.add(Sk.Len(U32, S.Cpu.vars(x, Gr.U(two))), Nat.add(n0, Nat.add(n1, Nat.add(n2, Nat.add(_, 0n)))))) : Nat}
  {==}

# Since
# -----

def starts.move(z: S.Cpu, +n: Lr.Nums, +d: Ss.Call, +w: Mm.Buffers, +t: Mm.Buffers, +e: St.Same(w, t), h: W.Call.starts(n, d, z, w)) -> W.Call.starts(n, d, z, t):
  match z h:
    case S.Cpu{+pc, _, _, +sp, _} Inl{x}:
      Inl{x}
    case S.Cpu{+pc, _, _, +sp, _} Inr{x}:
      (+y, (a, b)) = x
      Inr{(y, (St.control(w, t, 0, y, e, a), b))}

def Fits(+t: N.Turn, +a: S.All, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Nat, q => W.Since(t, Most.of(N.Turn.two(t), bs), a, q, bs))

def since.to(+g: N.Prog, +x1: Ss.Fix, +s: Fl.Step, +r1: U32, +e1: U32, +w1: Nat, +c: Ss.Call, +bs: Mm.Buffers, +v: Mm.Buffers, +x: S.Cpu, +z: S.Cpu, +w: Mm.Buffers, +e: Ss.Call, +view: S.View.of(bs, 0n, N.Prog.two(g), v), sv: S.Cpu.saved(x, v),
  nx: W.Call.next(W.At.is(N.Prog.two(g), bs, G.At.mode(), G.Mode.stop()), N.Prog.blocks(g), c, e), st: W.Call.starts(N.Prog.nums(g), e, z, w), h: Short(N.Prog.two(g), S.Cpu.vars(x, Gr.U(N.Prog.two(g))), v, z, w)) ->
  Hp.Ex(Nat, q => W.Since.call(Some{c}, N.Turn{g, x1, s, r1, e1, w1}, Most.of(N.Prog.two(g), bs), q, bs)):
  (+q, (+t, ((l1, l2), (go, +y)))) = h
  (q, ((l1, (%view.below(N.Prog.two(g), x, v, bs, view) : Gc.Le(q, _); l2)), (v, (x, (z, (t, (e, (view, (sv, (go, (nx, starts.move(z, N.Prog.nums(g), e, w, t, y, st))))))))))))

def since.of(c: Maybe<&2, Ss.Call>, t: N.Turn, +most: Nat, +r: Nat, +bs: Mm.Buffers, h: W.Since.call(c, t, most, r, bs)) -> Hp.Ex(Nat, q => W.Since.call(c, t, Most.of(N.Turn.two(t), bs), q, bs)):
  match c t:
    case None{} N.Turn{+g, +x1, +s, +r1, +e1, +w1}:
      (r, h)
    case Some{+d} N.Turn{+g, +x1, +s, +r1, +e1, +w1}:
      ((l, _), (+v, (+x, (+z, (+w, (+e, (view, (sv, (go, (nx, st)))))))))) = h
      since.to(g, x1, s, r1, e1, w1, d, bs, v, x, z, w, e, view, sv, nx, st, bound(r, N.Prog.two(g), S.Cpu.vars(x, Gr.U(N.Prog.two(g))), v, z, w, l, go))

# FACT: when the lane comes to its next call at all, it does so in at most Most.of turns
def since(+t: N.Turn, +most: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, h: W.Since(t, most, a, r, bs)) -> Fits(t, a, bs):
  since.of(W.First.call(N.All.tasks(a)), t, most, r, bs, h)

def wide.of(c: Maybe<&2, Ss.Call>, t: N.Turn, +n: Nat, +m: Nat, +r: Nat, +bs: Mm.Buffers, l: Gc.Le(n, m), h: W.Since.call(c, t, n, r, bs)) -> W.Since.call(c, t, m, r, bs):
  match c t:
    case None{} N.Turn{_, _, _, _, _, _}:
      h
    case Some{+d} N.Turn{+g, _, _, _, _, _}:
      ((a, b), x) = h
      ((a, K.le.trans(r, n, m, b, l)), x)

# FACT: and in at most any greater number
def wide(+t: N.Turn, +n: Nat, +m: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, l: Gc.Le(n, m), h: W.Since(t, n, a, r, bs)) -> W.Since(t, m, a, r, bs):
  wide.of(W.First.call(N.All.tasks(a)), t, n, m, r, bs, l, h)

def le.mul(a: Nat, +b: Nat, +l: Co.Le(1n, b)) -> Co.Le(a, Nat.mul(a, b)):
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      B.le.add2(1n, p, b, Nat.mul(p, b), l, le.mul(p, b, l))

def pow.one(n: Nat, +b: Nat, +l: Co.Le(1n, b)) -> Co.Le(1n, Co.Pow(b, n)):
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      K.le.trans(1n, Co.Pow(b, m), Nat.mul(Co.Pow(b, m), b), pow.one(m, b, l), le.mul(Co.Pow(b, m), b, l))

def pow.le(n: Nat, m: Nat, +b: Nat, +l: Co.Le(1n, b), h: Co.Le(n, m)) -> Co.Le(Co.Pow(b, n), Co.Pow(b, m)):
  match n m:
    case 0n +m0:
      pow.one(m0, b, l)
    case 1n+(+p) 1n+(+q):
      Co.mul.le(Co.Pow(b, p), Co.Pow(b, q), b, pow.le(p, q, b, l, h))
    case 1n+(+p) 0n:
      K.ff(Co.Le(Co.Pow(b, 1n+p), 1n), h)

def most.any(+k: Nat, +s: Nat, +t: Nat, +a: Nat, +b: Nat, +c: Nat, +n1: Nat, +n2: Nat, +n3: Nat, h1: Co.Le(a, n1), h2: Co.Le(b, n2), h3: Co.Le(c, n3)) ->
  Co.Le(Co.Pow(1n+t, Nat.add(k, Nat.add(s, Nat.add(a, Nat.add(b, Nat.add(c, 0n)))))), Co.Pow(1n+t, Nat.add(k, Nat.add(s, Nat.add(n1, Nat.add(n2, Nat.add(n3, 0n))))))):
  pow.le(Nat.add(k, Nat.add(s, Nat.add(a, Nat.add(b, Nat.add(c, 0n))))), Nat.add(k, Nat.add(s, Nat.add(n1, Nat.add(n2, Nat.add(n3, 0n))))), 1n+t, K.le.of_zero(t),
    K.le.mono(k, Nat.add(s, Nat.add(a, Nat.add(b, Nat.add(c, 0n)))), Nat.add(s, Nat.add(n1, Nat.add(n2, Nat.add(n3, 0n)))), K.le.mono(s, Nat.add(a, Nat.add(b, Nat.add(c, 0n))), Nat.add(n1, Nat.add(n2, Nat.add(n3, 0n))),
      B.le.add2(a, Nat.add(b, Nat.add(c, 0n)), n1, Nat.add(n2, Nat.add(n3, 0n)), h1, B.le.add2(b, Nat.add(c, 0n), n2, Nat.add(n3, 0n), h2, B.le.add2(c, 0n, n3, 0n, h3, {==}))))))

# FACT: greater buffers have a greater bound. So the most pages of the driver give one number for a whole run
def most.le(+two: Nat, +a: Nat, +b: Nat, +c: Nat, +n1: Nat, +n2: Nat, +n3: Nat, h1: Co.Le(a, n1), h2: Co.Le(b, n2), h3: Co.Le(c, n3)) -> Co.Le(Most(two, a, b, c), Most(two, n1, n2, n3)):
  most.any(Cpu.count(), U32.to_nat(Gr.U(Sl.Slice.size(two))), Sk.Two(32n), a, b, c, n1, n2, n3, h1, h2, h3)
