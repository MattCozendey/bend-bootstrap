# After the last call, all but the way of the first lane
# ======================================================
#
# Done.law of lanes_x2_laws.bend says Boots of lanes_boots.bend. Tail.law below says what Boots asks of the first lane: the questions that it still makes, each in time. LAW done: with it Done.law holds. The other lanes have no work, as
# the program is alone, and the links of the first lane are at rest.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Shader/proofs/meaning.bend as Me
import ../../Model/proofs/up.bend as Up
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_main.bend as M
import ./lanes_boots.bend as Br
import ./lanes_first_turn.bend as Ft
import ./lanes_boots_halt.bend as Hl
import ./lanes_boots_act.bend as Ac
import ./lanes_x2.bend as X
import ./lanes_x2_word.bend as Xw
import ./lanes_x2_laws.bend as L

def Over(+v: Fl.Val) -> S.All:
  N.Alone(Ss.Call.done{v}, None{})

# the program is at its last call, in the first lane
def Task(+v: Fl.Val) -> List<&2, S.Task>:
  [S.Task{None{}, S.Hand.runs{0n}, S.Point.call{Ss.Call.done{v}}, Nil{}}]

# The law of the first lane
# -------------------------

# the first lane, at c with u, has watched nothing since its call, and it goes on as Br.Root.now says
def Tail.ends(+z: X.Fixed, +s: Fl.Step, +v: Fl.Val, +xs: X.Bs(), +bs: Mm.Buffers) -> Type:
  Sigma<Mm.Buffers, u => Sigma<S.Cpu, c => Gc.And(Gc.And(S.View.of(bs, 0n, X.Fixed.two(z), u), S.Cpu.saved(c, u)), Gc.And(S.Link.is(u, X.Fixed.two(z), 20, 0), Br.Count.zero(u))) &
    Br.Root.now(False{}, X.Done.steps(X.Fixed.size(z), s, v, xs), X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), Br.Start.next(Fs.Val.turn(v), xs, s), Br.Says.gives{Fs.Val.turn(v)}, xs, c, u)>>

def Tail.goes(+z: X.Fixed, +s: Fl.Step, +v: Fl.Val, +xs: X.Bs(), +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers) -> Type:
  L.Turn.at(z, s, xs) -> N.Means(X.Turn.of(z, s, r, e, w), Over(v)) -> L.Last(z, X.Turn.of(z, s, r, e, w), v, bs) -> Tail.ends(z, s, v, xs, bs)

# LAW, open. bs are settled
def Tail.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> @+v: Fl.Val -> @+xs: X.Bs() -> @+r: U32 -> @+e: U32 -> @+w: Nat -> @+bs: Mm.Buffers -> Tail.goes(z, s, v, xs, r, e, w, bs)

# The links of the first lane
# ---------------------------

def into(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +i: Nat, +x: U32, +hi: Gc.Le(1n+i, 128n), +vw: S.View.of(bs, 0n, two, v), h: S.Link.is(bs, two, Gr.U(i), x)) -> S.Link.is(v, two, Gr.U(i), x):
  +j = Nat.add(Sl.Slice.links(two), i)
  Hl.link.to(two, bs, v, i, x, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(j)), Me.Read(bs, 0, Gr.U(j)), Ft.inside(v, bs, Sl.Slice.size(two), j, K.le.lt(j, Sl.Slice.size(two), Sl.link.word(two, i, hi)), vw)), h)

# between two views of the first lane
def over(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +i: Nat, +x: U32, +hi: Gc.Le(1n+i, 128n), +vw: S.View.of(bs, 0n, two, v), +uw: S.View.of(bs, 0n, two, u), h: S.Link.is(v, two, Gr.U(i), x)) -> S.Link.is(u, two, Gr.U(i), x):
  into(two, u, bs, i, x, hi, uw, Hl.of.view(two, v, bs, i, x, hi, vw, h))

def one(m: Maybe<&2, U32>, +x: U32, +y: U32, a: {m == Some{x} : Maybe<&2, U32>}, b: {m == Some{y} : Maybe<&2, U32>}) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, m, Some{y}, Equal.sym(Maybe<&2, U32>, m, Some{x}, a), b))

# m is the mode with the pieces, and it is not
def no.many(-P: Type, +m: U32, a: {m == G.Mode.many() : U32}, b: {U32.is_eq(m, G.Mode.many()) == False{} : Bool}) -> P:
  K.ft(P, Equal.trans(Bool, True{}, U32.is_eq(G.Mode.many(), G.Mode.many()), False{}, {==}, (%a : {U32.is_eq(_, G.Mode.many()) == False{} : Bool}; b)))

# What the lane of the last call has in its links
# -----------------------------------------------

def Rests(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(S.Link.is(v, two, 17, 0), Gc.And(S.Link.is(v, two, 21, 0), Gc.And(Gc.And(S.Link.is(v, two, 44, 0), S.Link.is(v, two, 45, 0)), S.Link.is(v, two, G.At.park(), 0))))

# the words of the task, with no work of its own and no offer
def words.join(+two: Nat, +v: Mm.Buffers, +c: Fl.Val, +xs: List<&2, S.Frames()>, h: N.Join.now(v, two, Ss.Call.done{c}, False{}, xs)) -> S.Link.is(v, two, 21, 0):
  match h:
    case Inl{Tuple{_, Tuple{_, h}}}:
      Empty.absurd(S.Link.is(v, two, 21, 0), h)
    case Inr{Tuple{h, _}}:
      h

# no entry, in two parts
def front.nil(ds: List<&2, S.Entry>, os: List<&2, S.Entry>, h: {Nil{} == List.append(&2, S.Entry, ds, os) : List<&2, S.Entry>}) -> {ds == Nil{} : List<&2, S.Entry>}:
  match ds h:
    case Nil{} _:
      {==}
    case Con{+d, +rest} +h:
      K.ft({Con{d, rest} == Nil{} : List<&2, S.Entry>}, Equal.cong(List<&2, S.Entry>, Bool, xs => Nat.is_eq(List.length(&2, S.Entry, xs), 0n), Nil{}, List.append(&2, S.Entry, Con{d, rest}, os), h))

def words.five(+two: Nat, +v: Mm.Buffers, +x: U32, +l: S.Link.is(v, two, 45, x), h: Gc.Alt({x == Gr.U(0n) : U32}, Gc.And({0n == N.Offers.most() : Nat}, Hp.Ex(U32, y => Gc.And(S.Link.is(v, two, 20, y), Gc.And(S.Yes(U32.is_le(8, x)), S.Yes(U32.is_le(x, y)))))))) -> S.Link.is(v, two, 45, 0):
  match h:
    case Inl{+e}:
      %e : S.Link.is(v, two, 45, _)
      l
    case Inr{Tuple{+e, _}}:
      K.ft(S.Link.is(v, two, 45, 0), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 0n), 0n, N.Offers.most(), e))

def words.count(+two: Nat, +v: Mm.Buffers, h: N.Entries.count(v, two, 0n, Nil{})) -> Gc.And(S.Link.is(v, two, 44, 0), S.Link.is(v, two, 45, 0)):
  match h:
    case Tuple{+ds, Tuple{+os, Tuple{+e, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, Tuple{+x, Tuple{+b, +c}}}}}}}}}:
      ((%front.nil(ds, os, e) : S.Link.is(v, two, 44, Gr.U(Nat.add(0n, List.length(&2, S.Entry, _)))); a), words.five(two, v, x, b, c))

def words.rest(+two: Nat, +v: Mm.Buffers, +c: Fl.Val, +k: Nt.Wd, +xs: List<&2, S.Noted>, +ys: N.Halfs(), cs: S.Cells, +s: S.Space, +h17: S.Link.is(v, two, 17, 0), +hp: S.Link.is(v, two, G.At.park(), 0), h: N.Task.words(None{}, Ss.Call.done{c}, k, Nil{}, xs, ys, v, two, cs, s)) -> Rests(two, v):
  match cs h:
    case S.Cells{+m, +shown, _, _} Tuple{+a, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+j, _}, _}}}}}:
      (h17, (words.join(two, v, c, S.Watched.own(None{}, False{}, S.Watched.entries(Nil{}, S.Watched.noted(xs))), j), (words.count(two, v, a), hp)))

# of each of the three places where the lane may be
def goes.rest(g: N.Prog, +v: Mm.Buffers, +c: Fl.Val, +cs: S.Cells, +s: S.Space, +h17: S.Link.is(v, N.Prog.two(g), 17, 0), +hp: S.Link.is(v, N.Prog.two(g), G.At.park(), 0), h: N.Lane.goes.far(None{}, g, 0n, None{}, Ss.Call.done{c}, Nil{}, cs, s, v)) -> Rests(N.Prog.two(g), v):
  match g h:
    case N.Prog{_, _, _, _, +two, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{+ys, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +h}}}}}}}}}}}}}}}}}}}}}}:
      words.rest(two, v, c, k, xs, ys, Se.Cells.seen(cs, m, ks), s, h17, hp, h)

def comes.rest(g: N.Prog, +v: Mm.Buffers, +c: Fl.Val, +cs: S.Cells, +s: S.Space, +h17: S.Link.is(v, N.Prog.two(g), 17, 0), +hp: S.Link.is(v, N.Prog.two(g), G.At.park(), 0), h: N.Lane.comes.far(None{}, g, 0n, None{}, Ss.Call.done{c}, Nil{}, cs, s, v)) -> Rests(N.Prog.two(g), v):
  match g h:
    case N.Prog{_, _, _, _, +two, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, +h}}}}}}}}:
      words.rest(two, v, c, k, Nil{}, Nil{}, cs, s, h17, hp, h)

def gathers.rest(g: N.Prog, +v: Mm.Buffers, +c: Fl.Val, +cs: S.Cells, +s: S.Space, +h17: S.Link.is(v, N.Prog.two(g), 17, 0), +hp: S.Link.is(v, N.Prog.two(g), G.At.park(), 0), h: N.Lane.gathers.far(None{}, g, 0n, None{}, Ss.Call.done{c}, Nil{}, cs, s, v)) -> Rests(N.Prog.two(g), v):
  match g h:
    case N.Prog{_, _, _, _, +two, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{_, Tuple{_, +h}}}}}}}}}}}}}}}}}}:
      words.rest(two, v, c, k, xs, Nil{}, Se.Cells.seen(cs, m, ks), s, h17, hp, h)

def Idles(+g: N.Prog, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 0n, N.Prog.two(g), v), Rests(N.Prog.two(g), v)))

def task.rest.of(+g: N.Prog, +e: U32, +c: Fl.Val, +cs: S.Cells, +bs: Mm.Buffers, h: N.Task.goes.far(None{}, g, e, Nil{}, cs, bs, S.Task{None{}, S.Hand.runs{0n}, S.Point.call{Ss.Call.done{c}}, Nil{}})) -> Idles(g, bs):
  match h:
    case Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{Tuple{+h17, Tuple{+hp, _}}, Tuple{+s, Tuple{_, Inl{w}}}}}}}}:
      (v, (vw, goes.rest(g, v, c, cs, s, h17, hp, w)))
    case Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{Tuple{+h17, Tuple{+hp, _}}, Tuple{+s, Tuple{_, Inr{Inl{w}}}}}}}}}:
      (v, (vw, comes.rest(g, v, c, cs, s, h17, hp, w)))
    case Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{Tuple{+h17, Tuple{+hp, _}}, Tuple{+s, Tuple{_, Inr{Inr{w}}}}}}}}}:
      (v, (vw, gathers.rest(g, v, c, cs, s, h17, hp, w)))

def task.rest(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +c: Fl.Val, +cs: S.Cells, +bs: Mm.Buffers, h: N.Tasks.now.far(None{}, Task(c), N.Turn{g, q, s, r, e, w}, o, Nil{}, cs, bs)) -> Idles(g, bs):
  match h:
    case Tuple{Inl{h}, _}:
      task.rest.of(g, e, c, cs, bs, h)
    case Tuple{Inr{Inl{h}}, _}:
      Empty.absurd(Idles(g, bs), h)
    case Tuple{Inr{Inr{Inl{h}}}, _}:
      Empty.absurd(Idles(g, bs), h)
    case Tuple{Inr{Inr{Inr{Inl{h}}}}, _}:
      Empty.absurd(Idles(g, bs), h)
    case Tuple{Inr{Inr{Inr{Inr{Inl{Tuple{h, _}}}}}}, _}:
      Empty.absurd(Idles(g, bs), h)
    case Tuple{Inr{Inr{Inr{Inr{Inr{h}}}}}, _}:
      Empty.absurd(Idles(g, bs), h)

# The other lanes
# ---------------

def Lone(+m: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +s: S.Space) -> S.Cells:
  S.Cells{m, shown, Nil{}, [S.Lane{0n, s}]}

def echo.zero(+t: N.Turn, +o: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +ts: List<&2, S.Task>, h: N.Echo.now(t, o, two, v, bs, Nil{}, ts, Nil{})) -> S.Link.is(v, two, G.At.echo(), 0):
  match h:
    case Inl{z}:
      z
    case Inr{Tuple{+id, Tuple{+i, Tuple{+x, Tuple{_, Tuple{_, Tuple{_, Tuple{no, _}}}}}}}}:
      Empty.absurd(S.Link.is(v, two, G.At.echo(), 0), no)

def free.of(+v: Mm.Buffers, +bs: Mm.Buffers, +two: Nat, +l: Nat, +c: Fl.Val, h: Gc.Alt(S.Yes(S.Nats.has(S.Tasks.lanes(Task(c)), 1n+l)), N.Lane.free(two, v, bs, Nil{}, S.Tasks.owns(Task(c)), S.Tasks.wants(Task(c)), Nil{}))) -> Ac.Free(v, two):
  match h:
    case Inl{no}:
      K.ff(Ac.Free(v, two), no)
    case Inr{Inl{z}}:
      z
    case Inr{Inr{Tuple{_, Tuple{_, Tuple{+id, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{no, _}}}}}}}}}}:
      Empty.absurd(Ac.Free(v, two), no)

def piece.of(+g: N.Prog, +e: U32, +l: Nat, +m: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +s: S.Space, +bs: Mm.Buffers, +v: Mm.Buffers, +p: U32, +k: U32, +c: U32, +b: Bool, h: N.Piece.now(g, e, l, Lone(m, shown, s), bs, v, p, k, c, b)) -> Ac.Made(v, N.Prog.two(g), e):
  match h:
    case Inl{Tuple{_, Tuple{+s2, Tuple{no, _}}}}:
      K.none.some(S.Space, Ac.Made(v, N.Prog.two(g), e), s2, no)
    case Inr{Tuple{m, _}}:
      m

def rests.of(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +l: Nat, +d: Fl.Val, +m: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +s: S.Space, +bs: Mm.Buffers, +v: Mm.Buffers, +p: U32, +k: U32, +c: U32, h: N.Lane.has(t, g, e, o, Task(d), Nil{}, Lone(m, shown, s), bs, v, p, k, c, l)) -> Ac.Rests(v, N.Prog.two(g), e):
  (f, (a, (b, q))) = h
  (f, (echo.zero(t, o, N.Prog.two(g), v, bs, Task(d), a), (free.of(v, bs, N.Prog.two(g), l, d, b), piece.of(g, e, l, m, shown, s, bs, v, p, k, c, S.Nats.has(S.Tasks.lanes(Task(d)), 1n+l), q))))

def quiet.of(j: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +d: Fl.Val, +m: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +s: S.Space, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, h: N.Lanes.now(j, t, g, e, o, Task(d), Nil{}, Lone(m, shown, s), bs, p, k, c)) -> Ac.Quiet(j, N.Prog.nums(g), N.Prog.two(g), e, bs):
  match j h:
    case 0n _:
      Unit{}
    case 1n++l Tuple{Tuple{+v, Tuple{+w, Inl{Tuple{x, Tuple{m1, _}}}}}, rest}:
      ((v, (w, Inl{(x, m1)})), quiet.of(l, t, g, e, o, d, m, shown, s, bs, p, k, c, rest))
    case 1n++l Tuple{Tuple{+v, Tuple{+w, Inr{Tuple{+z, has}}}}, rest}:
      ((v, (w, Inr{(z, rests.of(t, g, e, o, l, d, m, shown, s, bs, v, p, k, c, has))})), quiet.of(l, t, g, e, o, d, m, shown, s, bs, p, k, c, rest))

# The first lane
# --------------

def ground.of(g: N.Prog, +q: Ss.Fix, cs: S.Cells, +v: Mm.Buffers, +b: Nat, h: N.Check.at(g, q, cs, v, None{}, b)) -> S.Link.is(v, N.Prog.two(g), G.At.ground(), 0):
  match g cs h:
    case N.Prog{_, _, _, _, _, _} S.Cells{_, _, _, _} h:
      h

def hole.of(+v: Mm.Buffers, +two: Nat, +b: Nat, +m: U32, +cs: S.Cells, +no: {U32.is_eq(m, G.Mode.many()) == False{} : Bool}, h: N.Hole.now(v, two, b, m, cs)) -> S.Link.is(v, two, G.At.hole(), 0):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{+n, Tuple{+l, Inl{e}}}:
      (%e : S.Link.is(v, two, G.At.hole(), S.Bytes(_)); l)
    case S.Cells{_, _, _, _} Tuple{+n, Tuple{+l, Inr{Tuple{e, _}}}}:
      no.many(S.Link.is(v, two, G.At.hole(), 0), m, e, no)

def Used(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(S.Link.is(v, two, G.At.used(), 0), S.Link.is(v, two, G.At.away.now(), 0))

def used.of(+v: Mm.Buffers, +two: Nat, +m: U32, +hm: S.Link.is(v, two, G.At.mode(), m), +no: {U32.is_eq(m, G.Mode.many()) == False{} : Bool}, h: N.Used.now(v, two)) -> Used(two, v):
  match h:
    case Tuple{+m2, Tuple{+u, Tuple{+a, Tuple{Tuple{+h2, _}, Inl{e}}}}}:
      no.many(Used(two, v), m, Equal.trans(U32, m, m2, G.Mode.many(), one(S.Link(v, two, G.At.mode()), m, m2, hm, h2), e), no)
    case Tuple{+m2, Tuple{+u, Tuple{+a, Tuple{Tuple{_, Tuple{+hu, +ha}}, Inr{Tuple{+e, +f}}}}}}:
      ((%e : S.Link.is(v, two, G.At.used(), _); hu), (%f : S.Link.is(v, two, G.At.away.now(), _); ha))

# what the whole control says of the first lane. u: its view
def Firm(+two: Nat, +e: U32, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Link.is(bs, two, G.At.echo(), 0), Gc.And(Hp.Ex(U32, m => Gc.And(S.Link.is(bs, two, G.At.mode(), m), Br.Calm.mode(m))), Gc.And(S.Link.is(bs, two, G.At.epoch(), e), S.Yes(U32.is_lt(e, N.Epoch.end()))))),
    Gc.And(Hp.Ex(U32, c => Gc.And(S.Link.is(bs, two, G.At.class(), c), S.Yes(U32.is_lt(c, 4)))), Gc.And(S.Link.is(bs, two, G.At.ground(), 0), Gc.And(S.Link.is(bs, two, G.At.hole(), 0), Gc.And(S.Link.is(bs, two, G.At.last(), 0), Gc.And(Used(two, bs), N.Less.now(bs, two)))))))

def class.to(+two: Nat, +u: Mm.Buffers, +bs: Mm.Buffers, +uw: S.View.of(bs, 0n, two, u), h: Hp.Ex(U32, c => Gc.And(S.Link.is(bs, two, G.At.class(), c), S.Yes(U32.is_lt(c, 4))))) -> Hp.Ex(U32, c => Gc.And(S.Link.is(u, two, G.At.class(), c), S.Yes(U32.is_lt(c, 4)))):
  match h:
    case Tuple{+c, Tuple{+l, +f}}:
      (c, (into(two, u, bs, 100n, c, {==}, uw, l), f))

def mode.to(+two: Nat, +u: Mm.Buffers, +bs: Mm.Buffers, +uw: S.View.of(bs, 0n, two, u), h: Hp.Ex(U32, m => Gc.And(S.Link.is(bs, two, G.At.mode(), m), Br.Calm.mode(m)))) -> Hp.Ex(U32, m => Gc.And(S.Link.is(u, two, G.At.mode(), m), Br.Calm.mode(m))):
  match h:
    case Tuple{+m, Tuple{+l, +f}}:
      (m, (into(two, u, bs, 49n, m, {==}, uw, l), f))

def quiet(+two: Nat, +e: U32, +u: Mm.Buffers, +v: Mm.Buffers, +bs: Mm.Buffers, +uw: S.View.of(bs, 0n, two, u), +vw: S.View.of(bs, 0n, two, v), +h20: S.Link.is(u, two, 20, 0), r: Rests(two, v), f: Firm(two, e, bs)) -> Br.Root.quiet(two, e, u):
  match r f:
    case Tuple{+h17, Tuple{+h21, Tuple{Tuple{+h44, +h45}, +hp}}} Tuple{Tuple{+ho, Tuple{+hm, Tuple{+he, +lt}}}, Tuple{+hc, Tuple{+hg, Tuple{+hh, Tuple{+hl, Tuple{Tuple{+hu, +ha}, Tuple{+ln, Tuple{+hn, +l6}}}}}}}}:
      (((over(two, v, u, bs, 17n, 0, {==}, vw, uw, h17), (h20, (over(two, v, u, bs, 21n, 0, {==}, vw, uw, h21), (over(two, v, u, bs, 44n, 0, {==}, vw, uw, h44), over(two, v, u, bs, 45n, 0, {==}, vw, uw, h45))))),
        (((over(two, v, u, bs, 119n, 0, {==}, vw, uw, hp), into(two, u, bs, 104n, 0, {==}, uw, ho)), (mode.to(two, u, bs, uw, hm), (into(two, u, bs, 47n, e, {==}, uw, he), lt))),
          (class.to(two, u, bs, uw, hc), (into(two, u, bs, 124n, 0, {==}, uw, hg), (into(two, u, bs, 125n, 0, {==}, uw, hh), (into(two, u, bs, 127n, 0, {==}, uw, hl), (into(two, u, bs, 80n, 0, {==}, uw, hu), (into(two, u, bs, 84n, 0, {==}, uw, ha), (ln, (into(two, u, bs, 57n, ln, {==}, uw, hn), l6)))))))))))

# Boots
# -----

def Settled(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Ac.Quiet(Nat.sub(N.Lanes.most(), 1n), N.Prog.nums(g), N.Prog.two(g), e, bs), N.Boards.quiet(w, bs, N.Prog.two(g), r, e)), Gc.And(Gc.And(N.Firsts(bs, N.Prog.two(g), r, e, w, 0, 0, 0, 0), N.Banks.now(bs, N.Prog.two(g), r, w, w)), Gc.And(Idles(g, bs), Firm(N.Prog.two(g), e, bs))))

def firsts.of(+bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +w: Nat, +m: U32, +p: U32, +k: U32, +c: U32, +no: {U32.is_eq(m, G.Mode.many()) == False{} : Bool}, h: N.Firsts(bs, two, r, e, w, m, p, k, c)) -> N.Firsts(bs, two, r, e, w, 0, 0, 0, 0):
  match h:
    case Tuple{+a, Tuple{Inl{Tuple{_, +x}}, +q}}:
      (a, (Inl{({==}, x)}, (%no : S.Link.is(bs, two, U32.add(G.At.pieces(), r), Bool.pick(U32, _, U32.or(p, U32.or(U32.shln(k, 16n), U32.shln(c, 24n))), 0)); q)))
    case Tuple{+a, Tuple{Inr{+x}, +q}}:
      (a, (Inr{x}, (%no : S.Link.is(bs, two, U32.add(G.At.pieces(), r), Bool.pick(U32, _, U32.or(p, U32.or(U32.shln(k, 16n), U32.shln(c, 24n))), 0)); q)))

def boards.of(+two: Nat, +bs: Mm.Buffers, +r: U32, +e: U32, +c: Fl.Val, +w: Nat, +m: U32, +no: {U32.is_eq(m, G.Mode.many()) == False{} : Bool}, h: N.Mode.now(bs, two, r, e, Task(c), w, m)) -> N.Boards.quiet(w, bs, two, r, e):
  match h:
    case Inl{e1}:
      no.many(N.Boards.quiet(w, bs, two, r, e), m, e1, no)
    case Inr{Tuple{_, Tuple{b, _}}}:
      b

def alone.of(+bs: Mm.Buffers, +two: Nat, +m: U32, +p: U32, +k: U32, +c: U32, +cs: S.Cells, +no: {U32.is_eq(m, G.Mode.many()) == False{} : Bool}, h: N.Pieces.are(bs, two, m, p, k, c, cs)) -> N.Alone.first(cs):
  match h:
    case Inl{Tuple{e, _}}:
      no.many(N.Alone.first(cs), m, e, no)
    case Inr{Tuple{_, Tuple{_, a}}}:
      a

def lanes.of(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +d: Fl.Val, +m: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +en: {notes == Nil{} : List<&2, Gc.Spot>}, a: N.Alone.first(S.Cells{m, shown, notes, ss}), h: N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), t, g, e, o, Task(d), Nil{}, S.Cells{m, shown, notes, ss}, bs, p, k, c)) -> Ac.Quiet(Nat.sub(N.Lanes.most(), 1n), N.Prog.nums(g), N.Prog.two(g), e, bs):
  match a:
    case Tuple{+s, +q}:
      quiet.of(Nat.sub(N.Lanes.most(), 1n), t, g, e, o, d, m, shown, s, bs, p, k, c, (%q : N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), t, g, e, o, Task(d), Nil{}, S.Cells{m, shown, Nil{}, _}, bs, p, k, c); (%en : N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), t, g, e, o, Task(d), Nil{}, S.Cells{m, shown, _, ss}, bs, p, k, c); h)))

def settled(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: Fl.Val, +bs: Mm.Buffers, h: N.Works.now(N.Turn{g, q, s, r, e, w}, Over(d), bs)) -> Settled(g, r, e, w, bs):
  match h:
    case Tuple{S.Cells{+mm, +shown, +notes, +ss}, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{Tuple{Tuple{_, Tuple{+ts, Tuple{_, Tuple{_, Tuple{+ec, +ls}}}}}, Tuple{_, Tuple{Tuple{+mo, Tuple{+dm, _}}, Tuple{Tuple{Tuple{+b, Tuple{+ca, Tuple{Tuple{+no, Tuple{+e1, +e2}}, Tuple{+ho, Tuple{+la, _}}}}}, _}, Tuple{Tuple{Tuple{+ep, Tuple{_, Tuple{+cl, Tuple{+sl, +us}}}}, _}, Tuple{+hm, Tuple{+pc, +lt}}}}}}}, Tuple{+fs, Tuple{+ba, _}}}}}}}}:
      +two = N.Prog.two(g)
      ((lanes.of(N.Turn{g, q, s, r, e, w}, g, e, w, d, mm, shown, notes, ss, bs, p, k, c, e2, alone.of(bs, two, m, p, k, c, S.Cells{mm, shown, notes, ss}, no, pc), ls), boards.of(two, bs, r, e, d, w, m, no, mo)),
        ((firsts.of(bs, two, r, e, w, m, p, k, c, no, fs), ba), (task.rest(g, q, s, r, e, w, w, d, S.Cells{mm, shown, notes, ss}, bs, ts),
          ((echo.zero(N.Turn{g, q, s, r, e, w}, w, two, bs, bs, Task(d), (%e2 : N.Echo.now(N.Turn{g, q, s, r, e, w}, w, two, bs, bs, _, Task(d), Nil{}); ec)), ((m, (hm, dm)), (ep, lt))),
            (cl, (ground.of(g, q, S.Cells{mm, shown, notes, ss}, bs, b, ca), (hole.of(bs, two, b, m, S.Cells{mm, shown, notes, ss}, no, ho), (la, (used.of(bs, two, m, hm, no, us), sl)))))))))

def size.view(+v: Mm.Buffers, +bs: Mm.Buffers, +two: Nat, h: S.View.of(bs, 0n, two, v)) -> {W.Size(v, 1) == W.Size(bs, 1) : Maybe<&2, U32>}:
  match h:
    case Tuple{_, Tuple{_, Tuple{+e, _}}}:
      Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, x => Maybe.map(&2, Mm.Buffer, U32, d => Mm.Buffer.size(d), x), Mm.Buffers.at(v, 1), Mm.Buffers.at(bs, 1), e)

def memory.of(+z: X.Fixed, +v: Mm.Buffers, +bs: Mm.Buffers, +two: Nat, +vw: S.View.of(bs, 0n, two, v), h: X.Sized(z, bs)) -> Br.Memory(v):
  match h:
    case Tuple{_, Tuple{_, Tuple{Tuple{Tuple{+n, Tuple{+e, +w}}, _}, _}}}:
      (n, (Equal.trans(Maybe<&2, U32>, W.Size(v, 1), W.Size(bs, 1), Some{n}, size.view(v, bs, two, vw), e), w))

def few.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers, h: N.Loaded(N.Turn{g, q, s, r, e, w}, bs)) -> Gc.Le(w, N.Lanes.most()):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{+l, _}:
      l

def root.of(+z: X.Fixed, +s: Fl.Step, +v: Fl.Val, +xs: X.Bs(), +e: U32, +bs: Mm.Buffers, +id: Idles(X.Fixed.g(z), bs), +fr: Firm(X.Fixed.two(z), e, bs), +sz: X.Sized(z, bs), h: Tail.ends(z, s, v, xs, bs)) ->
  Br.Root(False{}, X.Done.steps(X.Fixed.size(z), s, v, xs), X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), Br.Start.next(Fs.Val.turn(v), xs, s), e, Br.Says.gives{Fs.Val.turn(v)}, xs, bs):
  match id h:
    case Tuple{+v1, Tuple{+vw, +rs}} Tuple{+u, Tuple{+c, Tuple{Tuple{Tuple{+uw, +sv}, Tuple{+h20, +cz}}, go}}}:
      (u, (c, ((uw, (sv, (quiet(X.Fixed.two(z), e, u, v1, bs, uw, vw, h20, rs, fr), (memory.of(z, u, bs, X.Fixed.two(z), uw, sz), cz)))), go)))

def boots.of(+z: X.Fixed, +s: Fl.Step, +v: Fl.Val, +xs: X.Bs(), +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers, +fits: Ac.Fits(X.Fixed.two(z)), +few: Gc.Le(w, N.Lanes.most()), +sz: X.Sized(z, Mm.Buffers.settle(bs)), st: Settled(X.Fixed.g(z), r, e, w, Mm.Buffers.settle(bs)), h: Tail.ends(z, s, v, xs, Mm.Buffers.settle(bs))) ->
  Br.Boots(False{}, X.Done.steps(X.Fixed.size(z), s, v, xs), X.Fixed.driver(z), Br.Says.gives{Fs.Val.turn(v)}, X.Turn.of(z, Br.Start.next(Fs.Val.turn(v), xs, s), r, e, w), xs, bs):
  match st:
    case Tuple{Tuple{+ot, +bo}, Tuple{+fb, Tuple{+id, +fr}}}:
      +g = X.Fixed.g(z)
      (root.of(z, s, v, xs, e, Mm.Buffers.settle(bs), id, fr, sz, h), (((fits, few), (Ac.quiet.to(Nat.sub(N.Lanes.most(), 1n), X.Turn.of(z, Br.Start.next(Fs.Val.turn(v), xs, s), r, e, w), g, e, w, Mm.Buffers.settle(bs), ot), bo)), fb))

def done.at(+z: X.Fixed, +s: Fl.Step, +v: Fl.Val, +xs: X.Bs(), +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers, +at: L.Turn.at(z, s, xs), +la: L.Last(z, X.Turn.of(z, s, r, e, w), v, Mm.Buffers.settle(bs)), h: Tail.ends(z, s, v, xs, Mm.Buffers.settle(bs))) ->
  Br.Boots(False{}, X.Done.steps(X.Fixed.size(z), s, v, xs), X.Fixed.driver(z), Br.Says.gives{Fs.Val.turn(v)}, X.Turn.of(z, Br.Start.next(Fs.Val.turn(v), xs, s), r, e, w), xs, bs):
  match at la:
    case Tuple{+f, _} Tuple{+wk, Tuple{+lo, Tuple{_, Tuple{+sz, _}}}}:
      boots.of(z, s, v, xs, r, e, w, bs, Xw.fits(z, f), few.of(X.Fixed.g(z), X.Fixed.x(z), s, r, e, w, Mm.Buffers.settle(bs), lo), sz, settled(X.Fixed.g(z), X.Fixed.x(z), s, r, e, w, v, Mm.Buffers.settle(bs), wk), h)

# LAW. Done.law, from the law of the first lane
def done(tail: Tail.law()) -> L.Done.law():
  +z => +s => +v => +xs => +r => +e => +w => +bs => +at => means => +la => done.at(z, s, v, xs, r, e, w, bs, at, la, tail(z)(s)(v)(xs)(r)(e)(w)(Mm.Buffers.settle(bs))(at)(means)(la))
