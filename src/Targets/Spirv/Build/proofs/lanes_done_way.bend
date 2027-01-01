import Base
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_block.bend as Bl
import ./lanes_done_parts.bend as Dp
import ./lanes_follow.bend as Fo
import ./lanes_now.bend as N
import ./lanes_says.bend as Sy
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy
import ./lanes_x2.bend as X

# The schedule that a road makes, and the next step of its way
# ============================================================
#
# For Done.law. A road asks Way of ./lanes_done_parts.bend at each step again, for the schedule so far (Made). LEMMA next: the lane is at the end of the part, or the way says what its next step is (Ahead).

def If(b: Bool, A: Data) -> Data:
  Bool.pick(Data, b, A, Unit)

# What a road knows
# -----------------

# call: the part ends at the first call of a turn. fr: the driver is free, and most is what it gives. waits: an answer of the host waits at the start
type Part is Data:
  Part{call: Bool, fr: Bool, most: U32, waits: Bool, g: N.Prog}

def call.of(p: Part) -> Bool:
  match p:
    case Part{call, _, _, _, _}:
      call

def Part.prog(p: Part) -> N.Prog:
  match p:
    case Part{_, _, _, _, g}:
      g

def Part.two(+p: Part) -> Nat:
  N.Prog.two(Part.prog(p))

# the lane goes on from here: no end of a part is like that
def Opens(p: Part, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match p:
    case Part{+call, _, _, _, +g}:
      Gc.And(N.Status.open(v), If(call, {N.Enters(g, d) == False{} : Bool}))

# what the step a needs beside that it is one
def Extra(a: Tr.Act, p: Part, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu) -> Data:
  match a:
    case Tr.Act.turn{}:
      Unit
    case Tr.Act.bulk{_, _}:
      Fo.Stays(v, d, d1)
    case Tr.Act.host{+w}:
      match p:
        case Part{_, +fr, +most, _, _}:
          Gc.And(Gc.And(Fo.Answers(True{}, Gr.U(N.Pages.most()), v, w), N.Served.low(v, w)), If(fr, Wy.Fills(most, v, w)))

def Steps(a: Tr.Act, +p: Part, +waits: Bool, +b: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.And(Hp.Ex(N.Halfs(), gs => Tr.Step(a, Part.two(p), d, v, d1, u, gs)), Gc.And(Sy.Waits(a, waits, v, u, b), Extra(a, p, d, v, d1)))

# the lane came from d and v to e and y by the steps as. last: whether an answer waits there
def Made(as: Tr.Acts(), +p: Part, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Gc.And({e == d : S.Cpu}, Gc.And({y == v : Mm.Buffers}, {last == waits : Bool}))
    case Con{+a, rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Bool, b => Gc.And(Gc.And(Steps(a, p, waits, b, d, v, d1, u), Opens(p, d, v)), Made(rest, p, b, last, d1, u, e, y)))))

# one step more
def snoc(as: Tr.Acts(), +a: Tr.Act, +p: Part, +waits: Bool, +last: Bool, +b: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +e1: S.Cpu, +y1: Mm.Buffers, +s: Steps(a, p, last, b, e, y, e1, y1), +o: Opens(p, e, y), h: Made(as, p, waits, last, d, v, e, y)) -> Made(Tr.Join(as, [a]), p, waits, b, d, v, e1, y1):
  match as h:
    case Nil{} Tuple{+x, Tuple{+z, +w}}:
      (e1, (y1, (b, (((%w : Steps(a, p, _, b, d, v, e1, y1); (%x : Steps(a, p, last, b, _, v, e1, y1); (%z : Steps(a, p, last, b, e, _, e1, y1); s))), (%x : Opens(p, _, v); (%z : Opens(p, e, _); o))), ({==}, ({==}, {==}))))))
    case Con{+c, +rest} Tuple{+d1, Tuple{+u, Tuple{+b1, Tuple{k, +more}}}}:
      (d1, (u, (b1, (k, snoc(rest, a, p, b1, last, b, d1, u, e, y, e1, y1, s, o, more)))))

# The same said as the laws ask for it
# ------------------------------------

def tracked.con(+a: Tr.Act, +rest: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, s: Hp.Ex(N.Halfs(), gs => Tr.Step(a, two, d, v, d1, u, gs)), h: Hp.Ex(N.Halfs(), hs => Tr.Track(rest, two, d1, u, e, y, hs))) -> Hp.Ex(N.Halfs(), hs => Tr.Track(Con{a, rest}, two, d, v, e, y, hs)):
  (+gs, s1) = s
  (+hs, h1) = h
  (Tr.Cat(gs, hs), (d1, (u, (gs, (hs, (s1, ({==}, h1)))))))

def tracked(as: Tr.Acts(), +p: Part, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, h: Made(as, p, waits, last, d, v, e, y)) -> Hp.Ex(N.Halfs(), hs => Tr.Track(as, Part.two(p), d, v, e, y, hs)):
  match as h:
    case Nil{} Tuple{x, Tuple{z, _}}:
      (Nil{}, (x, (z, {==})))
    case Con{+a, +rest} Tuple{+d1, Tuple{+u, Tuple{+b, Tuple{Tuple{Tuple{s, _}, _}, more}}}}:
      tracked.con(a, rest, Part.two(p), d, v, d1, u, e, y, s, tracked(rest, p, b, last, d1, u, e, y, more))

def hosted.con(a: Tr.Act, +rest: Tr.Acts(), +p: Part, +waits: Bool, +b: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, s: Steps(a, p, waits, b, d, v, d1, u), h: Sy.Hosted(rest, b, 0n, Part.two(p), d1, u)) -> Sy.Hosted(Con{a, rest}, waits, 0n, Part.two(p), d, v):
  match a p s:
    case Tr.Act.turn{} Part{_, _, _, _, +g} Tuple{Tuple{+gs, t}, Tuple{+w, _}}:
      (d1, (u, (gs, ((t, Unit{}), (%w : Sy.Hosted(rest, _, 0n, N.Prog.two(g), d1, u); h)))))
    case Tr.Act.bulk{+d3, +y} Part{_, _, _, _, +g} Tuple{Tuple{_, Tuple{Tuple{+x, Tuple{+z, _}}, _}}, Tuple{+w, k}}:
      ((%x : Fo.Stays(v, d, _); k), (%x : Sy.Hosted(rest, False{}, 0n, N.Prog.two(g), _, y); (%z : Sy.Hosted(rest, False{}, 0n, N.Prog.two(g), d1, _); (%w : Sy.Hosted(rest, _, 0n, N.Prog.two(g), d1, u); h))))
    case Tr.Act.host{+y} Part{_, _, _, _, +g} Tuple{Tuple{_, Tuple{Tuple{+x, Tuple{+z, _}}, _}}, Tuple{w, Tuple{k, _}}}:
      (b, (((%z : N.Break.next(waits, v, _, b); w), k), (%x : Sy.Hosted(rest, b, 0n, N.Prog.two(g), _, y); (%z : Sy.Hosted(rest, b, 0n, N.Prog.two(g), d1, _); h))))

def hosted(as: Tr.Acts(), +p: Part, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, h: Made(as, p, waits, last, d, v, e, y)) -> Sy.Hosted(as, waits, 0n, Part.two(p), d, v):
  match as h:
    case Nil{} _:
      Unit{}
    case Con{+a, +rest} Tuple{+d1, Tuple{+u, Tuple{+b, Tuple{Tuple{s, _}, more}}}}:
      hosted.con(a, rest, p, waits, b, d, v, d1, u, s, hosted(rest, p, b, last, d1, u, e, y, more))

def fr.of(p: Part) -> Bool:
  match p:
    case Part{_, fr, _, _, _}:
      fr

def most.of(p: Part) -> U32:
  match p:
    case Part{_, _, most, _, _}:
      most

def gives.con(a: Tr.Act, +rest: Tr.Acts(), +p: Part, +waits: Bool, +b: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +f: {fr.of(p) == True{} : Bool}, s: Steps(a, p, waits, b, d, v, d1, u), h: Wy.Gives(rest, most.of(p), Part.two(p), d1, u)) -> Wy.Gives(Con{a, rest}, most.of(p), Part.two(p), d, v):
  match a p f s:
    case Tr.Act.turn{} Part{_, _, _, _, _} _ Tuple{Tuple{+gs, t}, _}:
      (d1, (u, (gs, (t, h))))
    case Tr.Act.bulk{+d3, +y} Part{_, _, +most, _, +g} _ Tuple{Tuple{_, Tuple{Tuple{+x, Tuple{+z, _}}, _}}, _}:
      %x : Wy.Gives(rest, most, N.Prog.two(g), _, y)
      %z : Wy.Gives(rest, most, N.Prog.two(g), d1, _)
      h
    case Tr.Act.host{+y} Part{_, +fr, +most, _, +g} +f Tuple{Tuple{_, Tuple{Tuple{+x, Tuple{+z, _}}, _}}, Tuple{_, Tuple{_, k}}}:
      ((%f : If(_, Wy.Fills(most, v, y)); k), (%x : Wy.Gives(rest, most, N.Prog.two(g), _, y); (%z : Wy.Gives(rest, most, N.Prog.two(g), d1, _); h)))

def gives.of(as: Tr.Acts(), +p: Part, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +f: {fr.of(p) == True{} : Bool}, h: Made(as, p, waits, last, d, v, e, y)) -> Wy.Gives(as, most.of(p), Part.two(p), d, v):
  match as h:
    case Nil{} _:
      Unit{}
    case Con{+a, +rest} Tuple{+d1, Tuple{+u, Tuple{+b, Tuple{Tuple{s, _}, more}}}}:
      gives.con(a, rest, p, waits, b, d, v, d1, u, f, s, gives.of(rest, p, b, last, d1, u, e, y, f, more))

# No two answers side by side
# ---------------------------

def Is.host(a: Tr.Act) -> Bool:
  match a:
    case Tr.Act.host{_}:
      True{}
    case Tr.Act.turn{}:
      False{}
    case Tr.Act.bulk{_, _}:
      False{}

# the last step is an answer
def Hosts.last(as: Tr.Acts(), b: Bool) -> Bool:
  match as:
    case Nil{}:
      b
    case Con{a, rest}:
      Hosts.last(rest, Is.host(a))

def single.nil(a: Tr.Act) -> Wy.Single([a]):
  match a:
    case Tr.Act.turn{}:
      Unit{}
    case Tr.Act.bulk{_, _}:
      Unit{}
    case Tr.Act.host{_}:
      Unit{}

def single.two(c: Tr.Act, a: Tr.Act, e: Gc.Alt({Is.host(a) == False{} : Bool}, {Is.host(c) == False{} : Bool})) -> Wy.Single([c, a]):
  match c a e:
    case Tr.Act.turn{} +a0 _:
      single.nil(a0)
    case Tr.Act.bulk{_, _} +a0 _:
      single.nil(a0)
    case Tr.Act.host{_} Tr.Act.turn{} _:
      Unit{}
    case Tr.Act.host{_} Tr.Act.bulk{_, _} _:
      Unit{}
    case Tr.Act.host{_} Tr.Act.host{_} Inl{e}:
      K.ft(Empty, e)
    case Tr.Act.host{_} Tr.Act.host{_} Inr{e}:
      K.ft(Empty, e)

def single.more(c: Tr.Act, a: Tr.Act, +q: Tr.Acts(), +r: Tr.Acts(), h: Wy.Single(Con{c, Con{a, q}}), k: Wy.Single(Con{a, q}) -> Wy.Single(Con{a, r})) -> Wy.Single(Con{c, Con{a, r}}):
  match c a h k:
    case Tr.Act.turn{} _ h0 k0:
      k0(h0)
    case Tr.Act.bulk{_, _} _ h0 k0:
      k0(h0)
    case Tr.Act.host{_} Tr.Act.turn{} h0 k0:
      k0(h0)
    case Tr.Act.host{_} Tr.Act.bulk{_, _} h0 k0:
      k0(h0)
    case Tr.Act.host{_} Tr.Act.host{_} h0 _:
      h0

def single.snoc(as: Tr.Acts(), +c: Tr.Act, +a: Tr.Act, +e: Gc.Alt({Is.host(a) == False{} : Bool}, {Hosts.last(as, Is.host(c)) == False{} : Bool}), h: Wy.Single(Con{c, as})) -> Wy.Single(Con{c, Tr.Join(as, [a])}):
  match as e h:
    case Nil{} +e0 _:
      single.two(c, a, e0)
    case Con{+a1, +rest} +e0 h0:
      single.more(c, a1, rest, Tr.Join(rest, [a]), h0, k => single.snoc(rest, a1, a, e0, k))

def single(as: Tr.Acts(), +a: Tr.Act, +e: Gc.Alt({Is.host(a) == False{} : Bool}, {Hosts.last(as, False{}) == False{} : Bool}), h: Wy.Single(as)) -> Wy.Single(Tr.Join(as, [a])):
  match as e h:
    case Nil{} _ _:
      single.nil(a)
    case Con{+c, +rest} +e0 h0:
      single.snoc(rest, c, a, e0, h0)

def last.snoc(as: Tr.Acts(), +a: Tr.Act, +b: Bool) -> {Hosts.last(Tr.Join(as, [a]), b) == Is.host(a) : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      last.snoc(rest, a, Is.host(c))

def turns.con(c: Tr.Act, a: Tr.Act, +rest: Tr.Acts(), +r: Tr.Acts(), +h: {Wy.Turns(r) == Nat.add(Wy.Turns([a]), Wy.Turns(rest)) : Nat}) -> {Wy.Turns(Con{c, r}) == Nat.add(Wy.Turns([a]), Wy.Turns(Con{c, rest})) : Nat}:
  match c a h:
    case Tr.Act.host{_} _ h0:
      h0
    case Tr.Act.turn{} Tr.Act.turn{} h0:
      Equal.cong(Nat, Nat, x => 1n+x, Wy.Turns(r), 1n+Wy.Turns(rest), h0)
    case Tr.Act.turn{} Tr.Act.bulk{_, _} h0:
      Equal.cong(Nat, Nat, x => 1n+x, Wy.Turns(r), 1n+Wy.Turns(rest), h0)
    case Tr.Act.turn{} Tr.Act.host{_} h0:
      Equal.cong(Nat, Nat, x => 1n+x, Wy.Turns(r), Wy.Turns(rest), h0)
    case Tr.Act.bulk{_, _} Tr.Act.turn{} h0:
      Equal.cong(Nat, Nat, x => 1n+x, Wy.Turns(r), 1n+Wy.Turns(rest), h0)
    case Tr.Act.bulk{_, _} Tr.Act.bulk{_, _} h0:
      Equal.cong(Nat, Nat, x => 1n+x, Wy.Turns(r), 1n+Wy.Turns(rest), h0)
    case Tr.Act.bulk{_, _} Tr.Act.host{_} h0:
      Equal.cong(Nat, Nat, x => 1n+x, Wy.Turns(r), Wy.Turns(rest), h0)

def turns.snoc(as: Tr.Acts(), +a: Tr.Act) -> {Wy.Turns(Tr.Join(as, [a])) == Nat.add(Wy.Turns([a]), Wy.Turns(as)) : Nat}:
  match as:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(Wy.Turns([a]), 0n), Wy.Turns([a]), K.add.zero(Wy.Turns([a]))) : {Wy.Turns([a]) == _ : Nat}
      {==}
    case Con{+c, +rest}:
      turns.con(c, a, rest, Tr.Join(rest, [a]), turns.snoc(rest, a))

# What the way says of each step
# ------------------------------

# old: how many steps of the way the lane has made. q: the rule of its program
def Said(a: Tr.Act, +old: Bool, +more: Bool, +p: Part, +q: Ck.Rule, +ps: Bl.Spots(), +waits: Bool, +b: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.And(Hp.Ex(N.Halfs(), gs => Tr.Step(a, Part.two(p), d, v, d1, u, gs)), Gc.And(Gc.And(Sy.Step.says(a, old, more, waits, q, Part.two(p), d, v, d1, u), Sy.Places.same(ps, v, u)), Gc.And(Sy.Waits(a, waits, v, u, b), Gc.And(Gc.And(Wy.Looks(a, Part.two(p), d, v), Dp.Jumps(a, call.of(p), Part.prog(p), d, v, d1)), If(Bool.not(b), Dp.Both(u))))))

# no start of a function of the program, when the part ends at one
def Gate(p: Part, +d: S.Cpu) -> Data:
  match p:
    case Part{+call, _, _, _, +g}:
      If(call, {N.Enters(g, d) == False{} : Bool})

def Line(as: Tr.Acts(), +old: Nat, +p: Part, +q: Ck.Rule, +ps: Bl.Spots(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Gc.And({e == d : S.Cpu}, {y == v : Mm.Buffers})
    case Con{+a, +rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Bool, b => Gc.And(Gc.And(Said(a, Sy.Is.old(old), Sy.Is.more(rest), p, q, ps, waits, b, d, v, d1, u), Gate(p, d)), Line(rest, Nat.sub(old, 1n), p, q, ps, b, d1, u, e, y)))))

def Four(x: Maybe<&2, U32>) -> Bool:
  match x:
    case Some{4}:
      True{}
    case _:
      False{}

# a flag behind a step is one
def flag.grown(+waits: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +b: Bool, +h: S.Control.is(v, 0, 4), k: N.Break.grown(v, u)) -> Empty:
  (z, _) = k
  K.ft(Empty, Equal.cong(Maybe<&2, U32>, Bool, x => Four(x), Some{4}, Some{0}, Equal.trans(Maybe<&2, U32>, Some{4}, Me.Read(v, 0, 0), Some{0}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, 0), Some{4}, h), z)))

def flag.host(+waits: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +b: Bool, +c: Bool, h: N.Break.next(waits, v, u, b), k: N.Break.next(waits, v, u, c)) -> {b == c : Bool}:
  match h k:
    case Inl{Tuple{_, e}} Inl{Tuple{_, f}}:
      Equal.trans(Bool, b, True{}, c, e, Equal.sym(Bool, c, True{}, f))
    case Inr{Tuple{_, Tuple{_, e}}} Inr{Tuple{_, Tuple{_, f}}}:
      Equal.trans(Bool, b, False{}, c, e, Equal.sym(Bool, c, False{}, f))
    case Inl{Tuple{+z, _}} Inr{Tuple{g, _}}:
      Empty.absurd({b == c : Bool}, flag.grown(waits, v, u, b, z, g))
    case Inr{Tuple{g, _}} Inl{Tuple{+z, _}}:
      Empty.absurd({b == c : Bool}, flag.grown(waits, v, u, b, z, g))

def flag.one(a: Tr.Act, +waits: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +b: Bool, +c: Bool, h: Sy.Waits(a, waits, v, u, b), k: Sy.Waits(a, waits, v, u, c)) -> {b == c : Bool}:
  match a h k:
    case Tr.Act.turn{} h k:
      Equal.trans(Bool, b, False{}, c, h, Equal.sym(Bool, c, False{}, k))
    case Tr.Act.bulk{_, _} h k:
      Equal.trans(Bool, b, False{}, c, h, Equal.sym(Bool, c, False{}, k))
    case Tr.Act.host{_} h k:
      flag.host(waits, v, u, b, c, h, k)

# both make the step a from d and v
def One(+d1: S.Cpu, +u: Mm.Buffers, +b: Bool, +d2: S.Cpu, +w: Mm.Buffers, +c: Bool) -> Data:
  Gc.And({d1 == d2 : S.Cpu}, Gc.And({u == w : Mm.Buffers}, {b == c : Bool}))

def one.of(+a: Tr.Act, +waits: Bool, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +b: Bool, +gs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +c: Bool, +hs: N.Halfs(), o: Tr.One(d1, u, gs, d2, w, hs), +h: Sy.Waits(a, waits, v, u, b), +k: Sy.Waits(a, waits, v, w, c)) -> One(d1, u, b, d2, w, c):
  (x, (+z, _)) = o
  (x, (z, flag.one(a, waits, v, u, b, c, h, (%Equal.sym(Mm.Buffers, u, w, z) : Sy.Waits(a, waits, v, _, c); k))))

def one(+a: Tr.Act, +two: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +b: Bool, +d2: S.Cpu, +w: Mm.Buffers, +c: Bool, s: Hp.Ex(N.Halfs(), gs => Tr.Step(a, two, d, v, d1, u, gs)), t: Hp.Ex(N.Halfs(), gs => Tr.Step(a, two, d, v, d2, w, gs)), h: Sy.Waits(a, waits, v, u, b), k: Sy.Waits(a, waits, v, w, c)) -> One(d1, u, b, d2, w, c):
  (+gs, s1) = s
  (+hs, t1) = t
  one.of(a, waits, v, d1, u, b, gs, d2, w, c, hs, Tr.step.one(a, two, d, v, d1, u, gs, d2, w, hs, s1, t1), h, k)

def line.one(+as: Tr.Acts(), +old: Nat, +p: Part, +q: Ck.Rule, +ps: Bl.Spots(), +d1: S.Cpu, +u: Mm.Buffers, +b: Bool, +d2: S.Cpu, +w: Mm.Buffers, +c: Bool, +e: S.Cpu, +y: Mm.Buffers, o: One(d1, u, b, d2, w, c), h: Line(as, old, p, q, ps, b, d1, u, e, y)) -> Line(as, old, p, q, ps, c, d2, w, e, y):
  (+x, (+z, +k)) = o
  %x : Line(as, old, p, q, ps, c, _, w, e, y)
  %z : Line(as, old, p, q, ps, c, d1, _, e, y)
  %k : Line(as, old, p, q, ps, _, d1, u, e, y)
  h

def len(as: Tr.Acts()) -> Nat:
  List.length(&2, Tr.Act, as)

# behind the steps as that were made
def line.cut(as: Tr.Acts(), +r: Tr.Acts(), +p: Part, +q: Ck.Rule, +ps: Bl.Spots(), +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +z: S.Cpu, +u: Mm.Buffers, m: Made(as, p, waits, last, d, v, e, y), h: Line(Tr.Join(as, r), len(as), p, q, ps, waits, d, v, z, u)) -> Line(r, 0n, p, q, ps, last, e, y, z, u):
  match as m h:
    case Nil{} Tuple{+a, Tuple{+b, +c}} h0:
      %Equal.sym(S.Cpu, e, d, a) : Line(r, 0n, p, q, ps, last, _, y, z, u)
      %Equal.sym(Mm.Buffers, y, v, b) : Line(r, 0n, p, q, ps, last, d, _, z, u)
      %Equal.sym(Bool, last, waits, c) : Line(r, 0n, p, q, ps, _, d, v, z, u)
      h0
    case Con{+a, +rest} Tuple{+d1, Tuple{+w, Tuple{+b, Tuple{Tuple{Tuple{s, Tuple{f, _}}, _}, more}}}} Tuple{+d2, Tuple{+w2, Tuple{+c, Tuple{Tuple{Tuple{t, Tuple{_, Tuple{g, _}}}, _}, k}}}}:
      line.cut(rest, r, p, q, ps, b, last, d1, w, e, y, z, u, more, (%K.sub.zero(len(rest)) : Line(Tr.Join(rest, r), _, p, q, ps, b, d1, w, z, u); line.one(Tr.Join(rest, r), Nat.sub(1n+len(rest), 1n), p, q, ps, d2, w2, c, d1, w, b, z, u, one(a, Part.two(p), waits, d, v, d2, w2, c, d1, w, b, t, s, g, f), k)))

# From the law of a part
# ----------------------

def at(-F: (S.Cpu -> Mm.Buffers -> Type), +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), o: Tr.One(d, u, gs, d2, w, hs), h: F(d)(u)) -> F(d2)(w):
  (+a, (+b, _)) = o
  %a : F(_)(w)
  %b : F(d)(_)
  h

def Front(as: Tr.Acts(), +p: Part, +d: S.Cpu) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{_, _}:
      Gate(p, d)

def front(rest: Tr.Acts(), +p: Part, +d: S.Cpu, h: If(call.of(p), Dp.Between(rest, Part.prog(p), d))) -> Front(rest, p, d):
  match rest p h:
    case Nil{} _ _:
      Unit{}
    case Con{_, _} Part{_, _, _, _, _} h0:
      h0

# Before, behind its first step
def Passed(c: Bool, +a: Tr.Act, +rest: Tr.Acts(), +p: Part, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  If(c, Gc.And(Dp.Between(rest, Part.prog(p), d1), Dp.Before(rest, Part.prog(p), d1, u)))

def passed(c: Bool, +a: Tr.Act, +rest: Tr.Acts(), +p: Part, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +s: Tr.Step(a, N.Prog.two(Part.prog(p)), d, v, d1, u, gs), h: If(c, Dp.Before(Con{a, rest}, Part.prog(p), d, v))) -> Passed(c, a, rest, p, d1, u):
  match c h:
    case False{} _:
      Unit{}
    case True{} Tuple{+d2, Tuple{+w, Tuple{+hs, Tuple{t, k}}}}:
      at(x => y => Gc.And(Dp.Between(rest, Part.prog(p), x), Dp.Before(rest, Part.prog(p), x, y)), d2, w, hs, d1, u, gs, Tr.step.one(a, N.Prog.two(Part.prog(p)), d, v, d2, w, hs, d1, u, gs, t, s), k)

def passed.front(c: Bool, +a: Tr.Act, +rest: Tr.Acts(), +p: Part, +d1: S.Cpu, +u: Mm.Buffers, h: Passed(c, a, rest, p, d1, u)) -> If(c, Dp.Between(rest, Part.prog(p), d1)):
  match c h:
    case True{} Tuple{x, _}:
      x
    case False{} _:
      Unit{}

def passed.rest(c: Bool, +a: Tr.Act, +rest: Tr.Acts(), +p: Part, +d1: S.Cpu, +u: Mm.Buffers, h: Passed(c, a, rest, p, d1, u)) -> If(c, Dp.Before(rest, Part.prog(p), d1, u)):
  match c h:
    case True{} Tuple{_, x}:
      x
    case False{} _:
      Unit{}

# Says and Counted behind the first step
def Tells(+a: Tr.Act, +rest: Tr.Acts(), +old: Nat, +p: Part, +q: Ck.Rule, +ps: Bl.Spots(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(Bool, b => Gc.And(Gc.And(Gc.And(Sy.Step.says(a, Sy.Is.old(old), Sy.Is.more(rest), waits, q, Part.two(p), d, v, d1, u), Sy.Places.same(ps, v, u)), Sy.Waits(a, waits, v, u, b)), Sy.Says(rest, Nat.sub(old, 1n), b, q, ps, Part.two(p), d1, u)))

def Counts(+a: Tr.Act, +rest: Tr.Acts(), +p: Part, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(Bool, b => Gc.And(Gc.And(Sy.Waits(a, waits, v, u, b), Gc.And(Wy.Looks(a, Part.two(p), d, v), Dp.Jumps(a, call.of(p), Part.prog(p), d, v, d1))), Gc.And(Bool.pick(Data, b, Unit, Dp.Both(u)), Dp.Counted(rest, call.of(p), b, Part.prog(p), d1, u))))

def tells(+a: Tr.Act, +rest: Tr.Acts(), +old: Nat, +p: Part, +q: Ck.Rule, +ps: Bl.Spots(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +s: Tr.Step(a, Part.two(p), d, v, d1, u, gs), h: Sy.Says(Con{a, rest}, old, waits, q, ps, Part.two(p), d, v)) -> Tells(a, rest, old, p, q, ps, waits, d, v, d1, u):
  (+d2, (+w, (+hs, (t, (x, (y, (+b, (z, k)))))))) = h
  at(c => m => Tells(a, rest, old, p, q, ps, waits, d, v, c, m), d2, w, hs, d1, u, gs, Tr.step.one(a, Part.two(p), d, v, d2, w, hs, d1, u, gs, t, s), (b, (((x, y), z), k)))

def counts(+a: Tr.Act, +rest: Tr.Acts(), +p: Part, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +s: Tr.Step(a, Part.two(p), d, v, d1, u, gs), h: Dp.Counted(Con{a, rest}, call.of(p), waits, Part.prog(p), d, v)) -> Counts(a, rest, p, waits, d, v, d1, u):
  (+d2, (+w, (+hs, (+b, ((t, x), (l, (n, k))))))) = h
  at(c => m => Counts(a, rest, p, waits, d, v, c, m), d2, w, hs, d1, u, gs, Tr.step.one(a, Part.two(p), d, v, d2, w, hs, d1, u, gs, t, s), (b, ((x, l), (n, k))))

def counted.if(b: Bool, +u: Mm.Buffers, h: Bool.pick(Data, b, Unit, Dp.Both(u))) -> If(Bool.not(b), Dp.Both(u)):
  match b h:
    case True{} _:
      Unit{}
    case False{} h0:
      h0

def line.con(+a: Tr.Act, +rest: Tr.Acts(), +old: Nat, +p: Part, +q: Ck.Rule, +ps: Bl.Spots(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +e: S.Cpu, +y: Mm.Buffers, +s: Tr.Step(a, Part.two(p), d, v, d1, u, gs), x: Tells(a, rest, old, p, q, ps, waits, d, v, d1, u), c: Counts(a, rest, p, waits, d, v, d1, u), g: Gate(p, d),
  k: @+b: Bool -> Sy.Says(rest, Nat.sub(old, 1n), b, q, ps, Part.two(p), d1, u) -> Dp.Counted(rest, call.of(p), b, Part.prog(p), d1, u) -> Line(rest, Nat.sub(old, 1n), p, q, ps, b, d1, u, e, y)) -> Line(Con{a, rest}, old, p, q, ps, waits, d, v, e, y):
  (+b, ((x1, +w1), x2)) = x
  (+b2, ((+w2, l), (+n, c2))) = c
  +eb = {flag.one(a, waits, v, u, b2, b, w2, w1) : {b2 == b : Bool}}
  (d1, (u, (b, ((((gs, s), (x1, (w1, (l, (%eb : If(Bool.not(_), Dp.Both(u)); counted.if(b2, u, n)))))), g), k(b, x2, (%eb : Dp.Counted(rest, call.of(p), _, Part.prog(p), d1, u); c2))))))

def st2(p: Part, +a: Tr.Act, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), h: Tr.Step(a, Part.two(p), d, v, d1, u, gs)) -> Tr.Step(a, N.Prog.two(Part.prog(p)), d, v, d1, u, gs):
  match p:
    case Part{_, _, _, _, _}:
      h

def line.go(+a: Tr.Act, +rest: Tr.Acts(), +old: Nat, +p: Part, +q: Ck.Rule, +ps: Bl.Spots(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +e: S.Cpu, +y: Mm.Buffers, +s: Tr.Step(a, Part.two(p), d, v, d1, u, gs), x: Tells(a, rest, old, p, q, ps, waits, d, v, d1, u), c: Counts(a, rest, p, waits, d, v, d1, u), g: Gate(p, d), +f: Passed(call.of(p), a, rest, p, d1, u),
  k: @+b: Bool -> Sy.Says(rest, Nat.sub(old, 1n), b, q, ps, Part.two(p), d1, u) -> Dp.Counted(rest, call.of(p), b, Part.prog(p), d1, u) -> Front(rest, p, d1) -> If(call.of(p), Dp.Before(rest, Part.prog(p), d1, u)) -> Line(rest, Nat.sub(old, 1n), p, q, ps, b, d1, u, e, y)) -> Line(Con{a, rest}, old, p, q, ps, waits, d, v, e, y):
  line.con(a, rest, old, p, q, ps, waits, d, v, d1, u, gs, e, y, s, x, c, g, b => w => z => k(b, w, z, front(rest, p, d1, passed.front(call.of(p), a, rest, p, d1, u, f)), passed.rest(call.of(p), a, rest, p, d1, u, f)))

# LEMMA
def line(as: Tr.Acts(), +old: Nat, +p: Part, +q: Ck.Rule, +ps: Bl.Spots(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +hs: N.Halfs(), t: Tr.Track(as, Part.two(p), d, v, e, y, hs), s: Sy.Says(as, old, waits, q, ps, Part.two(p), d, v), c: Dp.Counted(as, call.of(p), waits, Part.prog(p), d, v), g: Front(as, p, d), f: If(call.of(p), Dp.Before(as, Part.prog(p), d, v))) ->
  Line(as, old, p, q, ps, waits, d, v, e, y):
  match as t s c g f:
    case Nil{} Tuple{a, Tuple{b, _}} _ _ _ _:
      (a, b)
    case Con{+a, +rest} Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{+st, Tuple{_, +t1}}}}}} s0 c0 g0 f0:
      line.go(a, rest, old, p, q, ps, waits, d, v, d1, u, gs, e, y, st, tells(a, rest, old, p, q, ps, waits, d, v, d1, u, gs, st, s0), counts(a, rest, p, waits, d, v, d1, u, gs, st, c0), g0, passed(call.of(p), a, rest, p, d, v, d1, u, gs, st2(p, a, d, v, d1, u, gs, st), f0),
        b => x => z => w => j => line(rest, Nat.sub(old, 1n), p, q, ps, b, d1, u, e, y, ks, t1, x, z, w, j))

# The next step
# -------------

def step.to(+a: Tr.Act, +p: Part, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w2: Mm.Buffers, +d1: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +r: Tr.Acts(), +b: Bool, +last: Bool, +e: S.Cpu, +y: Mm.Buffers, +st: Tr.Step(a, Part.two(p), d, v, d1, w, gs), s: Hp.Ex(N.Halfs(), gs => Tr.Step(a, Part.two(p), d, v, d2, w2, gs)), h: Made(r, p, b, last, d2, w2, e, y)) -> Made(r, p, b, last, d1, w, e, y):
  (+hs, t) = s
  at(x => m => Made(r, p, b, last, x, m, e, y), d2, w2, hs, d1, w, gs, Tr.step.one(a, Part.two(p), d, v, d2, w2, hs, d1, w, gs, t, st), h)

# the schedule passed a place before its end: so the lane went on from there
def made.cut(as: Tr.Acts(), +r: Tr.Acts(), +p: Part, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +z: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), t: Tr.Track(as, Part.two(p), d, v, z, u, hs), h: Made(Tr.Join(as, r), p, waits, last, d, v, e, y)) -> Hp.Ex(Bool, b => Made(r, p, b, last, z, u, e, y)):
  match as t h:
    case Nil{} Tuple{+a, Tuple{+b, _}} h0:
      (waits, (%Equal.sym(S.Cpu, z, d, a) : Made(r, p, waits, last, _, u, e, y); (%Equal.sym(Mm.Buffers, u, v, b) : Made(r, p, waits, last, d, _, e, y); h0)))
    case Con{+a, +rest} Tuple{+d1, Tuple{+w, Tuple{+gs, Tuple{+ks, Tuple{+st, Tuple{_, +t1}}}}}} Tuple{+d2, Tuple{+w2, Tuple{+b, Tuple{Tuple{Tuple{s, _}, _}, more}}}}:
      made.cut(rest, r, p, b, last, d1, w, e, y, z, u, ks, t1, step.to(a, p, d, v, d2, w2, d1, w, gs, Tr.Join(rest, r), b, last, e, y, st, s, more))

def open.of(a: Tr.Act, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Hp.Ex(N.Halfs(), gs => Tr.Step(a, two, d, v, d1, u, gs))) -> N.Status.open(v):
  match a h:
    case Tr.Act.turn{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{z, _}, _}, _}}}}}:
      Inl{z}
    case Tr.Act.bulk{_, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{Tuple{z, _}, _}}}, _}}}}}}:
      Inl{z}
    case Tr.Act.host{_} Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{o, _}}}}, _}}}:
      o

def opens(p: Part, +d: S.Cpu, +v: Mm.Buffers, o: N.Status.open(v), g: Gate(p, d)) -> Opens(p, d, v):
  match p:
    case Part{_, _, _, _, _}:
      (o, g)

def cells.cut(as: Tr.Acts(), +a: Tr.Act, +rest: Tr.Acts(), +group: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, h: Wy.Cells(len(as), Tr.Join(as, Con{a, rest}), group, two, z, v)) -> Wy.Cells.at(a, group, two, z, v):
  match as:
    case Nil{}:
      h
    case Con{_, +r}:
      cells.cut(r, a, rest, group, two, z, v, h)

def turns.le(a: Tr.Act, +x: Nat, +y: Nat, h: Gc.Le(x, y)) -> Gc.Le(Nat.add(Wy.Turns([a]), x), Nat.add(Wy.Turns([a]), y)):
  match a:
    case Tr.Act.turn{}:
      h
    case Tr.Act.bulk{_, _}:
      h
    case Tr.Act.host{_}:
      h

def turns.one(a: Tr.Act, +r: Tr.Acts()) -> {Nat.add(Wy.Turns([a]), Wy.Turns(r)) == Wy.Turns(Con{a, r}) : Nat}:
  match a:
    case Tr.Act.turn{}:
      {==}
    case Tr.Act.bulk{_, _}:
      {==}
    case Tr.Act.host{_}:
      {==}

def turns.part(as: Tr.Acts(), +a: Tr.Act, +rest: Tr.Acts()) -> Gc.Le(Wy.Turns(Tr.Join(as, [a])), Wy.Turns(Tr.Join(as, Con{a, rest}))):
  match as:
    case Nil{}:
      %turns.one(a, rest) : Gc.Le(Wy.Turns([a]), _)
      %K.add.zero(Wy.Turns([a])) : Gc.Le(_, Nat.add(Wy.Turns([a]), Wy.Turns(rest)))
      turns.le(a, 0n, Wy.Turns(rest), K.le.of_zero(Wy.Turns(rest)))
    case Con{+c, +r}:
      %turns.one(c, Tr.Join(r, [a])) : Gc.Le(_, Wy.Turns(Con{c, Tr.Join(r, Con{a, rest})}))
      %turns.one(c, Tr.Join(r, Con{a, rest})) : Gc.Le(Nat.add(Wy.Turns([c]), Wy.Turns(Tr.Join(r, [a]))), _)
      turns.le(c, Wy.Turns(Tr.Join(r, [a])), Wy.Turns(Tr.Join(r, Con{a, rest})), turns.part(r, a, rest))

# the next step is a, to d1 and u
def Ahead(+p: Part, +group: Bool, +n: Nat, +as: Tr.Acts(), +ps: Bl.Spots(), +last: Bool, +e: S.Cpu, +y: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Act, a => Hp.Ex(Bool, more => Hp.Ex(Ck.Rule, q => Hp.Ex(Bool, b => Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Gc.And(Gc.And(Said(a, False{}, more, p, q, ps, last, b, e, y, d1, u), Opens(p, e, y)), Gc.And(Wy.Cells.at(a, group, Part.two(p), e, y), Gc.Le(Wy.Turns(Tr.Join(as, [a])), n)))))))))

def Next(-P: (S.Cpu -> Mm.Buffers -> Type), +p: Part, +group: Bool, +n: Nat, +as: Tr.Acts(), +ps: Bl.Spots(), +last: Bool, +e: S.Cpu, +y: Mm.Buffers) -> Type:
  Either<P(e)(y), Ahead(p, group, n, as, ps, last, e, y)>

def on(-P: (S.Cpu -> Mm.Buffers -> Type), +p: Part, +group: Bool, +n: Nat, +as: Tr.Acts(), r: Tr.Acts(), +ps: Bl.Spots(), +last: Bool, +q: Ck.Rule, +e: S.Cpu, +y: Mm.Buffers, +z: S.Cpu, +u: Mm.Buffers, l: Line(r, 0n, p, q, ps, last, e, y, z, u), +le: Gc.Le(Wy.Turns(Tr.Join(as, r)), n), c: Wy.Cells(len(as), Tr.Join(as, r), group, Part.two(p), e, y), x: P(z)(u)) -> Next(P, p, group, n, as, ps, last, e, y):
  match r l c:
    case Nil{} Tuple{+a, +b} _:
      Inl{(%a : P(_)(y); (%b : P(z)(_); x))}
    case Con{+a, +rest} Tuple{+d1, Tuple{+w, Tuple{+b, Tuple{Tuple{Tuple{+s, more}, g}, _}}}} c0:
      Inr{(a, (Sy.Is.more(rest), (q, (b, (d1, (w, (((s, more), opens(p, e, y, open.of(a, Part.two(p), e, y, d1, w, s), g)), (cells.cut(as, a, rest, group, Part.two(p), e, y, c0), K.le.trans(Wy.Turns(Tr.Join(as, [a])), Wy.Turns(Tr.Join(as, Con{a, rest})), n, turns.part(as, a, rest), le)))))))))}

def shut(r: Tr.Acts(), -X: Type, -F: Type, +p: Part, +b: Bool, +last: Bool, +z: S.Cpu, +u: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, h: Made(r, p, b, last, z, u, e, y), f: F, no: F -> Opens(p, z, u) -> Empty, nil: F -> {r == Nil{} : Tr.Acts()} -> X) -> X:
  match r h:
    case Nil{} _:
      nil(f, {==})
    case Con{_, _} Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, o}, _}}}}:
      Empty.absurd(X, no(f, o))

def Part.of(+z: X.Fixed, +call: Bool, +waits: Bool) -> Part:
  Part{call, Dp.Free(z), X.Fixed.most(z), waits, X.Fixed.g(z)}

def gives.if(fr: Bool, +as: Tr.Acts(), +most: U32, +g: N.Prog, +call: Bool, +w0: Bool, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, m: Made(as, Part{call, fr, most, w0, g}, waits, last, d, v, e, y)) -> Bool.pick(Data, fr, Wy.Gives(as, most, N.Prog.two(g), d, v), Unit):
  match fr:
    case True{}:
      gives.of(as, Part{call, True{}, most, w0, g}, waits, last, d, v, e, y, {==}, m)
    case False{}:
      Unit{}

def front.of(as: Tr.Acts(), +p: Part, +d: S.Cpu, g: Gate(p, d)) -> Front(as, p, d):
  match as:
    case Nil{}:
      Unit{}
    case Con{_, _}:
      g

# no end of the part is a place from which the lane goes on
def Closed(-P: (S.Cpu -> Mm.Buffers -> Type), +p: Part) -> Type:
  @+d: S.Cpu -> @+v: Mm.Buffers -> P(d)(v) -> Opens(p, d, v) -> Empty

def shut.ex(+r: Tr.Acts(), -X: Type, -F: Type, +p: Part, +last: Bool, +z: S.Cpu, +u: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, h: Hp.Ex(Bool, b => Made(r, p, b, last, z, u, e, y)), f: F, no: F -> Opens(p, z, u) -> Empty, nil: F -> {r == Nil{} : Tr.Acts()} -> X) -> X:
  (+b, k) = h
  shut(r, X, F, p, b, last, z, u, e, y, k, f, no, nil)

def nil.back(+as: Tr.Acts(), +bs: Tr.Acts(), +r: Tr.Acts(), +j: {as == Tr.Join(bs, r) : Tr.Acts()}, +f: {r == Nil{} : Tr.Acts()}) -> {bs == Tr.Join(as, Nil{}) : Tr.Acts()}:
  Equal.trans(Tr.Acts(), bs, as, Tr.Join(as, Nil{}), Equal.sym(Tr.Acts(), as, bs, Equal.trans(Tr.Acts(), as, Tr.Join(bs, Nil{}), bs, (%f : {as == Tr.Join(bs, _) : Tr.Acts()}; j), K.app.nil(Tr.Act, bs))), Equal.sym(Tr.Acts(), Tr.Join(as, Nil{}), as, K.app.nil(Tr.Act, as)))

def next.on(-P: (S.Cpu -> Mm.Buffers -> Type), +call: Bool, +waits: Bool, +z: X.Fixed, +n: Nat, +group: Bool, +as: Tr.Acts(), +bs: Tr.Acts(), +r: Tr.Acts(), +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +e2: S.Cpu, +u: Mm.Buffers, +q: Ck.Rule, +m: Made(as, Part.of(z, call, waits), waits, last, d, v, e, y), +g: Gate(Part.of(z, call, waits), d),
  +j: {bs == Tr.Join(as, r) : Tr.Acts()}, +le: Gc.Le(Wy.Turns(bs), n), +c: Wy.Cells(len(as), bs, group, N.Prog.two(X.Fixed.g(z)), e, y), +t: Tr.Track(bs, N.Prog.two(X.Fixed.g(z)), d, v, e2, u, Nil{}), +b: If(call, Dp.Before(bs, X.Fixed.g(z), d, v)),
  +co: Dp.Counted(bs, call, waits, X.Fixed.g(z), d, v), +s: Sy.Says(bs, len(as), waits, q, Dp.Two(N.Prog.layout(X.Fixed.g(z))), N.Prog.two(X.Fixed.g(z)), d, v), x: P(e2)(u)) -> Next(P, Part.of(z, call, waits), group, n, as, Dp.Two(N.Prog.layout(X.Fixed.g(z))), last, e, y):
  on(P, Part.of(z, call, waits), group, n, as, r, Dp.Two(N.Prog.layout(X.Fixed.g(z))), last, q, e, y, e2, u,
    line.cut(as, r, Part.of(z, call, waits), q, Dp.Two(N.Prog.layout(X.Fixed.g(z))), waits, last, d, v, e, y, e2, u, m, (%j : Line(_, len(as), Part.of(z, call, waits), q, Dp.Two(N.Prog.layout(X.Fixed.g(z))), waits, d, v, e2, u); line(bs, len(as), Part.of(z, call, waits), q, Dp.Two(N.Prog.layout(X.Fixed.g(z))), waits, d, v, e2, u, Nil{}, t, s, co, front.of(bs, Part.of(z, call, waits), d, g), b))),
    (%j : Gc.Le(Wy.Turns(_), n); le), (%j : Wy.Cells(len(as), _, group, N.Prog.two(X.Fixed.g(z)), e, y); c), x)

def next.past(-P: (S.Cpu -> Mm.Buffers -> Type), +call: Bool, +waits: Bool, +z: X.Fixed, +n: Nat, +group: Bool, +as: Tr.Acts(), +bs: Tr.Acts(), +r: Tr.Acts(), +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +e2: S.Cpu, +u: Mm.Buffers, +q: Ck.Rule, +m: Made(as, Part.of(z, call, waits), waits, last, d, v, e, y), +g: Gate(Part.of(z, call, waits), d), no: Closed(P, Part.of(z, call, waits)),
  +j: {as == Tr.Join(bs, r) : Tr.Acts()}, +le: Gc.Le(Wy.Turns(bs), n), +c: Wy.Cells(len(as), bs, group, N.Prog.two(X.Fixed.g(z)), e, y), +t: Tr.Track(bs, N.Prog.two(X.Fixed.g(z)), d, v, e2, u, Nil{}), +b: If(call, Dp.Before(bs, X.Fixed.g(z), d, v)),
  +co: Dp.Counted(bs, call, waits, X.Fixed.g(z), d, v), +s: Sy.Says(bs, len(as), waits, q, Dp.Two(N.Prog.layout(X.Fixed.g(z))), N.Prog.two(X.Fixed.g(z)), d, v), x: P(e2)(u)) -> Next(P, Part.of(z, call, waits), group, n, as, Dp.Two(N.Prog.layout(X.Fixed.g(z))), last, e, y):
  shut.ex(r, Next(P, Part.of(z, call, waits), group, n, as, Dp.Two(N.Prog.layout(X.Fixed.g(z))), last, e, y), P(e2)(u), Part.of(z, call, waits), last, e2, u, e, y, made.cut(bs, r, Part.of(z, call, waits), waits, last, d, v, e, y, e2, u, Nil{}, t, (%j : Made(_, Part.of(z, call, waits), waits, last, d, v, e, y); m)), x, no(e2)(u),
    x1 => +f => next.on(P, call, waits, z, n, group, as, bs, Nil{}, last, d, v, e, y, e2, u, q, m, g, nil.back(as, bs, r, j, f), le, c, t, b, co, s, x1))

def next.of(-P: (S.Cpu -> Mm.Buffers -> Type), +call: Bool, +waits: Bool, +z: X.Fixed, +n: Nat, +group: Bool, +as: Tr.Acts(), +bs: Tr.Acts(), +r: Tr.Acts(), +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +e2: S.Cpu, +u: Mm.Buffers, +q: Ck.Rule, +m: Made(as, Part.of(z, call, waits), waits, last, d, v, e, y), +g: Gate(Part.of(z, call, waits), d), no: Closed(P, Part.of(z, call, waits)),
  a: Gc.Alt({as == Tr.Join(bs, r) : Tr.Acts()}, {bs == Tr.Join(as, r) : Tr.Acts()}), +le: Gc.Le(Wy.Turns(bs), n), +c: Wy.Cells(len(as), bs, group, N.Prog.two(X.Fixed.g(z)), e, y), +t: Tr.Track(bs, N.Prog.two(X.Fixed.g(z)), d, v, e2, u, Nil{}), +b: If(call, Dp.Before(bs, X.Fixed.g(z), d, v)),
  +co: Dp.Counted(bs, call, waits, X.Fixed.g(z), d, v), +s: Sy.Says(bs, len(as), waits, q, Dp.Two(N.Prog.layout(X.Fixed.g(z))), N.Prog.two(X.Fixed.g(z)), d, v), x: P(e2)(u)) -> Next(P, Part.of(z, call, waits), group, n, as, Dp.Two(N.Prog.layout(X.Fixed.g(z))), last, e, y):
  match a:
    case Inl{+j}:
      next.past(P, call, waits, z, n, group, as, bs, r, last, d, v, e, y, e2, u, q, m, g, no, j, le, c, t, b, co, s, x)
    case Inr{+j}:
      next.on(P, call, waits, z, n, group, as, bs, r, last, d, v, e, y, e2, u, q, m, g, j, le, c, t, b, co, s, x)

# what Way gives
def Goes(-P: (S.Cpu -> Mm.Buffers -> Type), +call: Bool, +waits: Bool, +z: X.Fixed, +n: Nat, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers) -> Type:
  +g = {X.Fixed.g(z) : N.Prog}
  +two = {N.Prog.two(g) : Nat}
  Sigma<Tr.Acts(), bs => Sigma<S.Cpu, e => Sigma<Mm.Buffers, u => Gc.And(Gc.And(Sy.Along(as, bs), Gc.And(Gc.Le(Wy.Turns(bs), n), Wy.Cells(List.length(&2, Tr.Act, as), bs, group, two, zh, vh))), Gc.And(Tr.Track(bs, two, d, v, e, u, Nil{}), Gc.And(Bool.pick(Data, call, Dp.Before(bs, g, d, v), Unit),
    Gc.And(Dp.Counted(bs, call, waits, g, d, v), Hp.Ex(Ck.Rule, q => Sy.Says(bs, List.length(&2, Tr.Act, as), waits, q, Dp.Two(N.Prog.layout(g)), two, d, v)))))) & P(e)(u)>>>

def next.way(-P: (S.Cpu -> Mm.Buffers -> Type), +call: Bool, +waits: Bool, +z: X.Fixed, +n: Nat, +group: Bool, +as: Tr.Acts(), +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +m: Made(as, Part.of(z, call, waits), waits, last, d, v, e, y), +g: Gate(Part.of(z, call, waits), d), no: Closed(P, Part.of(z, call, waits)), h: Goes(P, call, waits, z, n, group, as, d, v, e, y)) ->
  Next(P, Part.of(z, call, waits), group, n, as, Dp.Two(N.Prog.layout(X.Fixed.g(z))), last, e, y):
  (+bs, h1) = h
  (+e2, h2) = h1
  (+u, h3) = h2
  ((((+r, a), (+le, +c)), (+t, (+b, (+co, (+q, +s))))), x) = h3
  next.of(P, call, waits, z, n, group, as, bs, r, last, d, v, e, y, e2, u, q, m, g, no, a, le, c, t, b, co, s, x)

def asked(-P: (S.Cpu -> Mm.Buffers -> Type), +call: Bool, +waits: Bool, +z: X.Fixed, +n: Nat, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, w: Dp.Way(P, call, waits, z, n, d, v), +sg: Wy.Single(as), t: Hp.Ex(N.Halfs(), hs => Tr.Track(as, N.Prog.two(X.Fixed.g(z)), d, v, e, y, hs)), +h: Sy.Hosted(as, waits, 0n, N.Prog.two(X.Fixed.g(z)), d, v),
  +gv: Bool.pick(Data, Dp.Free(z), Wy.Gives(as, X.Fixed.most(z), N.Prog.two(X.Fixed.g(z)), d, v), Unit)) -> Goes(P, call, waits, z, n, group, as, d, v, e, y):
  (+hh, +t1) = t
  w(group)(as)(e)(y)(hh)(t1)(h)(sg)(gv)

# LEMMA
def next(-P: (S.Cpu -> Mm.Buffers -> Type), +call: Bool, +waits: Bool, +z: X.Fixed, +n: Nat, +group: Bool, +as: Tr.Acts(), +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, w: Dp.Way(P, call, waits, z, n, d, v), +m: Made(as, Part.of(z, call, waits), waits, last, d, v, e, y), +sg: Wy.Single(as), +g: Gate(Part.of(z, call, waits), d), no: Closed(P, Part.of(z, call, waits))) ->
  Next(P, Part.of(z, call, waits), group, n, as, Dp.Two(N.Prog.layout(X.Fixed.g(z))), last, e, y):
  next.way(P, call, waits, z, n, group, as, last, d, v, e, y, m, g, no, asked(P, call, waits, z, n, group, as, d, v, e, y, w, sg, tracked(as, Part.of(z, call, waits), waits, last, d, v, e, y, m), hosted(as, Part.of(z, call, waits), waits, last, d, v, e, y, m),
    gives.if(Dp.Free(z), as, X.Fixed.most(z), X.Fixed.g(z), call, waits, waits, last, d, v, e, y, m)))
