# The parts of a way, one behind the other
# ========================================
#
# For the laws of ./lanes_done_parts.bend. Legs: Way of that file, in one piece: each step of the way says all that is known of it (Told), and the schedule says the same of each of its steps (Came). The rule of the program is the one that allows all. P knows whether an answer of the host waits where the part ends.
#
# LEMMA join: n1 turns to P, and from each P n2 turns to Q, are n1 + n2 turns to Q. LEMMA way: Legs give Way.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_reached.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/rule.bend as Ru
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_block.bend as Bl
import ./lanes_done_parts.bend as Dp
import ./lanes_done_way.bend as Dw
import ./lanes_now.bend as N
import ./lanes_says.bend as Sy
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy
import ./lanes_x2.bend as X

def Places(p: Dw.Part) -> Bl.Spots():
  match p:
    case Dw.Part{_, _, _, _, g}:
      Dp.Two(N.Prog.layout(g))

# The schedule
# ------------

# from d and v to e and y. last: whether an answer waits there
def Came(as: Tr.Acts(), +p: Dw.Part, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Gc.And({e == d : S.Cpu}, Gc.And({y == v : Mm.Buffers}, {last == waits : Bool}))
    case Con{+a, rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Bool, b => Gc.And(Dw.Steps(a, p, waits, b, d, v, d1, u), Came(rest, p, b, last, d1, u, e, y)))))

# The way
# -------

def Told(+a: Tr.Act, +old: Bool, +more: Bool, +p: Dw.Part, +waits: Bool, +b: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Tr.Step(a, Dw.Part.two(p), d, v, d1, u, Nil{}), Dw.Gate(p, d)), Gc.And(Gc.And(Sy.Step.says(a, old, more, waits, Ck.Rule.all(), Dw.Part.two(p), d, v, d1, u), Sy.Places.same(Places(p), v, u)),
    Gc.And(Sy.Waits(a, waits, v, u, b), Gc.And(Gc.And(Wy.Looks(a, Dw.Part.two(p), d, v), Dp.Jumps(a, Dw.call.of(p), Dw.Part.prog(p), d, v, d1)), Bool.pick(Data, b, Unit, Dp.Both(u))))))

def Ran(as: Tr.Acts(), +old: Nat, +p: Dw.Part, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Gc.And({e == d : S.Cpu}, Gc.And({y == v : Mm.Buffers}, {last == waits : Bool}))
    case Con{+a, +rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Bool, b => Gc.And(Told(a, Sy.Is.old(old), Sy.Is.more(rest), p, waits, b, d, v, d1, u), Ran(rest, Nat.sub(old, 1n), p, b, last, d1, u, e, y)))))

# what a schedule gets. zh, vh: its end
def Gone(-P: (Bool -> S.Cpu -> Mm.Buffers -> Type), +p: Dw.Part, +waits: Bool, +n: Nat, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers) -> Type:
  Sigma<Tr.Acts(), bs => Sigma<S.Cpu, e => Sigma<Mm.Buffers, u => Sigma<Bool, b => Gc.And(Gc.And(Sy.Along(as, bs), Gc.And(Gc.Le(Wy.Turns(bs), n), Wy.Cells(Dw.len(as), bs, group, Dw.Part.two(p), zh, vh))), Ran(bs, Dw.len(as), p, waits, b, d, v, e, u)) & P(b)(e)(u)>>>>

def Legs(-P: (Bool -> S.Cpu -> Mm.Buffers -> Type), +p: Dw.Part, +waits: Bool, +n: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Type:
  @+group: Bool -> @+as: Tr.Acts() -> @+last: Bool -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> Came(as, p, waits, last, d, v, zh, vh) -> Wy.Single(as) -> Gone(P, p, waits, n, group, as, d, v, zh, vh)

# One way behind another
# ----------------------

# how many of the steps that were made are behind as
def Past(as: Tr.Acts(), +old: Nat) -> Nat:
  match as:
    case Nil{}:
      old
    case Con{_, rest}:
      Past(rest, Nat.sub(old, 1n))

def past.len(as: Tr.Acts(), +r: Tr.Acts()) -> {Past(as, Dw.len(Tr.Join(as, r))) == Dw.len(r) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      %Equal.sym(Nat, Nat.sub(1n+Dw.len(Tr.Join(rest, r)), 1n), Dw.len(Tr.Join(rest, r)), K.sub.zero(Dw.len(Tr.Join(rest, r)))) : {Past(rest, _) == Dw.len(r) : Nat}
      past.len(rest, r)

def past.zero(as: Tr.Acts()) -> {Past(as, 0n) == 0n : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      past.zero(rest)

def past.all(as: Tr.Acts(), +r: Tr.Acts()) -> {Past(Tr.Join(as, r), Dw.len(as)) == 0n : Nat}:
  match as:
    case Nil{}:
      past.zero(r)
    case Con{+a, +rest}:
      %Equal.sym(Nat, Nat.sub(1n+Dw.len(rest), 1n), Dw.len(rest), K.sub.zero(Dw.len(rest))) : {Past(Tr.Join(rest, r), _) == 0n : Nat}
      past.all(rest, r)

# a lane that goes on is as Status says it, whatever comes next
def status.zero(m1: Bool, m2: Bool, +x: Bool, h: {Sy.Status.of(Some{0}, m1, x) == True{} : Bool}) -> {Sy.Status.of(Some{0}, m2, x) == True{} : Bool}:
  match m1 m2 h:
    case True{} True{} h0:
      h0
    case True{} False{} h0:
      h0
    case False{} True{} h0:
      h0
    case False{} False{} h0:
      h0

def status.four(m1: Bool, m2: Bool, +x: Bool, h: {Sy.Status.of(Some{4}, m1, x) == True{} : Bool}) -> {Sy.Status.of(Some{4}, m2, x) == True{} : Bool}:
  match m1 m2 h:
    case True{} True{} h0:
      h0
    case True{} False{} h0:
      h0
    case False{} True{} h0:
      h0
    case False{} False{} h0:
      h0

def status.any(+st: Maybe<&2, U32>, +m1: Bool, +m2: Bool, +x: Bool, o: Gc.Alt({st == Some{0} : Maybe<&2, U32>}, {st == Some{4} : Maybe<&2, U32>}), h: {Sy.Status.of(st, m1, x) == True{} : Bool}) -> {Sy.Status.of(st, m2, x) == True{} : Bool}:
  match o:
    case Inl{+e}:
      %Equal.sym(Maybe<&2, U32>, st, Some{0}, e) : {Sy.Status.of(_, m2, x) == True{} : Bool}
      status.zero(m1, m2, x, (%e : {Sy.Status.of(_, m1, x) == True{} : Bool}; h))
    case Inr{+e}:
      %Equal.sym(Maybe<&2, U32>, st, Some{4}, e) : {Sy.Status.of(_, m2, x) == True{} : Bool}
      status.four(m1, m2, x, (%e : {Sy.Status.of(_, m1, x) == True{} : Bool}; h))

def says.any(a: Tr.Act, +old: Bool, +m1: Bool, +m2: Bool, +waits: Bool, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +o: N.Status.open(u), h: Sy.Step.says(a, old, m1, waits, Ck.Rule.all(), two, d, v, d1, u)) -> Sy.Step.says(a, old, m2, waits, Ck.Rule.all(), two, d, v, d1, u):
  match a h:
    case Tr.Act.turn{} Tuple{s, r}:
      (status.any(Me.Read(u, 0, 0), m1, m2, Ru.Asks.of(Me.Read(u, 0, 0), Some{Sy.Cpu.fp(d1)}, Me.Read(u, 0, 3), Me.Read(u, 0, 5)), o, s), r)
    case Tr.Act.bulk{_, _} h0:
      h0
    case Tr.Act.host{_} h0:
      h0

def told.any(+a: Tr.Act, +old: Bool, +m1: Bool, +m2: Bool, +p: Dw.Part, +waits: Bool, +b: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, o: Gc.Alt({m1 == m2 : Bool}, N.Status.open(u)), h: Told(a, old, m1, p, waits, b, d, v, d1, u)) -> Told(a, old, m2, p, waits, b, d, v, d1, u):
  match o h:
    case Inl{+e} h0:
      %e : Told(a, old, _, p, waits, b, d, v, d1, u)
      h0
    case Inr{+o0} Tuple{x, Tuple{Tuple{s, y}, z}}:
      (x, ((says.any(a, old, m1, m2, waits, Dw.Part.two(p), d, v, d1, u, o0, s), y), z))

def opened(bs: Tr.Acts(), +old: Nat, +p: Dw.Part, +mid: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +z: S.Cpu, +u: Mm.Buffers, +a: {y == v : Mm.Buffers}, h: Ran(bs, old, p, mid, last, e, y, z, u)) -> Gc.Alt({False{} == Sy.Is.more(bs) : Bool}, N.Status.open(v)):
  match bs h:
    case Nil{} _:
      Inl{{==}}
    case Con{+c, +rest} Tuple{+d1, Tuple{+w, Tuple{+b, Tuple{Tuple{Tuple{s, _}, _}, _}}}}:
      Inr{(%a : N.Status.open(_); Dw.open.of(c, Dw.Part.two(p), e, y, d1, w, (Nil{}, s)))}

def more.of(rest: Tr.Acts(), +bs: Tr.Acts(), +old: Nat, +old2: Nat, +p: Dw.Part, +b: Bool, +mid: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +z: S.Cpu, +u: Mm.Buffers, h: Ran(rest, old, p, b, mid, d, v, e, y), k: Ran(bs, old2, p, mid, last, e, y, z, u)) ->
  Gc.Alt({Sy.Is.more(rest) == Sy.Is.more(Tr.Join(rest, bs)) : Bool}, N.Status.open(v)):
  match rest h:
    case Nil{} Tuple{_, Tuple{+a, _}}:
      opened(bs, old2, p, mid, last, d, v, e, y, z, u, a, k)
    case Con{_, _} _:
      Inl{{==}}

def ran.app(as: Tr.Acts(), +bs: Tr.Acts(), +old: Nat, +p: Dw.Part, +waits: Bool, +mid: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +z: S.Cpu, +u: Mm.Buffers, h: Ran(as, old, p, waits, mid, d, v, e, y), +k: Ran(bs, Past(as, old), p, mid, last, e, y, z, u)) -> Ran(Tr.Join(as, bs), old, p, waits, last, d, v, z, u):
  match as h:
    case Nil{} Tuple{+a, Tuple{+b, +c}}:
      %a : Ran(bs, old, p, waits, last, _, v, z, u)
      %b : Ran(bs, old, p, waits, last, e, _, z, u)
      %c : Ran(bs, old, p, _, last, e, y, z, u)
      k
    case Con{+a, +rest} Tuple{+d1, Tuple{+w, Tuple{+b, Tuple{t, +r}}}}:
      (d1, (w, (b, (told.any(a, Sy.Is.old(old), Sy.Is.more(rest), Sy.Is.more(Tr.Join(rest, bs)), p, waits, b, d, v, d1, w, more.of(rest, bs, Nat.sub(old, 1n), Past(rest, Nat.sub(old, 1n)), p, b, mid, last, d1, w, e, y, z, u, r, k), t),
        ran.app(rest, bs, Nat.sub(old, 1n), p, b, mid, last, d1, w, e, y, z, u, r, k)))))

# The schedule behind a way that it made
# --------------------------------------

def came.one(+as: Tr.Acts(), +p: Dw.Part, +last: Bool, +d1: S.Cpu, +u: Mm.Buffers, +b: Bool, +d2: S.Cpu, +w: Mm.Buffers, +c: Bool, +e: S.Cpu, +y: Mm.Buffers, o: Dw.One(d1, u, b, d2, w, c), h: Came(as, p, b, last, d1, u, e, y)) -> Came(as, p, c, last, d2, w, e, y):
  (+x, (+z, +k)) = o
  %x : Came(as, p, c, last, _, w, e, y)
  %z : Came(as, p, c, last, d1, _, e, y)
  %k : Came(as, p, _, last, d1, u, e, y)
  h

def came.cut(as: Tr.Acts(), +r: Tr.Acts(), +old: Nat, +p: Dw.Part, +waits: Bool, +mid: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +z: S.Cpu, +u: Mm.Buffers, h: Ran(as, old, p, waits, mid, d, v, e, y), k: Came(Tr.Join(as, r), p, waits, last, d, v, z, u)) -> Came(r, p, mid, last, e, y, z, u):
  match as h k:
    case Nil{} Tuple{+a, Tuple{+b, +c}} k0:
      %Equal.sym(S.Cpu, e, d, a) : Came(r, p, mid, last, _, y, z, u)
      %Equal.sym(Mm.Buffers, y, v, b) : Came(r, p, mid, last, d, _, z, u)
      %Equal.sym(Bool, mid, waits, c) : Came(r, p, _, last, d, v, z, u)
      k0
    case Con{+a, +rest} Tuple{+d1, Tuple{+w, Tuple{+b, Tuple{Tuple{Tuple{s, _}, Tuple{_, Tuple{f, _}}}, more}}}} Tuple{+d2, Tuple{+w2, Tuple{+c, Tuple{Tuple{t, Tuple{g, _}}, m}}}}:
      came.cut(rest, r, Nat.sub(old, 1n), p, b, mid, last, d1, w, e, y, z, u, more, came.one(Tr.Join(rest, r), p, last, d2, w2, c, d1, w, b, z, u, Dw.one(a, Dw.Part.two(p), waits, d, v, d2, w2, c, d1, w, b, t, (Nil{}, s), g, f), m))

def single.tail(a: Tr.Act, rest: Tr.Acts(), h: Wy.Single(Con{a, rest})) -> Wy.Single(rest):
  match a rest h:
    case Tr.Act.turn{} _ h0:
      h0
    case Tr.Act.bulk{_, _} _ h0:
      h0
    case Tr.Act.host{_} Nil{} _:
      Unit{}
    case Tr.Act.host{_} Con{Tr.Act.turn{}, _} h0:
      h0
    case Tr.Act.host{_} Con{Tr.Act.bulk{_, _}, _} h0:
      h0
    case Tr.Act.host{_} Con{Tr.Act.host{+w}, +r} h0:
      Empty.absurd(Wy.Single(Con{Tr.Act.host{w}, r}), h0)

def single.drop(as: Tr.Acts(), +r: Tr.Acts(), h: Wy.Single(Tr.Join(as, r))) -> Wy.Single(r):
  match as h:
    case Nil{} h0:
      h0
    case Con{+a, +rest} h0:
      single.drop(rest, r, single.tail(a, Tr.Join(rest, r), h0))

# The rest of the facts
# ---------------------

def app.assoc(as: Tr.Acts(), +bs: Tr.Acts(), +cs: Tr.Acts()) -> {Tr.Join(Tr.Join(as, bs), cs) == Tr.Join(as, Tr.Join(bs, cs)) : Tr.Acts()}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.cong(Tr.Acts(), Tr.Acts(), x => Con{a, x}, Tr.Join(Tr.Join(rest, bs), cs), Tr.Join(rest, Tr.Join(bs, cs)), app.assoc(rest, bs, cs))

def turns.app(as: Tr.Acts(), +bs: Tr.Acts()) -> {Wy.Turns(Tr.Join(as, bs)) == Nat.add(Wy.Turns(as), Wy.Turns(bs)) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{Tr.Act.turn{}, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, Wy.Turns(Tr.Join(rest, bs)), Nat.add(Wy.Turns(rest), Wy.Turns(bs)), turns.app(rest, bs))
    case Con{Tr.Act.bulk{_, _}, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, Wy.Turns(Tr.Join(rest, bs)), Nat.add(Wy.Turns(rest), Wy.Turns(bs)), turns.app(rest, bs))
    case Con{Tr.Act.host{_}, +rest}:
      turns.app(rest, bs)

def turns.le(+as: Tr.Acts(), +bs: Tr.Acts(), +n: Nat, +m: Nat, +a: Gc.Le(Wy.Turns(as), n), +b: Gc.Le(Wy.Turns(bs), m)) -> Gc.Le(Wy.Turns(Tr.Join(as, bs)), Nat.add(n, m)):
  %Equal.sym(Nat, Wy.Turns(Tr.Join(as, bs)), Nat.add(Wy.Turns(as), Wy.Turns(bs)), turns.app(as, bs)) : Gc.Le(_, Nat.add(n, m))
  Re.sum.le(Wy.Turns(as), Wy.Turns(bs), n, m, a, b)

def cells.app(as: Tr.Acts(), +r: Tr.Acts(), +bs: Tr.Acts(), +group: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, h: Wy.Cells(Dw.len(r), bs, group, two, z, v)) -> Wy.Cells(Dw.len(Tr.Join(as, r)), Tr.Join(as, bs), group, two, z, v):
  match as:
    case Nil{}:
      h
    case Con{_, +rest}:
      cells.app(rest, r, bs, group, two, z, v, h)

def cells.more(as: Tr.Acts(), +a: Tr.Act, +rest: Tr.Acts(), +bs: Tr.Acts(), +group: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, h: Wy.Cells(Dw.len(as), Tr.Join(as, Con{a, rest}), group, two, z, v)) -> Wy.Cells(Dw.len(as), Tr.Join(Tr.Join(as, Con{a, rest}), bs), group, two, z, v):
  match as:
    case Nil{}:
      h
    case Con{_, +r}:
      cells.more(r, a, rest, bs, group, two, z, v, h)

def along.app(+bs: Tr.Acts(), +r: Tr.Acts(), +cs: Tr.Acts(), h: Sy.Along(r, cs)) -> Sy.Along(Tr.Join(bs, r), Tr.Join(bs, cs)):
  match h:
    case Tuple{+t, Inl{+e}}:
      (t, Inl{Equal.trans(Tr.Acts(), Tr.Join(bs, r), Tr.Join(bs, Tr.Join(cs, t)), Tr.Join(Tr.Join(bs, cs), t), (%e : {Tr.Join(bs, r) == Tr.Join(bs, _) : Tr.Acts()}; {==}), Equal.sym(Tr.Acts(), Tr.Join(Tr.Join(bs, cs), t), Tr.Join(bs, Tr.Join(cs, t)), app.assoc(bs, cs, t)))})
    case Tuple{+t, Inr{+e}}:
      (t, Inr{Equal.trans(Tr.Acts(), Tr.Join(bs, cs), Tr.Join(bs, Tr.Join(r, t)), Tr.Join(Tr.Join(bs, r), t), (%e : {Tr.Join(bs, cs) == Tr.Join(bs, _) : Tr.Acts()}; {==}), Equal.sym(Tr.Acts(), Tr.Join(Tr.Join(bs, r), t), Tr.Join(bs, Tr.Join(r, t)), app.assoc(bs, r, t)))})

# The join
# --------

# the schedule is bs and r. cs: the way from there
def join.on(-Q: (Bool -> S.Cpu -> Mm.Buffers -> Type), +p: Dw.Part, +waits: Bool, +mid: Bool, +n: Nat, +m: Nat, +group: Bool, +bs: Tr.Acts(), +r: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +u: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers,
  +le: Gc.Le(Wy.Turns(bs), n), +ran: Ran(bs, Dw.len(Tr.Join(bs, r)), p, waits, mid, d, v, e, u), h: Gone(Q, p, mid, m, group, r, e, u, zh, vh)) -> Gone(Q, p, waits, Nat.add(n, m), group, Tr.Join(bs, r), d, v, zh, vh):
  (+cs, h1) = h
  (+e2, h2) = h1
  (+u2, h3) = h2
  (+b2, h4) = h3
  (((al, (+le2, ce)), +ran2), x) = h4
  (Tr.Join(bs, cs), (e2, (u2, (b2, (((along.app(bs, r, cs, al), (turns.le(bs, cs, n, m, le, le2), cells.app(bs, r, cs, group, Dw.Part.two(p), zh, vh, ce))),
    ran.app(bs, cs, Dw.len(Tr.Join(bs, r)), p, waits, mid, b2, d, v, e, u, e2, u2, ran, (%Equal.sym(Nat, Past(bs, Dw.len(Tr.Join(bs, r))), Dw.len(r), past.len(bs, r)) : Ran(cs, _, p, mid, b2, e, u, e2, u2); ran2))), x)))))

# the way went past the end of the schedule, with a and rest
def join.past(-Q: (Bool -> S.Cpu -> Mm.Buffers -> Type), +p: Dw.Part, +waits: Bool, +mid: Bool, +n: Nat, +m: Nat, +group: Bool, +as: Tr.Acts(), +a: Tr.Act, +rest: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +u: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers,
  +le: Gc.Le(Wy.Turns(Tr.Join(as, Con{a, rest})), n), +ce: Wy.Cells(Dw.len(as), Tr.Join(as, Con{a, rest}), group, Dw.Part.two(p), zh, vh), +ran: Ran(Tr.Join(as, Con{a, rest}), Dw.len(as), p, waits, mid, d, v, e, u), h: Gone(Q, p, mid, m, group, Nil{}, e, u, e, u)) -> Gone(Q, p, waits, Nat.add(n, m), group, as, d, v, zh, vh):
  (+cs, h1) = h
  (+e2, h2) = h1
  (+u2, h3) = h2
  (+b2, h4) = h3
  (((_, (+le2, _)), +ran2), x) = h4
  +bs = Tr.Join(as, Con{a, rest})
  (Tr.Join(bs, cs), (e2, (u2, (b2, ((((Con{a, Tr.Join(rest, cs)}, Inr{app.assoc(as, Con{a, rest}, cs)}), (turns.le(bs, cs, n, m, le, le2), cells.more(as, a, rest, cs, group, Dw.Part.two(p), zh, vh, ce))),
    ran.app(bs, cs, Dw.len(as), p, waits, mid, b2, d, v, e, u, e2, u2, ran, (%Equal.sym(Nat, Past(bs, Dw.len(as)), 0n, past.all(as, Con{a, rest})) : Ran(cs, _, p, mid, b2, e, u, e2, u2); ran2))), x)))))

def join.go(r: Tr.Acts(), -P: (Bool -> S.Cpu -> Mm.Buffers -> Type), -Q: (Bool -> S.Cpu -> Mm.Buffers -> Type), +p: Dw.Part, +waits: Bool, +mid: Bool, +last: Bool, +n: Nat, +m: Nat, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +u: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers,
  +ca: Came(as, p, waits, last, d, v, zh, vh), +le: Gc.Le(Wy.Turns(Tr.Join(as, r)), n), +ce: Wy.Cells(Dw.len(as), Tr.Join(as, r), group, Dw.Part.two(p), zh, vh), +ran: Ran(Tr.Join(as, r), Dw.len(as), p, waits, mid, d, v, e, u), w: Legs(Q, p, mid, m, e, u)) -> Gone(Q, p, waits, Nat.add(n, m), group, as, d, v, zh, vh):
  match r le ce ran:
    case Nil{} +le0 _ +ran0:
      +q = K.app.nil(Tr.Act, as)
      +ran1 = {(%q : Ran(_, Dw.len(as), p, waits, mid, d, v, e, u); ran0) : Ran(as, Dw.len(as), p, waits, mid, d, v, e, u)}
      +q2 = Equal.sym(Tr.Acts(), Tr.Join(as, Nil{}), as, q)
      %q : Gone(Q, p, waits, Nat.add(n, m), group, _, d, v, zh, vh)
      join.on(Q, p, waits, mid, n, m, group, as, Nil{}, d, v, e, u, zh, vh, (%q : Gc.Le(Wy.Turns(_), n); le0), (%q2 : Ran(as, Dw.len(_), p, waits, mid, d, v, e, u); ran1),
        w(group)(Nil{})(last)(zh)(vh)(came.cut(as, Nil{}, Dw.len(as), p, waits, mid, last, d, v, e, u, zh, vh, ran1, (%q2 : Came(_, p, waits, last, d, v, zh, vh); ca)))(Unit{}))
    case Con{+a, +rest} +le0 +ce0 +ran0:
      join.past(Q, p, waits, mid, n, m, group, as, a, rest, d, v, e, u, zh, vh, le0, ce0, ran0, w(group)(Nil{})(mid)(e)(u)(({==}, ({==}, {==})))(Unit{}))

def join.of(-Q: (Bool -> S.Cpu -> Mm.Buffers -> Type), +p: Dw.Part, +waits: Bool, +mid: Bool, +last: Bool, +n: Nat, +m: Nat, +group: Bool, +as: Tr.Acts(), +bs: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +u: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers,
  +ca: Came(as, p, waits, last, d, v, zh, vh), +sg: Wy.Single(as), a: Sy.Along(as, bs), +le: Gc.Le(Wy.Turns(bs), n), +ce: Wy.Cells(Dw.len(as), bs, group, Dw.Part.two(p), zh, vh), +ran: Ran(bs, Dw.len(as), p, waits, mid, d, v, e, u), w: Legs(Q, p, mid, m, e, u)) -> Gone(Q, p, waits, Nat.add(n, m), group, as, d, v, zh, vh):
  match a:
    case Tuple{+r, Inl{+j}}:
      +ran1 = {(%j : Ran(bs, Dw.len(_), p, waits, mid, d, v, e, u); ran) : Ran(bs, Dw.len(Tr.Join(bs, r)), p, waits, mid, d, v, e, u)}
      %Equal.sym(Tr.Acts(), as, Tr.Join(bs, r), j) : Gone(Q, p, waits, Nat.add(n, m), group, _, d, v, zh, vh)
      join.on(Q, p, waits, mid, n, m, group, bs, r, d, v, e, u, zh, vh, le, ran1, w(group)(r)(last)(zh)(vh)(came.cut(bs, r, Dw.len(Tr.Join(bs, r)), p, waits, mid, last, d, v, e, u, zh, vh, ran1, (%j : Came(_, p, waits, last, d, v, zh, vh); ca)))(single.drop(bs, r, (%j : Wy.Single(_); sg))))
    case Tuple{+r, Inr{+j}}:
      join.go(r, Q, Q, p, waits, mid, last, n, m, group, as, d, v, e, u, zh, vh, ca, (%j : Gc.Le(Wy.Turns(_), n); le), (%j : Wy.Cells(Dw.len(as), _, group, Dw.Part.two(p), zh, vh); ce), (%j : Ran(_, Dw.len(as), p, waits, mid, d, v, e, u); ran), w)

def join.two(-P: (Bool -> S.Cpu -> Mm.Buffers -> Type), -Q: (Bool -> S.Cpu -> Mm.Buffers -> Type), +p: Dw.Part, +waits: Bool, +last: Bool, +n: Nat, +m: Nat, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +ca: Came(as, p, waits, last, d, v, zh, vh), +sg: Wy.Single(as), h: Gone(P, p, waits, n, group, as, d, v, zh, vh),
  w: @+b: Bool -> @+e: S.Cpu -> @+u: Mm.Buffers -> P(b)(e)(u) -> Legs(Q, p, b, m, e, u)) -> Gone(Q, p, waits, Nat.add(n, m), group, as, d, v, zh, vh):
  (+bs, h1) = h
  (+e, h2) = h1
  (+u, h3) = h2
  (+b, h4) = h3
  (((al, (+le, +ce)), +ran), x) = h4
  join.of(Q, p, waits, b, last, n, m, group, as, bs, d, v, e, u, zh, vh, ca, sg, al, le, ce, ran, w(b)(e)(u)(x))

# LEMMA
def join(-P: (Bool -> S.Cpu -> Mm.Buffers -> Type), -Q: (Bool -> S.Cpu -> Mm.Buffers -> Type), +p: Dw.Part, +waits: Bool, +n: Nat, +m: Nat, +d: S.Cpu, +v: Mm.Buffers, h: Legs(P, p, waits, n, d, v), w: @+b: Bool -> @+e: S.Cpu -> @+u: Mm.Buffers -> P(b)(e)(u) -> Legs(Q, p, b, m, e, u)) -> Legs(Q, p, waits, Nat.add(n, m), d, v):
  +group => +as => +last => +zh => +vh => +ca => +sg => join.two(P, Q, p, waits, last, n, m, group, as, d, v, zh, vh, ca, sg, h(group)(as)(last)(zh)(vh)(ca)(sg), w)

# no step at all
def stay.of(-P: (Bool -> S.Cpu -> Mm.Buffers -> Type), +p: Dw.Part, +waits: Bool, +n: Nat, +group: Bool, as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, x: P(waits)(d)(v)) -> Gone(P, p, waits, n, group, as, d, v, zh, vh):
  match as:
    case Nil{}:
      (Nil{}, (d, (v, (waits, ((((Nil{}, Inl{{==}}), (K.le.of_zero(n), Unit{})), ({==}, ({==}, {==}))), x)))))
    case Con{+a, +rest}:
      (Nil{}, (d, (v, (waits, ((((Con{a, rest}, Inl{{==}}), (K.le.of_zero(n), Unit{})), ({==}, ({==}, {==}))), x)))))

# LEMMA
def stay(-P: (Bool -> S.Cpu -> Mm.Buffers -> Type), +p: Dw.Part, +waits: Bool, +n: Nat, +d: S.Cpu, +v: Mm.Buffers, x: P(waits)(d)(v)) -> Legs(P, p, waits, n, d, v):
  +group => +as => +last => +zh => +vh => _ => _ => stay.of(P, p, waits, n, group, as, d, v, zh, vh, x)
