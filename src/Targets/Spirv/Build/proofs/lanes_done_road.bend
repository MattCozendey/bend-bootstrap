# The road after the last call, made of parts
# ==========================================
#
# So the number of steps in Done.law of lanes_boots.bend may be a bound: LAW longer, LAW longer.by. LAW road.on: a road is made of parts, each of which says where it ends.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/host/model.bend as Md
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B

# from what comes after a step to what else comes after it
def Carry(-P: B.Later(), -Q: B.Later()) -> Type:
  @+keep: Bool -> @+o: B.Says -> @+xs: Md.Bytes() -> @+z: S.Cpu -> @+w: Mm.Buffers -> P(keep)(o)(xs)(z)(w) -> Q(keep)(o)(xs)(z)(w)

def turned.on(-P: B.Later(), -Q: B.Later(), c: Carry(P, Q), +two: Nat, +m: U32, +o: B.Says, +xs: Md.Bytes(), +i: U32, +vs: B.Vars(), +more: B.Vars(), +u: Mm.Buffers, h: B.Turned(P, two, m, o, xs, i, vs, more, u)) -> B.Turned(Q, two, m, o, xs, i, vs, more, u):
  (+ws, +ys, +y, +w, +q, good, p) = h
  (ws, ys, y, w, q, good, c(Bool.not(U32.is_eq(q, 0)))(o)(xs)(y)(w)(p))

def looked.on(-P: B.Later(), -Q: B.Later(), c: Carry(P, Q), +two: Nat, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +i: U32, +vs: B.Vars(), +more: B.Vars(), +u: Mm.Buffers, h: B.Looked(P, two, o, xs, z, i, vs, more, u)) -> B.Looked(Q, two, o, xs, z, i, vs, more, u):
  (+ls, +bs, +ws, +ys, +w, good, p) = h
  (ls, bs, ws, ys, w, good, turned.on(P, Q, c, two, G.Mode.none(), o, xs, U32.sub(i, 1), ws, ys, w, p))

def Turn.of(-P: B.Later(), +two: Nat, +m: U32, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +i: U32, +vs: B.Vars(), +more: B.Vars(), +u: Mm.Buffers) -> Type:
  Either<B.Turned(P, two, m, o, xs, i, vs, more, u), (Gc.And(S.Yes(U32.is_lt(0, i)), B.Looks(m, more)) & B.Looked(P, two, o, xs, z, i, vs, more, u))>

def turn.of(-P: B.Later(), -Q: B.Later(), c: Carry(P, Q), +two: Nat, +m: U32, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +i: U32, +vs: B.Vars(), +more: B.Vars(), +u: Mm.Buffers, h: Turn.of(P, two, m, o, xs, z, i, vs, more, u)) -> Turn.of(Q, two, m, o, xs, z, i, vs, more, u):
  match h:
    case Inl{a}:
      Inl{turned.on(P, Q, c, two, m, o, xs, i, vs, more, u, a)}
    case Inr{Tuple{l, b}}:
      Inr{(l, looked.on(P, Q, c, two, o, xs, z, i, vs, more, u, b))}

def turn.on(-P: B.Later(), -Q: B.Later(), c: Carry(P, Q), +two: Nat, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, h: B.Road.turn(P, two, o, xs, z, u)) -> B.Road.turn(Q, two, o, xs, z, u):
  +i => +m => +vs => +more => calm => runs => idle => asks => turn.of(P, Q, c, two, m, o, xs, z, i, vs, more, u, h(i)(m)(vs)(more)(calm)(runs)(idle)(asks))

def Fed(-P: B.Later(), +x: List<&2, Word(8n)>, +rest: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers) -> Type:
  Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, w =>
    Gc.And(B.Asked(u, a, n), Gc.And({Sv.Spirv.put(u, a, n, x) == Some{w} : Maybe<&2, Mm.Buffers>}, B.Count.zero(w))) & P(True{})(B.Wants(x, n))(B.Inputs(x, n, rest))(z)(B.Served(w))>>>

def fed.on(-P: B.Later(), -Q: B.Later(), c: Carry(P, Q), +x: List<&2, Word(8n)>, +rest: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, h: Fed(P, x, rest, z, u)) -> Fed(Q, x, rest, z, u):
  (+a, +n, +w, good, p) = h
  (a, n, w, good, c(True{})(B.Wants(x, n))(B.Inputs(x, n, rest))(z)(B.Served(w))(p))

def input.on(-P: B.Later(), -Q: B.Later(), c: Carry(P, Q), xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, h: B.Road.input(P, xs, z, u)) -> B.Road.input(Q, xs, z, u):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      fits => fed.on(P, Q, c, x, rest, z, u, h(fits))

def Given(-P: B.Later(), +d: B.Driver, +x: Maybe<&2, Nat>, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers) -> Type:
  Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, w =>
    Gc.And(Gc.And(Gc.And(S.Yes(U32.is_lt(0, a)), B.Whole(u, a)), B.Asked(u, a, n)), Gc.And({Sv.Spirv.grow(u, a, n, x, B.Driver.most(d)) == Some{w} : Maybe<&2, Mm.Buffers>}, B.Count.zero(w))) & P(True{})(o)(xs)(z)(B.Served(w))>>>

def given.on(-P: B.Later(), -Q: B.Later(), c: Carry(P, Q), +d: B.Driver, +x: Maybe<&2, Nat>, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, h: Given(P, d, x, o, xs, z, u)) -> Given(Q, d, x, o, xs, z, u):
  (+a, +n, +w, good, p) = h
  (a, n, w, good, c(True{})(o)(xs)(z)(B.Served(w))(p))

def pages.on(-P: B.Later(), -Q: B.Later(), c: Carry(P, Q), +d: B.Driver, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, h: B.Road.pages(P, d, o, xs, z, u)) -> B.Road.pages(Q, d, o, xs, z, u):
  +x => gives => given.on(P, Q, c, d, x, o, xs, z, u, h(x)(gives))

def first.on(-P: B.Later(), -Q: B.Later(), c: Carry(P, Q), +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, h: Either<B.Came(False{}, g, fx, s, z, u), B.Road.turn(P, N.Prog.two(g), B.Says.has{}, xs, z, u)>) -> Either<B.Came(False{}, g, fx, s, z, u), B.Road.turn(Q, N.Prog.two(g), B.Says.has{}, xs, z, u)>:
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{b}:
      Inr{turn.on(P, Q, c, N.Prog.two(g), B.Says.has{}, xs, z, u, b)}

def asked.on(-P: B.Later(), -Q: B.Later(), c: Carry(P, Q), +req: List<&2, Word(8n)>, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, h: B.Saying(u, req) & P(False{})(B.Says.wants{})(xs)(z)(B.Served(u))) -> B.Saying(u, req) & Q(False{})(B.Says.wants{})(xs)(z)(B.Served(u)):
  (said, p) = h
  (said, c(False{})(B.Says.wants{})(xs)(z)(B.Served(u))(p))

def at.on(-P: B.Later(), -Q: B.Later(), c: Carry(P, Q), +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, q: Nat, o: B.Says, h: B.Road.at(P, d, g, fx, s, xs, z, u, q, o)) -> B.Road.at(Q, d, g, fx, s, xs, z, u, q, o):
  match q o:
    case 0n B.Says.wants{}:
      turn.on(P, Q, c, N.Prog.two(g), B.Says.wants{}, xs, z, u, h)
    case 0n B.Says.has{}:
      first.on(P, Q, c, g, fx, s, xs, z, u, h)
    case 0n B.Says.gives{Fs.Turn.halt{+out}}:
      turn.on(P, Q, c, N.Prog.two(g), B.Says.gives{Fs.Turn.halt{out}}, xs, z, u, h)
    case 0n B.Says.gives{Fs.Turn.ask{+req, +f}}:
      turn.on(P, Q, c, N.Prog.two(g), B.Says.gives{Fs.Turn.ask{req, f}}, xs, z, u, h)
    case 0n B.Says.gives{Fs.Turn.none{}}:
      turn.on(P, Q, c, N.Prog.two(g), B.Says.gives{Fs.Turn.none{}}, xs, z, u, h)
    case 0n B.Says.gives{Fs.Turn.wrong{}}:
      turn.on(P, Q, c, N.Prog.two(g), B.Says.gives{Fs.Turn.wrong{}}, xs, z, u, h)
    case 0n B.Says.gives{Fs.Turn.more{}}:
      turn.on(P, Q, c, N.Prog.two(g), B.Says.gives{Fs.Turn.more{}}, xs, z, u, h)
    case 1n B.Says.wants{}:
      input.on(P, Q, c, xs, z, u, h)
    case 1n B.Says.has{}:
      h
    case 1n B.Says.gives{Fs.Turn.halt{+out}}:
      h
    case 1n B.Says.gives{Fs.Turn.ask{+req, +f}}:
      h
    case 1n B.Says.gives{Fs.Turn.none{}}:
      h
    case 1n B.Says.gives{Fs.Turn.wrong{}}:
      h
    case 1n B.Says.gives{Fs.Turn.more{}}:
      h
    case 2n B.Says.wants{}:
      h
    case 2n B.Says.has{}:
      h
    case 2n B.Says.gives{Fs.Turn.halt{+out}}:
      h
    case 2n B.Says.gives{Fs.Turn.ask{+req, +f}}:
      h
    case 2n B.Says.gives{Fs.Turn.none{}}:
      h
    case 2n B.Says.gives{Fs.Turn.wrong{}}:
      h
    case 2n B.Says.gives{Fs.Turn.more{}}:
      h
    case 3n B.Says.wants{}:
      h
    case 3n B.Says.has{}:
      h
    case 3n B.Says.gives{Fs.Turn.halt{+out}}:
      h
    case 3n B.Says.gives{Fs.Turn.ask{+req, +f}}:
      asked.on(P, Q, c, req, xs, z, u, h)
    case 3n B.Says.gives{Fs.Turn.none{}}:
      h
    case 3n B.Says.gives{Fs.Turn.wrong{}}:
      h
    case 3n B.Says.gives{Fs.Turn.more{}}:
      h
    case 4n B.Says.wants{}:
      pages.on(P, Q, c, d, B.Says.wants{}, xs, z, u, h)
    case 4n B.Says.has{}:
      pages.on(P, Q, c, d, B.Says.has{}, xs, z, u, h)
    case 4n B.Says.gives{Fs.Turn.halt{+out}}:
      pages.on(P, Q, c, d, B.Says.gives{Fs.Turn.halt{out}}, xs, z, u, h)
    case 4n B.Says.gives{Fs.Turn.ask{+req, +f}}:
      pages.on(P, Q, c, d, B.Says.gives{Fs.Turn.ask{req, f}}, xs, z, u, h)
    case 4n B.Says.gives{Fs.Turn.none{}}:
      pages.on(P, Q, c, d, B.Says.gives{Fs.Turn.none{}}, xs, z, u, h)
    case 4n B.Says.gives{Fs.Turn.wrong{}}:
      pages.on(P, Q, c, d, B.Says.gives{Fs.Turn.wrong{}}, xs, z, u, h)
    case 4n B.Says.gives{Fs.Turn.more{}}:
      pages.on(P, Q, c, d, B.Says.gives{Fs.Turn.more{}}, xs, z, u, h)
    case 5n B.Says.wants{}:
      h
    case 5n B.Says.has{}:
      h
    case 5n B.Says.gives{Fs.Turn.halt{+out}}:
      h
    case 5n B.Says.gives{Fs.Turn.ask{+req, +f}}:
      h
    case 5n B.Says.gives{Fs.Turn.none{}}:
      h
    case 5n B.Says.gives{Fs.Turn.wrong{}}:
      h
    case 5n B.Says.gives{Fs.Turn.more{}}:
      h
    case 6n B.Says.wants{}:
      h
    case 6n B.Says.has{}:
      h
    case 6n B.Says.gives{Fs.Turn.halt{+out}}:
      h
    case 6n B.Says.gives{Fs.Turn.ask{+req, +f}}:
      h
    case 6n B.Says.gives{Fs.Turn.none{}}:
      h
    case 6n B.Says.gives{Fs.Turn.wrong{}}:
      h
    case 6n B.Says.gives{Fs.Turn.more{}}:
      h
    case 7n+_ B.Says.wants{}:
      h
    case 7n+_ B.Says.has{}:
      h
    case 7n+_ B.Says.gives{Fs.Turn.halt{+out}}:
      h
    case 7n+_ B.Says.gives{Fs.Turn.ask{+req, +f}}:
      h
    case 7n+_ B.Says.gives{Fs.Turn.none{}}:
      h
    case 7n+_ B.Says.gives{Fs.Turn.wrong{}}:
      h
    case 7n+_ B.Says.gives{Fs.Turn.more{}}:
      h

# a road of k steps, for each start
def Roads(k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step) -> B.Later():
  keep => o => xs => z => v => B.Road(k, d, g, fx, s, keep, o, xs, z, v)

# Stretches
# ---------
#
# A part of a road: within k steps the lane comes to Q, whatever changes between two of them, or the turn is over on the way (Road.at). So a road is made of parts, each with its own reason

# one step more before P
def Ahead(-P: B.Later(), +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers) -> Type:
  S.Placed(z) & (@+u: Mm.Buffers -> B.Near(keep, N.Prog.two(g), v, u) -> B.Road.at(P, d, g, fx, s, xs, z, u, B.Status(u), o))

def ahead.at(-P: B.Later(), -Q: B.Later(), c: Carry(P, Q), +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, h: Ahead(P, d, g, fx, s, keep, o, xs, z, v)) -> Ahead(Q, d, g, fx, s, keep, o, xs, z, v):
  (placed, goes) = h
  (placed, +u => near => at.on(P, Q, c, d, g, fx, s, xs, z, u, B.Status(u), o, goes(u)(near)))

def Aheads(-P: B.Later(), +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step) -> B.Later():
  keep => o => xs => z => v => Ahead(P, d, g, fx, s, keep, o, xs, z, v)

def ahead.on(-P: B.Later(), -Q: B.Later(), c: Carry(P, Q), +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step) -> Carry(Aheads(P, d, g, fx, s), Aheads(Q, d, g, fx, s)):
  +keep => +o => +xs => +z => +v => h => ahead.at(P, Q, c, d, g, fx, s, keep, o, xs, z, v, h)

def Stretch(k: Nat, -Q: B.Later(), +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers) -> Type:
  match k:
    case 0n:
      Either<Q(keep)(o)(xs)(z)(v), Empty>
    case 1n+p:
      Either<Q(keep)(o)(xs)(z)(v), Ahead(keep2 => o2 => ys => y => w => Stretch(p, Q, d, g, fx, s, keep2, o2, ys, y, w), d, g, fx, s, keep, o, xs, z, v)>

def Stretches(+k: Nat, -Q: B.Later(), +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step) -> B.Later():
  keep => o => xs => z => v => Stretch(k, Q, d, g, fx, s, keep, o, xs, z, v)

def stretch.step(-P: B.Later(), -Q: B.Later(), -A: B.Later(), -C: B.Later(), +keep: Bool, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, c: Carry(P, Q), a: Carry(A, C), h: Either<P(keep)(o)(xs)(z)(v), A(keep)(o)(xs)(z)(v)>) -> Either<Q(keep)(o)(xs)(z)(v), C(keep)(o)(xs)(z)(v)>:
  match h:
    case Inl{x}:
      Inl{c(keep)(o)(xs)(z)(v)(x)}
    case Inr{y}:
      Inr{a(keep)(o)(xs)(z)(v)(y)}

# from P or A to the same Q
def stretch.join(-P: B.Later(), -Q: B.Later(), -A: B.Later(), +keep: Bool, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, c: Carry(P, Q), a: Carry(A, Q), h: Either<P(keep)(o)(xs)(z)(v), A(keep)(o)(xs)(z)(v)>) -> Q(keep)(o)(xs)(z)(v):
  match h:
    case Inl{x}:
      c(keep)(o)(xs)(z)(v)(x)
    case Inr{y}:
      a(keep)(o)(xs)(z)(v)(y)

# LAW longer
def longer(k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step) -> Carry(Roads(k, d, g, fx, s), Roads(1n+k, d, g, fx, s)):
  match k:
    case 0n:
      +keep => +o => +xs => +z => +v => h => Empty.absurd(Roads(1n, d, g, fx, s)(keep)(o)(xs)(z)(v), h)
    case 1n+p:
      ahead.on(Roads(p, d, g, fx, s), Roads(1n+p, d, g, fx, s), longer(p, d, g, fx, s), d, g, fx, s)

# LAW longer.by
def longer.by(n: Nat, +k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step) -> Carry(Roads(k, d, g, fx, s), Roads(Nat.add(n, k), d, g, fx, s)):
  match n:
    case 0n:
      +keep => +o => +xs => +z => +v => h => h
    case 1n++p:
      +keep => +o => +xs => +z => +v => h => longer(Nat.add(p, k), d, g, fx, s)(keep)(o)(xs)(z)(v)(longer.by(p, k, d, g, fx, s)(keep)(o)(xs)(z)(v)(h))

def nothing(-Q: B.Later()) -> Carry(keep => o => xs => z => v => Empty, Q):
  +keep => +o => +xs => +z => +v => h => Empty.absurd(Q(keep)(o)(xs)(z)(v), h)

# such a step from P to Q, once for each place where the stretch can end
def Carries(k: Nat, -P: B.Later(), -Q: B.Later()) -> Type:
  match k:
    case 0n:
      Carry(P, Q)
    case 1n+p:
      Carry(P, Q) & Carries(p, P, Q)

# LAW stretch.on: with another end
def stretch.on(k: Nat, -P: B.Later(), -Q: B.Later(), +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, c: Carries(k, P, Q)) -> Carry(Stretches(k, P, d, g, fx, s), Stretches(k, Q, d, g, fx, s)):
  match k c:
    case 0n c0:
      +keep => +o => +xs => +z => +v => h => stretch.step(P, Q, keep => o => xs => z => v => Empty, keep => o => xs => z => v => Empty, keep, o, xs, z, v, c0, nothing(keep => o => xs => z => v => Empty), h)
    case 1n++p Tuple{c0, rest}:
      +keep => +o => +xs => +z => +v => h => stretch.step(P, Q, Aheads(Stretches(p, P, d, g, fx, s), d, g, fx, s), Aheads(Stretches(p, Q, d, g, fx, s), d, g, fx, s), keep, o, xs, z, v, c0,
        ahead.on(Stretches(p, P, d, g, fx, s), Stretches(p, Q, d, g, fx, s), stretch.on(p, P, Q, d, g, fx, s, rest), d, g, fx, s), h)

# LAW road.on: a road goes on where a stretch ends
def road.on(k: Nat, -Q: B.Later(), +n: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, c: Carries(k, Q, Roads(n, d, g, fx, s))) -> Carry(Stretches(k, Q, d, g, fx, s), Roads(Nat.add(k, n), d, g, fx, s)):
  match k c:
    case 0n c0:
      +keep => +o => +xs => +z => +v => h => stretch.join(Q, Roads(n, d, g, fx, s), keep => o => xs => z => v => Empty, keep, o, xs, z, v, c0, nothing(Roads(n, d, g, fx, s)), h)
    case 1n++p Tuple{c0, rest}:
      +keep => +o => +xs => +z => +v => h => stretch.join(Q, Roads(1n+Nat.add(p, n), d, g, fx, s), Aheads(Stretches(p, Q, d, g, fx, s), d, g, fx, s), keep, o, xs, z, v,
        +keep2 => +o2 => +ys => +y => +w => q => longer.by(1n+p, n, d, g, fx, s)(keep2)(o2)(ys)(y)(w)(c0(keep2)(o2)(ys)(y)(w)(q)),
        ahead.on(Stretches(p, Q, d, g, fx, s), Roads(Nat.add(p, n), d, g, fx, s), road.on(p, Q, n, d, g, fx, s, rest), d, g, fx, s), h)

# A road from an invariant
# ------------------------
#
# I(k) says what holds k steps before the end at the latest. When each step takes I(1n+k) to I(k), for all that may change before it, I(k) is a road of k steps. So a proof of a road looks at one step only

def Invariant() -> Type:
  Nat -> B.Later()

def Keeps(-I: Invariant(), +k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step) -> Type:
  Carry(I(1n+k), Aheads(I(k), d, g, fx, s))

def Ends(-I: Invariant()) -> Type:
  @+keep: Bool -> @+o: B.Says -> @+xs: Md.Bytes() -> @+z: S.Cpu -> @+v: Mm.Buffers -> I(0n)(keep)(o)(xs)(z)(v) -> Empty

# each of the last k steps keeps it
def Kept(-I: Invariant(), k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step) -> Type:
  match k:
    case 0n:
      Ends(I)
    case 1n++p:
      Keeps(I, p, d, g, fx, s) & Kept(I, p, d, g, fx, s)

# LAW road
def road(-I: Invariant(), k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, h: Kept(I, k, d, g, fx, s)) -> Carry(I(k), Roads(k, d, g, fx, s)):
  match k h:
    case 0n ends:
      +keep => +o => +xs => +z => +v => i => Empty.absurd(Roads(0n, d, g, fx, s)(keep)(o)(xs)(z)(v), ends(keep)(o)(xs)(z)(v)(i))
    case 1n++p Tuple{step, rest}:
      +keep => +o => +xs => +z => +v => i => ahead.at(I(p), Roads(p, d, g, fx, s), road(I, p, d, g, fx, s, rest), d, g, fx, s, keep, o, xs, z, v, step(keep)(o)(xs)(z)(v)(i))
