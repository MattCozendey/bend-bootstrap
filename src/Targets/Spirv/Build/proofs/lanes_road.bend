# A road within k steps is one within more steps
# ===============================================
#
# So the number of steps in Done.law of lanes_boots.bend may be a bound: LAW longer, LAW longer.by.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/host/model.bend as Md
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
    Gc.And(Gc.And(S.Yes(U32.is_lt(0, a)), B.Asked(u, a, n)), Gc.And({Sv.Spirv.grow(u, a, n, x, B.Driver.most(d)) == Some{w} : Maybe<&2, Mm.Buffers>}, B.Count.zero(w))) & P(True{})(o)(xs)(z)(B.Served(w))>>>

def given.on(-P: B.Later(), -Q: B.Later(), c: Carry(P, Q), +d: B.Driver, +x: Maybe<&2, Nat>, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, h: Given(P, d, x, o, xs, z, u)) -> Given(Q, d, x, o, xs, z, u):
  (+a, +n, +w, good, p) = h
  (a, n, w, good, c(True{})(o)(xs)(z)(B.Served(w))(p))

def pages.on(-P: B.Later(), -Q: B.Later(), c: Carry(P, Q), +d: B.Driver, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, h: B.Road.pages(P, d, o, xs, z, u)) -> B.Road.pages(Q, d, o, xs, z, u):
  +x => gives => given.on(P, Q, c, d, x, o, xs, z, u, h(x)(gives))

def first.on(-P: B.Later(), -Q: B.Later(), c: Carry(P, Q), +g: N.Prog, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, h: Either<B.Arrives(g, s, z, u), B.Road.turn(P, N.Prog.two(g), B.Says.has{}, xs, z, u)>) -> Either<B.Arrives(g, s, z, u), B.Road.turn(Q, N.Prog.two(g), B.Says.has{}, xs, z, u)>:
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{b}:
      Inr{turn.on(P, Q, c, N.Prog.two(g), B.Says.has{}, xs, z, u, b)}

def asked.on(-P: B.Later(), -Q: B.Later(), c: Carry(P, Q), +req: List<&2, Word(8n)>, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, h: B.Saying(u, req) & P(False{})(B.Says.wants{})(xs)(z)(B.Served(u))) -> B.Saying(u, req) & Q(False{})(B.Says.wants{})(xs)(z)(B.Served(u)):
  (said, p) = h
  (said, c(False{})(B.Says.wants{})(xs)(z)(B.Served(u))(p))

def at.on(-P: B.Later(), -Q: B.Later(), c: Carry(P, Q), +d: B.Driver, +g: N.Prog, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, q: Nat, o: B.Says, h: B.Road.at(P, d, g, s, xs, z, u, q, o)) -> B.Road.at(Q, d, g, s, xs, z, u, q, o):
  match q o:
    case 0n B.Says.wants{}:
      turn.on(P, Q, c, N.Prog.two(g), B.Says.wants{}, xs, z, u, h)
    case 0n B.Says.has{}:
      first.on(P, Q, c, g, s, xs, z, u, h)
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
def Roads(k: Nat, +d: B.Driver, +g: N.Prog, +s: Fl.Step) -> B.Later():
  keep => o => xs => z => v => B.Road(k, d, g, s, keep, o, xs, z, v)

# LAW longer
def longer(k: Nat, +d: B.Driver, +g: N.Prog, +s: Fl.Step) -> Carry(Roads(k, d, g, s), Roads(1n+k, d, g, s)):
  match k:
    case 0n:
      +keep => +o => +xs => +z => +v => h => Empty.absurd(Roads(1n, d, g, s)(keep)(o)(xs)(z)(v), h)
    case 1n+p:
      +keep => +o => +xs => +z => +v => h => +u => near => at.on(Roads(p, d, g, s), Roads(1n+p, d, g, s), longer(p, d, g, s), d, g, s, xs, z, u, B.Status(u), o, h(u)(near))

# LAW longer.by
def longer.by(n: Nat, +k: Nat, +d: B.Driver, +g: N.Prog, +s: Fl.Step) -> Carry(Roads(k, d, g, s), Roads(Nat.add(n, k), d, g, s)):
  match n:
    case 0n:
      +keep => +o => +xs => +z => +v => h => h
    case 1n++p:
      +keep => +o => +xs => +z => +v => h => longer(Nat.add(p, k), d, g, s)(keep)(o)(xs)(z)(v)(longer.by(p, k, d, g, s)(keep)(o)(xs)(z)(v)(h))

# A road from an invariant
# ------------------------
#
# I(k) says what holds k steps before the end at the latest. When each step takes I(1n+k) to I(k), for all that may change before it, I(k) is a road of k steps. So a proof of a road looks at one step only

def Invariant() -> Type:
  Nat -> B.Later()

def Keeps(-I: Invariant(), +k: Nat, +d: B.Driver, +g: N.Prog, +s: Fl.Step) -> Type:
  @+keep: Bool -> @+o: B.Says -> @+xs: Md.Bytes() -> @+z: S.Cpu -> @+v: Mm.Buffers -> I(1n+k)(keep)(o)(xs)(z)(v) -> @+u: Mm.Buffers -> B.Near(keep, N.Prog.two(g), v, u) -> B.Road.at(I(k), d, g, s, xs, z, u, B.Status(u), o)

def Ends(-I: Invariant()) -> Type:
  @+keep: Bool -> @+o: B.Says -> @+xs: Md.Bytes() -> @+z: S.Cpu -> @+v: Mm.Buffers -> I(0n)(keep)(o)(xs)(z)(v) -> Empty

# each of the last k steps keeps it
def Kept(-I: Invariant(), k: Nat, +d: B.Driver, +g: N.Prog, +s: Fl.Step) -> Type:
  match k:
    case 0n:
      Ends(I)
    case 1n++p:
      Keeps(I, p, d, g, s) & Kept(I, p, d, g, s)

# LAW road
def road(-I: Invariant(), k: Nat, +d: B.Driver, +g: N.Prog, +s: Fl.Step, h: Kept(I, k, d, g, s)) -> Carry(I(k), Roads(k, d, g, s)):
  match k h:
    case 0n ends:
      +keep => +o => +xs => +z => +v => i => Empty.absurd(Roads(0n, d, g, s)(keep)(o)(xs)(z)(v), ends(keep)(o)(xs)(z)(v)(i))
    case 1n++p Tuple{step, rest}:
      +keep => +o => +xs => +z => +v => i => +u => near => at.on(I(p), Roads(p, d, g, s), road(I, p, d, g, s, rest), d, g, s, xs, z, u, B.Status(u), o, step(keep)(o)(xs)(z)(v)(i)(u)(near))
