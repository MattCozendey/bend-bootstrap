# LAW Boot.law: the start of a program comes to its last jump, or the run ends
# ============================================================================
#
# From the laws of ./lanes_boot_laws.bend, by the list of the steps. Each step takes at most three steps of So.Early: a turn, and an answer or the end without memory.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/proofs/boot_line.bend as Ln
import ../../Link/proofs/rel.bend as Re
import ./lanes_boot_laws.bend as Bw
import ./lanes_boot_steps.bend as Bs
import ./lanes_boots.bend as B
import ./lanes_boots_host.bend as Bh
import ./lanes_control_zero.bend as Ze
import ./lanes_done_boot.bend as Db
import ./lanes_solo.bend as So
import ./lanes_state.bend as S
import ./lanes_x2.bend as X
import ./lanes_x2_one.bend as O

def Early(+z: X.Fixed, +j: Nat, +keep: Bool, +zc: S.Cpu, +v: Mm.Buffers) -> Type:
  So.Early(j, True{}, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), Db.First(z), keep, B.Says.wants{}, Db.Inputs(z), zc, v)

def Later(+z: X.Fixed, +p: Nat) -> B.Later():
  keep => o => ys => y => w => So.Early(p, True{}, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), Db.First(z), keep, o, ys, y, w)

def At(+z: X.Fixed, +p: Nat, +zc: S.Cpu, +u: Mm.Buffers, +q: Nat) -> Type:
  So.Early.at(Later(z, p), X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), Db.First(z), Db.Inputs(z), zc, u, q, B.Says.wants{})

# The laws as often as the steps use them
# ---------------------------------------

def Stays() -> Type:
  Bw.Behind.law() & Bw.Move.law()

def Kits(ds: Bs.Dos()) -> Type:
  match ds:
    case Nil{}:
      Unit
    case Con{_, rest}:
      (Stays() & Stays()) & ((Bw.Line.law() & Bw.Answer.law()) & Kits(rest))

def Kits.law() -> Type:
  @+ds: Bs.Dos() -> Kits(ds)

def End(+z: X.Fixed, +k: Nat) -> Type:
  ((Stays() & Stays()) & (Bw.Short.law() & Bw.Ends.law())) & (Db.Alone.goes(z, k) & Db.Slices.goes(z, k))

# One step
# --------

def status(+z: X.Fixed, +p: Bs.Place, +zc: S.Cpu, +v: Mm.Buffers, h: Bs.Here(z, p, zc, v)) -> S.Control.is(v, 0, Bs.Place.status(p)):
  ((((s, _), _), _), _) = h
  s

def count(+z: X.Fixed, +p: Bs.Place, +zc: S.Cpu, +v: Mm.Buffers, h: Bs.Here(z, p, zc, v)) -> So.Early.count(v):
  (((_, (_, (_, c))), _), _) = h
  c

def placed(+z: X.Fixed, +p: Bs.Place, +zc: S.Cpu, +v: Mm.Buffers, h: Bs.Here(z, p, zc, v)) -> S.Placed(zc):
  ((_, pl), _) = h
  pl

def zeros(+z: X.Fixed, +pl: Bs.Place, +zc: S.Cpu, +v: Mm.Buffers, h: Bs.Here(z, pl, zc, v)) -> Ze.Zeros(v):
  (((_, (_, ((_, (ze, _)), _))), _), _) = h
  ze

def cells(+z: X.Fixed, +pl: Bs.Place, +zc: S.Cpu, +v: Mm.Buffers, h: Bs.Here(z, pl, zc, v)) -> Ze.Whole(Mm.Buffers.at(v, 1)):
  (((_, ((_, ((w, _), _)), _)), _), _) = h
  w

def move(+z: X.Fixed, +fine: X.Fixed.fine(z), +pl: Bs.Place, +zc: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +h: Bs.Here(z, pl, zc, v), nr: So.Early.near(Bs.Two(z), v, u), st: Stays()) -> Bs.Here(z, pl, zc, u):
  (b, m) = st
  m(z)(fine)(pl)(zc)(v)(u)(h)(b(Bs.Two(z))(v)(u)(nr)(zeros(z, pl, zc, v, h))(cells(z, pl, zc, v, h)))

def stand.at(+z: X.Fixed, +fine: X.Fixed.fine(z), +pl: Bs.Place, +p: Nat, +zc: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +h: Bs.Here(z, pl, zc, v), nr: So.Early.near(Bs.Two(z), v, u), st: Stays(), f: @+u: Mm.Buffers -> Bs.Here(z, pl, zc, u) -> At(z, p, zc, u, U32.to_nat(Bs.Place.status(pl)))) -> At(z, p, zc, u, B.Status(u)):
  +hu = {move(z, fine, pl, zc, v, u, h, nr, st) : Bs.Here(z, pl, zc, u)}
  %Equal.sym(U32, Sv.Spirv.control(u, 0), Bs.Place.status(pl), Bh.control(u, 0, Bs.Place.status(pl), status(z, pl, zc, u, hu))) : At(z, p, zc, u, U32.to_nat(_))
  f(u)(hu)

# the next dispatch finds the place, whatever lies between
def stand(+z: X.Fixed, +fine: X.Fixed.fine(z), +pl: Bs.Place, +p: Nat, +zc: S.Cpu, +v: Mm.Buffers, +keep: Bool, +h: Bs.Here(z, pl, zc, v), +nw: Bs.Narrow(v), st: Stays(), f: @+u: Mm.Buffers -> Bs.Here(z, pl, zc, u) -> At(z, p, zc, u, U32.to_nat(Bs.Place.status(pl)))) -> Early(z, 1n+p, keep, zc, v):
  Inr{((nw, placed(z, pl, zc, v, h)), +u => nr => stand.at(z, fine, pl, p, zc, v, u, h, nr, st, f))}

def Goes.on(+z: X.Fixed, +q: Bs.Place, +p: Nat) -> Type:
  @+y: S.Cpu -> @+w: Mm.Buffers -> Bs.Here(z, q, y, w) -> Early(z, p, Bool.not(U32.is_eq(Bs.Place.status(q), 0)), y, w)

def turned(+z: X.Fixed, +q: Bs.Place, +p: Nat, +i: U32, +vs: B.Vars(), +u: Mm.Buffers, h: Bw.Turned(z, q, vs, i, u), f: Goes.on(z, q, p)) ->
  Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<U32, e =>
    Gc.And({Me.Code.run(Ma.Turn(), 0, 0, 0, vs, u) == Some{Me.St{ws, w}} : Maybe<&2, Me.St>}, Gc.And(B.Ran(ws, Bs.Two(z), y, i, e),
      Gc.And(S.Control.is(w, 0, e), Gc.And(So.Behind.same(Bs.Two(z), u, w), Gc.And(So.Early.count(w), So.Five(u, w)))))) & Early(z, p, Bool.not(U32.is_eq(e, 0)), y, w)>>>>:
  (+ws, (+y, (+w, ((ru, rn), ((be, fi), +he))))) = h
  (ws, (y, (w, (Bs.Place.status(q), ((ru, (rn, (status(z, q, y, w, he), (be, (count(z, q, y, w, he), fi))))), f(y)(w)(he))))))

def turn.of(+z: X.Fixed, +q: Bs.Place, +p: Nat, +zc: S.Cpu, +u: Mm.Buffers, t: @+i: U32 -> @+vs: B.Vars() -> B.Runs(vs, Bs.Two(z), zc, i) -> Bw.Turned(z, q, vs, i, u), f: Goes.on(z, q, p)) ->
  So.Early.turn(Later(z, p), Bs.Two(z), B.Says.wants{}, Db.Inputs(z), zc, u):
  +i => +vs => rn => turned(z, q, p, i, vs, u, t(i)(vs)(rn), f)

# The end without memory
# ----------------------

def out.at(+z: X.Fixed, +y: S.Cpu, +u: Mm.Buffers, h: Bs.Here(z, Bs.Out{}, y, u)) -> {Bs.Free(z) == False{} : Bool}:
  (_, (_, no)) = h
  no

def out.narrow(+z: X.Fixed, +y: S.Cpu, +u: Mm.Buffers, h: Bs.Here(z, Bs.Out{}, y, u)) -> Bs.Narrow(u):
  (_, (nw, _)) = h
  nw

def out(+z: X.Fixed, +fine: X.Fixed.fine(z), +p: Nat, st: Stays()) -> Goes.on(z, Bs.Out{}, 1n+p):
  +y => +w => +h => stand(z, fine, Bs.Out{}, p, y, w, True{}, h, out.narrow(z, y, w, h), st, u => h2 => out.at(z, y, u, h2))

def short.narrow(+z: X.Fixed, +y: S.Cpu, +u: Mm.Buffers, h: Bs.Here(z, Bs.Short{}, y, u)) -> Bs.Narrow(u):
  (_, (_, (nw, _))) = h
  nw

def short(+z: X.Fixed, +p: Nat, +fine: X.Fixed.fine(z), st: Stays(), st2: Stays(), lw: Bw.Short.law()) -> Goes.on(z, Bs.Short{}, 2n+p):
  +y => +w => +h => stand(z, fine, Bs.Short{}, 1n+p, y, w, False{}, h, short.narrow(z, y, w, h), st, +u => h2 => turn.of(z, Bs.Out{}, 1n+p, y, u, lw(z)(fine)(y)(u)(h2), out(z, fine, p, st2)))

# Behind the last step
# --------------------

def ended.at(+z: X.Fixed, +k: Nat, +p: Nat, +zc: S.Cpu, +v: Mm.Buffers, +le: Gc.Le(k, 1n+p), a: Db.Alone.goes(z, k), b: Db.Slices.goes(z, k),
  e: Either<Db.Alone(z, zc, v), (Bw.Ready(z, v) & (@+w: Mm.Buffers -> S.View.of(v, 0n, Bs.Two(z), w) -> Db.Begun(z, zc, w, w)))>) -> Early(z, 1n+p, False{}, zc, v):
  match e:
    case Inl{al}:
      a(1n+p)(le)(zc)(v)(al)
    case Inr{r}:
      (rd, f) = r
      Inl{(rd, +w => vw => b(1n+p)(le)(zc)(w)(f(w)(vw)))}

def ended(+z: X.Fixed, +k: Nat, +p: Nat, +s: Ln.State, +zc: S.Cpu, +v: Mm.Buffers, +fine: X.Fixed.fine(z), +le: Gc.Le(k, 1n+p), h: Bs.Here(z, Bs.Line{Nil{}, s}, zc, v), en: End(z, k)) -> Early(z, 1n+p, False{}, zc, v):
  ((_, (_, lw)), (a, b)) = en
  ended.at(z, k, p, zc, v, le, a, b, lw(z)(fine)(s)(zc)(v)(h))

# The list of the steps
# ---------------------

def Cost(ds: Bs.Dos()) -> Nat:
  match ds:
    case Nil{}:
      1n
    case Con{_, rest}:
      3n+Cost(rest)

# a question is there only before a step that reads its answer
def Kept(ds: Bs.Dos(), +keep: Bool) -> Data:
  match ds:
    case Nil{}:
      {keep == False{} : Bool}
    case Con{_, _}:
      Unit

def kept.turn(ds: Bs.Dos()) -> Kept(ds, False{}):
  match ds:
    case Nil{}:
      {==}
    case Con{_, _}:
      Unit{}

def kept.more(ds: Bs.Dos(), h: Bs.Is.more(ds)) -> Kept(ds, True{}):
  match ds h:
    case Nil{} x:
      Empty.absurd(Kept(Nil{}, True{}), x)
    case Con{_, _} _:
      Unit{}

def Rest(+z: X.Fixed, +k: Nat, +ds: Bs.Dos()) -> Type:
  @+s: Ln.State -> @+j: Nat -> @+keep: Bool -> @+zc: S.Cpu -> @+v: Mm.Buffers -> Gc.Le(Nat.add(Cost(ds), k), j) -> Kept(ds, keep) -> Bs.Here(z, Bs.Line{ds, s}, zc, v) -> End(z, k) -> Early(z, j, keep, zc, v)

def line(+z: X.Fixed, +k: Nat, +ds: Bs.Dos(), +s: Ln.State, +j: Nat, +le: Gc.Le(Nat.add(Cost(ds), k), j), f: Rest(z, k, ds), en: End(z, k)) -> Goes.on(z, Bs.Line{ds, s}, j):
  +y => +w => +h => f(s)(j)(False{})(y)(w)(le)(kept.turn(ds))(h)(en)

def asked.narrow(+z: X.Fixed, +b: Ln.Buf, +req: U32, +ds: Bs.Dos(), +s: Ln.State, +y: S.Cpu, +u: Mm.Buffers, h: Bs.Here(z, Bs.Asked{b, req, ds, s}, y, u)) -> Bs.Narrow(u):
  (_, (_, ((nw, _), _))) = h
  nw

def asked.more(+z: X.Fixed, +b: Ln.Buf, +req: U32, +ds: Bs.Dos(), +s: Ln.State, +y: S.Cpu, +u: Mm.Buffers, h: Bs.Here(z, Bs.Asked{b, req, ds, s}, y, u)) -> Bs.Is.more(ds):
  (_, (_, ((_, mo), _))) = h
  mo

def most(+z: X.Fixed) -> {X.Fixed.most(z) == B.Driver.most(X.Fixed.driver(z)) : U32}:
  {==}

def Answers(+z: X.Fixed, +b: Ln.Buf, +req: U32, +ds: Bs.Dos(), +s: Ln.State, +zc: S.Cpu, +u: Mm.Buffers, +x: Maybe<&2, Nat>) -> Data:
  Hp.Ex(U32, a => Hp.Ex(U32, n => Hp.Ex(Mm.Buffers, w => Gc.And(Gc.And(Gc.And({U32.is_lt(a, 3) == True{} : Bool}, B.Asked(u, a, n)), Gc.And({Sv.Spirv.grow(u, a, n, x, X.Fixed.most(z)) == Some{w} : Maybe<&2, Mm.Buffers>}, B.Count.zero(w))), Bs.Here(z, Bs.Line{ds, Bs.Answered(z, b, req, s, x)}, zc, B.Served(w))))))

def answer.of(+z: X.Fixed, +k: Nat, +b: Ln.Buf, +req: U32, +ds: Bs.Dos(), +s: Ln.State, +p: Nat, +zc: S.Cpu, +u: Mm.Buffers, +x: Maybe<&2, Nat>, +le: Gc.Le(Nat.add(Cost(ds), k), p), +mo: Bs.Is.more(ds), h: Answers(z, b, req, ds, s, zc, u, x), f: Rest(z, k, ds), en: End(z, k)) ->
  Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, w =>
    Gc.And(Gc.And(S.Yes(U32.is_lt(a, 3)), B.Asked(u, a, n)), Gc.And({Sv.Spirv.grow(u, a, n, x, B.Driver.most(X.Fixed.driver(z))) == Some{w} : Maybe<&2, Mm.Buffers>}, B.Count.zero(w))) & Early(z, p, True{}, zc, B.Served(w))>>>:
  (+a, (+n, (+w, (fa, he)))) = h
  (a, (n, (w, (fa, f(Bs.Answered(z, b, req, s, x))(p)(True{})(zc)(B.Served(w))(le)(kept.more(ds, mo))(he)(en)))))

def asked(+z: X.Fixed, +k: Nat, +b: Ln.Buf, +req: U32, +ds: Bs.Dos(), +s: Ln.State, +p: Nat, +fine: X.Fixed.fine(z), +le: Gc.Le(Nat.add(Cost(ds), k), p), st: Stays(), lw: Bw.Answer.law(), f: Rest(z, k, ds), en: End(z, k)) -> Goes.on(z, Bs.Asked{b, req, ds, s}, 1n+p):
  +y => +w => +h => stand(z, fine, Bs.Asked{b, req, ds, s}, p, y, w, True{}, h, asked.narrow(z, b, req, ds, s, y, w, h), st,
    +u => +h2 => +x => gi => answer.of(z, k, b, req, ds, s, p, y, u, x, le, asked.more(z, b, req, ds, s, y, u, h2), lw(z)(fine)(b)(req)(ds)(s)(y)(u)(h2)(x)(gi), f, en))

def le.two(+a: Nat, +p: Nat, h: Gc.Le(a, p)) -> Gc.Le(a, 2n+p):
  K.le.succ(a, 1n+p, K.le.succ(a, p, h))

def le.low(+c: Nat, +k: Nat, +p: Nat, h: Gc.Le(Nat.add(c, k), p)) -> Gc.Le(k, 2n+p):
  K.le.trans(k, Nat.add(c, k), 2n+p, K.le.right(c, k), le.two(Nat.add(c, k), p, h))

def less(+z: X.Fixed, +k: Nat, +ds: Bs.Dos(), +s: Ln.State, +p: Nat, lt: Bool, on: Bool, +fine: X.Fixed.fine(z), +le: Gc.Le(Nat.add(Cost(ds), k), p), st: Stays(), f: Rest(z, k, ds), en: End(z, k)) ->
  Goes.on(z, Bool.pick(Bs.Place, lt, Bool.pick(Bs.Place, on, Bs.Line{Nil{}, s}, Bs.Short{}), Bs.Line{ds, s}), 2n+p):
  match lt on:
    case True{} True{}:
      +y => +w => +h => ended(z, k, 1n+p, s, y, w, fine, le.low(Cost(ds), k, p, le), h, en)
    case True{} False{}:
      (((st2, _), (lw, _)), _) = en
      short(z, p, fine, st, st2, lw)
    case False{} _:
      line(z, k, ds, s, 2n+p, le.two(Nat.add(Cost(ds), k), p, le), f, en)

def step(+z: X.Fixed, +k: Nat, d: Ln.Do, +ds: Bs.Dos(), +s: Ln.State, +p: Nat, +fine: X.Fixed.fine(z), +le: Gc.Le(Nat.add(Cost(ds), k), p), st: Stays(), lw: Bw.Answer.law(), f: Rest(z, k, ds), en: End(z, k)) -> Goes.on(z, Bs.Line.next(z, Con{d, ds}, s), 2n+p):
  match d:
    case Ln.Do.ask{+b, +req}:
      asked(z, k, b, req, ds, s, 1n+p, fine, K.le.succ(Nat.add(Cost(ds), k), p, le), st, lw, f, en)
    case Ln.Do.less{+n, +on}:
      less(z, k, ds, s, p, U32.is_lt(Ln.State.ans(s), n), on, fine, le, st, f, en)
    case Ln.Do.set{+i, +x}:
      line(z, k, ds, Ln.State.put(s, i, Re.Lo(Bs.Nums(z), x), Re.Hi(Bs.Nums(z), x)), 2n+p, le.two(Nat.add(Cost(ds), k), p, le), f, en)
    case Ln.Do.said{+i}:
      line(z, k, ds, Ln.State.put(s, i, Ln.State.ans(s), 0), 2n+p, le.two(Nat.add(Cost(ds), k), p, le), f, en)

def line.narrow(+z: X.Fixed, +d: Ln.Do, +ds: Bs.Dos(), +s: Ln.State, +y: S.Cpu, +u: Mm.Buffers, h: Bs.Here(z, Bs.Line{Con{d, ds}, s}, y, u)) -> Bs.Narrow(u):
  (_, (_, (nw, _))) = h
  nw

def turned.line(+z: X.Fixed, +k: Nat, +d: Ln.Do, +ds: Bs.Dos(), +s: Ln.State, +keep: Bool, +zc: S.Cpu, +v: Mm.Buffers, +h: Bs.Here(z, Bs.Line{Con{d, ds}, s}, zc, v), +fine: X.Fixed.fine(z), kit: (Stays() & Stays()) & (Bw.Line.law() & Bw.Answer.law()), f: Rest(z, k, ds), en: End(z, k), +p: Nat, +le: Gc.Le(Nat.add(Cost(ds), k), p)) -> Early(z, 3n+p, keep, zc, v):
  ((st, st2), (lw, ans)) = kit
  stand(z, fine, Bs.Line{Con{d, ds}, s}, 2n+p, zc, v, keep, h, line.narrow(z, d, ds, s, zc, v, h), st,
    +u => h2 => turn.of(z, Bs.Line.next(z, Con{d, ds}, s), 2n+p, zc, u, lw(z)(d)(ds)(s)(fine)(zc)(u)(h2), step(z, k, d, ds, s, p, fine, le, st2, ans, f, en)))

def three(j: Nat, +c: Nat, +z: X.Fixed, +keep: Bool, +zc: S.Cpu, +v: Mm.Buffers, le: Gc.Le(3n+c, j), f: @+p: Nat -> Gc.Le(c, p) -> Early(z, 3n+p, keep, zc, v)) -> Early(z, j, keep, zc, v):
  match j le:
    case 0n x:
      K.ff(Early(z, 0n, keep, zc, v), x)
    case 1n x:
      K.ff(Early(z, 1n, keep, zc, v), x)
    case 2n x:
      K.ff(Early(z, 2n, keep, zc, v), x)
    case 3n++p x:
      f(p)(x)

def nil(j: Nat, +z: X.Fixed, +k: Nat, +s: Ln.State, +zc: S.Cpu, +v: Mm.Buffers, +fine: X.Fixed.fine(z), le: Gc.Le(1n+k, j), h: Bs.Here(z, Bs.Line{Nil{}, s}, zc, v), en: End(z, k)) -> Early(z, j, False{}, zc, v):
  match j le:
    case 0n x:
      K.ff(Early(z, 0n, False{}, zc, v), x)
    case 1n++p x:
      ended(z, k, p, s, zc, v, fine, K.le.succ(k, p, x), h, en)

def go(ds: Bs.Dos(), +z: X.Fixed, +k: Nat, +fine: X.Fixed.fine(z), ks: Kits(ds)) -> Rest(z, k, ds):
  match ds ks:
    case Nil{} _:
      +s => +j => +keep => +zc => +v => le => e => h => en => %Equal.sym(Bool, keep, False{}, e) : Early(z, j, _, zc, v) ; nil(j, z, k, s, zc, v, fine, le, h, en)
    case Con{+d, +rest} Tuple{st, Tuple{la, ks}}:
      +s => +j => +keep => +zc => +v => le => _ => +h => en => three(j, Nat.add(Cost(rest), k), z, keep, zc, v, le, turned.line(z, k, d, rest, s, keep, zc, v, h, fine, (st, la), go(rest, z, k, fine, ks), en))

# The start
# ---------

def skip.narrow(+z: X.Fixed, +y: S.Cpu, +u: Mm.Buffers, h: Bs.Here(z, Bs.Skip{}, y, u)) -> Bs.Narrow(u):
  (_, (_, (nw, _))) = h
  nw

def five(+z: X.Fixed, +p: Bs.Place, +y: S.Cpu, +u: Mm.Buffers, h: Bs.Here(z, p, y, u)) -> S.Control.is(u, 5, 0):
  ((((_, (_, c)), _), _), _) = h
  c

def skip(+z: X.Fixed, +k: Nat, +zc: S.Cpu, +v: Mm.Buffers, +fine: X.Fixed.fine(z), +h: Bs.Here(z, Bs.Skip{}, zc, v), st: Stays(), lw: Bw.Skip.law(), ks: Kits(Bs.Steps(z)), en: End(z, k)) -> Early(z, 1n+Nat.add(Cost(Bs.Steps(z)), k), False{}, zc, v):
  stand(z, fine, Bs.Skip{}, Nat.add(Cost(Bs.Steps(z)), k), zc, v, False{}, h, skip.narrow(z, zc, v, h), st,
    +u => h2 => turn.of(z, Bs.Line{Bs.Steps(z), Bs.Start()}, Nat.add(Cost(Bs.Steps(z)), k), zc, u, lw(z)(fine)(zc)(u)(h2),
      line(z, k, Bs.Steps(z), Bs.Start(), Nat.add(Cost(Bs.Steps(z)), k), K.le.refl(Nat.add(Cost(Bs.Steps(z)), k)), go(Bs.Steps(z), z, k, fine, ks), en)))

def Firsts(+z: X.Fixed, +m: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, zc => Gc.And(Bs.Here(z, Bs.Skip{}, zc, m), Gc.And(X.Wakes(True{}, zc, Bs.Two(z), m), X.Blanks(True{}, X.Fixed.g(z), m))))

def ahead(+z: X.Fixed, +k: Nat, +m: Mm.Buffers, +fine: X.Fixed.fine(z), fi: Firsts(z, m), st: Stays(), lw: Bw.Skip.law(), ks: Kits(Bs.Steps(z)), en: End(z, k)) ->
  X.Ahead.early(True{}, False{}, 1n+Nat.add(Cost(Bs.Steps(z)), k), X.Fixed.driver(z), B.Says.wants{}, X.Fixed.g(z), X.Fixed.x(z), Db.First(z), Db.Inputs(z), m):
  (+zc, (+h, (wk, bl))) = fi
  (zc, (False{}, (True{}, ((((skip.narrow(z, zc, m, h), {==}), (wk, status(z, Bs.Skip{}, zc, m, h))), (five(z, Bs.Skip{}, zc, m, h), (count(z, Bs.Skip{}, zc, m, h), bl))), skip(z, k, zc, m, fine, h, st, lw, ks, en)))))

# LAW Boot.law, from the laws of the steps
def boot(first: Bw.First.law(), lw: Bw.Skip.law(), st: Stays(), ks: Kits.law(), st2: Stays() & Stays(), ends: Bw.Short.law() & Bw.Ends.law()) -> Db.Boot.law():
  +z => +fine => (1n+Cost(Bs.Steps(z)), +k => +n => a => s => ahead(z, k, Md.Ready(Sv.Spirv.first(O.Fixed.code(z)), n), fine, first(z)(fine)(n), st, lw, ks(Bs.Steps(z)), ((st2, ends), (a, s))))
