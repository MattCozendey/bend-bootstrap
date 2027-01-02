# Link: a turn of a module is a turn of its program
# =================================================
#
# turn: with the fuel g, an instance in the state s of the program does what the program does
# in this turn (Nt.Program.turn) with the fuel k. Turned says what this means; b is more than
# the steps of the turn, and depends only on the program and k (Cost).

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Wasm/impl.bend as Wm
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/limits.bend as Lm
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/grow.bend as Gw
import ../../shared/proofs/host.bend as Hs
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/memstep.bend as Ms
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./writes.bend as Wr
import ./world.bend as Wl
import ./does.bend as Do
import ./ins_call.bend as Ic
import ./host.bend as Ho
import ./turn_size.bend as Tz
import ./turn_put.bend as Tp
import ./turn_get.bend as Tg
import ./turn_call.bend as Tc
import ./turn_seen.bend as Ts
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/arith.bend as A1
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/u32.bend as U322
import ./equal.bend as Equ
import ../../shared/proofs/code.bend as Cod
import ../../shared/proofs/run.bend as Run
import ../../../../Shared/proofs/half.bend as Hal
import ./terms.bend as Te

def Bs() -> Data:
  List<&2, Word(8n)>

# What a turn is
# --------------

# it does not end with the fuel g
def Early(+g: Nat, +b: Nat, -u: Wm.Wasm.Turn) -> Data:
  K.P2({u == Wm.Wasm.Turn.not_done{} : Wm.Wasm.Turn}, K.Yes(Nat.is_lt(g, b)))

# the engine, with the answers cs, refuses a call that a program may need
def Refused(+cs: Do.Asks(), -u: Wm.Wasm.Turn) -> Data:
  K.P2(K.No(Do.Holds(cs)), {u == Wm.Wasm.Turn.out_of_stack{} : Wm.Wasm.Turn})

# the request req, and an instance in the state s with the fuel that is left
def Asks(+req: Bs(), +s: Nt.State, +g: Nat, +b: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), -u: Wm.Wasm.Turn) -> Data:
  Sigma<&2, &2, Pc.Values(), gl => Sigma<&2, &2, Ms.Two, mem => Sigma<&2, &2, Do.Asks(), ds => Sigma<&2, &2, Nat, left => Sigma<&2, &2, Ms.Out, q =>
    K.P2({u == Wm.Wasm.Turn.effect{req, Wm.Wasm.Instance{fx, Do.Store(q, gl, mem, s), ds}, left} : Wm.Wasm.Turn},
      K.P2(Do.Glob(fx, n, gl, mem, s), K.P2(Do.Keeps(cs, ds), K.P2(Ts.Same(o, q), K.P2(K.Yes(Nat.is_le(left, g)), K.Yes.of5(g, b, left))))))>>>>>

# The memory of an instance
# -------------------------

def host.index(+fx: Ex.Wasm.Fixed, -a: U32, -r: U32, h: Ho.Host(fx, a, r)) -> {Wm.Wasm.host.index(fx) == Some{0} : Maybe<&2, U32>}:
  (h1, _) = h
  %h1 : {Wm.Wasm.host.memory(Wm.Wasm.export(Wm.Wasm.fixed.exports(fx), Wm.Wasm.name.memory())) == Wm.Wasm.host.memory(_) : Maybe<&2, U32>}
  {==}

def run.mem(+fx: Ex.Wasm.Fixed, -a: U32, -r: U32, h: Ho.Host(fx, a, r), +o: Ms.Out, +gl: Pc.Values(), +p: Nat, +mem: Ms.Two, +gr: List<&2, Bool>, -cs: Do.Asks()) -> {Wm.Wasm.run.mem(Wm.Wasm.Instance{fx, Ms.St(o, gl, p, mem, gr), cs}) == Some{A.Pages(p, Ms.Two.b(mem))} : Maybe<&2, Mm.Wasm.Mem>}:
  %Equal.sym(Maybe<&2, U32>, Wm.Wasm.host.index(fx), Some{0}, host.index(fx, a, r, h)) : {Maybe.bind(&2, U32, Mm.Wasm.Mem, _, x => Ex.Wasm.Store.mem(Ms.St(o, gl, p, mem, gr), x)) == Some{A.Pages(p, Ms.Two.b(mem))} : Maybe<&2, Mm.Wasm.Mem>}
  {\{Ms.Out: _ => _ => _ => _ => _ => {==}; \{}} : @o2: Ms.Out -> {Ex.Wasm.Store.mem(Ms.St(o2, gl, p, mem, gr), 0) == Some{A.Pages(p, Ms.Two.b(mem))} : Maybe<&2, Mm.Wasm.Mem>}}(o)

def glob.words(-fx: Ex.Wasm.Fixed, -n: Nu.Nums, -gl: Pc.Values(), -mem: Ms.Two, -m: Sa.Wds(), -gs: Sa.Wds(), -p: Nat, -max: Nat, -gr: List<&2, Bool>, h: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, p, max, gr})) -> Tp.Words(m, Ms.Two.b(mem), p, n):
  (_, h1) = h
  (x, h2) = h1
  (y0, _) = h2
  (y, _) = y0
  (x, y)

def glob.few(+fx: Ex.Wasm.Fixed, -n: Nu.Nums, -gl: Pc.Values(), -mem: Ms.Two, -m: Sa.Wds(), -gs: Sa.Wds(), +p: Nat, +max: Nat, -gr: List<&2, Bool>, h: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, p, max, gr})) -> A.Few(p):
  (_, h1) = h
  (_, h2) = h1
  (_, h3) = h2
  (l, h4) = h3
  (e, _) = h4
  Bo.to(True{}, Te.is_le.of2(p), Equal.sym(Bool, Te.is_le.of2(p), True{}, K.le.trans(p, max, U32.to_nat(65536), l, Bo.to(True{}, Te.is_le.of2(max), Equal.sym(Bool, Te.is_le.of2(max), True{}, (%Equal.sym(Nat, max, Gw.Limit.pages(fx), e) : A.Few(_); Gw.limit.few(Ex.Wasm.Fixed.pages(fx)))), {==}))), {==})

# The end of a turn
# -----------------

# what the host reads at the end of a turn
def out(+fx: Ex.Wasm.Fixed, -a: U32, -r: U32, h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +gl: Pc.Values(), +mem: Ms.Two, -es: Do.Asks(), +m: Sa.Wds(), +gs: Sa.Wds(), +p: Nat, +max: Nat, +gr: List<&2, Bool>, +hg: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, p, max, gr}), +bs: Bs(),
  +e: {Nt.State.read(Nt.State{m, gs, p, max, gr}) == Some{bs} : Maybe<&2, Bs()>}) -> {Wm.Wasm.run.output(Wm.Wasm.run.mem(Wm.Wasm.Instance{fx, Ms.St(o, gl, p, mem, gr), es})) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}:
  +t1 = glob.words(fx, n, gl, mem, m, gs, p, max, gr, hg)
  %Equal.sym(Maybe<&2, Mm.Wasm.Mem>, Wm.Wasm.run.mem(Wm.Wasm.Instance{fx, Ms.St(o, gl, p, mem, gr), es}), Some{A.Pages(p, Ms.Two.b(mem))}, run.mem(fx, a, r, h, o, gl, p, mem, gr, es)) : {Wm.Wasm.run.output(_) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}
  Tg.word0(Nt.Mem.get(m, 0n), m, p, Ms.Two.b(mem), n, bs, glob.few(fx, n, gl, mem, m, gs, p, max, gr, hg), t1, {==}, Sa.mems.get(m, 0n, 0n, Ms.Two.b(mem), n, K.p2.fst(Sa.Mems(m, 0n, Ms.Two.b(mem), n), Sa.InMem(m, 0n, p), t1)), e)

# the turn u of the module, with the fuel g, is the turn t of the program, with the fuel k
def Turned(t: Nt.Turn, +k: Nat, +g: Nat, +b: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), -u: Wm.Wasm.Turn) -> Data:
  match t:
    case Nt.Turn.halt{+out}:
      Either<&2, &2, Early(g, b, u), Either<&2, &2, Refused(cs, u), {u == Wm.Wasm.Turn.halt{out} : Wm.Wasm.Turn}>>
    case Nt.Turn.ask{+req, +s}:
      Either<&2, &2, Early(g, b, u), Either<&2, &2, Refused(cs, u), Asks(req, s, g, b, fx, o, n, cs, u)>>
    case Nt.Turn.memory{}:
      Either<&2, &2, Early(g, b, u), Either<&2, &2, Refused(cs, u), {u == Wm.Wasm.Turn.out_of_memory{} : Wm.Wasm.Turn}>>
    case Nt.Turn.none{}:
      Either<&2, &2, Early(g, b, u), Either<&2, &2, Refused(cs, u), {u == Wm.Wasm.Turn.no_result{} : Wm.Wasm.Turn}>>
    case Nt.Turn.trap{}:
      Either<&2, &2, Early(g, b, u), Either<&2, &2, Refused(cs, u), {u == Wm.Wasm.Turn.trap{} : Wm.Wasm.Turn}>>
    # no program of the compiler does this
    case Nt.Turn.wrong{}:
      Unit
    # the program needs more fuel: so does the module
    case Nt.Turn.more{}:
      Either<&2, &2, K.No(Nat.is_le(g, k)), Either<&2, &2, Refused(cs, u), {u == Wm.Wasm.Turn.not_done{} : Wm.Wasm.Turn}>>

def same(t: Nt.Turn, +k: Nat, +g: Nat, +b: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, +q: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), -u: Wm.Wasm.Turn, eq: Ts.Same(o, q), h: Turned(t, k, g, b, fx, q, n, cs, u)) -> Turned(t, k, g, b, fx, o, n, cs, u):
  match t:
    case Nt.Turn.halt{_}:
      h
    case Nt.Turn.ask{+req, +s}:
      match h:
        case Inl{_}:
          h
        case Inr{Inl{_}}:
          h
        case Inr{Inr{x}}:
          Inr{Inr{{\{Tuple: gl => \{Tuple: mem => \{Tuple: es => \{Tuple: l => \{Tuple: +z => \{Tuple: e => \{Tuple: hg => \{Tuple: hk => \{Tuple: hz => h9 => (gl, (mem, (es, (l, (z, (e, (hg, (hk, (Equal.trans(List<&2, Ex.Wasm.Tab>, Ms.Out.tables(z), Ms.Out.tables(q), Ms.Out.tables(o), hz, eq), h9))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h10: Asks(req, s, g, b, fx, q, n, cs, u) -> Asks(req, s, g, b, fx, o, n, cs, u)}(x)}}
    case Nt.Turn.memory{}:
      h
    case Nt.Turn.none{}:
      h
    case Nt.Turn.trap{}:
      h
    case Nt.Turn.wrong{}:
      h
    case Nt.Turn.more{}:
      h

def refused(t: Nt.Turn, -k: Nat, -g: Nat, -b: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -cs: Do.Asks(), -u: Wm.Wasm.Turn, h: Refused(cs, u)) -> Turned(t, k, g, b, fx, o, n, cs, u):
  match t:
    case Nt.Turn.halt{_}:
      Inr{Inl{h}}
    case Nt.Turn.ask{_, _}:
      Inr{Inl{h}}
    case Nt.Turn.memory{}:
      Inr{Inl{h}}
    case Nt.Turn.none{}:
      Inr{Inl{h}}
    case Nt.Turn.trap{}:
      Inr{Inl{h}}
    case Nt.Turn.wrong{}:
      Unit{}
    case Nt.Turn.more{}:
      Inr{Inl{h}}

def early.later(+g: Nat, +c: Nat, +a: Nat, +b: Nat, -u: Wm.Wasm.Turn, +l1: K.Yes(Nat.is_le(c, g)), l2: K.Yes(Nat.is_le(c, a)), h: Early(Nat.sub(g, c), b, u)) -> Early(g, Nat.add(a, b), u):
  (e, l) = h
  (e, (+d = Nat.sub(g, c); K.le.lt(g, Nat.add(a, b), (%K.le.sub(c, g, l1) : K.Yes(Nat.is_le(1n+_, Nat.add(a, b))); K.le.trans(1n+Nat.add(c, d), Nat.add(c, b), Nat.add(a, b), (%K.add.succ(c, d) : K.Yes(Nat.is_le(_, Nat.add(c, b))); K.le.mono(c, 1n+d, b, K.lt.le(d, b, l)) : K.Yes(Nat.is_le(1n+Nat.add(c, d), Nat.add(c, b)))), (%K.add.comm(b, c) : K.Yes(Nat.is_le(_, Nat.add(a, b))); %K.add.comm(b, a) : K.Yes(Nat.is_le(Nat.add(b, c), _)); K.le.mono(b, c, a, l2) : K.Yes(Nat.is_le(Nat.add(c, b), Nat.add(a, b))))) : K.Yes(Nat.is_le(1n+g, Nat.add(a, b)))))))

def refused.later(+cs: Do.Asks(), +ds: Do.Asks(), -u: Wm.Wasm.Turn, p: Do.Keeps(cs, ds), h: Refused(ds, u)) -> Refused(cs, u):
  (e, l) = h
  (Do.keeps.not(cs, ds, p, e), l)

def later.of(-A: Data, -B: Data, -C: Data, -D: Data, -E: Data, -F: Data, f: A -> D, g: B -> E, k: C -> F, h: Either<&2, &2, A, Either<&2, &2, B, C>>) -> Either<&2, &2, D, Either<&2, &2, E, F>>:
  match h:
    case Inl{x}:
      Inl{f(x)}
    case Inr{Inl{x}}:
      Inr{Inl{g(x)}}
    case Inr{Inr{x}}:
      Inr{Inr{k(x)}}

def later(t: Nt.Turn, +k: Nat, +g: Nat, +c: Nat, +a: Nat, +b: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), +ds: Do.Asks(), -u: Wm.Wasm.Turn, +p: Do.Keeps(cs, ds), +l1: K.Yes(Nat.is_le(c, g)), +l2: K.Yes(Nat.is_le(c, a)),
  h: Turned(t, k, Nat.sub(g, c), b, fx, o, n, ds, u)) -> Turned(t, k, g, Nat.add(a, b), fx, o, n, cs, u):
  match t:
    case Nt.Turn.halt{+out}:
      later.of(Early(Nat.sub(g, c), b, u), Refused(ds, u), {u == Wm.Wasm.Turn.halt{out} : Wm.Wasm.Turn}, Early(g, Nat.add(a, b), u), Refused(cs, u), {u == Wm.Wasm.Turn.halt{out} : Wm.Wasm.Turn}, x => early.later(g, c, a, b, u, l1, l2, x), x => refused.later(cs, ds, u, p, x), x => x, h)
    case Nt.Turn.memory{}:
      later.of(Early(Nat.sub(g, c), b, u), Refused(ds, u), {u == Wm.Wasm.Turn.out_of_memory{} : Wm.Wasm.Turn}, Early(g, Nat.add(a, b), u), Refused(cs, u), {u == Wm.Wasm.Turn.out_of_memory{} : Wm.Wasm.Turn}, x => early.later(g, c, a, b, u, l1, l2, x), x => refused.later(cs, ds, u, p, x), x => x, h)
    case Nt.Turn.none{}:
      later.of(Early(Nat.sub(g, c), b, u), Refused(ds, u), {u == Wm.Wasm.Turn.no_result{} : Wm.Wasm.Turn}, Early(g, Nat.add(a, b), u), Refused(cs, u), {u == Wm.Wasm.Turn.no_result{} : Wm.Wasm.Turn}, x => early.later(g, c, a, b, u, l1, l2, x), x => refused.later(cs, ds, u, p, x), x => x, h)
    case Nt.Turn.trap{}:
      later.of(Early(Nat.sub(g, c), b, u), Refused(ds, u), {u == Wm.Wasm.Turn.trap{} : Wm.Wasm.Turn}, Early(g, Nat.add(a, b), u), Refused(cs, u), {u == Wm.Wasm.Turn.trap{} : Wm.Wasm.Turn}, x => early.later(g, c, a, b, u, l1, l2, x), x => refused.later(cs, ds, u, p, x), x => x, h)
    case Nt.Turn.ask{+req, +s}:
      -t2 = Asks(req, s, g, Nat.add(a, b), fx, o, n, cs, u)
      -t1 = Asks(req, s, Nat.sub(g, c), b, fx, o, n, ds, u)
      later.of(Early(Nat.sub(g, c), b, u), Refused(ds, u), t1, Early(g, Nat.add(a, b), u), Refused(cs, u), t2, x => early.later(g, c, a, b, u, l1, l2, x), x => refused.later(cs, ds, u, p, x), x => {\{Tuple: gl => \{Tuple: mem => \{Tuple: +es => \{Tuple: +l => \{Tuple: q => \{Tuple: e => \{Tuple: hg => \{Tuple: hk => \{Tuple: hq => \{Tuple: x2 => y => (gl, (mem, (es, (l, (q, (e, (hg, (Do.keeps.then(cs, ds, es, p, hk), (hq, (K.le.trans(l, Nat.sub(g, c), g, x2, A1.sub.le(g, c)), (+d = Nat.sub(g, c); +e2 = Nat.add(b, l); %Equal.sym(Nat, Nat.add(Nat.add(a, b), l), Nat.add(a, e2), K.add.assoc(a, b, l)) : K.Yes(Nat.is_le(g, _)); %K.le.sub(c, g, l1) : K.Yes(Nat.is_le(_, Nat.add(a, e2))); K.le.trans(Nat.add(c, d), Nat.add(c, e2), Nat.add(a, e2), K.le.mono(c, d, e2, y), (%K.add.comm(e2, c) : K.Yes(Nat.is_le(_, Nat.add(a, e2))); %K.add.comm(e2, a) : K.Yes(Nat.is_le(Nat.add(e2, c), _)); K.le.mono(e2, c, a, l2) : K.Yes(Nat.is_le(Nat.add(c, e2), Nat.add(a, e2)))))))))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h10: t1 -> t2}(x), h)
    case Nt.Turn.wrong{}:
      Unit{}
    case Nt.Turn.more{}:
      later.of(K.No(Nat.is_le(Nat.sub(g, c), k)), Refused(ds, u), {u == Wm.Wasm.Turn.not_done{} : Wm.Wasm.Turn}, K.No(Nat.is_le(g, k)), Refused(cs, u), {u == Wm.Wasm.Turn.not_done{} : Wm.Wasm.Turn},
        x => By.bool.of(Nat.is_le(g, k), b2 => K.No(b2), +eb => (%K.le.trans(Nat.sub(g, c), g, k, A1.sub.le(g, c), eb) : {_ == False{} : Bool}; x), eb => {==}), x => refused.later(cs, ds, u, p, x), x => x, h)

def put.other(ws: Sa.Wds(), +m: Sa.Wds(), +a: Nat, +j: Nat, +h: K.Yes(Nat.is_lt(j, a))) -> {Nt.Mem.get(Nt.Mem.put(ws, m, a), j) == Nt.Mem.get(m, j) : Nt.Wd}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      %Wr.get.other(m, a, j, w, K.not.back(j, a, h)) : {Nt.Mem.get(Nt.Mem.put(rest, Nt.Wds.set(m, a, w), 1n+a), j) == _ : Nt.Wd}
      put.other(rest, Nt.Wds.set(m, a, w), 1n+a, j, K.lt.succ(j, a, h))

# another memory with other words
def glob.with(-fx: Ex.Wasm.Fixed, +n: Nu.Nums, -gl: Pc.Values(), +mem: Ms.Two, +m: Sa.Wds(), -gs: Sa.Wds(), -p: Nat, +max: Nat, -gr: List<&2, Bool>, +b: Mm.Wasm.Bytes, +m2: Sa.Wds(), h: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, p, max, gr}), x: Tp.Words(m2, b, p, n),
  +e: {Nt.Mem.get(m2, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}) -> Do.Glob(fx, n, gl, Ms.Two.with(mem, b), Nt.State{m2, gs, p, max, gr}):
  (h0, h1) = h
  (_, h2) = h1
  (hw, h3) = h2
  (_, hr) = hw
  (c, d) = hr
  (x1, x2) = x
  -t2 = Nt.Mem.get(m, Nt.Flat.at())
  +t1 = Ms.Two.with(mem, b)
  (h0, ((%Equal.sym(Mm.Wasm.Bytes, Ms.Two.b(t1), b, {\{Ms.Two: _ => _ => _ => {==}; \{}} : @mem2: Ms.Two -> {Ms.Two.b(Ms.Two.with(mem2, b)) == b : Mm.Wasm.Bytes}}(mem)) : Sa.Mems(m2, 0n, _, n); x1 : Sa.Mems(m2, 0n, Ms.Two.b(t1), n)),
    ((x2, (c, (%Equal.sym(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), t2, e) : Sa.Arrays(_, max, t1, n); {\{Ms.Two: _ => _ => _ => h4 => h4; \{}} : @mem3: Ms.Two -> @h4: Sa.Arrays(t2, max, mem3, n) -> Sa.Arrays(t2, max, Ms.Two.with(mem3, b), n)}(mem, d) : Sa.Arrays(Nt.Mem.get(m2, Nt.Flat.at()), max, t1, n)))), h3)))

# the module's end of the turn, when run gives lo after c steps
def Status(+lo: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +es: Do.Asks(), +g: Nat, +c: Nat) -> Wm.Wasm.Turn:
  Wm.Wasm.turn.status(U32.is_eq(lo, 0), U32.is_eq(lo, 1), U32.is_eq(lo, 2), U32.is_eq(lo, 3), Wm.Wasm.Instance{fx, s, es}, Nat.sub(g, c))

# x: the number that run gives
def status.num(x: Nat, -k: Nat, +g: Nat, +c: Nat, +b: Nat, +fx: Ex.Wasm.Fixed, -a: U32, -r: U32, h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), +gl: Pc.Values(), +mem: Ms.Two, +es: Do.Asks(), +m: Sa.Wds(), +gs: Sa.Wds(), +p: Nat, +max: Nat, +gr: List<&2, Bool>, +hg: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, p, max, gr}), hk: Do.Keeps(cs, es), +l1: K.Yes(Nat.is_le(c, g)), l2: K.Yes(Nat.is_le(c, b))) -> Turned(Nt.Turn.status(Nt.Wd.num{x}, Nt.State{m, gs, p, max, gr}), k, g, b, fx, o, n, cs, Status(U.U(x), fx, Ms.St(o, gl, p, mem, gr), es, g, c)):
  match x:
    case 0n:
      -t1 = Wm.Wasm.run.output(Wm.Wasm.run.mem(Wm.Wasm.Instance{fx, Ms.St(o, gl, p, mem, gr), es}))
      By.maybe.of(Bs(), Nt.State.read(Nt.State{m, gs, p, max, gr}), x2 => Turned(Nt.Turn.read(x2, bs => Nt.Turn.halt{bs}), k, g, b, fx, o, n, cs, Wm.Wasm.turn.out_halt(t1)), +ex => Unit{}, +bs => ex => Inr{Inr{Equal.cong(Wm.Wasm.Outcome, Wm.Wasm.Turn, y => Wm.Wasm.turn.out_halt(y), t1, Wm.Wasm.Outcome.result{bs}, out(fx, a, r, h, o, n, gl, mem, es, m, gs, p, max, gr, hg, bs, ex))}})
    case 1n:
      Inr{Inr{{==}}}
    case 2n:
      Inr{Inr{{==}}}
    case 3n:
      +t2: Wm.Wasm.Instance = Wm.Wasm.Instance{fx, Ms.St(o, gl, p, mem, gr), es}
      By.maybe.of(Bs(), Nt.State.read(Nt.State{m, gs, p, max, gr}), x3 => Turned(Nt.Turn.read(x3, bs2 => Nt.Turn.ask{bs2, Nt.State{m, gs, p, max, gr}}), k, g, b, fx, o, n, cs, Wm.Wasm.turn.out_effect(Wm.Wasm.run.output(Wm.Wasm.run.mem(t2)), t2, Nat.sub(g, c))), +ex2 => Unit{}, +bs2 => ex2 => (+inst = {t2 : Wm.Wasm.Instance}; Inr{Inr{(gl, (mem, (es, (Nat.sub(g, c), (o, (Equal.cong(Wm.Wasm.Outcome, Wm.Wasm.Turn, y2 => Wm.Wasm.turn.out_effect(y2, inst, Nat.sub(g, c)), Wm.Wasm.run.output(Wm.Wasm.run.mem(inst)), Wm.Wasm.Outcome.result{bs2}, out(fx, a, r, h, o, n, gl, mem, es, m, gs, p, max, gr, hg, bs2, ex2)), (hg, (hk, ({==}, (A1.sub.le(g, c), (+d = Nat.sub(g, c); %K.add.comm(d, b) : K.Yes(Nat.is_le(g, _)); K.le.trans(g, Nat.add(d, c), Nat.add(d, b), (%K.add.comm(c, d) : K.Yes(Nat.is_le(g, _)); %Equal.sym(Nat, Nat.add(c, d), g, K.le.sub(c, g, l1)) : K.Yes(Nat.is_le(g, _)); K.le.refl(g) : K.Yes.of5(g, d, c)), K.le.mono(d, c, b, l2)))))))))))))}}))
    case 4n+_:
      Unit{}

# what the host gets of a call, when it goes on with the function f
def seen.early(t: Nt.Turn, -k: Nat, +g: Nat, +b: Nat, +d: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -cs: Do.Asks(), -v: Wm.Wasm.Invoked, -f: Wm.Wasm.Invoked -> Wm.Wasm.Turn, e0: {f(Wm.Wasm.Invoked.not_done{}) == Wm.Wasm.Turn.not_done{} : Wm.Wasm.Turn}, l0: K.Yes(Nat.is_le(b, d)), x: Ts.Early(g, b, v)) -> Turned(t, k, g, d, fx, o, n, cs, f(v)):
  (e, l) = x
  {\{Nt.Turn.halt: _ => h2 => Inl{h2}; \{Nt.Turn.ask: _ => _ => h2 => Inl{h2}; \{Nt.Turn.memory: h2 => Inl{h2}; \{Nt.Turn.none: h2 => Inl{h2}; \{Nt.Turn.trap: h2 => Inl{h2}; \{Nt.Turn.wrong: h2 => Unit{}; \{Nt.Turn.more: \{Tuple: e2 => _ => Inr{Inr{e2}}; \{}}; \{}}}}}}}} : @t2: Nt.Turn -> @h2: Early(g, d, f(v)) -> Turned(t2, k, g, d, fx, o, n, cs, f(v))}(t, (Equal.trans(Wm.Wasm.Turn, f(v), f(Wm.Wasm.Invoked.not_done{}), Wm.Wasm.Turn.not_done{}, (%e : {f(v) == f(_) : Wm.Wasm.Turn}; {==}), e0), K.lt.le.lt(g, b, d, l, l0)))

def seen.refused(t: Nt.Turn, -k: Nat, -g: Nat, -b: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -cs: Do.Asks(), -v: Wm.Wasm.Invoked, -f: Wm.Wasm.Invoked -> Wm.Wasm.Turn, e0: @-i: Wm.Wasm.Instance -> {f(Wm.Wasm.Invoked.out_of_stack{i}) == Wm.Wasm.Turn.out_of_stack{} : Wm.Wasm.Turn}, x: Ts.Refused(cs, v)) -> Turned(t, k, g, b, fx, o, n, cs, f(v)):
  (h1, h2) = x
  (+i, e) = h2
  refused(t, k, g, b, fx, o, n, cs, f(v), (h1, (%e0(i) : {f(v) == _ : Wm.Wasm.Turn}; %e : {f(v) == f(_) : Wm.Wasm.Turn}; {==})))

def ran(q: Nt.Res, +k: Nat, +g: Nat, +b: Nat, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), +v: Wm.Wasm.Invoked, y: Ts.Seen(q, k, g, b, fx, o, n, cs, v)) -> Turned(Nt.Turn.then(q, x => s => Nt.Turn.status(x, s)), k, g, b, fx, o, n, cs, Wm.Wasm.turn.ran(v, g)):
  match q:
    case Nt.Res.ret{+x, +s}:
      match y:
        case Inl{z}:
          seen.early(Nt.Turn.status(x, s), k, g, b, b, fx, o, n, cs, v, u => Wm.Wasm.turn.ran(u, g), {==}, K.le.refl(b), z)
        case Inr{Inl{z}}:
          seen.refused(Nt.Turn.status(x, s), k, g, b, fx, o, n, cs, v, u => Wm.Wasm.turn.ran(u, g), i => {==}, z)
        case Inr{Inr{z}}:
          {\{Nt.State: +m => +gs => +p => +max => +gr => (+t2: Nt.State = Nt.State{m, gs, p, max, gr}; \{Tuple: hi => \{Tuple: +lo => \{Tuple: +gl => \{Tuple: +mem => \{Tuple: +es => \{Tuple: +c => \{Tuple: +q2 => (-t1 = Ms.St(q2, gl, p, mem, gr); \{Tuple: e3 => \{Tuple: ri => \{Tuple: hg => \{Tuple: hk => \{Tuple: hq => \{Tuple: l1 => l2 => (%Equal.sym(Wm.Wasm.Invoked, v, Wm.Wasm.Invoked.values{[S.I(lo)], Wm.Wasm.Instance{fx, t1, es}, c}, e3) : Turned(Nt.Turn.status(x, t2), k, g, b, fx, o, n, cs, Wm.Wasm.turn.ran(_, g)); same(Nt.Turn.status(x, t2), k, g, b, fx, o, q2, n, cs, Status(lo, fx, t1, es, g, c), hq, {\{Nt.Wd.ptr: _ => _ => _ => _ => ri2 => Unit{}; \{Nt.Wd.ctor: _ => ri2 => Unit{}; \{Nt.Wd.odd: _ => ri2 => Unit{}; \{Nt.Wd.lab: _ => ri2 => Unit{}; \{Nt.Wd.rfl: ri2 => Unit{}; \{Nt.Wd.opq: ri2 => Unit{}; \{Nt.Wd.nil: ri2 => Unit{}; \{Nt.Wd.nat: _ => ri2 => Unit{}; \{Nt.Wd.word: _ => _ => ri2 => Unit{}; \{Nt.Wd.u32: _ => ri2 => Unit{}; \{Nt.Wd.fun: _ => ri2 => Unit{}; \{Nt.Wd.exp: _ => ri2 => Unit{}; \{Nt.Wd.none: ri2 => Unit{}; \{Nt.Wd.hdr: _ => _ => ri2 => Unit{}; \{Nt.Wd.fwd: _ => ri2 => Unit{}; \{Nt.Wd.adr: _ => ri2 => Unit{}; \{Nt.Wd.num: +j => \{Tuple: _ => \{Tuple: _ => e2 => (%Equal.sym(U32, lo, U.U(j), e2) : Turned(Nt.Turn.status(Nt.Wd.num{j}, t2), k, g, b, fx, q2, n, cs, Status(_, fx, t1, es, g, c)); status.num(j, k, g, c, b, fx, a, r, h, q2, n, cs, gl, mem, es, m, gs, p, max, gr, hg, hk, l1, l2)); \{}}; \{}}; \{Nt.Wd.slot: _ => _ => ri2 => Unit{}; \{Nt.Wd.raw: _ => ri2 => Unit{}; \{Nt.Wd.flat: _ => _ => ri2 => Unit{}; \{Nt.Wd.arr: _ => _ => _ => _ => ri2 => Unit{}; \{}}}}}}}}}}}}}}}}}}}}}} : @x2: Nt.Wd -> @ri2: Re.Is(n, x2, hi, lo) -> Turned(Nt.Turn.status(x2, t2), k, g, b, fx, q2, n, cs, Status(lo, fx, t1, es, g, c))}(x, ri))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}); \{}} : @+s2: Nt.State -> @y13: Ts.Value(x, s2, g, b, fx, o, n, cs, v) -> Turned(Nt.Turn.status(x, s2), k, g, b, fx, o, n, cs, Wm.Wasm.turn.ran(v, g))}(s, z)
    case Nt.Res.trap{}:
      match y:
        case Inl{z}:
          seen.early(Nt.Turn.trap{}, k, g, b, b, fx, o, n, cs, v, u => Wm.Wasm.turn.ran(u, g), {==}, K.le.refl(b), z)
        case Inr{Inl{z}}:
          seen.refused(Nt.Turn.trap{}, k, g, b, fx, o, n, cs, v, u => Wm.Wasm.turn.ran(u, g), i => {==}, z)
        case Inr{Inr{z}}:
          (+i, e) = z
          Inr{Inr{Equal.cong(Wm.Wasm.Invoked, Wm.Wasm.Turn, u => Wm.Wasm.turn.ran(u, g), v, Wm.Wasm.Invoked.trap{i}, e)}}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      match y:
        case Inl{_}:
          y
        case Inr{Inl{z}}:
          seen.refused(Nt.Turn.more{}, k, g, b, fx, o, n, cs, v, u => Wm.Wasm.turn.ran(u, g), i => {==}, z)
        case Inr{Inr{z}}:
          Inr{Inr{Equal.cong(Wm.Wasm.Invoked, Wm.Wasm.Turn, u => Wm.Wasm.turn.ran(u, g), v, Wm.Wasm.Invoked.not_done{}, z)}}

# the turn of the program when alloc has given the address c, in the state s
def Written(+k: Nat, +fs: List<&2, Nt.Fun>, +i: Bs(), +c: Nat, s: Maybe<&2, Nt.State>) -> Nt.Turn:
  Nt.Turn.state(s, t => Nt.Turn.call(k, Rt.Rt.run(), [Nt.Wd.adr{c}, Nt.Wd.num{Sd.Name.len(i)}], t, fs, x => t2 => Nt.Turn.status(x, t2)))

# The call of alloc
# -----------------

# the turn of the program when alloc has given the word x, in the state s
def After(+k: Nat, +fs: List<&2, Nt.Fun>, +i: Bs(), x: Nt.Wd, s: Nt.State) -> Nt.Turn:
  Nt.Turn.alloced(x, +c => Written(k, fs, i, c, Nt.State.write(s, c, i)))

# more than the steps of a turn whose functions have the fuel k
def Cost(+k: Nat, +fs: List<&2, Nt.Fun>, +n: Nu.Nums) -> Nat:
  Nat.add(Ts.Alloc.cost(k, fs, n), Ts.Run.cost(k, fs, n))

# v: what the host gets of alloc
# the calls after any call
def All(-k: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -fs: List<&2, Nt.Fun>, -ds: List<&2, Nat>) -> Kind(&1):
  @+q: Ms.Out -> @+e: Ts.Same(o, q) -> Ic.Calls(k, fx, q, n, fs, ds)

def alloced(q: Nt.Res, +k: Nat, +g: Nat, +i: Bs(), +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +bs: List<&2, Nat>, +w: Wl.World(fs, fx, o, n, fs, bs), +cs: Do.Asks(), +v: Wm.Wasm.Invoked, +fj: K.Yes(N.fits(32n, Sd.Name.len(i))),
  cal: All(k, fx, o, n, fs, bs), y: Ts.Seen(q, k, g, Ts.Alloc.cost(k, fs, n), fx, o, n, cs, v)) -> Turned(Nt.Turn.then(q, x => s => After(k, fs, i, x, s)), k, g, Cost(k, fs, n), fx, o, n, cs, Wm.Wasm.turn.alloced(v, g, U.U(Sd.Name.len(i)), i)):
  match q:
    case Nt.Res.ret{+x, +s}:
      match y:
        case Inl{z}:
          seen.early(After(k, fs, i, x, s), k, g, Ts.Alloc.cost(k, fs, n), Cost(k, fs, n), fx, o, n, cs, v, u => Wm.Wasm.turn.alloced(u, g, U.U(Sd.Name.len(i)), i), {==}, K.le.add(Ts.Alloc.cost(k, fs, n), Ts.Run.cost(k, fs, n)), z)
        case Inr{Inl{z}}:
          seen.refused(After(k, fs, i, x, s), k, g, Cost(k, fs, n), fx, o, n, cs, v, u => Wm.Wasm.turn.alloced(u, g, U.U(Sd.Name.len(i)), i), j => {==}, z)
        case Inr{Inr{z}}:
          +t14: Cod.As = Cod.As.op{Cod.Op.wrap{}}
          +t13 = Cod.As.code(Ho.Run.xs(), Nil{})
          +t10 = Wm.Wasm.name.run()
          +t9: Cod.As = Cod.As.op{Cod.Op.extend{False{}}}
          +t6: Cod.As = Cod.As.call{U32.from_nat(Rt.Rt.run())}
          -t3 = U.U(Sd.Name.len(i))
          {\{Nt.State: +m => +gs => +p => +max => +gr => (+t2: Nt.State = Nt.State{m, gs, p, max, gr}; +t17 = After(k, fs, i, x, t2); \{Tuple: hi => \{Tuple: +lo => \{Tuple: +gl => \{Tuple: +mem => \{Tuple: +ds => \{Tuple: +c => \{Tuple: +q3 => (+t1: Wm.Wasm.Instance = Wm.Wasm.Instance{fx, Ms.St(q3, gl, p, mem, gr), ds}; \{Tuple: e3 => \{Tuple: ri => \{Tuple: +hg => \{Tuple: hk => \{Tuple: +hq => \{Tuple: l1 => l2 => (+inst = {t1 : Wm.Wasm.Instance}; -t7 = Wm.Wasm.turn.alloced.if(U32.is_eq(lo, 4294967295), Nat.sub(g, c), inst, lo, t3, i); %Equal.sym(Wm.Wasm.Invoked, v, Wm.Wasm.Invoked.values{[S.I(lo)], inst, c}, e3) : Turned(t17, k, g, Cost(k, fs, n), fx, o, n, cs, Wm.Wasm.turn.alloced(_, g, t3, i)); later(t17, k, g, c, Ts.Alloc.cost(k, fs, n), Ts.Run.cost(k, fs, n), fx, o, n, cs, ds, t7, hk, l1, l2, same(t17, k, Nat.sub(g, c), Ts.Run.cost(k, fs, n), fx, o, q3, n, ds, t7, hq, {\{Nt.Wd.ptr: _ => _ => _ => _ => ri2 => Unit{}; \{Nt.Wd.ctor: _ => ri2 => Unit{}; \{Nt.Wd.odd: _ => ri2 => Unit{}; \{Nt.Wd.lab: _ => ri2 => Unit{}; \{Nt.Wd.rfl: ri2 => Unit{}; \{Nt.Wd.opq: ri2 => Unit{}; \{Nt.Wd.nil: ri2 => Unit{}; \{Nt.Wd.nat: _ => ri2 => Unit{}; \{Nt.Wd.word: _ => _ => ri2 => Unit{}; \{Nt.Wd.u32: _ => ri2 => Unit{}; \{Nt.Wd.fun: _ => ri2 => Unit{}; \{Nt.Wd.exp: _ => ri2 => Unit{}; \{Nt.Wd.none: \{Tuple: _ => \{Tuple: _ => e2 => (%Equal.sym(U32, lo, 4294967295, e2) : Turned(After(k, fs, i, Nt.Wd.none{}, t2), k, Nat.sub(g, c), Ts.Run.cost(k, fs, n), fx, q3, n, ds, Wm.Wasm.turn.alloced.if(U32.is_eq(_, 4294967295), Nat.sub(g, c), t1, _, t3, i)); Inr{Inr{{==}}}); \{}}; \{}}; \{Nt.Wd.hdr: _ => _ => ri2 => Unit{}; \{Nt.Wd.fwd: _ => ri2 => Unit{}; \{Nt.Wd.adr: +c2 => (+t16 = Hs.Write(i, Q.times2(3n, c2), Ms.Two.b(mem)); (+t11 = Nt.Mem.put(Nt.Bytes.words(i), m, c2); (+t8 = U.U(Q.times2(3n, c2)); \{Tuple: _ => \{Tuple: _ => e2 => (%Equal.sym(U32, lo, U32.shln(U.U(c2), 3n), e2) : Turned(After(k, fs, i, Nt.Wd.adr{c2}, t2), k, Nat.sub(g, c), Ts.Run.cost(k, fs, n), fx, q3, n, ds, Wm.Wasm.turn.alloced.if(U32.is_eq(_, 4294967295), Nat.sub(g, c), t1, _, t3, i)); %Equal.sym(Bool, U32.is_eq(U32.shln(U.U(c2), 3n), 4294967295), False{}, By.bool.of(U32.is_eq(U32.shln(U.U(c2), 3n), 4294967295), b => K.No(b), e => K.ft(K.No(True{}), (%Q.eq.of(U32.shln(U.U(c2), 3n), 4294967295, e) : K.No(U322.Bit(_)); Equ.low.bit(U.U(c2)) : K.No(U322.Bit(4294967295)))), e => {==})) : Turned(After(k, fs, i, Nt.Wd.adr{c2}, t2), k, Nat.sub(g, c), Ts.Run.cost(k, fs, n), fx, q3, n, ds, Wm.Wasm.turn.alloced.if(_, Nat.sub(g, c), t1, U32.shln(U.U(c2), 3n), t3, i)); By.bool(Nat.is_lt(Nt.Flat.at(), c2) && Nt.Mem.has_bytes(c2, Sd.Name.len(i), p), l => @+el: {(Nat.is_lt(Nt.Flat.at(), c2) && Nt.Mem.has_bytes(c2, Sd.Name.len(i), p)) == l : Bool} -> Turned(Written(k, fs, i, c2, Nt.State.write.if(l, Nt.State{t11, gs, p, max, gr})), k, Nat.sub(g, c), Ts.Run.cost(k, fs, n), fx, q3, n, ds, Wm.Wasm.turn.input.of(Wm.Wasm.run.mem(t1), Nat.sub(g, c), t1, U32.shln(U.U(c2), 3n), t3, i)), +el => (+j2 = Sd.Name.len(i); -t12 = Nt.Mem.has_bytes(c2, j2, p); +inst3 = {t1 : Wm.Wasm.Instance}; +b2 = t16; +mem2 = Ms.Two.with(mem, b2); +hh = {K.and.r(Nat.is_lt(Nt.Flat.at(), c2), t12, el) : K.Yes(t12)}; +h1 = {K.and.l(Nat.is_lt(Nt.Flat.at(), c2), t12, el) : K.Yes(Nat.is_lt(Nt.Flat.at(), c2))}; +s2 = {Nt.State{t11, gs, p, max, gr} : Nt.State}; +t4 = Tc.Native(k, Rt.Rt.run(), [Nt.Wd.adr{c2}, Nt.Wd.num{j2}], s2, fs); +few = {glob.few(fx, n, gl, mem, m, gs, p, max, gr, hg) : A.Few(p)}; +fc = {Tg.has.fits(c2, j2, p, hh) : Q.Yes.fits(c2)}; +rw = {Tg.has.room(c2, j2, p, hh) : K.Yes(Nat.is_le(Nat.add(Nt.Byte.words(j2), c2), A.Pages.words(p)))}; +hg2 = {glob.with(fx, n, gl, mem, m, gs, p, max, gr, b2, t11, hg, Tp.put(i, c2, m, p, Ms.Two.b(mem), n, few, rw, glob.words(fx, n, gl, mem, m, gs, p, max, gr, hg)), put.other(Nt.Bytes.words(i), m, c2, Nt.Flat.at(), h1)) : Do.Glob(fx, n, gl, mem2, s2)}; +inv = {Wm.Wasm.invoke(Nat.sub(g, c), Wm.Wasm.Instance{fx, Ms.St(q3, gl, p, mem2, gr), ds}, t10, [S.I(t8), S.I(U.U(j2))]) : Wm.Wasm.Invoked}; %Equal.sym(U32, U32.shln(U.U(c2), 3n), t8, Ps.eight(c2, fc)) : Turned(Written(k, fs, i, c2, Some{s2}), k, Nat.sub(g, c), Ts.Run.cost(k, fs, n), fx, q3, n, ds, Wm.Wasm.turn.input.of(Wm.Wasm.run.mem(inst3), Nat.sub(g, c), inst3, _, U.U(j2), i)); %Equal.sym(Wm.Wasm.Turn, Wm.Wasm.turn.input.of(Wm.Wasm.run.mem(inst3), Nat.sub(g, c), inst3, t8, U.U(j2), i), Wm.Wasm.turn.ran(inv, Nat.sub(g, c)), (+x2 = t8; -t5 = Ex.Wasm.write.bytes(i, x2, Ms.Two.b(mem)); +y13 = U.U(j2); +s3 = Ms.St(q3, gl, p, mem, gr); +inst2 = {Wm.Wasm.Instance{fx, s3, ds} : Wm.Wasm.Instance}; +mem22 = t16; +t15 = Ms.St(q3, gl, p, Ms.Two.with(mem, mem22), gr); +q2 = {Wm.Wasm.turn.ran(Wm.Wasm.invoke(Nat.sub(g, c), Wm.Wasm.Instance{fx, t15, ds}, t10, [S.I(x2), S.I(y13)]), Nat.sub(g, c)) : Wm.Wasm.Turn}; %Equal.sym(Maybe<&2, Mm.Wasm.Mem>, Wm.Wasm.run.mem(inst2), Some{A.Pages(p, Ms.Two.b(mem))}, run.mem(fx, a, r, h, q3, gl, p, mem, gr, ds)) : {Wm.Wasm.turn.input.of(_, Nat.sub(g, c), inst2, x2, y13, i) == q2 : Wm.Wasm.Turn}; %Equal.sym(U32, Ex.Wasm.u32(N.from(64n, p)), U.U(p), Q.wide.lo(p)) : {Wm.Wasm.turn.written32(Ex.Wasm.fits(_, x2, y13), Nat.sub(g, c), inst2, A.Pages(p, t5), x2, y13) == q2 : Wm.Wasm.Turn}; %Equal.sym(Bool, Ex.Wasm.fits(U.U(p), x2, y13), True{}, Hs.fits(p, Q.times2(3n, c2), j2, few, fc, fj, Tg.room(c2, j2, p, rw))) : {Wm.Wasm.turn.written32(_, Nat.sub(g, c), inst2, A.Pages(p, t5), x2, y13) == q2 : Wm.Wasm.Turn}; %Equal.sym(Maybe<&2, U32>, Wm.Wasm.host.index(fx), Some{0}, host.index(fx, a, r, h)) : {Wm.Wasm.turn.ran(Wm.Wasm.invoke(Nat.sub(g, c), Wm.Wasm.Instance{fx, Ex.Wasm.Store.with_mem(s3, Maybe.default(&2, U32, _, 0), A.Pages(p, t5)), ds}, t10, [S.I(x2), S.I(y13)]), Nat.sub(g, c)) == q2 : Wm.Wasm.Turn}; %Equal.sym(Mm.Wasm.Bytes, t5, mem22, Hs.write(i, Q.times2(3n, c2), Ms.Two.b(mem))) : {Wm.Wasm.turn.ran(Wm.Wasm.invoke(Nat.sub(g, c), Wm.Wasm.Instance{fx, Ex.Wasm.Store.with_mem(s3, 0, A.Pages(p, _)), ds}, t10, [S.I(x2), S.I(y13)]), Nat.sub(g, c)) == q2 : Wm.Wasm.Turn}; %Equal.sym(Ex.Wasm.Store, Ex.Wasm.Store.with_mem(s3, 0, A.Pages(p, mem22)), t15, {\{Ms.Out: _ => _ => _ => _ => _ => \{Ms.Two: _ => _ => _ => {==}; \{}}; \{}} : @o2: Ms.Out -> @mem3: Ms.Two -> {Ex.Wasm.Store.with_mem(Ms.St(o2, gl, p, mem3, gr), 0, A.Pages(p, mem22)) == Ms.St(o2, gl, p, Ms.Two.with(mem3, mem22), gr) : Ex.Wasm.Store}}(q3, mem)) : {Wm.Wasm.turn.ran(Wm.Wasm.invoke(Nat.sub(g, c), Wm.Wasm.Instance{fx, _, ds}, t10, [S.I(x2), S.I(y13)]), Nat.sub(g, c)) == q2 : Wm.Wasm.Turn}; {==})) : Turned(Written(k, fs, i, c2, Some{s2}), k, Nat.sub(g, c), Ts.Run.cost(k, fs, n), fx, q3, n, ds, _); ran(t4, k, Nat.sub(g, c), Ts.Run.cost(k, fs, n), fx, a, r, h, q3, n, ds, inv, (+st = Do.Store(q3, gl, mem2, s2); +x = t8; +y = U.U(j2); +cs1 = List.drop(&2, Nat, ds, 1n); %Equal.sym(Wm.Wasm.Invoked, Wm.Wasm.invoke(Nat.sub(g, c), Wm.Wasm.Instance{fx, st, ds}, t10, [S.I(x), S.I(y)]), Ho.Called(Nat.sub(g, c), fx, Ho.Run.xs(), [S.I(x), S.I(y)], st, ds), Ho.run(Nat.sub(g, c), fx, a, r, h, st, ds, x, y)) : Ts.Seen(t4, k, Nat.sub(g, c), Ts.Run.cost(k, fs, n), fx, q3, n, ds, _); Ts.begun(Wm.Wasm.grants.call(ds, 1n), t4, k, Nat.sub(g, c), Ts.Run.cost(k, fs, n), fx, q3, n, ds, t13, [S.I(x), S.I(y)], st, {==}, Tc.export(k, Rt.Rt.run(), [Nt.Wd.adr{c2}, Nt.Wd.num{j2}], [Ts.El(x), Ts.El(y)], s2, fs, bs, fx, q3, n, gl, mem2, cs1, [S.I(x), S.I(y)], Tc.Pos(cs1, t13, Nil{}, [S.I(x), S.I(y)], st), Ts.Run.cost(k, fs, n), Wl.world.same(fs, fx, o, q3, n, fs, bs, hq, w), (Ts.is.adr(n, c2, fc), (Ts.is.num(n, j2, fj), Unit{})), hg2, (+e = S.Env.top(Nil{}, cs1); +ls = {[S.I(x), S.I(y)] : Pc.Values()}; +k1 = {Cod.As.code([t9, Cod.As.get{1}, t9, t6, t14], Nil{}) : Tc.Instrs()}; +k2 = {Cod.As.code([Cod.As.get{1}, t9, t6, t14], Nil{}) : Tc.Instrs()}; +k3 = {Cod.As.code([t9, t6, t14], Nil{}) : Tc.Instrs()}; +k4 = {Cod.As.code([t6, t14], Nil{}) : Tc.Instrs()}; +v = S.V(Hal.W64(0, x)); +fin = Tc.Before(Rt.Rt.run(), [Ts.El(x), Ts.El(y)], cs1, ls, st); Run.then(fx, Tc.Pos(cs1, t13, Nil{}, ls, st), Tc.Pos(cs1, k1, [S.I(x)], ls, st), fin, 3n+(1n+Nat.add(Wl.Most(1n+k, fs, n), 2n)), 1n+Nat.add(Wl.Most(1n+k, fs, n), 2n), S.get(fx, e, 0, S.I(x), k1, Nil{}, ls, st, {==}), Run.then(fx, Tc.Pos(cs1, k1, [S.I(x)], ls, st), Tc.Pos(cs1, k2, [v], ls, st), fin, 2n+(1n+Nat.add(Wl.Most(1n+k, fs, n), 2n)), 1n+Nat.add(Wl.Most(1n+k, fs, n), 2n), S.extend(fx, e, x, k2, Nil{}, ls, st), Run.then(fx, Tc.Pos(cs1, k2, [v], ls, st), Tc.Pos(cs1, k3, [S.I(y), v], ls, st), fin, 1n+(1n+Nat.add(Wl.Most(1n+k, fs, n), 2n)), 1n+Nat.add(Wl.Most(1n+k, fs, n), 2n), S.get(fx, e, 1, S.I(y), k3, [v], ls, st, {==}), Run.one(fx, Tc.Pos(cs1, k3, [S.I(y), v], ls, st), fin, 1n+Nat.add(Wl.Most(1n+k, fs, n), 2n), S.extend(fx, e, y, k4, [v], ls, st)))))), cal(q3, hq)))))), el => Unit{})({==})); \{}}; \{}}))); \{Nt.Wd.num: _ => ri2 => Unit{}; \{Nt.Wd.slot: _ => _ => ri2 => Unit{}; \{Nt.Wd.raw: _ => ri2 => Unit{}; \{Nt.Wd.flat: _ => _ => ri2 => Unit{}; \{Nt.Wd.arr: _ => _ => _ => _ => ri2 => Unit{}; \{}}}}}}}}}}}}}}}}}}}}}} : @x3: Nt.Wd -> @ri2: Re.Is(n, x3, hi, lo) -> Turned(After(k, fs, i, x3, t2), k, Nat.sub(g, c), Ts.Run.cost(k, fs, n), fx, q3, n, ds, Wm.Wasm.turn.alloced.if(U32.is_eq(lo, 4294967295), Nat.sub(g, c), t1, lo, t3, i))}(x, ri)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}); \{}} : @+s4: Nt.State -> @y14: Ts.Value(x, s4, g, Ts.Alloc.cost(k, fs, n), fx, o, n, cs, v) -> Turned(After(k, fs, i, x, s4), k, g, Cost(k, fs, n), fx, o, n, cs, Wm.Wasm.turn.alloced(v, g, t3, i))}(s, z)
    case Nt.Res.trap{}:
      match y:
        case Inl{z}:
          seen.early(Nt.Turn.trap{}, k, g, Ts.Alloc.cost(k, fs, n), Cost(k, fs, n), fx, o, n, cs, v, u => Wm.Wasm.turn.alloced(u, g, U.U(Sd.Name.len(i)), i), {==}, K.le.add(Ts.Alloc.cost(k, fs, n), Ts.Run.cost(k, fs, n)), z)
        case Inr{Inl{z}}:
          seen.refused(Nt.Turn.trap{}, k, g, Cost(k, fs, n), fx, o, n, cs, v, u => Wm.Wasm.turn.alloced(u, g, U.U(Sd.Name.len(i)), i), j => {==}, z)
        case Inr{Inr{z}}:
          (+j, e) = z
          Inr{Inr{Equal.cong(Wm.Wasm.Invoked, Wm.Wasm.Turn, u => Wm.Wasm.turn.alloced(u, g, U.U(Sd.Name.len(i)), i), v, Wm.Wasm.Invoked.trap{j}, e)}}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      match y:
        case Inl{_}:
          y
        case Inr{Inl{z}}:
          seen.refused(Nt.Turn.more{}, k, g, Cost(k, fs, n), fx, o, n, cs, v, u => Wm.Wasm.turn.alloced(u, g, U.U(Sd.Name.len(i)), i), j => {==}, z)
        case Inr{Inr{z}}:
          Inr{Inr{Equal.cong(Wm.Wasm.Invoked, Wm.Wasm.Turn, u => Wm.Wasm.turn.alloced(u, g, U.U(Sd.Name.len(i)), i), v, Wm.Wasm.Invoked.not_done{}, z)}}
