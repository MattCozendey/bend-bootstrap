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

def Bs() -> Data:
  List<&2, Word(8n)>

# What a turn is
# --------------

# it does not end with the fuel g
def Early(+g: Nat, +b: Nat, -u: Wm.Wasm.Turn) -> Data:
  K.P2({u == Wm.Wasm.Turn.not_done{} : Wm.Wasm.Turn}, {Nat.is_lt(g, b) == True{} : Bool})

# the engine, with the answers cs, refuses a call that a program may need
def Refused(+cs: Do.Asks(), -u: Wm.Wasm.Turn) -> Data:
  K.P2({Do.Holds(cs) == False{} : Bool}, {u == Wm.Wasm.Turn.out_of_stack{} : Wm.Wasm.Turn})

# the request req, and an instance in the state s with the fuel that is left
def Asks(+req: Bs(), +s: Nt.State, +g: Nat, +b: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), -u: Wm.Wasm.Turn) -> Data:
  Sigma<&2, &2, Pc.Values(), gl => Sigma<&2, &2, Ms.Two, mem => Sigma<&2, &2, Do.Asks(), ds => Sigma<&2, &2, Nat, left => Sigma<&2, &2, Ms.Out, q =>
    K.P2({u == Wm.Wasm.Turn.effect{req, Wm.Wasm.Instance{fx, Do.Store(q, gl, mem, s), ds}, left} : Wm.Wasm.Turn},
      K.P2(Do.Glob(fx, n, gl, mem, s), K.P2(Do.Keeps(cs, ds), K.P2(Ts.Same(o, q), K.P2({Nat.is_le(left, g) == True{} : Bool}, {Nat.is_le(g, Nat.add(b, left)) == True{} : Bool})))))>>>>>

# The memory of an instance
# -------------------------

def host.index(+fx: Ex.Wasm.Fixed, -a: U32, -r: U32, h: Ho.Host(fx, a, r)) -> {Wm.Wasm.host.index(fx) == Some{0} : Maybe<&2, U32>}:
  (h1, _) = h
  Equal.cong(Maybe<&2, Sx.Wasm.Externidx>, Maybe<&2, U32>, x => Wm.Wasm.host.memory(x), Wm.Wasm.export(Wm.Wasm.fixed.exports(fx), Wm.Wasm.name.memory()), Some{Sx.Wasm.Externidx.memory{0}}, h1)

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
  A.few.in(p, K.le.trans(p, max, U32.to_nat(65536), l, A.few.le(max, (%Equal.sym(Nat, max, Gw.Limit(Ex.Wasm.Fixed.pages(fx)), e) : A.Few(_); Gw.limit.few(Ex.Wasm.Fixed.pages(fx))))))

# The end of a turn
# -----------------

# what the host reads at the end of a turn
def out(+fx: Ex.Wasm.Fixed, -a: U32, -r: U32, h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +gl: Pc.Values(), +mem: Ms.Two, -es: Do.Asks(), +m: Sa.Wds(), +gs: Sa.Wds(), +p: Nat, +max: Nat, +gr: List<&2, Bool>, +hg: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, p, max, gr}), +bs: Bs(),
  +e: {Nt.State.read(Nt.State{m, gs, p, max, gr}) == Some{bs} : Maybe<&2, Bs()>}) -> {Wm.Wasm.run.output(Wm.Wasm.run.mem(Wm.Wasm.Instance{fx, Ms.St(o, gl, p, mem, gr), es})) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}:
  %Equal.sym(Maybe<&2, Mm.Wasm.Mem>, Wm.Wasm.run.mem(Wm.Wasm.Instance{fx, Ms.St(o, gl, p, mem, gr), es}), Some{A.Pages(p, Ms.Two.b(mem))}, run.mem(fx, a, r, h, o, gl, p, mem, gr, es)) : {Wm.Wasm.run.output(_) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}
  Tg.output(m, p, Ms.Two.b(mem), n, bs, glob.few(fx, n, gl, mem, m, gs, p, max, gr, hg), glob.words(fx, n, gl, mem, m, gs, p, max, gr, hg), e)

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
      Either<&2, &2, {Nat.is_le(g, k) == False{} : Bool}, Either<&2, &2, Refused(cs, u), {u == Wm.Wasm.Turn.not_done{} : Wm.Wasm.Turn}>>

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
          Inr{Inr{{\{Tuple: +gl => \{Tuple: +mem => \{Tuple: +es => \{Tuple: +l => \{Tuple: +z => \{Tuple: e => \{Tuple: hg => \{Tuple: hk => \{Tuple: hz => h9 => (gl, (mem, (es, (l, (z, (e, (hg, (hk, (Equal.trans(List<&2, Ex.Wasm.Tab>, Ms.Out.tables(z), Ms.Out.tables(q), Ms.Out.tables(o), hz, eq), h9))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h10: Asks(req, s, g, b, fx, q, n, cs, u) -> Asks(req, s, g, b, fx, o, n, cs, u)}(x)}}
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

def sub.le(+g: Nat, +c: Nat, h: {Nat.is_le(c, g) == True{} : Bool}) -> {Nat.is_le(Nat.sub(g, c), g) == True{} : Bool}:
  +d = Nat.sub(g, c)
  K.le.trans(d, Nat.add(d, c), g, K.le.add(d, c), (%K.add.comm(c, d) : {Nat.is_le(_, g) == True{} : Bool}; %Equal.sym(Nat, Nat.add(c, d), g, K.le.sub(c, g, h)) : {Nat.is_le(_, g) == True{} : Bool}; K.le.refl(g) : {Nat.is_le(Nat.add(d, c), g) == True{} : Bool}))

def early.later(+g: Nat, +c: Nat, +a: Nat, +b: Nat, -u: Wm.Wasm.Turn, +l1: {Nat.is_le(c, g) == True{} : Bool}, l2: {Nat.is_le(c, a) == True{} : Bool}, h: Early(Nat.sub(g, c), b, u)) -> Early(g, Nat.add(a, b), u):
  (e, l) = h
  (e, (+d = Nat.sub(g, c); K.le.lt(g, Nat.add(a, b), (%K.le.sub(c, g, l1) : {Nat.is_le(1n+_, Nat.add(a, b)) == True{} : Bool}; K.le.trans(1n+Nat.add(c, d), Nat.add(c, b), Nat.add(a, b), (%K.add.succ(c, d) : {Nat.is_le(_, Nat.add(c, b)) == True{} : Bool}; K.le.mono(c, 1n+d, b, K.lt.le(d, b, l)) : {Nat.is_le(1n+Nat.add(c, d), Nat.add(c, b)) == True{} : Bool}), (%K.add.comm(b, c) : {Nat.is_le(_, Nat.add(a, b)) == True{} : Bool}; %K.add.comm(b, a) : {Nat.is_le(Nat.add(b, c), _) == True{} : Bool}; K.le.mono(b, c, a, l2) : {Nat.is_le(Nat.add(c, b), Nat.add(a, b)) == True{} : Bool})) : {Nat.is_le(1n+g, Nat.add(a, b)) == True{} : Bool}))))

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

def later(t: Nt.Turn, +k: Nat, +g: Nat, +c: Nat, +a: Nat, +b: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), +ds: Do.Asks(), -u: Wm.Wasm.Turn, +p: Do.Keeps(cs, ds), +l1: {Nat.is_le(c, g) == True{} : Bool}, +l2: {Nat.is_le(c, a) == True{} : Bool},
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
      later.of(Early(Nat.sub(g, c), b, u), Refused(ds, u), Asks(req, s, Nat.sub(g, c), b, fx, o, n, ds, u), Early(g, Nat.add(a, b), u), Refused(cs, u), Asks(req, s, g, Nat.add(a, b), fx, o, n, cs, u), x => early.later(g, c, a, b, u, l1, l2, x), x => refused.later(cs, ds, u, p, x), x => {\{Tuple: +gl => \{Tuple: +mem => \{Tuple: +es => \{Tuple: +l => \{Tuple: +q => \{Tuple: e => \{Tuple: hg => \{Tuple: hk => \{Tuple: hq => \{Tuple: x2 => y => (gl, (mem, (es, (l, (q, (e, (hg, (Do.keeps.then(cs, ds, es, p, hk), (hq, (K.le.trans(l, Nat.sub(g, c), g, x2, sub.le(g, c, l1)), (+d = Nat.sub(g, c); +e2 = Nat.add(b, l); %Equal.sym(Nat, Nat.add(Nat.add(a, b), l), Nat.add(a, e2), K.add.assoc(a, b, l)) : {Nat.is_le(g, _) == True{} : Bool}; %K.le.sub(c, g, l1) : {Nat.is_le(_, Nat.add(a, e2)) == True{} : Bool}; K.le.trans(Nat.add(c, d), Nat.add(c, e2), Nat.add(a, e2), K.le.mono(c, d, e2, y), (%K.add.comm(e2, c) : {Nat.is_le(_, Nat.add(a, e2)) == True{} : Bool}; %K.add.comm(e2, a) : {Nat.is_le(Nat.add(e2, c), _) == True{} : Bool}; K.le.mono(e2, c, a, l2) : {Nat.is_le(Nat.add(c, e2), Nat.add(a, e2)) == True{} : Bool}))))))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h10: Asks(req, s, Nat.sub(g, c), b, fx, o, n, ds, u) -> Asks(req, s, g, Nat.add(a, b), fx, o, n, cs, u)}(x), h)
    case Nt.Turn.wrong{}:
      Unit{}
    case Nt.Turn.more{}:
      later.of({Nat.is_le(Nat.sub(g, c), k) == False{} : Bool}, Refused(ds, u), {u == Wm.Wasm.Turn.not_done{} : Wm.Wasm.Turn}, {Nat.is_le(g, k) == False{} : Bool}, Refused(cs, u), {u == Wm.Wasm.Turn.not_done{} : Wm.Wasm.Turn},
        x => By.bool.of(Nat.is_le(g, k), b2 => {b2 == False{} : Bool}, +eb => Equal.trans(Bool, True{}, Nat.is_le(Nat.sub(g, c), k), False{}, Equal.sym(Bool, Nat.is_le(Nat.sub(g, c), k), True{}, K.le.trans(Nat.sub(g, c), g, k, sub.le(g, c, l1), eb)), x), +eb => {==}), x => refused.later(cs, ds, u, p, x), x => x, h)

def put.other(ws: Sa.Wds(), +m: Sa.Wds(), +a: Nat, +j: Nat, +h: {Nat.is_lt(j, a) == True{} : Bool}) -> {Nt.Mem.get(Nt.Mem.put(ws, m, a), j) == Nt.Mem.get(m, j) : Nt.Wd}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Mem.put(rest, Nt.Wds.set(m, a, w), 1n+a), j), Nt.Mem.get(Nt.Wds.set(m, a, w), j), Nt.Mem.get(m, j),
        put.other(rest, Nt.Wds.set(m, a, w), 1n+a, j, K.lt.succ(j, a, h)), Wr.get.other(m, a, j, w, Wr.later(j, a, h)))

# another memory with other words
def glob.with(-fx: Ex.Wasm.Fixed, +n: Nu.Nums, -gl: Pc.Values(), +mem: Ms.Two, +m: Sa.Wds(), -gs: Sa.Wds(), -p: Nat, +max: Nat, -gr: List<&2, Bool>, +b: Mm.Wasm.Bytes, +m2: Sa.Wds(), h: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, p, max, gr}), x: Tp.Words(m2, b, p, n),
  +e: {Nt.Mem.get(m2, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}) -> Do.Glob(fx, n, gl, Ms.Two.with(mem, b), Nt.State{m2, gs, p, max, gr}):
  (h0, h1) = h
  (_, h2) = h1
  (hw, h3) = h2
  (_, hr) = hw
  (c, d) = hr
  (x1, x2) = x
  (h0, ((%Equal.sym(Mm.Wasm.Bytes, Ms.Two.b(Ms.Two.with(mem, b)), b, {\{Ms.Two: _ => _ => _ => {==}; \{}} : @mem2: Ms.Two -> {Ms.Two.b(Ms.Two.with(mem2, b)) == b : Mm.Wasm.Bytes}}(mem)) : Sa.Mems(m2, 0n, _, n); x1 : Sa.Mems(m2, 0n, Ms.Two.b(Ms.Two.with(mem, b)), n)),
    ((x2, (c, (%Equal.sym(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), e) : Sa.Arrays(_, max, Ms.Two.with(mem, b), n); {\{Ms.Two: _ => _ => _ => h4 => h4; \{}} : @mem3: Ms.Two -> @h4: Sa.Arrays(Nt.Mem.get(m, Nt.Flat.at()), max, mem3, n) -> Sa.Arrays(Nt.Mem.get(m, Nt.Flat.at()), max, Ms.Two.with(mem3, b), n)}(mem, d) : Sa.Arrays(Nt.Mem.get(m2, Nt.Flat.at()), max, Ms.Two.with(mem, b), n)))), h3)))

# the module's end of the turn, when run gives lo after c steps
def Status(+lo: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +es: Do.Asks(), +g: Nat, +c: Nat) -> Wm.Wasm.Turn:
  Wm.Wasm.turn.status(U32.is_eq(lo, 0), U32.is_eq(lo, 1), U32.is_eq(lo, 2), U32.is_eq(lo, 3), Wm.Wasm.Instance{fx, s, es}, Nat.sub(g, c))

# x: the number that run gives
def status.num(x: Nat, -k: Nat, +g: Nat, +c: Nat, +b: Nat, +fx: Ex.Wasm.Fixed, -a: U32, -r: U32, h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), +gl: Pc.Values(), +mem: Ms.Two, +es: Do.Asks(), +m: Sa.Wds(), +gs: Sa.Wds(), +p: Nat, +max: Nat, +gr: List<&2, Bool>, +hg: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, p, max, gr}), hk: Do.Keeps(cs, es), +l1: {Nat.is_le(c, g) == True{} : Bool}, l2: {Nat.is_le(c, b) == True{} : Bool}) -> Turned(Nt.Turn.status(Nt.Wd.num{x}, Nt.State{m, gs, p, max, gr}), k, g, b, fx, o, n, cs, Status(U.U(x), fx, Ms.St(o, gl, p, mem, gr), es, g, c)):
  match x:
    case 0n:
      By.maybe.of(Bs(), Nt.State.read(Nt.State{m, gs, p, max, gr}), x2 => Turned(Nt.Turn.read(x2, bs => Nt.Turn.halt{bs}), k, g, b, fx, o, n, cs, Wm.Wasm.turn.out_halt(Wm.Wasm.run.output(Wm.Wasm.run.mem(Wm.Wasm.Instance{fx, Ms.St(o, gl, p, mem, gr), es})))), +ex => Unit{}, +bs => +ex => Inr{Inr{Equal.cong(Wm.Wasm.Outcome, Wm.Wasm.Turn, y => Wm.Wasm.turn.out_halt(y), Wm.Wasm.run.output(Wm.Wasm.run.mem(Wm.Wasm.Instance{fx, Ms.St(o, gl, p, mem, gr), es})), Wm.Wasm.Outcome.result{bs}, out(fx, a, r, h, o, n, gl, mem, es, m, gs, p, max, gr, hg, bs, ex))}})
    case 1n:
      Inr{Inr{{==}}}
    case 2n:
      Inr{Inr{{==}}}
    case 3n:
      By.maybe.of(Bs(), Nt.State.read(Nt.State{m, gs, p, max, gr}), x3 => Turned(Nt.Turn.read(x3, bs2 => Nt.Turn.ask{bs2, Nt.State{m, gs, p, max, gr}}), k, g, b, fx, o, n, cs, Wm.Wasm.turn.out_effect(Wm.Wasm.run.output(Wm.Wasm.run.mem(Wm.Wasm.Instance{fx, Ms.St(o, gl, p, mem, gr), es})), Wm.Wasm.Instance{fx, Ms.St(o, gl, p, mem, gr), es}, Nat.sub(g, c))), +ex2 => Unit{}, +bs2 => +ex2 => (+inst = {Wm.Wasm.Instance{fx, Ms.St(o, gl, p, mem, gr), es} : Wm.Wasm.Instance}; Inr{Inr{(gl, (mem, (es, (Nat.sub(g, c), (o, (Equal.cong(Wm.Wasm.Outcome, Wm.Wasm.Turn, y2 => Wm.Wasm.turn.out_effect(y2, inst, Nat.sub(g, c)), Wm.Wasm.run.output(Wm.Wasm.run.mem(inst)), Wm.Wasm.Outcome.result{bs2}, out(fx, a, r, h, o, n, gl, mem, es, m, gs, p, max, gr, hg, bs2, ex2)), (hg, (hk, ({==}, (sub.le(g, c, l1), (+d = Nat.sub(g, c); %K.add.comm(d, b) : {Nat.is_le(g, _) == True{} : Bool}; K.le.trans(g, Nat.add(d, c), Nat.add(d, b), (%K.add.comm(c, d) : {Nat.is_le(g, _) == True{} : Bool}; %Equal.sym(Nat, Nat.add(c, d), g, K.le.sub(c, g, l1)) : {Nat.is_le(g, _) == True{} : Bool}; K.le.refl(g) : {Nat.is_le(g, Nat.add(d, c)) == True{} : Bool}), K.le.mono(d, c, b, l2)))))))))))))}}))
    case 4n+_:
      Unit{}

# what the host gets of a call, when it goes on with the function f
def seen.early(t: Nt.Turn, -k: Nat, +g: Nat, +b: Nat, +d: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -cs: Do.Asks(), -v: Wm.Wasm.Invoked, -f: Wm.Wasm.Invoked -> Wm.Wasm.Turn, e0: {f(Wm.Wasm.Invoked.not_done{}) == Wm.Wasm.Turn.not_done{} : Wm.Wasm.Turn}, l0: {Nat.is_le(b, d) == True{} : Bool}, x: Ts.Early(g, b, v)) -> Turned(t, k, g, d, fx, o, n, cs, f(v)):
  (e, l) = x
  {\{Nt.Turn.halt: _ => h2 => Inl{h2}; \{Nt.Turn.ask: _ => _ => h2 => Inl{h2}; \{Nt.Turn.memory: h2 => Inl{h2}; \{Nt.Turn.none: h2 => Inl{h2}; \{Nt.Turn.trap: h2 => Inl{h2}; \{Nt.Turn.wrong: h2 => Unit{}; \{Nt.Turn.more: \{Tuple: e2 => _ => Inr{Inr{e2}}; \{}}; \{}}}}}}}} : @t2: Nt.Turn -> @h2: Early(g, d, f(v)) -> Turned(t2, k, g, d, fx, o, n, cs, f(v))}(t, (Equal.trans(Wm.Wasm.Turn, f(v), f(Wm.Wasm.Invoked.not_done{}), Wm.Wasm.Turn.not_done{}, Equal.cong(Wm.Wasm.Invoked, Wm.Wasm.Turn, y => f(y), v, Wm.Wasm.Invoked.not_done{}, e), e0), K.lt.le.lt(g, b, d, l, l0)))

def seen.refused(t: Nt.Turn, -k: Nat, -g: Nat, -b: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -cs: Do.Asks(), -v: Wm.Wasm.Invoked, -f: Wm.Wasm.Invoked -> Wm.Wasm.Turn, e0: @-i: Wm.Wasm.Instance -> {f(Wm.Wasm.Invoked.out_of_stack{i}) == Wm.Wasm.Turn.out_of_stack{} : Wm.Wasm.Turn}, x: Ts.Refused(cs, v)) -> Turned(t, k, g, b, fx, o, n, cs, f(v)):
  (h1, h2) = x
  (+i, e) = h2
  refused(t, k, g, b, fx, o, n, cs, f(v), (h1, Equal.trans(Wm.Wasm.Turn, f(v), f(Wm.Wasm.Invoked.out_of_stack{i}), Wm.Wasm.Turn.out_of_stack{}, Equal.cong(Wm.Wasm.Invoked, Wm.Wasm.Turn, y => f(y), v, Wm.Wasm.Invoked.out_of_stack{i}, e), e0(i))))

def ran(q: Nt.Res, +k: Nat, +g: Nat, +b: Nat, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +cs: Do.Asks(), +v: Wm.Wasm.Invoked, y: Ts.Seen(q, k, g, b, fx, o, n, cs, v)) -> Turned(Nt.Turn.then(q, x => s => Nt.Turn.status(x, s)), k, g, b, fx, o, n, cs, Wm.Wasm.turn.ran(v, g)):
  match q:
    case Nt.Res.ret{+x, +s}:
      match y:
        case Inl{z}:
          seen.early(Nt.Turn.status(x, s), k, g, b, b, fx, o, n, cs, v, u => Wm.Wasm.turn.ran(u, g), {==}, K.le.refl(b), z)
        case Inr{Inl{z}}:
          seen.refused(Nt.Turn.status(x, s), k, g, b, fx, o, n, cs, v, u => Wm.Wasm.turn.ran(u, g), i => {==}, z)
        case Inr{Inr{z}}:
          {\{Nt.State: +m => +gs => +p => +max => +gr => \{Tuple: +hi => \{Tuple: +lo => \{Tuple: +gl => \{Tuple: +mem => \{Tuple: +es => \{Tuple: +c => \{Tuple: +q2 => \{Tuple: e3 => \{Tuple: ri => \{Tuple: hg => \{Tuple: hk => \{Tuple: +hq => \{Tuple: l1 => l2 => (%Equal.sym(Wm.Wasm.Invoked, v, Wm.Wasm.Invoked.values{[S.I(lo)], Wm.Wasm.Instance{fx, Ms.St(q2, gl, p, mem, gr), es}, c}, e3) : Turned(Nt.Turn.status(x, Nt.State{m, gs, p, max, gr}), k, g, b, fx, o, n, cs, Wm.Wasm.turn.ran(_, g)); same(Nt.Turn.status(x, Nt.State{m, gs, p, max, gr}), k, g, b, fx, o, q2, n, cs, Status(lo, fx, Ms.St(q2, gl, p, mem, gr), es, g, c), hq, {\{Nt.Wd.ptr: _ => _ => _ => _ => ri2 => Unit{}; \{Nt.Wd.ctor: _ => ri2 => Unit{}; \{Nt.Wd.odd: _ => ri2 => Unit{}; \{Nt.Wd.lab: _ => ri2 => Unit{}; \{Nt.Wd.rfl: ri2 => Unit{}; \{Nt.Wd.opq: ri2 => Unit{}; \{Nt.Wd.nil: ri2 => Unit{}; \{Nt.Wd.nat: _ => ri2 => Unit{}; \{Nt.Wd.word: _ => _ => ri2 => Unit{}; \{Nt.Wd.u32: _ => ri2 => Unit{}; \{Nt.Wd.fun: _ => ri2 => Unit{}; \{Nt.Wd.exp: _ => ri2 => Unit{}; \{Nt.Wd.none: ri2 => Unit{}; \{Nt.Wd.hdr: _ => _ => ri2 => Unit{}; \{Nt.Wd.fwd: _ => ri2 => Unit{}; \{Nt.Wd.adr: _ => ri2 => Unit{}; \{Nt.Wd.num: +j => \{Tuple: _ => \{Tuple: _ => e2 => (%Equal.sym(U32, lo, U.U(j), e2) : Turned(Nt.Turn.status(Nt.Wd.num{j}, Nt.State{m, gs, p, max, gr}), k, g, b, fx, q2, n, cs, Status(_, fx, Ms.St(q2, gl, p, mem, gr), es, g, c)); status.num(j, k, g, c, b, fx, a, r, h, q2, n, cs, gl, mem, es, m, gs, p, max, gr, hg, hk, l1, l2)); \{}}; \{}}; \{Nt.Wd.slot: _ => _ => ri2 => Unit{}; \{Nt.Wd.raw: _ => ri2 => Unit{}; \{Nt.Wd.flat: _ => _ => ri2 => Unit{}; \{Nt.Wd.arr: _ => _ => _ => _ => ri2 => Unit{}; \{}}}}}}}}}}}}}}}}}}}}}} : @x2: Nt.Wd -> @ri2: Re.Is(n, x2, hi, lo) -> Turned(Nt.Turn.status(x2, Nt.State{m, gs, p, max, gr}), k, g, b, fx, q2, n, cs, Status(lo, fx, Ms.St(q2, gl, p, mem, gr), es, g, c))}(x, ri))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+s2: Nt.State -> @y13: Ts.Value(x, s2, g, b, fx, o, n, cs, v) -> Turned(Nt.Turn.status(x, s2), k, g, b, fx, o, n, cs, Wm.Wasm.turn.ran(v, g))}(s, z)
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
  Nt.Turn.state(s, t => Nt.Turn.call(k, Rt.Rt.run(), [Nt.Wd.adr{c}, Nt.Wd.num{Tz.Len(i)}], t, fs, x => t2 => Nt.Turn.status(x, t2)))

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

def alloced(q: Nt.Res, +k: Nat, +g: Nat, +i: Bs(), +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +bs: List<&2, Nat>, +w: Wl.World(fs, fx, o, n, fs, bs), +cs: Do.Asks(), +v: Wm.Wasm.Invoked, +fj: {N.fits(32n, Tz.Len(i)) == True{} : Bool},
  cal: All(k, fx, o, n, fs, bs), y: Ts.Seen(q, k, g, Ts.Alloc.cost(k, fs, n), fx, o, n, cs, v)) -> Turned(Nt.Turn.then(q, x => s => After(k, fs, i, x, s)), k, g, Cost(k, fs, n), fx, o, n, cs, Wm.Wasm.turn.alloced(v, g, U.U(Tz.Len(i)), i)):
  match q:
    case Nt.Res.ret{+x, +s}:
      match y:
        case Inl{z}:
          seen.early(After(k, fs, i, x, s), k, g, Ts.Alloc.cost(k, fs, n), Cost(k, fs, n), fx, o, n, cs, v, u => Wm.Wasm.turn.alloced(u, g, U.U(Tz.Len(i)), i), {==}, K.le.add(Ts.Alloc.cost(k, fs, n), Ts.Run.cost(k, fs, n)), z)
        case Inr{Inl{z}}:
          seen.refused(After(k, fs, i, x, s), k, g, Cost(k, fs, n), fx, o, n, cs, v, u => Wm.Wasm.turn.alloced(u, g, U.U(Tz.Len(i)), i), j => {==}, z)
        case Inr{Inr{z}}:
          {\{Nt.State: +m => +gs => +p => +max => +gr => \{Tuple: +hi => \{Tuple: +lo => \{Tuple: +gl => \{Tuple: +mem => \{Tuple: +ds => \{Tuple: +c => \{Tuple: +q3 => \{Tuple: e3 => \{Tuple: ri => \{Tuple: +hg => \{Tuple: hk => \{Tuple: +hq => \{Tuple: l1 => l2 => (+inst = {Wm.Wasm.Instance{fx, Ms.St(q3, gl, p, mem, gr), ds} : Wm.Wasm.Instance}; %Equal.sym(Wm.Wasm.Invoked, v, Wm.Wasm.Invoked.values{[S.I(lo)], inst, c}, e3) : Turned(After(k, fs, i, x, Nt.State{m, gs, p, max, gr}), k, g, Cost(k, fs, n), fx, o, n, cs, Wm.Wasm.turn.alloced(_, g, U.U(Tz.Len(i)), i)); later(After(k, fs, i, x, Nt.State{m, gs, p, max, gr}), k, g, c, Ts.Alloc.cost(k, fs, n), Ts.Run.cost(k, fs, n), fx, o, n, cs, ds, Wm.Wasm.turn.alloced.if(U32.is_eq(lo, 4294967295), Nat.sub(g, c), inst, lo, U.U(Tz.Len(i)), i), hk, l1, l2, same(After(k, fs, i, x, Nt.State{m, gs, p, max, gr}), k, Nat.sub(g, c), Ts.Run.cost(k, fs, n), fx, o, q3, n, ds, Wm.Wasm.turn.alloced.if(U32.is_eq(lo, 4294967295), Nat.sub(g, c), inst, lo, U.U(Tz.Len(i)), i), hq, {\{Nt.Wd.ptr: _ => _ => _ => _ => ri2 => Unit{}; \{Nt.Wd.ctor: _ => ri2 => Unit{}; \{Nt.Wd.odd: _ => ri2 => Unit{}; \{Nt.Wd.lab: _ => ri2 => Unit{}; \{Nt.Wd.rfl: ri2 => Unit{}; \{Nt.Wd.opq: ri2 => Unit{}; \{Nt.Wd.nil: ri2 => Unit{}; \{Nt.Wd.nat: _ => ri2 => Unit{}; \{Nt.Wd.word: _ => _ => ri2 => Unit{}; \{Nt.Wd.u32: _ => ri2 => Unit{}; \{Nt.Wd.fun: _ => ri2 => Unit{}; \{Nt.Wd.exp: _ => ri2 => Unit{}; \{Nt.Wd.none: \{Tuple: _ => \{Tuple: _ => e2 => (%Equal.sym(U32, lo, 4294967295, e2) : Turned(After(k, fs, i, Nt.Wd.none{}, Nt.State{m, gs, p, max, gr}), k, Nat.sub(g, c), Ts.Run.cost(k, fs, n), fx, q3, n, ds, Wm.Wasm.turn.alloced.if(U32.is_eq(_, 4294967295), Nat.sub(g, c), Wm.Wasm.Instance{fx, Ms.St(q3, gl, p, mem, gr), ds}, _, U.U(Tz.Len(i)), i)); Inr{Inr{{==}}}); \{}}; \{}}; \{Nt.Wd.hdr: _ => _ => ri2 => Unit{}; \{Nt.Wd.fwd: _ => ri2 => Unit{}; \{Nt.Wd.adr: +c2 => \{Tuple: _ => \{Tuple: _ => e2 => (%Equal.sym(U32, lo, U32.shln(U.U(c2), 3n), e2) : Turned(After(k, fs, i, Nt.Wd.adr{c2}, Nt.State{m, gs, p, max, gr}), k, Nat.sub(g, c), Ts.Run.cost(k, fs, n), fx, q3, n, ds, Wm.Wasm.turn.alloced.if(U32.is_eq(_, 4294967295), Nat.sub(g, c), Wm.Wasm.Instance{fx, Ms.St(q3, gl, p, mem, gr), ds}, _, U.U(Tz.Len(i)), i)); %Equal.sym(Bool, U32.is_eq(U32.shln(U.U(c2), 3n), 4294967295), False{}, Tz.no_address(U.U(c2))) : Turned(After(k, fs, i, Nt.Wd.adr{c2}, Nt.State{m, gs, p, max, gr}), k, Nat.sub(g, c), Ts.Run.cost(k, fs, n), fx, q3, n, ds, Wm.Wasm.turn.alloced.if(_, Nat.sub(g, c), Wm.Wasm.Instance{fx, Ms.St(q3, gl, p, mem, gr), ds}, U32.shln(U.U(c2), 3n), U.U(Tz.Len(i)), i)); By.bool(Nat.is_lt(Nt.Flat.at(), c2) && Nt.Mem.has_bytes(c2, Tz.Len(i), p), l => @+el: {(Nat.is_lt(Nt.Flat.at(), c2) && Nt.Mem.has_bytes(c2, Tz.Len(i), p)) == l : Bool} -> Turned(Written(k, fs, i, c2, Nt.State.write.if(l, Nt.State{Nt.Mem.put(Nt.Bytes.words(i), m, c2), gs, p, max, gr})), k, Nat.sub(g, c), Ts.Run.cost(k, fs, n), fx, q3, n, ds, Wm.Wasm.turn.input.of(Wm.Wasm.run.mem(Wm.Wasm.Instance{fx, Ms.St(q3, gl, p, mem, gr), ds}), Nat.sub(g, c), Wm.Wasm.Instance{fx, Ms.St(q3, gl, p, mem, gr), ds}, U32.shln(U.U(c2), 3n), U.U(Tz.Len(i)), i)), +el => (+j2 = Tz.Len(i); +inst3 = {Wm.Wasm.Instance{fx, Ms.St(q3, gl, p, mem, gr), ds} : Wm.Wasm.Instance}; +b2 = Hs.Write(i, Q.times2(3n, c2), Ms.Two.b(mem)); +mem2 = Ms.Two.with(mem, b2); +hh = {K.and.r(Nat.is_lt(Nt.Flat.at(), c2), Nt.Mem.has_bytes(c2, j2, p), el) : {Nt.Mem.has_bytes(c2, j2, p) == True{} : Bool}}; +h1 = {K.and.l(Nat.is_lt(Nt.Flat.at(), c2), Nt.Mem.has_bytes(c2, j2, p), el) : {Nat.is_lt(Nt.Flat.at(), c2) == True{} : Bool}}; +s2 = {Nt.State{Nt.Mem.put(Nt.Bytes.words(i), m, c2), gs, p, max, gr} : Nt.State}; +few = {glob.few(fx, n, gl, mem, m, gs, p, max, gr, hg) : A.Few(p)}; +fc = {Tg.has.fits(c2, j2, p, hh) : {N.fits(32n, Q.times2(3n, c2)) == True{} : Bool}}; +rw = {Tg.has.room(c2, j2, p, hh) : {Nat.is_le(Nat.add(Nt.Byte.words(j2), c2), A.Pages.words(p)) == True{} : Bool}}; +hg2 = {glob.with(fx, n, gl, mem, m, gs, p, max, gr, b2, Nt.Mem.put(Nt.Bytes.words(i), m, c2), hg, Tp.put(i, c2, m, p, Ms.Two.b(mem), n, few, rw, glob.words(fx, n, gl, mem, m, gs, p, max, gr, hg)), put.other(Nt.Bytes.words(i), m, c2, Nt.Flat.at(), h1)) : Do.Glob(fx, n, gl, mem2, s2)}; +inv = {Wm.Wasm.invoke(Nat.sub(g, c), Wm.Wasm.Instance{fx, Ms.St(q3, gl, p, mem2, gr), ds}, Wm.Wasm.name.run(), [S.I(U.U(Q.times2(3n, c2))), S.I(U.U(j2))]) : Wm.Wasm.Invoked}; %Equal.sym(U32, U32.shln(U.U(c2), 3n), U.U(Q.times2(3n, c2)), Ps.eight(c2, fc)) : Turned(Written(k, fs, i, c2, Some{s2}), k, Nat.sub(g, c), Ts.Run.cost(k, fs, n), fx, q3, n, ds, Wm.Wasm.turn.input.of(Wm.Wasm.run.mem(inst3), Nat.sub(g, c), inst3, _, U.U(j2), i)); %Equal.sym(Wm.Wasm.Turn, Wm.Wasm.turn.input.of(Wm.Wasm.run.mem(inst3), Nat.sub(g, c), inst3, U.U(Q.times2(3n, c2)), U.U(j2), i), Wm.Wasm.turn.ran(inv, Nat.sub(g, c)), (+x2 = U.U(Q.times2(3n, c2)); +y13 = U.U(j2); +s3 = Ms.St(q3, gl, p, mem, gr); +inst2 = {Wm.Wasm.Instance{fx, s3, ds} : Wm.Wasm.Instance}; +mem22 = Hs.Write(i, Q.times2(3n, c2), Ms.Two.b(mem)); +q2 = {Wm.Wasm.turn.ran(Wm.Wasm.invoke(Nat.sub(g, c), Wm.Wasm.Instance{fx, Ms.St(q3, gl, p, Ms.Two.with(mem, mem22), gr), ds}, Wm.Wasm.name.run(), [S.I(x2), S.I(y13)]), Nat.sub(g, c)) : Wm.Wasm.Turn}; %Equal.sym(Maybe<&2, Mm.Wasm.Mem>, Wm.Wasm.run.mem(inst2), Some{A.Pages(p, Ms.Two.b(mem))}, run.mem(fx, a, r, h, q3, gl, p, mem, gr, ds)) : {Wm.Wasm.turn.input.of(_, Nat.sub(g, c), inst2, x2, y13, i) == q2 : Wm.Wasm.Turn}; %Equal.sym(U32, Ex.Wasm.u32(N.from(64n, p)), U.U(p), Gw.low(p)) : {Wm.Wasm.turn.written32(Ex.Wasm.fits(_, x2, y13), Nat.sub(g, c), inst2, A.Pages(p, Ex.Wasm.write.bytes(i, x2, Ms.Two.b(mem))), x2, y13) == q2 : Wm.Wasm.Turn}; %Equal.sym(Bool, Ex.Wasm.fits(U.U(p), x2, y13), True{}, Hs.fits(p, Q.times2(3n, c2), j2, few, fc, fj, Tg.room(c2, j2, p, rw))) : {Wm.Wasm.turn.written32(_, Nat.sub(g, c), inst2, A.Pages(p, Ex.Wasm.write.bytes(i, x2, Ms.Two.b(mem))), x2, y13) == q2 : Wm.Wasm.Turn}; %Equal.sym(Maybe<&2, U32>, Wm.Wasm.host.index(fx), Some{0}, host.index(fx, a, r, h)) : {Wm.Wasm.turn.ran(Wm.Wasm.invoke(Nat.sub(g, c), Wm.Wasm.Instance{fx, Ex.Wasm.Store.with_mem(s3, Maybe.default(&2, U32, _, 0), A.Pages(p, Ex.Wasm.write.bytes(i, x2, Ms.Two.b(mem)))), ds}, Wm.Wasm.name.run(), [S.I(x2), S.I(y13)]), Nat.sub(g, c)) == q2 : Wm.Wasm.Turn}; %Equal.sym(Mm.Wasm.Bytes, Ex.Wasm.write.bytes(i, x2, Ms.Two.b(mem)), mem22, Hs.write(i, Q.times2(3n, c2), Ms.Two.b(mem))) : {Wm.Wasm.turn.ran(Wm.Wasm.invoke(Nat.sub(g, c), Wm.Wasm.Instance{fx, Ex.Wasm.Store.with_mem(s3, 0, A.Pages(p, _)), ds}, Wm.Wasm.name.run(), [S.I(x2), S.I(y13)]), Nat.sub(g, c)) == q2 : Wm.Wasm.Turn}; %Equal.sym(Ex.Wasm.Store, Ex.Wasm.Store.with_mem(s3, 0, A.Pages(p, mem22)), Ms.St(q3, gl, p, Ms.Two.with(mem, mem22), gr), {\{Ms.Out: _ => _ => _ => _ => _ => \{Ms.Two: _ => _ => _ => {==}; \{}}; \{}} : @o2: Ms.Out -> @mem3: Ms.Two -> {Ex.Wasm.Store.with_mem(Ms.St(o2, gl, p, mem3, gr), 0, A.Pages(p, mem22)) == Ms.St(o2, gl, p, Ms.Two.with(mem3, mem22), gr) : Ex.Wasm.Store}}(q3, mem)) : {Wm.Wasm.turn.ran(Wm.Wasm.invoke(Nat.sub(g, c), Wm.Wasm.Instance{fx, _, ds}, Wm.Wasm.name.run(), [S.I(x2), S.I(y13)]), Nat.sub(g, c)) == q2 : Wm.Wasm.Turn}; {==})) : Turned(Written(k, fs, i, c2, Some{s2}), k, Nat.sub(g, c), Ts.Run.cost(k, fs, n), fx, q3, n, ds, _); ran(Tc.Native(k, Rt.Rt.run(), [Nt.Wd.adr{c2}, Nt.Wd.num{j2}], s2, fs), k, Nat.sub(g, c), Ts.Run.cost(k, fs, n), fx, a, r, h, q3, n, ds, inv, Ts.run(k, Nat.sub(g, c), c2, j2, s2, gl, mem2, ds, fx, a, r, h, q3, n, fs, bs, Wl.world.same(fs, fx, o, q3, n, fs, bs, hq, w), hg2, fc, fj, cal(q3, hq)))), +el => Unit{})({==})); \{}}; \{}}; \{Nt.Wd.num: _ => ri2 => Unit{}; \{Nt.Wd.slot: _ => _ => ri2 => Unit{}; \{Nt.Wd.raw: _ => ri2 => Unit{}; \{Nt.Wd.flat: _ => _ => ri2 => Unit{}; \{Nt.Wd.arr: _ => _ => _ => _ => ri2 => Unit{}; \{}}}}}}}}}}}}}}}}}}}}}} : @x3: Nt.Wd -> @ri2: Re.Is(n, x3, hi, lo) -> Turned(After(k, fs, i, x3, Nt.State{m, gs, p, max, gr}), k, Nat.sub(g, c), Ts.Run.cost(k, fs, n), fx, q3, n, ds, Wm.Wasm.turn.alloced.if(U32.is_eq(lo, 4294967295), Nat.sub(g, c), Wm.Wasm.Instance{fx, Ms.St(q3, gl, p, mem, gr), ds}, lo, U.U(Tz.Len(i)), i))}(x, ri)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+s4: Nt.State -> @y14: Ts.Value(x, s4, g, Ts.Alloc.cost(k, fs, n), fx, o, n, cs, v) -> Turned(After(k, fs, i, x, s4), k, g, Cost(k, fs, n), fx, o, n, cs, Wm.Wasm.turn.alloced(v, g, U.U(Tz.Len(i)), i))}(s, z)
    case Nt.Res.trap{}:
      match y:
        case Inl{z}:
          seen.early(Nt.Turn.trap{}, k, g, Ts.Alloc.cost(k, fs, n), Cost(k, fs, n), fx, o, n, cs, v, u => Wm.Wasm.turn.alloced(u, g, U.U(Tz.Len(i)), i), {==}, K.le.add(Ts.Alloc.cost(k, fs, n), Ts.Run.cost(k, fs, n)), z)
        case Inr{Inl{z}}:
          seen.refused(Nt.Turn.trap{}, k, g, Cost(k, fs, n), fx, o, n, cs, v, u => Wm.Wasm.turn.alloced(u, g, U.U(Tz.Len(i)), i), j => {==}, z)
        case Inr{Inr{z}}:
          (+j, e) = z
          Inr{Inr{Equal.cong(Wm.Wasm.Invoked, Wm.Wasm.Turn, u => Wm.Wasm.turn.alloced(u, g, U.U(Tz.Len(i)), i), v, Wm.Wasm.Invoked.trap{j}, e)}}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      match y:
        case Inl{_}:
          y
        case Inr{Inl{z}}:
          seen.refused(Nt.Turn.more{}, k, g, Cost(k, fs, n), fx, o, n, cs, v, u => Wm.Wasm.turn.alloced(u, g, U.U(Tz.Len(i)), i), j => {==}, z)
        case Inr{Inr{z}}:
          Inr{Inr{Equal.cong(Wm.Wasm.Invoked, Wm.Wasm.Turn, u => Wm.Wasm.turn.alloced(u, g, U.U(Tz.Len(i)), i), v, Wm.Wasm.Invoked.not_done{}, z)}}

# the functions of the program are those of the parts ps
def turn(+k: Nat, +g: Nat, +i: Bs(), +ps: List<&2, Nt.Part>, +rs: Sa.Wds(), +pages: Nat, +s: Nt.State, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +bs: List<&2, Nat>, +w: Wl.World(Nt.Parts.funs(ps), fx, o, n, Nt.Parts.funs(ps), bs), +gl: Pc.Values(), +mem: Ms.Two, +cs: Do.Asks(), +hg: Do.Glob(fx, n, gl, mem, s),
  ca: Ic.Calls(k, fx, o, n, Nt.Parts.funs(ps), bs), cr: All(k, fx, o, n, Nt.Parts.funs(ps), bs)) ->
  Turned(Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), rs, pages}, i, s), k, g, Cost(k, Nt.Parts.funs(ps), n), fx, o, n, cs, Wm.Wasm.turn(g, Wm.Wasm.Instance{fx, Do.Store(o, gl, mem, s), cs}, i)):
  +fs = Nt.Parts.funs(ps)
  +j = Tz.Len(i)
  +inst = {Wm.Wasm.Instance{fx, Do.Store(o, gl, mem, s), cs} : Wm.Wasm.Instance}
  %Equal.sym(Maybe<&2, U32>, Wm.Wasm.length32(i), Tz.Number(N.fits(32n, j), j), Tz.length(i)) : Turned(Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), rs, pages}, i, s), k, g, Cost(k, fs, n), fx, o, n, cs, Wm.Wasm.turn.sized(_, g, inst, i))
  %Equal.sym(Bool, Nt.Nat.fits(j), N.fits(32n, j), Lm.fits.eq(j)) :
    Turned(Nt.Turn.sized(_, u => Nt.Turn.call(k, Rt.Rt.alloc(), [Nt.Wd.num{j}], s, fs, x => t => After(k, fs, i, x, t))), k, g, Cost(k, fs, n), fx, o, n, cs, Wm.Wasm.turn.sized(Tz.Number(N.fits(32n, j), j), g, inst, i))
  By.bool(N.fits(32n, j), l => @+el: {N.fits(32n, Tz.Len(i)) == l : Bool} -> Turned(Nt.Turn.sized(l, u2 => Nt.Turn.call(k, Rt.Rt.alloc(), [Nt.Wd.num{Tz.Len(i)}], s, fs, x2 => t2 => After(k, fs, i, x2, t2))), k, g, Cost(k, fs, n), fx, o, n, cs, Wm.Wasm.turn.sized(Tz.Number(l, Tz.Len(i)), g, Wm.Wasm.Instance{fx, Do.Store(o, gl, mem, s), cs}, i)), +el => (+j2 = Tz.Len(i); alloced(Tc.Native(k, Rt.Rt.alloc(), [Nt.Wd.num{j2}], s, fs), k, g, i, fx, a, r, h, o, n, fs, bs, w, cs, Wm.Wasm.invoke(g, Wm.Wasm.Instance{fx, Do.Store(o, gl, mem, s), cs}, Wm.Wasm.name.alloc(), [S.I(U.U(j2))]), el, cr, Ts.alloc(k, g, j2, s, gl, mem, cs, fx, a, r, h, o, n, fs, bs, w, hg, el, ca))), +el => Inr{Inr{{==}}})({==})
