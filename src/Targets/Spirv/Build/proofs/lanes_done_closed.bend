import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/ins.bend as I
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/frames.bend as Fr
import ../../../../Compiler/Native/impl.bend as Nt
import ./lane_done_way.bend as Dw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_x2.bend as X
import ./lanes_done_parts.bend as Dp
import ./lanes_done_way.bend as Wa
import ./lanes_done_stand.bend as St

# The end of a part is an end
# ===========================
#
# For Done.law. Where a part of the way ends, no step follows: the lane asks the host for an input or a request, or it has no memory or is stuck, or it stands at the first word of a function. LEMMA closed. And the last part does not start at such a word. LEMMA gate

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def one(+u: Mm.Buffers, +i: U32, +a: U32, +b: U32, x: S.Control.is(u, i, a), y: S.Control.is(u, i, b)) -> {a == b : U32}:
  K.some.inj(U32, a, b, Equal.trans(Mu(), Some{a}, Me.Read(u, 0, i), Some{b}, Equal.sym(Mu(), Me.Read(u, 0, i), Some{a}, x), y))

def ne(+a: U32, +b: U32, e: {a == b : U32}, +h: {U32.is_eq(a, b) == False{} : Bool}, +r: Yes(U32.is_eq(a, a))) -> Empty:
  K.ft(Empty, Equal.trans(Bool, True{}, U32.is_eq(a, a), False{}, Equal.sym(Bool, U32.is_eq(a, a), True{}, r), (%Equal.sym(U32, a, b, e) : {U32.is_eq(a, _) == False{} : Bool}; h)))

# a lane that goes on has the status 0 or 4
def shut(+u: Mm.Buffers, +q: U32, +e: S.Control.is(u, 0, q), +a: {U32.is_eq(q, 0) == False{} : Bool}, +b: {U32.is_eq(q, 4) == False{} : Bool}, +r: Yes(U32.is_eq(q, q)), h: N.Status.open(u)) -> Empty:
  match h:
    case Inl{z}:
      ne(q, 0, one(u, 0, q, 0, e, z), a, r)
    case Inr{z}:
      ne(q, 4, one(u, 0, q, 4, e, z), b, r)

def said(t: Fs.Turn, +z: X.Fixed, +e: S.Cpu, +u: Mm.Buffers, h: Dp.Said.turn(t, z, e, u), o: N.Status.open(u)) -> Empty:
  match t h:
    case Fs.Turn.halt{_} Tuple{+q, _}:
      shut(u, 2, q, {==}, {==}, {==}, o)
    case Fs.Turn.ask{_, _} Tuple{+q, _}:
      shut(u, 3, q, {==}, {==}, {==}, o)
    case Fs.Turn.none{} +q:
      shut(u, 6, q, {==}, {==}, {==}, o)
    case Fs.Turn.wrong{} h0:
      h0
    case Fs.Turn.more{} h0:
      h0

def short(+z: X.Fixed, +u: Mm.Buffers, h: Dp.Short(z, u), o: N.Status.open(u)) -> Empty:
  (+q, _) = h
  shut(u, 5, q, {==}, {==}, {==}, o)

def said.goal(+z: X.Fixed, +r: Fl.Val, +e: S.Cpu, +u: Mm.Buffers, h: Dp.Said.goal(z, r, e, u), o: N.Status.open(u)) -> Empty:
  match h:
    case Inl{x}:
      short(z, u, x, o)
    case Inr{x}:
      said(Fs.Val.turn(r), z, e, u, x, o)

def asks.goal(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +e: S.Cpu, +u: Mm.Buffers, h: Dp.Asks.goal(z, f, e, u), o: N.Status.open(u)) -> Empty:
  ((+q, _), _) = h
  shut(u, 1, q, {==}, {==}, {==}, o)

def takes.goal(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +e: S.Cpu, +u: Mm.Buffers, h: Dp.Takes.goal(z, f, x, e, u), o: N.Status.open(u)) -> Empty:
  match h:
    case Inl{y}:
      short(z, u, y, o)
    case Inr{Tuple{+q, _}}:
      shut(u, 1, q, {==}, {==}, {==}, o)

def first.goal(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +e: S.Cpu, +u: Mm.Buffers, h: Dp.First.goal(z, f, x, e, u), o: Gc.And(N.Status.open(u), {N.Enters(X.Fixed.g(z), e) == False{} : Bool})) -> Empty:
  match h o:
    case Inl{Inl{y}} Tuple{s, _}:
      short(z, u, y, s)
    case Inl{Inr{Tuple{+q, _}}} Tuple{s, _}:
      shut(u, 6, q, {==}, {==}, {==}, s)
    case Inr{Tuple{Tuple{t, _}, _}} Tuple{_, no}:
      K.ft(Empty, Equal.trans(Bool, True{}, N.Enters(X.Fixed.g(z), e), False{}, Equal.sym(Bool, N.Enters(X.Fixed.g(z), e), True{}, t), no))

# LEMMA
def closed(p: St.Seg, +z: X.Fixed) -> Wa.Closed(e => u => St.Goal(p, z, e, u), St.Part(p, z)):
  match p:
    case St.Seg.said{+r}:
      +e => +u => h => o => said.goal(z, r, e, u, h, K.p2.fst(N.Status.open(u), Unit, o))
    case St.Seg.asks{+f}:
      +e => +u => h => o => asks.goal(z, f, e, u, h, K.p2.fst(N.Status.open(u), Unit, o))
    case St.Seg.takes{+f, +x}:
      +e => +u => h => o => takes.goal(z, f, x, e, u, h, K.p2.fst(N.Status.open(u), Unit, o))
    case St.Seg.first{+f, +x}:
      +e => +u => h => o => first.goal(z, f, x, e, u, h, o)

# The start of the last part
# --------------------------

def out.of(g: N.Prog, +pc: U32, +fp: U32, +alt: U32, +k: U32) -> {N.Enters(g, S.Cpu{pc, fp, alt, 0, k}) == False{} : Bool}:
  match g:
    case N.Prog{_, _, _, _, _, _}:
      {==}

def out.code(+g: N.Prog, +ev: I.Env, +i: Nat, +ws: Dp.Words(), +st: I.St, +d: S.Cpu, +v: Mm.Buffers, h: Dp.Code.at(ev, i, ws, st, d, v)) -> {N.Enters(g, d) == False{} : Bool}:
  (+b, (+pc, (+kc, (_, (_, (_, +e)))))) = h
  %Equal.sym(S.Cpu, d, S.Cpu{pc, Gr.U(Fr.Fp(0n, I.Env.top(ev), b)), Gr.U(Fr.Alt(0n, I.Env.top(ev), b)), 0, 4294967295}, e) : {N.Enters(g, _) == False{} : Bool}
  out.of(g, pc, Gr.U(Fr.Fp(0n, I.Env.top(ev), b)), Gr.U(Fr.Alt(0n, I.Env.top(ev), b)), 4294967295)

def out.ready(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +d: S.Cpu, +v: Mm.Buffers, h: Dp.Ready(z, f, x, d, v)) -> {N.Enters(X.Fixed.g(z), d) == False{} : Bool}:
  match h:
    case Inl{Tuple{_, Tuple{+ds, Tuple{+l, Tuple{+w, Tuple{+us, Tuple{+m, Tuple{+r, Tuple{+pg, Tuple{+new, Tuple{+old, Tuple{+a, Tuple{Tuple{c, _}, _}}}}}}}}}}}}}:
      out.code(X.Fixed.g(z), Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds), Dp.Runs(), [Nt.Wd.num{Dp.Len(x)}, Nt.Wd.adr{a}], I.St{m, Dw.Regs(r, us), pg}, d, v, c)
    case Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{+ds, Tuple{+l, Tuple{+w, Tuple{+us, Tuple{+m, Tuple{+r, Tuple{+pg, Tuple{+new, Tuple{+old, Tuple{Tuple{c, _}, _}}}}}}}}}}}}}}:
      out.code(X.Fixed.g(z), Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds), 1n, Nil{}, I.St{m, Dw.Regs(r, us), pg}, d, v, c)

# LEMMA
def gate(p: St.Seg, +z: X.Fixed, +s: Fl.Step, +o: B.Says, +xs: X.Bs(), +d: S.Cpu, +v: Mm.Buffers, h: St.Start(p, z, s, o, xs, d, v)) -> Wa.Gate(St.Part(p, z), d):
  match p h:
    case St.Seg.said{_} _:
      Unit{}
    case St.Seg.asks{_} _:
      Unit{}
    case St.Seg.takes{_, _} _:
      Unit{}
    case St.Seg.first{+f, +x} Tuple{_, Tuple{_, Tuple{_, r}}}:
      out.ready(z, f, x, d, v, r)
