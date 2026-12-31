import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/double.bend as Dou
import ../../../shared/proofs/word.bend as Wp
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32.bend as U321
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/start.bend as Ss
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/tests.bend as Mt
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Sure
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/rest.bend as Hr
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ../../../shared/place.bend as Pl
import ../impl.bend as Lk
import ./buffers.bend as Bf
import ./rel.bend as Re
import ./head.bend as Hd
import ./decode.bend as De
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./refs.bend as Rf
import ./writes.bend as Wr
import ./layout.bend as La
import ./may_slots.bend as Ms
import ../../Machine/proofs/may.bend as My
import ./host_step.bend as Hs
import ../../../../Shared/proofs/nums.bend as Nms
import ./boot.bend as Bt

# The start of a program, as a line of steps
# ===========================================
#
# The start asks for pages, looks at the answer and sets registers. Line is the code of such steps, Run says what they do, and goes says that the machine does it.

# The steps
# ---------

type Buf is Data:
  Buf.control{}
  Buf.cells{}
  Buf.bytes{}

def Buf.number(b: Buf) -> U32:
  match b:
    case Buf.control{}: 0
    case Buf.cells{}: 1
    case Buf.bytes{}: 2

# Ask: for req more pages of b, the answer is how many it has then. Less: when the answer is less than k, go to the end, which goes on (on) or stops.
# Set: the register i gets the constant x. Said: the register i gets the answer
type Do is Data:
  Do.ask{b: Buf, req: U32}
  Do.less{k: U32, on: Bool}
  Do.set{i: Nat, x: Cd.Ref}
  Do.said{i: Nat}

def Do.put(d: Do, r: Cd.Out) -> Cd.Out:
  match d:
    case Do.ask{b, req}: Cd.Host.put(Cd.Status.pages(), Cd.Const(Buf.number(b), 0), Cd.Const(req, 0), r)
    case Do.less{k, on}: Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(k, 0), Bool.pick(U32, on, 2, 1), r)
    case Do.set{i, x}: Cd.Reg.put(U32.from_nat(i), x, r)
    case Do.said{i}: Cd.Reg.put(U32.from_nat(i), Lk.Reg.answer(), r)

def Turn() -> Cd.Out:
  Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End()))

def Line(ds: List<&2, Do>) -> Cd.Out:
  match ds:
    case Nil{}: Turn()
    case Con{d, rest}: Do.put(d, Line(rest))

# the same as a list: c is how many instructions come after the step
def Ins(d: Do, +c: U32) -> Cd.Instr:
  match d:
    case Do.ask{b, req}: Cd.Instr{Ma.Op.host{}, Cd.Const(Buf.number(b), 0), Cd.Const(req, 0), 0, Cd.Word32.k{4}}
    case Do.less{k, on}: Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(k, 0), 0, Cd.Word32.k{U32.shln(U32.sub(U32.inc(c), Bool.pick(U32, on, 2, 1)), 2n)}}
    case Do.set{i, x}: Cd.Instr{Ma.Op.set{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}
    case Do.said{i}: Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}

def Len(ds: List<&2, Do>) -> Nat:
  match ds:
    case Nil{}: 0n
    case Con{_, rest}: 1n+Len(rest)

def Jump() -> Cd.Instr:
  Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.fn{Lk.Fn.turn()}}

def Lines(ds: List<&2, Do>) -> List<&2, Cd.Instr>:
  match ds:
    case Nil{}: Con{Jump(), Con{Bt.Stop5Instr(), Nil{}}}
    case Con{d, +rest}: Con{Ins(d, U32.from_nat(2n+Len(rest))), Lines(rest)}

def put.ins(d: Do, +c: U32, +xs: List<&2, Cd.Instr>) -> {Do.put(d, Cd.Out{c, 0n, xs}) == Cd.Out{U32.inc(c), 0n, Con{Ins(d, c), xs}} : Cd.Out}:
  match d:
    case Do.ask{_, _}: {==}
    case Do.less{_, _}: {==}
    case Do.set{_, _}: {==}
    case Do.said{_}: {==}

def put.out(+d: Do, +k: Nat, +xs: List<&2, Cd.Instr>) -> {Do.put(d, Cd.Out{U32.from_nat(2n+k), 0n, xs}) == Cd.Out{U32.from_nat(3n+k), 0n, Con{Ins(d, U32.from_nat(2n+k)), xs}} : Cd.Out}:
  %Bt.u32.inc.from(2n+k) : {Do.put(d, Cd.Out{U32.from_nat(2n+k), 0n, xs}) == Cd.Out{_, 0n, Con{Ins(d, U32.from_nat(2n+k)), xs}} : Cd.Out}
  put.ins(d, U32.from_nat(2n+k), xs)

def line.is(ds: List<&2, Do>) -> {Line(ds) == Cd.Out{U32.from_nat(2n+Len(ds)), 0n, Lines(ds)} : Cd.Out}:
  match ds:
    case Nil{}: {==}
    case Con{+d, +rest}:
      %Equal.sym(Cd.Out, Line(rest), Cd.Out{U32.from_nat(2n+Len(rest)), 0n, Lines(rest)}, line.is(rest)) : {Do.put(d, _) == Cd.Out{U32.from_nat(3n+Len(rest)), 0n, Con{Ins(d, U32.from_nat(2n+Len(rest))), Lines(rest)}} : Cd.Out}
      put.out(d, Len(rest), Lines(rest))

def lines.len(ds: List<&2, Do>) -> {List.length(&2, Cd.Instr, Lines(ds)) == 2n+Len(ds) : Nat}:
  match ds:
    case Nil{}: {==}
    case Con{+d, +rest}: Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Cd.Instr, Lines(rest)), 2n+Len(rest), lines.len(rest))

def lines.jump(ds: List<&2, Do>) -> {List.drop(&2, Cd.Instr, Lines(ds), Len(ds)) == Lines(Nil{}) : List<&2, Cd.Instr>}:
  match ds:
    case Nil{}: {==}
    case Con{_, +rest}: lines.jump(rest)

def lines.stop(ds: List<&2, Do>) -> {List.drop(&2, Cd.Instr, Lines(ds), 1n+Len(ds)) == [Bt.Stop5Instr()] : List<&2, Cd.Instr>}:
  match ds:
    case Nil{}: {==}
    case Con{_, +rest}: lines.stop(rest)

# What they do
# ------------

# the register i has these halves
type Reg is Data:
  Reg{i: Nat, lo: U32, hi: U32}

# the pages of the three buffers, the last answer, and what is known of the registers
type State is Data:
  State{q0: U32, q1: U32, q2: U32, ans: U32, rs: List<&2, Reg>}

def But(rs: List<&2, Reg>, +i: Nat) -> List<&2, Reg>:
  match rs:
    case Nil{}: Nil{}
    case Con{Reg{+j, +lo, +hi}, rest}:
      +more = But(rest, i)
      Bool.pick(List<&2, Reg>, Nat.is_eq(j, i), more, Con{Reg{j, lo, hi}, more})

def State.put(s: State, +i: Nat, +lo: U32, +hi: U32) -> State:
  match s:
    case State{q0, q1, q2, ans, rs}: State{q0, q1, q2, ans, Con{Reg{i, lo, hi}, But(rs, i)}}

def State.has(s: State, b: Buf) -> U32:
  match s b:
    case State{q, _, _, _, _} Buf.control{}: q
    case State{_, q, _, _, _} Buf.cells{}: q
    case State{_, _, q, _, _} Buf.bytes{}: q

def State.ans(s: State) -> U32:
  match s:
    case State{_, _, _, a, _}: a

def State.grow(s: State, b: Buf, +q: U32) -> State:
  match s b:
    case State{_, q1, q2, _, rs} Buf.control{}: State{q, q1, q2, q, rs}
    case State{q0, _, q2, _, rs} Buf.cells{}: State{q0, q, q2, q, rs}
    case State{q0, q1, _, _, rs} Buf.bytes{}: State{q0, q1, q, q, rs}

def Grants() -> Data:
  List<&2, Maybe<&2, Nat>>

def Got(+s: State, +b: Buf, +req: U32, +gs: Grants(), +most: U32) -> U32:
  Sv.Spirv.grown(Sv.Spirv.answer(gs), State.has(s, b), req, most)

type Res is Data:
  Oom{}
  Ended{s: State, gs: List<&2, Maybe<&2, Nat>>}

def Run(ds: List<&2, Do>, +n: Re.Nums, +most: U32, +s: State, +gs: Grants()) -> Res:
  match ds:
    case Nil{}: Ended{s, gs}
    case Con{Do.ask{+b, +req}, rest}: Run(rest, n, most, State.grow(s, b, Got(s, b, req, gs, most)), Sv.Spirv.rest(Maybe<&2, Nat>, gs))
    case Con{Do.less{+k, +on}, rest}: Bool.pick(Res, U32.is_lt(State.ans(s), k), Bool.pick(Res, on, Ended{s, gs}, Oom{}), Run(rest, n, most, s, gs))
    case Con{Do.set{+i, +x}, rest}: Run(rest, n, most, State.put(s, i, Re.Lo(n, x), Re.Hi(n, x)), gs)
    case Con{Do.said{+i}, rest}: Run(rest, n, most, State.put(s, i, State.ans(s), 0), gs)

# The memory
# ----------

def Held(rs: List<&2, Reg>, +m: Mm.Buffers) -> Data:
  match rs:
    case Nil{}: Unit
    case Con{Reg{+i, +lo, +hi}, rest}:
      K.P2(K.P2({N.fits(Nms.n31(), i) == True{} : Bool}, K.P2(Li.Le(6n, i), W.Holds(m, 0, St.At(i), lo, hi))), Held(rest, m))

def Pages(+m: Mm.Buffers, +b: U32, +q: U32) -> Data:
  K.P2({W.Size(m, b) == Some{U32.mul(q, 16384)} : Maybe<&2, U32>}, {U32.is_lt(q, 65536) == True{} : Bool})

def Sizes(s: State, +m: Mm.Buffers) -> Data:
  match s:
    case State{+q0, +q1, +q2, _, _}: K.P2(Pages(m, 0, q0), K.P2(Pages(m, 1, q1), Pages(m, 2, q2)))

def State.rs(s: State) -> List<&2, Reg>:
  match s:
    case State{_, _, _, _, rs}: rs

def Means(+s: State, +two: U32, +m: Mm.Buffers) -> Data:
  K.P2(Aw.Calm(m, two), K.P2(Ov.Reads(m, 0, 5, 0), K.P2(Ov.Reads(m, 0, 4, State.ans(s)), K.P2(Sizes(s, m), Held(State.rs(s), m)))))

def Is.const(x: Cd.Ref) -> Data:
  match x:
    case Cd.Ref.const{_, _}: Unit
    case _: Empty

# the registers of the steps are those of a program
def Good(ds: List<&2, Do>, +two: U32) -> Data:
  match ds:
    case Nil{}: Unit
    case Con{Do.ask{_, _}, rest}: Good(rest, two)
    case Con{Do.less{_, _}, rest}: Good(rest, two)
    case Con{Do.set{+i, +x}, rest}: K.P2(K.P2(Li.Le(6n, i), K.P2(Bt.Slot.good(two, i), Is.const(x))), Good(rest, two))
    case Con{Do.said{+i}, rest}: K.P2(K.P2(Li.Le(6n, i), Bt.Slot.good(two, i)), Good(rest, two))

def Bound(ds: List<&2, Do>) -> Nat:
  match ds:
    case Nil{}: 3n
    case Con{_, rest}: 3n+Bound(rest)

# in at most bound steps the machine is out of memory, or at the turn with what s says
def Reach(r: Res, +bound: Nat, -c: Md.Cfg, +m: Mm.Buffers, +two: U32, +alt: U32, +turn: U32, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  match r:
    case Oom{}: Bt.BootOom.of(bound, c, qs, most)
    case Ended{+s, +gs}:
      Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
        K.P2(L.Le(k, bound), K.P2(Bl.Same3(m, m2), K.P2(Bf.SameBuf2(m, m2), K.P2(Means(s, two, m2),
          Aw.At(Sure.Steps(k, c, most), m2, U32.add(turn, 1), alt, 64, 0, two, 4294967295, gs, xs, qs)))))>>

# What is known of the registers stays
# ------------------------------------

def held.low(rs: List<&2, Reg>, +ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +l: Lo.Lows(ws, m, m2), h: Held(rs, m)) -> Held(rs, m2):
  match rs h:
    case Nil{} _: Unit{}
    case Con{Reg{+i, +lo, +hi}, +rest} Tuple{Tuple{+f, Tuple{+g, r}}, t}:
      ((f, (g, St.holds.low(ws, m, m2, 0, St.At(i), lo, hi, l, St.at.far.lo(i, f, g), St.at.far.hi(i, f, g), r))), held.low(rest, ws, m, m2, l, t))

def held.pick(b: Bool, +j: Nat, +lo: U32, +hi: U32, +more: List<&2, Reg>, +i: Nat, +l0: U32, +h0: U32, +m: Mm.Buffers, +m2: Mm.Buffers, +fi: {N.fits(Nms.n31(), i) == True{} : Bool}, +p: W.Put(m, 0, St.At(i), l0, h0, m2),
  +e: {Nat.is_eq(j, i) == b : Bool}, h: K.P2({N.fits(Nms.n31(), j) == True{} : Bool}, K.P2(Li.Le(6n, j), W.Holds(m, 0, St.At(j), lo, hi))), t: Held(more, m2)) -> Held(Bool.pick(List<&2, Reg>, b, more, Con{Reg{j, lo, hi}, more}), m2):
  match b h:
    case True{} _: t
    case False{} Tuple{+f, Tuple{g, r}}:
      ((f, (g, St.holds.put.other(m, 0, St.At(i), l0, h0, m2, 0, St.At(j), lo, hi, p, St.apart.at.ll(0, i, j, fi, f, e), St.apart.at.hl(0, i, j, fi, f), St.apart.at.lh(0, i, j, fi, f), St.apart.at.hh(0, i, j, fi, f, e), r))), t)

def held.but(rs: List<&2, Reg>, +i: Nat, +l0: U32, +h0: U32, +m: Mm.Buffers, +m2: Mm.Buffers, +fi: {N.fits(Nms.n31(), i) == True{} : Bool}, +p: W.Put(m, 0, St.At(i), l0, h0, m2), h: Held(rs, m)) -> Held(But(rs, i), m2):
  match rs h:
    case Nil{} _: Unit{}
    case Con{Reg{+j, +lo, +hi}, +rest} Tuple{x, t}:
      held.pick(Nat.is_eq(j, i), j, lo, hi, But(rest, i), i, l0, h0, m, m2, fi, p, {==}, x, held.but(rest, i, l0, h0, m, m2, fi, p, t))

def held.put(+rs: List<&2, Reg>, +i: Nat, +l0: U32, +h0: U32, +m: Mm.Buffers, +m2: Mm.Buffers, +fi: {N.fits(Nms.n31(), i) == True{} : Bool}, +gi: Li.Le(6n, i), +p: W.Put(m, 0, St.At(i), l0, h0, m2), h: Held(rs, m)) -> Held(Con{Reg{i, l0, h0}, But(rs, i)}, m2):
  ((fi, (gi, W.puts.there(m, 0, St.At(i), l0, h0, m2, St.at.ne.next(i, fi), p))), held.but(rs, i, l0, h0, m, m2, fi, p, h))

# another buffer grows
def held.other(rs: List<&2, Reg>, +m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +q: U32, +e: {U32.is_eq(0, b) == False{} : Bool}, +br: Bt.GrowBridge(m, m2, b, q), h: Held(rs, m)) -> Held(rs, m2):
  match rs h:
    case Nil{} _: Unit{}
    case Con{Reg{+i, +lo, +hi}, +rest} Tuple{Tuple{+f, Tuple{+g, r}}, t}:
      ((f, (g, Bt.holds.grow.other(m, m2, b, q, i, lo, hi, e, f, g, br, r))), held.other(rest, m, m2, b, q, e, br, t))

# control grows
def size.old(+m: Mm.Buffers, +b: U32, +x: U32, +y: U32, +ws: Tr.Tree<Word(Nms.n32())>, +cs: Tr.Tree<Mm.Cell>, +e: {Mm.Buffers.at(m, b) == Some{Mm.Buffer{x, ws, cs}} : Maybe<&2, Mm.Buffer>}, h: {W.Size(m, b) == Some{y} : Maybe<&2, U32>}) -> {x == y : U32}:
  K.some.inj(U32, x, y, (%e : {W.Size.of(_) == Some{y} : Maybe<&2, U32>}; h))

def holds.grow(+m: Mm.Buffers, +m2: Mm.Buffers, +q: U32, +old: U32, +i: Nat, +lo: U32, +hi: U32, +z: {W.Size(m, 0) == Some{old} : Maybe<&2, U32>}, +le: {U32.is_le(old, U32.mul(q, 16384)) == True{} : Bool},
  +f: {N.fits(Nms.n31(), i) == True{} : Bool}, +g: Li.Le(6n, i), br: Bt.GrowBridge(m, m2, 0, q), h: W.Holds(m, 0, St.At(i), lo, hi)) -> W.Holds(m2, 0, St.At(i), lo, hi):
  (+m5, (+ws1, (+mr, (+ws2, (+tw, (+tc, (+l1, (+er, (+l2, (+x, +at)))))))))) = br
  +r = St.holds.low(ws1, m, m5, 0, St.At(i), lo, hi, l1, St.at.far.lo(i, f, g), St.at.far.hi(i, f, g), h)
  +ex = size.old(m5, 0, x, old, tw, tc, at, Equal.trans(Maybe<&2, U32>, W.Size(m5, 0), W.Size(m, 0), Some{old}, Lo.size(ws1, m, m5, 0, l1), z))
  +le2 : {U32.is_le(x, U32.mul(q, 16384)) == True{} : Bool} = (%Equal.sym(U32, x, old, ex) : {U32.is_le(_, U32.mul(q, 16384)) == True{} : Bool}; le)
  St.holds.low(ws2, mr, m2, 0, St.At(i), lo, hi, l2, St.at.far.lo(i, f, g), St.at.far.hi(i, f, g),
    (%Equal.sym(Mm.Buffers, mr, Hs.Resize(m5, 0, U32.mul(q, 16384), tw, tc), er) : W.Holds(_, 0, St.At(i), lo, hi);
     (Hs.resize.read.same(m5, 0, St.At(i), lo, x, U32.mul(q, 16384), tw, tc, at, le2, K.p2.fst(Ov.Reads(m5, 0, St.At(i), lo), Ov.Reads(m5, 0, U32.add(St.At(i), 1), hi), r)), Hs.resize.read.same(m5, 0, U32.add(St.At(i), 1), hi, x, U32.mul(q, 16384), tw, tc, at, le2, K.p2.snd(Ov.Reads(m5, 0, St.At(i), lo), Ov.Reads(m5, 0, U32.add(St.At(i), 1), hi), r)))))

def held.grow(rs: List<&2, Reg>, +m: Mm.Buffers, +m2: Mm.Buffers, +q: U32, +old: U32, +z: {W.Size(m, 0) == Some{old} : Maybe<&2, U32>}, +le: {U32.is_le(old, U32.mul(q, 16384)) == True{} : Bool}, +br: Bt.GrowBridge(m, m2, 0, q), h: Held(rs, m)) -> Held(rs, m2):
  match rs h:
    case Nil{} _: Unit{}
    case Con{Reg{+i, +lo, +hi}, +rest} Tuple{Tuple{+f, Tuple{+g, r}}, t}:
      ((f, (g, holds.grow(m, m2, q, old, i, lo, hi, z, le, f, g, br, r))), held.grow(rest, m, m2, q, old, z, le, br, t))

def pages.same(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +q: U32, e: {W.Size(m2, b) == W.Size(m, b) : Maybe<&2, U32>}, h: Pages(m, b, q)) -> Pages(m2, b, q):
  (z, l) = h
  (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{U32.mul(q, 16384)}, e, z), l)

def sizes.low(s: State, +ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +l: Lo.Lows(ws, m, m2), h: Sizes(s, m)) -> Sizes(s, m2):
  match s h:
    case State{+q0, +q1, +q2, _, _} Tuple{a, Tuple{b, c}}:
      (pages.same(m, m2, 0, q0, Lo.size(ws, m, m2, 0, l), a), (pages.same(m, m2, 1, q1, Lo.size(ws, m, m2, 1, l), b), pages.same(m, m2, 2, q2, Lo.size(ws, m, m2, 2, l), c)))

def sizes.put(s: State, +i: Nat, +lo: U32, +hi: U32, +m: Mm.Buffers, +m2: Mm.Buffers, +p: W.Put(m, 0, St.At(i), lo, hi, m2), h: Sizes(s, m)) -> Sizes(State.put(s, i, lo, hi), m2):
  match s h:
    case State{+q0, +q1, +q2, _, _} Tuple{a, Tuple{b, c}}:
      (pages.same(m, m2, 0, q0, W.puts.size(m, 0, St.At(i), lo, hi, m2, 0, p), a), (pages.same(m, m2, 1, q1, W.puts.size(m, 0, St.At(i), lo, hi, m2, 1, p), b), pages.same(m, m2, 2, q2, W.puts.size(m, 0, St.At(i), lo, hi, m2, 2, p), c)))
