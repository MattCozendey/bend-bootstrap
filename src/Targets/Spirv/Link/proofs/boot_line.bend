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
import ./grow.bend as Gw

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
    case Con{Do.set{+i, +x}, rest}: K.P2(K.P2(Li.Le(6n, i), K.P2(Bt.Slot.free(two, i), Is.const(x))), Good(rest, two))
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

# One step
# --------

# in at most three steps the machine is at the place pc with what s says
def Moved(+s: State, +gs: Grants(), +pc: U32, -c: Md.Cfg, +m: Mm.Buffers, +two: U32, +alt: U32, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 3n), K.P2(Bl.Same3(m, m2), K.P2(Bf.SameBuf2(m, m2), K.P2(Means(s, two, m2),
      Aw.At(Sure.Steps(k, c, most), m2, pc, 64, alt, 0, two, 4294967295, gs, xs, qs)))))>>

def le3(+k: Nat, h: L.Le(k, 2n)) -> L.Le(k, 3n):
  K.le.trans(k, 2n, 3n, h, {==})

def put.means(s: State, +i: Nat, +lo: U32, +hi: U32, +two: U32, +m: Mm.Buffers, calm: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), r4: Ov.Reads(m, 0, 4, State.ans(s)), z: Sizes(State.put(s, i, lo, hi), m), h: Held(Con{Reg{i, lo, hi}, But(State.rs(s), i)}, m)) -> Means(State.put(s, i, lo, hi), two, m):
  match s r4 z h:
    case State{_, _, _, _, _} a b d: (calm, (r5, (a, (b, d))))

def set.done(+s: State, +i: Nat, +lo: U32, +hi: U32, +gs: Grants(), +pc: U32, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +two: U32, +alt: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +gi: Li.Le(6n, i), +fi: {N.fits(Nms.n31(), i) == True{} : Bool}, +zs: Sizes(s, m), +rs: Held(State.rs(s), m),
  +k: Nat, +m2: Mm.Buffers, +m3: Mm.Buffers, +ws: List<&2, Lo.Low>, hk: L.Le(k, 2n), +lw: Lo.Lows(ws, m, m2), +hp: W.Put(m2, 0, St.At(i), lo, hi, m3), s3: Bl.Same3(m, m3), calm: Aw.Calm(m3, two), r4: Ov.Reads(m3, 0, 4, State.ans(s)), r5: Ov.Reads(m3, 0, 5, 0),
  hat: Aw.At(Sure.Steps(k, c, most), m3, pc, 64, alt, 0, two, 4294967295, gs, xs, qs)) -> Moved(State.put(s, i, lo, hi), gs, pc, c, m, two, alt, xs, qs, most):
  (k, (m3, (le3(k, hk), (s3, (Bf.same2.trans(m, m2, m3, Bf.same2.low(ws, m, m2, lw), Bf.same2.put(m2, 0, St.At(i), lo, hi, m3, hp, {==})),
    (put.means(s, i, lo, hi, two, m3, calm, r5, r4, sizes.put(s, i, lo, hi, m2, m3, hp, sizes.low(s, ws, m, m2, lw, zs)), held.put(State.rs(s), i, lo, hi, m2, m3, fi, gi, hp, held.low(State.rs(s), ws, m, m2, lw, rs))), hat))))))

def set.goes(x: Cd.Ref, +s: State, +i: Nat, +rest: List<&2, Cd.Instr>, +gs: Grants(), +pc: U32, +kc: U32, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +two: U32, +alt: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +gi: Li.Le(6n, i), +good: Bt.Slot.free(two, i), ok: Is.const(x), +fi: {N.fits(Nms.n31(), i) == True{} : Bool}, +calm: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), r4: Ov.Reads(m, 0, 4, State.ans(s)), +zs: Sizes(s, m), +rs: Held(State.rs(s), m),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, pc, kc), hat: Aw.At(c, m, pc, 64, alt, 0, two, 4294967295, gs, xs, qs)) ->
  Moved(State.put(s, i, Re.Lo(n, x), Re.Hi(n, x)), gs, U32.add(pc, 4), c, m, two, alt, xs, qs, most):
  match x ok hbl:
    case Cd.Ref.const{+lo, +hi} _ b:
      Bt.boot.reg.const.cps(Moved(State.put(s, i, Re.Number(n, lo), Re.Hi.of(n, lo, hi)), gs, U32.add(pc, 4), c, m, two, alt, xs, qs, most), c, n, m, pc, kc, 64, alt, 0, two, 4294967295, State.ans(s), i, lo, hi, rest, Sp.Streams{gs, xs, qs}, most, gi, good, calm, r4, r5, {==}, b, hat,
        +k => +m2 => +m3 => +ws => hk => +lw => +hp => s3 => calm3 => r43 => r53 => at3 =>
          set.done(s, i, Re.Number(n, lo), Re.Hi.of(n, lo, hi), gs, U32.add(pc, 4), c, n, m, two, alt, xs, qs, most, gi, fi, zs, rs, k, m2, m3, ws, hk, lw, hp, s3, calm3, r43, r53, at3))
    case Cd.Ref.local{_} e _: Empty.absurd(Moved(State.put(s, i, 0, 0), gs, U32.add(pc, 4), c, m, two, alt, xs, qs, most), e)
    case Cd.Ref.cell{_, _} e _: Empty.absurd(Moved(State.put(s, i, 0, 0), gs, U32.add(pc, 4), c, m, two, alt, xs, qs, most), e)
    case Cd.Ref.reg{_} e _: Empty.absurd(Moved(State.put(s, i, 0, 0), gs, U32.add(pc, 4), c, m, two, alt, xs, qs, most), e)
    case Cd.Ref.any{} e _: Empty.absurd(Moved(State.put(s, i, 0, 0), gs, U32.add(pc, 4), c, m, two, alt, xs, qs, most), e)

def said.goes(+s: State, +i: Nat, +rest: List<&2, Cd.Instr>, +gs: Grants(), +pc: U32, +kc: U32, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +two: U32, +alt: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hq: {Sure.is.none(qs) == True{} : Bool},
  +gi: Li.Le(6n, i), +good: Bt.Slot.good(two, i), +fi: {N.fits(Nms.n31(), i) == True{} : Bool}, +calm: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), r4: Ov.Reads(m, 0, 4, State.ans(s)), +zs: Sizes(s, m), +rs: Held(State.rs(s), m),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, pc, kc), hat: Aw.At(c, m, pc, 64, alt, 0, two, 4294967295, gs, xs, qs)) ->
  Moved(State.put(s, i, State.ans(s), 0), gs, U32.add(pc, 4), c, m, two, alt, xs, qs, most):
  Bt.boot.reg.ans.cps(Moved(State.put(s, i, State.ans(s), 0), gs, U32.add(pc, 4), c, m, two, alt, xs, qs, most), c, n, m, pc, kc, 64, alt, 0, two, 4294967295, State.ans(s), i, rest, Sp.Streams{gs, xs, qs}, most, hq, gi, good, calm, r4, r5, {==}, hbl, hat,
    +k => +m2 => +m3 => +ws => hk => +lw => +hp => s3 => calm3 => r43 => r53 => at3 =>
      set.done(s, i, State.ans(s), 0, gs, U32.add(pc, 4), c, n, m, two, alt, xs, qs, most, gi, fi, zs, rs, k, m2, m3, ws, hk, lw, hp, s3, calm3, r43, r53, at3))

# the pages of a buffer in words, and back
def pages.back(+q: U32, +l: {U32.is_lt(q, 65536) == True{} : Bool}) -> {U32.div(U32.mul(q, 16384), 16384) == q : U32}:
  %U321.back(q) : {U32.div(U32.mul(_, 16384), 16384) == _ : U32}
  Gw.div.mul.page(U32.to_nat(q), Bt.u32.lt_most.fits16(q, l))

def ask.old(+x: Maybe<&2, Nat>, +q: U32, +req: U32, +most: U32, +l: {U32.is_lt(q, 65536) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool}) ->
  K.P2({U32.is_le(U32.mul(q, 16384), U32.mul(Sv.Spirv.grown(x, q, req, most), 16384)) == True{} : Bool}, {U32.is_lt(Sv.Spirv.grown(x, q, req, most), 65536) == True{} : Bool}):
  +g = Bt.grown.ge.lt(x, q, req, most, l, hm)
  +g2 = K.p2.snd({U32.is_le(q, Sv.Spirv.grown(x, q, req, most)) == True{} : Bool}, {U32.is_lt(Sv.Spirv.grown(x, q, req, most), 65536) == True{} : Bool}, g)
  (Bt.u32.mul.page.le(q, Sv.Spirv.grown(x, q, req, most), K.p2.fst({U32.is_le(q, Sv.Spirv.grown(x, q, req, most)) == True{} : Bool}, {U32.is_lt(Sv.Spirv.grown(x, q, req, most), 65536) == True{} : Bool}, g), g2), g2)

def ask.control(+q0: U32, +q1: U32, +q2: U32, +ans: U32, +rs: List<&2, Reg>, +req: U32, +rest: List<&2, Cd.Instr>, +gs: Grants(), +pc: U32, +kc: U32, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +two: U32, +alt: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +z0: Pages(m, 0, q0), +z1: Pages(m, 1, q1), +z2: Pages(m, 2, q2), +hs: Held(rs, m), +ho: K.P2({U32.is_le(U32.mul(q0, 16384), U32.mul(Sv.Spirv.grown(Sv.Spirv.answer(gs), q0, req, most), 16384)) == True{} : Bool}, {U32.is_lt(Sv.Spirv.grown(Sv.Spirv.answer(gs), q0, req, most), 65536) == True{} : Bool}),
  h: Bt.BootGrow(c, m, pc, 64, alt, 0, two, 4294967295, 0, Sv.Spirv.grown(Sv.Spirv.answer(gs), q0, req, most), U32.mul(q0, 16384), U32.mul(q1, 16384), U32.mul(q2, 16384), Sp.Streams{gs, xs, qs}, most)) ->
  Moved(State.grow(State{q0, q1, q2, ans, rs}, Buf.control{}, Got(State{q0, q1, q2, ans, rs}, Buf.control{}, req, gs, most)), Sv.Spirv.rest(Maybe<&2, Nat>, gs), U32.add(pc, 4), c, m, two, alt, xs, qs, most):
  (+a0, +l0) = z0
  (_, +l1) = z1
  (_, +l2) = z2
  (+le, +lt) = ho
  (+k, (+m2, (+hk, (+s3, (+s2, (+calm, (+r4, (+r5, (+y0, (+y1, (+y2, (+br, hat)))))))))))) = h
  (k, (m2, (hk, (s3, (s2, ((calm, (r5, (r4, (((y0, lt), ((y1, l1), (y2, l2))), held.grow(rs, m, m2, Sv.Spirv.grown(Sv.Spirv.answer(gs), q0, req, most), U32.mul(q0, 16384), a0, le, br, hs))))), hat))))))

def ask.cells(+q0: U32, +q1: U32, +q2: U32, +ans: U32, +rs: List<&2, Reg>, +req: U32, +rest: List<&2, Cd.Instr>, +gs: Grants(), +pc: U32, +kc: U32, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +two: U32, +alt: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +z0: Pages(m, 0, q0), +z1: Pages(m, 1, q1), +z2: Pages(m, 2, q2), +hs: Held(rs, m), +ho: K.P2({U32.is_le(U32.mul(q1, 16384), U32.mul(Sv.Spirv.grown(Sv.Spirv.answer(gs), q1, req, most), 16384)) == True{} : Bool}, {U32.is_lt(Sv.Spirv.grown(Sv.Spirv.answer(gs), q1, req, most), 65536) == True{} : Bool}),
  h: Bt.BootGrow(c, m, pc, 64, alt, 0, two, 4294967295, 1, Sv.Spirv.grown(Sv.Spirv.answer(gs), q1, req, most), U32.mul(q0, 16384), U32.mul(q1, 16384), U32.mul(q2, 16384), Sp.Streams{gs, xs, qs}, most)) ->
  Moved(State.grow(State{q0, q1, q2, ans, rs}, Buf.cells{}, Got(State{q0, q1, q2, ans, rs}, Buf.cells{}, req, gs, most)), Sv.Spirv.rest(Maybe<&2, Nat>, gs), U32.add(pc, 4), c, m, two, alt, xs, qs, most):
  (+a0, +l0) = z0
  (_, +l1) = z1
  (_, +l2) = z2
  (+le, +lt) = ho
  (+k, (+m2, (+hk, (+s3, (+s2, (+calm, (+r4, (+r5, (+y0, (+y1, (+y2, (+br, hat)))))))))))) = h
  (k, (m2, (hk, (s3, (s2, ((calm, (r5, (r4, (((y0, l0), ((y1, lt), (y2, l2))), held.other(rs, m, m2, 1, Sv.Spirv.grown(Sv.Spirv.answer(gs), q1, req, most), {==}, br, hs))))), hat))))))

def ask.bytes(+q0: U32, +q1: U32, +q2: U32, +ans: U32, +rs: List<&2, Reg>, +req: U32, +rest: List<&2, Cd.Instr>, +gs: Grants(), +pc: U32, +kc: U32, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +two: U32, +alt: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +z0: Pages(m, 0, q0), +z1: Pages(m, 1, q1), +z2: Pages(m, 2, q2), +hs: Held(rs, m), +ho: K.P2({U32.is_le(U32.mul(q2, 16384), U32.mul(Sv.Spirv.grown(Sv.Spirv.answer(gs), q2, req, most), 16384)) == True{} : Bool}, {U32.is_lt(Sv.Spirv.grown(Sv.Spirv.answer(gs), q2, req, most), 65536) == True{} : Bool}),
  h: Bt.BootGrow(c, m, pc, 64, alt, 0, two, 4294967295, 2, Sv.Spirv.grown(Sv.Spirv.answer(gs), q2, req, most), U32.mul(q0, 16384), U32.mul(q1, 16384), U32.mul(q2, 16384), Sp.Streams{gs, xs, qs}, most)) ->
  Moved(State.grow(State{q0, q1, q2, ans, rs}, Buf.bytes{}, Got(State{q0, q1, q2, ans, rs}, Buf.bytes{}, req, gs, most)), Sv.Spirv.rest(Maybe<&2, Nat>, gs), U32.add(pc, 4), c, m, two, alt, xs, qs, most):
  (+a0, +l0) = z0
  (_, +l1) = z1
  (_, +l2) = z2
  (+le, +lt) = ho
  (+k, (+m2, (+hk, (+s3, (+s2, (+calm, (+r4, (+r5, (+y0, (+y1, (+y2, (+br, hat)))))))))))) = h
  (k, (m2, (hk, (s3, (s2, ((calm, (r5, (r4, (((y0, l0), ((y1, l1), (y2, lt))), held.other(rs, m, m2, 2, Sv.Spirv.grown(Sv.Spirv.answer(gs), q2, req, most), {==}, br, hs))))), hat))))))

def ask.goes(s: State, b: Buf, +req: U32, +rest: List<&2, Cd.Instr>, +gs: Grants(), +pc: U32, +kc: U32, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +two: U32, +alt: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hm: {U32.is_lt(most, 65536) == True{} : Bool},
  +calm: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), zs: Sizes(s, m), rs: Held(State.rs(s), m),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Const(Buf.number(b), 0), Cd.Const(req, 0), 0, Cd.Word32.k{4}}, rest}, n, m, pc, kc), hat: Aw.At(c, m, pc, 64, alt, 0, two, 4294967295, gs, xs, qs)) ->
  Moved(State.grow(s, b, Got(s, b, req, gs, most)), Sv.Spirv.rest(Maybe<&2, Nat>, gs), U32.add(pc, 4), c, m, two, alt, xs, qs, most):
  match s b zs rs hbl:
    case State{+q0, +q1, +q2, +ans, +hs} Buf.control{} Tuple{Tuple{+a0, +l0}, Tuple{Tuple{+a1, +l1}, Tuple{+a2, +l2}}} +held bl:
      +ho = ask.old(Sv.Spirv.answer(gs), q0, req, most, l0, hm)
      ask.control(q0, q1, q2, ans, hs, req, rest, gs, pc, kc, c, n, m, two, alt, xs, qs, most, (a0, l0), (a1, l1), (a2, l2), held, ho,
        Bt.boot.grow(c, n, m, pc, kc, 64, alt, 0, two, 4294967295, 0, req, q0, U32.mul(q0, 16384), U32.mul(q0, 16384), U32.mul(q1, 16384), U32.mul(q2, 16384), rest, gs, xs, qs, most, hm, {==}, pages.back(q0, l0), a0, a0, a1, a2,
          K.p2.fst({U32.is_le(U32.mul(q0, 16384), U32.mul(Sv.Spirv.grown(Sv.Spirv.answer(gs), q0, req, most), 16384)) == True{} : Bool}, {U32.is_lt(Sv.Spirv.grown(Sv.Spirv.answer(gs), q0, req, most), 65536) == True{} : Bool}, ho), calm, r5, {==}, bl, hat))
    case State{+q0, +q1, +q2, +ans, +hs} Buf.cells{} Tuple{Tuple{+a0, +l0}, Tuple{Tuple{+a1, +l1}, Tuple{+a2, +l2}}} +held bl:
      +ho = ask.old(Sv.Spirv.answer(gs), q1, req, most, l1, hm)
      ask.cells(q0, q1, q2, ans, hs, req, rest, gs, pc, kc, c, n, m, two, alt, xs, qs, most, (a0, l0), (a1, l1), (a2, l2), held, ho,
        Bt.boot.grow(c, n, m, pc, kc, 64, alt, 0, two, 4294967295, 1, req, q1, U32.mul(q1, 16384), U32.mul(q0, 16384), U32.mul(q1, 16384), U32.mul(q2, 16384), rest, gs, xs, qs, most, hm, {==}, pages.back(q1, l1), a1, a0, a1, a2,
          K.p2.fst({U32.is_le(U32.mul(q1, 16384), U32.mul(Sv.Spirv.grown(Sv.Spirv.answer(gs), q1, req, most), 16384)) == True{} : Bool}, {U32.is_lt(Sv.Spirv.grown(Sv.Spirv.answer(gs), q1, req, most), 65536) == True{} : Bool}, ho), calm, r5, {==}, bl, hat))
    case State{+q0, +q1, +q2, +ans, +hs} Buf.bytes{} Tuple{Tuple{+a0, +l0}, Tuple{Tuple{+a1, +l1}, Tuple{+a2, +l2}}} +held bl:
      +ho = ask.old(Sv.Spirv.answer(gs), q2, req, most, l2, hm)
      ask.bytes(q0, q1, q2, ans, hs, req, rest, gs, pc, kc, c, n, m, two, alt, xs, qs, most, (a0, l0), (a1, l1), (a2, l2), held, ho,
        Bt.boot.grow(c, n, m, pc, kc, 64, alt, 0, two, 4294967295, 2, req, q2, U32.mul(q2, 16384), U32.mul(q0, 16384), U32.mul(q1, 16384), U32.mul(q2, 16384), rest, gs, xs, qs, most, hm, {==}, pages.back(q2, l2), a2, a0, a1, a2,
          K.p2.fst({U32.is_le(U32.mul(q2, 16384), U32.mul(Sv.Spirv.grown(Sv.Spirv.answer(gs), q2, req, most), 16384)) == True{} : Bool}, {U32.is_lt(Sv.Spirv.grown(Sv.Spirv.answer(gs), q2, req, most), 65536) == True{} : Bool}, ho), calm, r5, {==}, bl, hat))

# The end
# -------

def turn.goes(+s: State, +gs: Grants(), +pc: U32, +kc: U32, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +two: U32, +alt: U32, +turn: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hp: Re.Place.at(n, Lk.Fn.turn(), turn), +zs: Sizes(s, m), +rs: Held(State.rs(s), m),
  hbl: Bl.Block(Lines(Nil{}), n, m, pc, kc), wk: Hs.Woke45(c, m, pc, 64, alt, 0, two, 4294967295, State.ans(s), Sp.Streams{gs, xs, qs}, most)) -> Reach(Ended{s, gs}, 3n, c, m, two, alt, turn, xs, qs, most):
  (+k1, (+m2, (+ws, (+left, (+b, (+ts, (hk1, (+lw, (+calm2, (r42, (r52, hup))))))))))) = wk
  +s3 = Bl.same3.low(ws, m, m2, lw)
  hbl2 = Bl.block.same3(Lines(Nil{}), n, m, m2, pc, kc, s3, hbl)
  +x1 = De.Pack(Ma.Op.number(Ma.Op.jump{}), 1, 1, 0)
  hturn = D.none(62, two, pc, 64, alt, 0, 4294967295, 0, turn, x1, 0, x1, 0, m2, False{}, U32.add(turn, 1), alt, 64, 0, 4294967295, 0, x1, 0, alt, m2,
    Bt.jump.turn.ins(two, turn, [Bt.Stop5Instr()], n, m2, pc, kc, 64, hp, hbl2), Ch.jump(two, pc, 64, alt, 0, 4294967295, 0, turn, x1, 0, x1, 0, m2), ({==}, {==}))
  +hat = Aw.going(Sure.Steps(k1, c, most), left, two, pc, 64, alt, 0, 4294967295, m2, U32.add(turn, 1), alt, 64, 0, 4294967295, m2, b, ts, gs, xs, qs, most, hup, hturn)
  (1n+k1, (m2, (K.le.trans(1n+k1, 2n, 3n, hk1, {==}), (s3, (Bf.same2.low(ws, m, m2, lw), ((calm2, (r52, (r42, (sizes.low(s, ws, m, m2, lw, zs), held.low(State.rs(s), ws, m, m2, lw, rs))))),
    %Equal.sym(Md.Cfg, Sure.Steps(1n+k1, c, most), Sure.Step(Sure.Steps(k1, c, most), most), Sp.steps.succ(k1, c, most)) : Aw.At(_, m2, U32.add(turn, 1), alt, 64, 0, two, 4294967295, gs, xs, qs);
    hat))))))

def end.goes(+s: State, +gs: Grants(), +pc: U32, +kc: U32, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +two: U32, +alt: U32, +turn: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hp: Re.Place.at(n, Lk.Fn.turn(), turn), h: Means(s, two, m),
  hbl: Bl.Block(Lines(Nil{}), n, m, pc, kc), hat: Aw.At(c, m, pc, 64, alt, 0, two, 4294967295, gs, xs, qs)) -> Reach(Ended{s, gs}, 3n, c, m, two, alt, turn, xs, qs, most):
  (calm, (r5, (r4, (+zs, +rs)))) = h
  turn.goes(s, gs, pc, kc, c, n, m, two, alt, turn, xs, qs, most, hp, zs, rs, hbl, Hs.wake45(c, m, pc, 64, alt, 0, two, 4294967295, State.ans(s), Sp.Streams{gs, xs, qs}, most, calm, r4, r5, {==}, hat))

# The parts of a run
# ------------------

def reach.after(r: Res, +b1: Nat, +b2: Nat, +k: Nat, +m1: Mm.Buffers, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +two: U32, +alt: U32, +turn: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, hk: L.Le(k, b1), +s3: Bl.Same3(m, m1), +s2: Bf.SameBuf2(m, m1),
  h: Reach(r, b2, Sure.Steps(k, c, most), m1, two, alt, turn, xs, qs, most)) -> Reach(r, Nat.add(b1, b2), c, m, two, alt, turn, xs, qs, most):
  match r h:
    case Oom{} Tuple{+j, Tuple{hj, e}}:
      (Nat.add(k, j), (Bt.le.add(k, b1, j, b2, hk, hj), Hs.stop.after(k, j, c, Oc.Outcome.out_of_memory{}, qs, most, e)))
    case Ended{+s, +gs} Tuple{+j, Tuple{+m2, Tuple{hj, Tuple{t3, Tuple{t2, Tuple{g, hat}}}}}}:
      (Nat.add(k, j), (m2, (Bt.le.add(k, b1, j, b2, hk, hj), (Bf.trans(3, m2, m1, m, t3, s3), (Bf.same2.trans(m, m1, m2, s2, t2), (g,
        %Equal.sym(Md.Cfg, Sure.Steps(Nat.add(k, j), c, most), Sure.Steps(j, Sure.Steps(k, c, most), most), Hs.steps.add(k, j, c, most)) : Aw.At(_, m2, U32.add(turn, 1), alt, 64, 0, two, 4294967295, gs, xs, qs);
        hat))))))

def reach.more(r: Res, +b1: Nat, +b2: Nat, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +two: U32, +alt: U32, +turn: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, le: L.Le(b1, b2), h: Reach(r, b1, c, m, two, alt, turn, xs, qs, most)) -> Reach(r, b2, c, m, two, alt, turn, xs, qs, most):
  match r h:
    case Oom{} Tuple{+j, Tuple{hj, e}}: (j, (K.le.trans(j, b1, b2, hj, le), e))
    case Ended{_, _} Tuple{+j, Tuple{+m2, Tuple{hj, t}}}: (j, (m2, (K.le.trans(j, b1, b2, hj, le), t)))

def bound.ge(ds: List<&2, Do>) -> L.Le(3n, Bound(ds)):
  match ds:
    case Nil{}: {==}
    case Con{_, +rest}: K.le.add(3n, Bound(rest))

# The test
# --------

# j instructions after the next one
def off(+pc: U32, +j: Nat) -> {U32.add(pc, U32.shln(U32.from_nat(1n+j), 2n)) == U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(j), 2n)) : U32}:
  %Equal.sym(U32, U32.shln(U32.from_nat(1n+j), 2n), U32.add(4, U32.shln(U32.from_nat(j), 2n)), La.four.succ(j)) : {U32.add(pc, _) == U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(j), 2n)) : U32}
  Gr.eq([], [pc, U32.shln(U32.from_nat(j), 2n)], Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.k{4}, Gr.G.v{1n}}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.v{1n}}, {==})

def last.two(+k: Nat) -> {U32.sub(U32.inc(U32.from_nat(2n+k)), 2) == U32.from_nat(1n+k) : U32}:
  %Equal.sym(U32, U32.inc(U32.from_nat(2n+k)), U32.from_nat(3n+k), Bt.u32.inc.from(2n+k)) : {U32.sub(_, 2) == U32.from_nat(1n+k) : U32}
  %Equal.sym(U32, U32.from_nat(3n+k), Gr.U(3n+k), N.u32.from(3n+k)) : {U32.sub(_, 2) == U32.from_nat(1n+k) : U32}
  %Equal.sym(U32, U32.from_nat(1n+k), Gr.U(1n+k), N.u32.from(1n+k)) : {U32.sub(Gr.U(3n+k), 2) == _ : U32}
  Gr.eq([k], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{3n}, Li.E.v{0n}}}, Gr.G.k{2}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, {==})

def last.one(+k: Nat) -> {U32.sub(U32.inc(U32.from_nat(2n+k)), 1) == U32.from_nat(2n+k) : U32}:
  %Equal.sym(U32, U32.inc(U32.from_nat(2n+k)), U32.from_nat(3n+k), Bt.u32.inc.from(2n+k)) : {U32.sub(_, 1) == U32.from_nat(2n+k) : U32}
  %Equal.sym(U32, U32.from_nat(3n+k), Gr.U(3n+k), N.u32.from(3n+k)) : {U32.sub(_, 1) == U32.from_nat(2n+k) : U32}
  %Equal.sym(U32, U32.from_nat(2n+k), Gr.U(2n+k), N.u32.from(2n+k)) : {U32.sub(Gr.U(3n+k), 1) == _ : U32}
  Gr.eq([k], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{3n}, Li.E.v{0n}}}, Gr.G.k{1}}, Gr.G.n{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}}, {==})

def Skip(+on: Bool, +k: Nat) -> U32:
  U32.shln(U32.sub(U32.inc(U32.from_nat(2n+k)), Bool.pick(U32, on, 2, 1)), 2n)

def skip.on(+pc: U32, +k: Nat) -> {U32.add(pc, Skip(True{}, k)) == U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(k), 2n)) : U32}:
  %Equal.sym(U32, U32.sub(U32.inc(U32.from_nat(2n+k)), 2), U32.from_nat(1n+k), last.two(k)) : {U32.add(pc, U32.shln(_, 2n)) == U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(k), 2n)) : U32}
  off(pc, k)

def skip.off(+pc: U32, +k: Nat) -> {U32.add(pc, Skip(False{}, k)) == U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(1n+k), 2n)) : U32}:
  %Equal.sym(U32, U32.sub(U32.inc(U32.from_nat(2n+k)), 1), U32.from_nat(2n+k), last.one(k)) : {U32.add(pc, U32.shln(_, 2n)) == U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(1n+k), 2n)) : U32}
  off(pc, 1n+k)

def less.stop(+s: State, +gs: Grants(), +pc: U32, +kc: U32, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +two: U32, +alt: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, h: Means(s, two, m),
  hbl: Bl.Block([Bt.Stop5Instr()], n, m, pc, kc), hat: Aw.At(c, m, pc, 64, alt, 0, two, 4294967295, gs, xs, qs)) -> Bt.BootOom.of(3n, c, qs, most):
  (calm, (r5, _)) = h
  Bt.boot.stop5(c, n, m, pc, kc, 64, alt, 0, two, 4294967295, gs, xs, qs, most, calm, r5, {==}, hbl, hat)

# the answer was less: at the last instructions
def less.end(on: Bool, +rest: List<&2, Do>, +s: State, +gs: Grants(), +pc: U32, +kc: U32, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +two: U32, +alt: U32, +turn: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hp: Re.Place.at(n, Lk.Fn.turn(), turn), h: Means(s, two, m),
  hbl: Bl.Block(Lines(rest), n, m, U32.add(pc, 4), kc), hat: Aw.At(c, m, U32.add(pc, Skip(on, Len(rest))), 64, alt, 0, two, 4294967295, gs, xs, qs)) -> Reach(Bool.pick(Res, on, Ended{s, gs}, Oom{}), 3n, c, m, two, alt, turn, xs, qs, most):
  match on hat:
    case True{} at:
      Bt.block.drop.cps(Reach(Ended{s, gs}, 3n, c, m, two, alt, turn, xs, qs, most), Len(rest), Lines(rest), n, m, U32.add(pc, 4), kc, hbl, +kc2 => b =>
        end.goes(s, gs, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Len(rest)), 2n)), kc2, c, n, m, two, alt, turn, xs, qs, most, hp, h,
          (%lines.jump(rest) : Bl.Block(_, n, m, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Len(rest)), 2n)), kc2); b),
          (%skip.on(pc, Len(rest)) : Aw.At(c, m, _, 64, alt, 0, two, 4294967295, gs, xs, qs); at)))
    case False{} at:
      Bt.block.drop.cps(Bt.BootOom.of(3n, c, qs, most), 1n+Len(rest), Lines(rest), n, m, U32.add(pc, 4), kc, hbl, +kc2 => b =>
        less.stop(s, gs, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(1n+Len(rest)), 2n)), kc2, c, n, m, two, alt, xs, qs, most, h,
          (%lines.stop(rest) : Bl.Block(_, n, m, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(1n+Len(rest)), 2n)), kc2); b),
          (%skip.off(pc, Len(rest)) : Aw.At(c, m, _, 64, alt, 0, two, 4294967295, gs, xs, qs); at)))

# The line
# --------

def Goes(+ds: List<&2, Do>, +n: Re.Nums, +two: U32, +alt: U32, +turn: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32) -> Type:
  @+s: State -> @+gs: Grants() -> @+c: Md.Cfg -> @+m: Mm.Buffers -> @+pc: U32 -> @+kc: U32 -> Means(s, two, m) -> Bl.Block(Lines(ds), n, m, pc, kc) -> Aw.At(c, m, pc, 64, alt, 0, two, 4294967295, gs, xs, qs) ->
    Reach(Run(ds, n, most, s, gs), Bound(ds), c, m, two, alt, turn, xs, qs, most)

def moved.goes(+rest: List<&2, Do>, +s: State, +gs: Grants(), +pc: U32, +kc: U32, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +two: U32, +alt: U32, +turn: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, hbl: Bl.Block(Lines(rest), n, m, U32.add(pc, 4), kc),
  h: Moved(s, gs, U32.add(pc, 4), c, m, two, alt, xs, qs, most), go: Goes(rest, n, two, alt, turn, xs, qs, most)) -> Reach(Run(rest, n, most, s, gs), 3n+Bound(rest), c, m, two, alt, turn, xs, qs, most):
  (+k, (+m2, (hk, (+s3, (+s2, (g, hat)))))) = h
  reach.after(Run(rest, n, most, s, gs), 3n, Bound(rest), k, m2, c, n, m, two, alt, turn, xs, qs, most, hk, s3, s2,
    go(s)(gs)(Sure.Steps(k, c, most))(m2)(U32.add(pc, 4))(kc)(g)(Bl.block.same3(Lines(rest), n, m, m2, U32.add(pc, 4), kc, s3, hbl))(hat))

def less.pick(b: Bool, +on: Bool, +rest: List<&2, Do>, +s: State, +gs: Grants(), +pc: U32, +kc: U32, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +two: U32, +alt: U32, +turn: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hp: Re.Place.at(n, Lk.Fn.turn(), turn), h: Means(s, two, m),
  hbl: Bl.Block(Lines(rest), n, m, U32.add(pc, 4), kc), hat: Aw.At(c, m, Bool.pick(U32, b, U32.add(pc, Skip(on, Len(rest))), U32.add(pc, 4)), 64, alt, 0, two, 4294967295, gs, xs, qs), go: Goes(rest, n, two, alt, turn, xs, qs, most)) ->
  Reach(Bool.pick(Res, b, Bool.pick(Res, on, Ended{s, gs}, Oom{}), Run(rest, n, most, s, gs)), Bound(rest), c, m, two, alt, turn, xs, qs, most):
  match b hat:
    case True{} at: reach.more(Bool.pick(Res, on, Ended{s, gs}, Oom{}), 3n, Bound(rest), c, n, m, two, alt, turn, xs, qs, most, bound.ge(rest), less.end(on, rest, s, gs, pc, kc, c, n, m, two, alt, turn, xs, qs, most, hp, h, hbl, at))
    case False{} at: go(s)(gs)(c)(m)(U32.add(pc, 4))(kc)(h)(hbl)(at)

def less.goes(+k: U32, +on: Bool, +rest: List<&2, Do>, +s: State, +gs: Grants(), +pc: U32, +kc: U32, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +two: U32, +alt: U32, +turn: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hp: Re.Place.at(n, Lk.Fn.turn(), turn), +zs: Sizes(s, m), +rs: Held(State.rs(s), m), +hbl: Bl.Block(Lines(rest), n, m, U32.add(pc, 4), kc),
  t: Sigma<&2, &2, Nat, j => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    K.P2(L.Le(j, 2n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 4, State.ans(s)), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.At(Sure.Steps(j, c, most), m2, Bool.pick(U32, U32.is_lt(State.ans(s), k), U32.add(pc, Skip(on, Len(rest))), U32.add(pc, 4)), 64, alt, 0, two, 4294967295, gs, xs, qs))))))>>>, go: Goes(rest, n, two, alt, turn, xs, qs, most)) ->
  Reach(Bool.pick(Res, U32.is_lt(State.ans(s), k), Bool.pick(Res, on, Ended{s, gs}, Oom{}), Run(rest, n, most, s, gs)), 3n+Bound(rest), c, m, two, alt, turn, xs, qs, most):
  (+j, (+m2, (+ws, (+hj, (+lw, (calm, (r4, (r5, hat)))))))) = t
  +s3 = Bl.same3.low(ws, m, m2, lw)
  reach.after(Bool.pick(Res, U32.is_lt(State.ans(s), k), Bool.pick(Res, on, Ended{s, gs}, Oom{}), Run(rest, n, most, s, gs)), 3n, Bound(rest), j, m2, c, n, m, two, alt, turn, xs, qs, most, le3(j, hj), s3, Bf.same2.low(ws, m, m2, lw),
    less.pick(U32.is_lt(State.ans(s), k), on, rest, s, gs, pc, kc, Sure.Steps(j, c, most), n, m2, two, alt, turn, xs, qs, most, hp, (calm, (r5, (r4, (sizes.low(s, ws, m, m2, lw, zs), held.low(State.rs(s), ws, m, m2, lw, rs))))),
      Bl.block.same3(Lines(rest), n, m, m2, U32.add(pc, 4), kc, s3, hbl), hat, go))

def one.ask(+rest: List<&2, Do>, +b: Buf, +req: U32, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +two: U32, +alt: U32, +turn: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +hp: Re.Place.at(n, Lk.Fn.turn(), turn), good: Good(Con{Do.ask{b, req}, rest}, two), +s: State, +gs: Grants(), +pc: U32, +kc: U32, h: Means(s, two, m), +hbl: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Const(Buf.number(b), 0), Cd.Const(req, 0), 0, Cd.Word32.k{4}}, Lines(rest)}, n, m, pc, kc), hat: Aw.At(c, m, pc, 64, alt, 0, two, 4294967295, gs, xs, qs),
  go: Goes(rest, n, two, alt, turn, xs, qs, most)) -> Reach(Run(Con{Do.ask{b, req}, rest}, n, most, s, gs), 3n+Bound(rest), c, m, two, alt, turn, xs, qs, most):
  (+calm, (r5, (r4, (zs, rs)))) = h
  Bt.block.step.cps(Reach(Run(Con{Do.ask{b, req}, rest}, n, most, s, gs), 3n+Bound(rest), c, m, two, alt, turn, xs, qs, most), Cd.Instr{Ma.Op.host{}, Cd.Const(Buf.number(b), 0), Cd.Const(req, 0), 0, Cd.Word32.k{4}}, Lines(rest), n, m, pc, kc, hbl, +kc2 => +b2 =>
    moved.goes(rest, State.grow(s, b, Got(s, b, req, gs, most)), Sv.Spirv.rest(Maybe<&2, Nat>, gs), pc, kc2, c, n, m, two, alt, turn, xs, qs, most, b2,
      ask.goes(s, b, req, Lines(rest), gs, pc, kc, c, n, m, two, alt, xs, qs, most, hm, calm, r5, zs, rs, hbl, hat), go))

def one.less(+rest: List<&2, Do>, +k: U32, +on: Bool, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +two: U32, +alt: U32, +turn: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hq: {Sure.is.none(qs) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +hp: Re.Place.at(n, Lk.Fn.turn(), turn), good: Good(Con{Do.less{k, on}, rest}, two), +s: State, +gs: Grants(), +pc: U32, +kc: U32, h: Means(s, two, m), +hbl: Bl.Block(Con{Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(k, 0), 0, Cd.Word32.k{Skip(on, Len(rest))}}, Lines(rest)}, n, m, pc, kc), hat: Aw.At(c, m, pc, 64, alt, 0, two, 4294967295, gs, xs, qs),
  go: Goes(rest, n, two, alt, turn, xs, qs, most)) -> Reach(Run(Con{Do.less{k, on}, rest}, n, most, s, gs), 3n+Bound(rest), c, m, two, alt, turn, xs, qs, most):
  (+calm, (r5, (r4, (zs, rs)))) = h
  Bt.block.step.cps(Reach(Run(Con{Do.less{k, on}, rest}, n, most, s, gs), 3n+Bound(rest), c, m, two, alt, turn, xs, qs, most), Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(k, 0), 0, Cd.Word32.k{Skip(on, Len(rest))}}, Lines(rest), n, m, pc, kc, hbl, +kc2 => +b =>
    less.goes(k, on, rest, s, gs, pc, kc2, c, n, m, two, alt, turn, xs, qs, most, hp, zs, rs, b,
      Bt.boot.test.no_lt(c, n, m, pc, kc, 64, alt, 0, two, 4294967295, State.ans(s), k, Skip(on, Len(rest)), Lines(rest), gs, xs, qs, most, hq, calm, r4, r5, {==}, hbl, hat), go))

def good.fits(+two: U32, +i: Nat, g: Bt.Slot.good(two, i)) -> {N.fits(Nms.n31(), i) == True{} : Bool}:
  (f, _) = g
  f

def free.fits(+two: U32, +i: Nat, g: Bt.Slot.free(two, i)) -> {N.fits(Nms.n31(), i) == True{} : Bool}:
  (f, _) = g
  f

def one.set(+rest: List<&2, Do>, +i: Nat, +x: Cd.Ref, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +two: U32, +alt: U32, +turn: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +hp: Re.Place.at(n, Lk.Fn.turn(), turn), good: Good(Con{Do.set{i, x}, rest}, two), +s: State, +gs: Grants(), +pc: U32, +kc: U32, h: Means(s, two, m), +hbl: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, Lines(rest)}, n, m, pc, kc), hat: Aw.At(c, m, pc, 64, alt, 0, two, 4294967295, gs, xs, qs),
  go: Goes(rest, n, two, alt, turn, xs, qs, most)) -> Reach(Run(Con{Do.set{i, x}, rest}, n, most, s, gs), 3n+Bound(rest), c, m, two, alt, turn, xs, qs, most):
  ((+gi, (+g, ok)), _) = good
  (+calm, (r5, (r4, (zs, rs)))) = h
  Bt.block.step.cps(Reach(Run(Con{Do.set{i, x}, rest}, n, most, s, gs), 3n+Bound(rest), c, m, two, alt, turn, xs, qs, most), Cd.Instr{Ma.Op.set{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, Lines(rest), n, m, pc, kc, hbl, +kc2 => +b =>
    moved.goes(rest, State.put(s, i, Re.Lo(n, x), Re.Hi(n, x)), gs, pc, kc2, c, n, m, two, alt, turn, xs, qs, most, b,
      set.goes(x, s, i, Lines(rest), gs, pc, kc, c, n, m, two, alt, xs, qs, most, gi, g, ok, free.fits(two, i, g), calm, r5, r4, zs, rs, hbl, hat), go))

def one.said(+rest: List<&2, Do>, +i: Nat, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +two: U32, +alt: U32, +turn: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hq: {Sure.is.none(qs) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +hp: Re.Place.at(n, Lk.Fn.turn(), turn), good: Good(Con{Do.said{i}, rest}, two), +s: State, +gs: Grants(), +pc: U32, +kc: U32, h: Means(s, two, m), +hbl: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, Lines(rest)}, n, m, pc, kc), hat: Aw.At(c, m, pc, 64, alt, 0, two, 4294967295, gs, xs, qs),
  go: Goes(rest, n, two, alt, turn, xs, qs, most)) -> Reach(Run(Con{Do.said{i}, rest}, n, most, s, gs), 3n+Bound(rest), c, m, two, alt, turn, xs, qs, most):
  ((+gi, +g), _) = good
  (+calm, (r5, (r4, (zs, rs)))) = h
  Bt.block.step.cps(Reach(Run(Con{Do.said{i}, rest}, n, most, s, gs), 3n+Bound(rest), c, m, two, alt, turn, xs, qs, most), Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, Lines(rest), n, m, pc, kc, hbl, +kc2 => +b =>
    moved.goes(rest, State.put(s, i, State.ans(s), 0), gs, pc, kc2, c, n, m, two, alt, turn, xs, qs, most, b,
      said.goes(s, i, Lines(rest), gs, pc, kc, c, n, m, two, alt, xs, qs, most, hq, gi, g, good.fits(two, i, g), calm, r5, r4, zs, rs, hbl, hat), go))

# LAW: the machine does what the line says
def goes(ds: List<&2, Do>, +n: Re.Nums, +two: U32, +alt: U32, +turn: U32, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hq: {Sure.is.none(qs) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +hp: Re.Place.at(n, Lk.Fn.turn(), turn), good: Good(ds, two)) -> Goes(ds, n, two, alt, turn, xs, qs, most):
  match ds good:
    case Nil{} _: +s => +gs => +c => +m => +pc => +kc => h => +b => at => end.goes(s, gs, pc, kc, c, n, m, two, alt, turn, xs, qs, most, hp, h, b, at)
    case Con{Do.ask{+b0, +req}, +rest} +g: +s => +gs => +c => +m => +pc => +kc => h => +b => at => one.ask(rest, b0, req, c, n, m, two, alt, turn, xs, qs, most, hm, hp, g, s, gs, pc, kc, h, b, at, goes(rest, n, two, alt, turn, xs, qs, most, hq, hm, hp, g))
    case Con{Do.less{+k, +on}, +rest} +g: +s => +gs => +c => +m => +pc => +kc => h => +b => at => one.less(rest, k, on, c, n, m, two, alt, turn, xs, qs, most, hq, hm, hp, g, s, gs, pc, kc, h, b, at, goes(rest, n, two, alt, turn, xs, qs, most, hq, hm, hp, g))
    case Con{Do.set{+i, +x}, +rest} Tuple{+a, +t}: +s => +gs => +c => +m => +pc => +kc => h => +b => at => one.set(rest, i, x, c, n, m, two, alt, turn, xs, qs, most, hm, hp, (a, t), s, gs, pc, kc, h, b, at, goes(rest, n, two, alt, turn, xs, qs, most, hq, hm, hp, t))
    case Con{Do.said{+i}, +rest} Tuple{+a, +t}: +s => +gs => +c => +m => +pc => +kc => h => +b => at => one.said(rest, i, c, n, m, two, alt, turn, xs, qs, most, hq, hm, hp, (a, t), s, gs, pc, kc, h, b, at, goes(rest, n, two, alt, turn, xs, qs, most, hq, hm, hp, t))
