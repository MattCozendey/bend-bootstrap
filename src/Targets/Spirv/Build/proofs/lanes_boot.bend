import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/order.bend as Ow
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/order.bend as Od
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../tuning.bend as Tune
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/lane.bend as L
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as Gr
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Sure
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../../../Shared/proofs/nat.bend as Na
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Link/proofs/host_step.bend as Hs
import ../../../shared/outcome.bend as Oc
import ../../Link/proofs/decode.bend as De
import ../../Link/proofs/layout.bend as La
import ../../Link/proofs/buffers.bend as Bf
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/head.bend as Hd
import ../../Link/proofs/state.bend as St
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/step.bend as Sp
import ../../Link/proofs/boot.bend as Bt
import ./lanes_slice_pages.bend as Sp1
import ../../Link/proofs/boot_line.bend as Ln
import ../group.bend as Bg

# The start of a program of the compiler for lanes
# ================================================
#
# Boot.out of ../group.bend is a line of steps. So the machine that starts it is out of memory, or it is at the first turn with the memory that ../../Link/proofs/boot.bend says, and More:
# the registers for the collector, and in the word 52 whether control has the slices of all lanes.

def Regs() -> List<&2, Nt.Wd>:
  Rp.Start.regs(~Tune.layout())

def Pages() -> U32:
  U32.from_nat(Rt.Layout.pages(Bg.Layout()))

# the words ws in the registers from i on
def Fill(ws: List<&2, Nt.Wd>, +i: Nat, r: List<&2, Ln.Do>) -> List<&2, Ln.Do>:
  match ws:
    case Nil{}: r
    case Con{w, rest}: Con{Ln.Do.set{i, Cd.Wd.ref(w)}, Fill(rest, 1n+i, r)}

def First() -> Nt.Wd:
  Nt.Wd.adr{Rt.Layout.start(Bg.Layout())}

def Old() -> Nt.Wd:
  Nt.Wd.adr{Rt.Layout.old(Bg.Layout())}

def Lim() -> Nt.Wd:
  Nt.Wd.adr{Rt.Layout.lim(Bg.Layout())}

# the pages of the slices. on: whether the program goes on without them
def Slices(+on: Bool, +n: U32, +all: U32, forks: Bool) -> List<&2, Ln.Do>:
  Bool.pick(List<&2, Ln.Do>, forks, [Ln.Do.ask{Ln.Buf.control{}, U32.sub(all, n)}, Ln.Do.less{all, on}, Ln.Do.set{26n, Cd.Const(1, 0)}], Nil{})

def Words(+on: Bool, +n: U32, +all: U32, +forks: Bool) -> List<&2, Ln.Do>:
  Fill(Regs(), 8n, Fill([First(), Old()], 20n, Fill([Lim()], 25n, Fill([First(), Old()], 27n, Slices(on, n, all, forks)))))

def Bytes(+on: Bool, +n: U32, +all: U32, +forks: Bool) -> List<&2, Ln.Do>:
  Con{Ln.Do.ask{Ln.Buf.bytes{}, 1}, Con{Ln.Do.less{1, False{}}, Con{Ln.Do.set{18n, Cd.Const(1, 0)}, Con{Ln.Do.said{19n}, Words(on, n, all, forks)}}}}

def Cells(+on: Bool, +n: U32, +all: U32, +forks: Bool) -> List<&2, Ln.Do>:
  Con{Ln.Do.ask{Ln.Buf.cells{}, Pages()}, Con{Ln.Do.less{Pages(), False{}}, Con{Ln.Do.set{16n, Cd.Const(Pages(), 0)}, Con{Ln.Do.said{17n}, Bytes(on, n, all, forks)}}}}

def Steps(+on: Bool, +n: U32, +all: U32, +forks: Bool) -> List<&2, Ln.Do>:
  Bool.pick(List<&2, Ln.Do>, U32.is_lt(1, n), Con{Ln.Do.ask{Ln.Buf.control{}, U32.sub(n, 1)}, Con{Ln.Do.less{n, False{}}, Cells(on, n, all, forks)}}, Cells(on, n, all, forks))

# whether the start goes on when the host refuses the pages of the slices
def On() -> Bool:
  True{}

# LAW: the start is these steps
def boot.is.of(b: Bool, +n: U32, +all: U32, forks: Bool) ->
  {Bool.pick(Cd.Out, b, Lk.Pages.ask(0, U32.sub(n, 1), n, Ln.Line(Cells(On(), n, all, forks))), Ln.Line(Cells(On(), n, all, forks))) ==
    Ln.Line(Bool.pick(List<&2, Ln.Do>, b, Con{Ln.Do.ask{Ln.Buf.control{}, U32.sub(n, 1)}, Con{Ln.Do.less{n, False{}}, Cells(On(), n, all, forks)}}, Cells(On(), n, all, forks))) : Cd.Out}:
  match b:
    case True{}: {==}
    case False{}: {==}

def boot.cells(+n: U32, +all: U32, forks: Bool) -> {Bg.Boot.out(n, all, forks) == Bool.pick(Cd.Out, U32.is_lt(1, n), Lk.Pages.ask(0, U32.sub(n, 1), n, Ln.Line(Cells(On(), n, all, forks))), Ln.Line(Cells(On(), n, all, forks))) : Cd.Out}:
  match forks:
    case True{}: {==}
    case False{}: {==}

def boot.is(+n: U32, +all: U32, +forks: Bool) -> {Bg.Boot.out(n, all, forks) == Ln.Line(Steps(On(), n, all, forks)) : Cd.Out}:
  Equal.trans(Cd.Out, Bg.Boot.out(n, all, forks), Bool.pick(Cd.Out, U32.is_lt(1, n), Lk.Pages.ask(0, U32.sub(n, 1), n, Ln.Line(Cells(On(), n, all, forks))), Ln.Line(Cells(On(), n, all, forks))), Ln.Line(Steps(On(), n, all, forks)),
    boot.cells(n, all, forks), boot.is.of(U32.is_lt(1, n), n, all, forks))

# What is there at the first turn
# -------------------------------

# the start and the bound of the first space, then no gaps and two words that are still 0
def Firsts() -> List<&2, Nt.Wd>:
  [First(), Old(), Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.num{0n}]

def firsts.ok(+nn: Re.Nums, h: Bt.AllOk([First(), Old()], nn)) -> Bt.AllOk(Firsts(), nn):
  (a, (b, _)) = h
  (a, (b, (({==}, Unit{}), (({==}, Unit{}), (({==}, Unit{}), Unit{})))))

# the word 52: 1 when control has at least all pages, else 0
def Wide(+m: Mm.Buffers, +all: U32) -> Data:
  Either<&2, &2, W.Holds(m, 0, St.At(26n), 0, 0), K.P2(W.Holds(m, 0, St.At(26n), 1, 0), Sigma<&2, &2, U32, q => K.P2({W.Size(m, 0) == Some{U32.mul(q, 16384)} : Maybe<&2, U32>}, {U32.is_le(all, q) == True{} : Bool})>)>

def More(+n: Re.Nums, +m: Mm.Buffers, +all: U32) -> Data:
  K.P2(St.Words(Firsts(), n, m, 0, 20n), K.P2(St.Words([Lim()], n, m, 0, 25n), K.P2(St.Words([First(), Old()], n, m, 0, 27n), Wide(m, all))))

# as BootDone.at of ../../Link/proofs/boot.bend, with More
def Done(+bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +turn: U32, +max: Nat, +oks: List<&2, Bool>, +all: U32, -c: Md.Cfg, +m: Mm.Buffers, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32, -gs: Ln.Grants()) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(K.P2(L.Le(k, bound), K.P2(Bl.Same3(m, m2), K.P2(Bf.SameBuf2(m, m2), K.P2(Bt.SizeMost(m2, 1, most), K.P2(Bt.SizeMost(m2, 2, most), K.P2(Ov.Reads(m2, 0, 5, 0),
      K.P2(Sp.Inv(n, top, two, Bt.Boot.state.of(Regs(), max, oks), Nil{}, Nil{}, True{}, m2),
        Aw.At(Sure.Steps(k, c, most), m2, U32.add(turn, 1), U32.from_nat(Fr.Fp(0n, top, True{})), U32.from_nat(Fr.Alt(0n, top, True{})), 0, two, 4294967295, gs, xs, qs)))))))), More(n, m2, all))>>

# r: what the steps say of the grants
def Is.oom(r: Ln.Res) -> Data:
  match r:
    case Ln.Oom{}: Unit
    case Ln.Ended{_, _}: Empty

def Said(r: Ln.Res, +gs: Ln.Grants(), +most: U32) -> Data:
  match r:
    case Ln.Oom{}: Empty
    case Ln.Ended{_, +hs}: K.P2({hs == gs : Ln.Grants()}, {U32.is_le(Pages(), most) == True{} : Bool})

def Run0(+forks: Bool, +nn: Re.Nums, +top: Nat, +all: U32, +most: U32, +gs: Ln.Grants()) -> Ln.Res:
  Ln.Run(Steps(On(), Bg.Slice.pages(U32.from_nat(top)), all, forks), nn, most, Ln.State{1, 0, 0, 0, [Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]}, gs)

def Ends(+r: Ln.Res, +n: Re.Nums, +top: Nat, +two: U32, +turn: U32, +max: Nat, +oks: List<&2, Bool>, +all: U32, -c: Md.Cfg, +m: Mm.Buffers, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  Either<&2, &2, K.P2(Bt.BootOom.of(90n, c, qs, most), Is.oom(r)), Sigma<&2, &2, Ln.Grants(), gs => K.P2(Said(r, gs, most), Done(90n, n, top, two, turn, max, oks, all, c, m, xs, qs, most, gs))>>

# The pages and the registers after the line
# ------------------------------------------

def Find(rs: List<&2, Ln.Reg>, +i: Nat) -> Maybe<&2, Ln.Reg>:
  match rs:
    case Nil{}: None{}
    case Con{Ln.Reg{+j, +lo, +hi}, rest}: Bool.pick(Maybe<&2, Ln.Reg>, Nat.is_eq(j, i), Some{Ln.Reg{j, lo, hi}}, Find(rest, i))

def Stays(r: Ln.Reg, +m: Mm.Buffers) -> Data:
  match r:
    case Ln.Reg{+i, +lo, +hi}: W.Holds(m, 0, St.At(i), lo, hi)

def held.find.pick(b: Bool, +j: Nat, +lo: U32, +hi: U32, +rest: Maybe<&2, Ln.Reg>, +r: Ln.Reg, +m: Mm.Buffers, x: W.Holds(m, 0, St.At(j), lo, hi), t: {rest == Some{r} : Maybe<&2, Ln.Reg>} -> Stays(r, m), e: {Bool.pick(Maybe<&2, Ln.Reg>, b, Some{Ln.Reg{j, lo, hi}}, rest) == Some{r} : Maybe<&2, Ln.Reg>}) -> Stays(r, m):
  match b e:
    case True{} f: (%K.some.inj(Ln.Reg, Ln.Reg{j, lo, hi}, r, f) : Stays(_, m); x)
    case False{} f: t(f)

def held.find(rs: List<&2, Ln.Reg>, +i: Nat, +r: Ln.Reg, +m: Mm.Buffers, h: Ln.Held(rs, m), e: {Find(rs, i) == Some{r} : Maybe<&2, Ln.Reg>}) -> Stays(r, m):
  match rs h:
    case Nil{} _: K.none.some(Ln.Reg, Stays(r, m), r, e)
    case Con{Ln.Reg{+j, +lo, +hi}, +rest} Tuple{Tuple{_, Tuple{_, x}}, t}:
      held.find.pick(Nat.is_eq(j, i), j, lo, hi, Find(rest, i), r, m, x, f => held.find(rest, i, r, m, t, f), e)

def Of(+nn: Re.Nums, +i: Nat, +w: Nt.Wd) -> Ln.Reg:
  Ln.Reg{i, Re.Lo(nn, Cd.Wd.ref(w)), Re.Hi(nn, Cd.Wd.ref(w))}

def Const(+nn: Re.Nums, +i: Nat, +x: U32) -> Ln.Reg:
  Ln.Reg{i, Re.Lo(nn, Cd.Const(x, 0)), Re.Hi(nn, Cd.Const(x, 0))}

def Has(+rs: List<&2, Ln.Reg>, +i: Nat, +r: Ln.Reg) -> Data:
  {Find(rs, i) == Some{r} : Maybe<&2, Ln.Reg>}

def Filled(ws: List<&2, Nt.Wd>, +i: Nat, +nn: Re.Nums, +rs: List<&2, Ln.Reg>) -> Data:
  match ws:
    case Nil{}: Unit
    case Con{w, rest}: K.P2(Has(rs, i, Of(nn, i, w)), Filled(rest, 1n+i, nn, rs))

# what the registers have when the cells have q1 pages, the bytes q2, and control q0
def Knows(+nn: Re.Nums, +all: U32, +q0: U32, +q1: U32, +q2: U32, +rs: List<&2, Ln.Reg>) -> Data:
  K.P2(K.P2(Has(rs, 16n, Const(nn, 16n, Pages())), K.P2(Has(rs, 17n, Ln.Reg{17n, q1, 0}), K.P2(Has(rs, 18n, Const(nn, 18n, 1)), Has(rs, 19n, Ln.Reg{19n, q2, 0})))),
    K.P2(Filled(Regs(), 8n, nn, rs), K.P2(Filled(Firsts(), 20n, nn, rs), K.P2(Filled([Lim()], 25n, nn, rs), K.P2(Filled([First(), Old()], 27n, nn, rs),
      Either<&2, &2, Has(rs, 26n, Ln.Reg{26n, 0, 0}), K.P2(Has(rs, 26n, Const(nn, 26n, 1)), {U32.is_le(all, q0) == True{} : Bool})>)))))

def Fine(+nn: Re.Nums, +n: U32, +all: U32, +most: U32, s: Ln.State) -> Data:
  match s:
    case Ln.State{+q0, +q1, +q2, _, +rs}:
      K.P2(K.P2({U32.is_le(n, q0) == True{} : Bool}, K.P2({U32.is_le(Pages(), q1) == True{} : Bool}, K.P2({U32.is_le(1, q2) == True{} : Bool}, K.P2({U32.is_le(q1, most) == True{} : Bool}, {U32.is_le(q2, most) == True{} : Bool})))), Knows(nn, all, q0, q1, q2, rs))

def Facts(+nn: Re.Nums, +n: U32, +all: U32, +most: U32, r: Ln.Res) -> Data:
  match r:
    case Ln.Oom{}: Unit
    case Ln.Ended{s, _}: Fine(nn, n, all, most, s)

def pick(-P: Ln.Res -> Data, b: Bool, -x: Ln.Res, -y: Ln.Res, hx: P(x), hy: {b == False{} : Bool} -> P(y)) -> P(Bool.pick(Ln.Res, b, x, y)):
  match b:
    case True{}: hx
    case False{}: hy({==})

# The line does this
# ------------------

def nothing(+most: U32) -> {U32.is_le(0, most) == True{} : Bool}:
  Bt.u32.le.of.nat(0, most, K.le.add(0n, U32.to_nat(most)))

def slices.refused(on: Bool, +nn: Re.Nums, +most: U32, +n: U32, +all: U32, +s: Ln.State, +gs: Ln.Grants(), h: Fine(nn, n, all, most, s)) -> Facts(nn, n, all, most, Bool.pick(Ln.Res, on, Ln.Ended{s, gs}, Ln.Oom{})):
  match on:
    case True{}: h
    case False{}: Unit{}

# the state after the registers are set
def Known(+nn: Re.Nums, +q0: U32, +q1: U32, +q2: U32, +a: U32) -> Ln.State:
  Ln.State{q0, q1, q2, a, [Of(nn, 28n, Old()), Of(nn, 27n, First()), Of(nn, 25n, Lim()), Of(nn, 21n, Old()), Of(nn, 20n, First()), Of(nn, 15n, Nt.Wd.nil{}), Of(nn, 14n, Nt.Wd.adr{Nat.mul(Rt.Start.pages(~Tune.layout()), Nt.Page.words())}), Of(nn, 13n, Nt.Wd.adr{Nat.add(Rt.Old.slack(~Tune.layout()), Rt.Old.start(~Tune.layout()))}), Of(nn, 12n, Nt.Wd.adr{Rt.Old.start(~Tune.layout())}), Of(nn, 11n, Nt.Wd.adr{Nat.add(Rt.Old.slack(~Tune.layout()), Rt.Old.start(~Tune.layout()))}), Of(nn, 10n, Nt.Wd.adr{Rt.Old.start(~Tune.layout())}), Of(nn, 9n, Nt.Wd.adr{Rt.Nursery.lim(~Tune.layout())}), Of(nn, 8n, Nt.Wd.adr{Rt.Nursery.start(~Tune.layout())}),
    Ln.Reg{19n, q2, 0}, Const(nn, 18n, 1), Ln.Reg{17n, q1, 0}, Const(nn, 16n, Pages()), Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]}

def Kept(+n: U32, +most: U32, +q0: U32, +q1: U32, +q2: U32) -> Data:
  K.P2({U32.is_le(n, q0) == True{} : Bool}, K.P2({U32.is_le(Pages(), q1) == True{} : Bool}, K.P2({U32.is_le(1, q2) == True{} : Bool}, K.P2({U32.is_le(q1, most) == True{} : Bool}, {U32.is_le(q2, most) == True{} : Bool}))))

def zero.some(nn: Re.Nums, +i: Nat) -> {Some{Ln.Reg{i, 0, 0}} == Some{Of(nn, i, Nt.Wd.num{0n})} : Maybe<&2, Ln.Reg>}:
  match nn:
    case Re.Nums{_, _, _}: {==}

def known.fine(+nn: Re.Nums, +n: U32, +all: U32, +most: U32, +q0: U32, +q1: U32, +q2: U32, +a: U32, h: Kept(n, most, q0, q1, q2)) -> Fine(nn, n, all, most, Known(nn, q0, q1, q2, a)):
  (h, (({==}, ({==}, ({==}, {==}))), (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))), (({==}, ({==}, (zero.some(nn, 22n), (zero.some(nn, 23n), (zero.some(nn, 24n), Unit{}))))), (({==}, Unit{}), (({==}, ({==}, Unit{})), Inl{{==}}))))))

def known.wide(+nn: Re.Nums, +n: U32, +all: U32, +most: U32, +q0: U32, +q1: U32, +q2: U32, +a: U32, h: Kept(n, most, q0, q1, q2), g: {U32.is_le(all, q0) == True{} : Bool}) ->
  Fine(nn, n, all, most, Ln.State.put(Known(nn, q0, q1, q2, a), 26n, Re.Lo(nn, Cd.Const(1, 0)), Re.Hi(nn, Cd.Const(1, 0)))):
  (h, (({==}, ({==}, ({==}, {==}))), (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))), (({==}, ({==}, (zero.some(nn, 22n), (zero.some(nn, 23n), (zero.some(nn, 24n), Unit{}))))), (({==}, Unit{}), (({==}, ({==}, Unit{})), Inr{({==}, g)}))))))

def kept.more(+n: U32, +most: U32, +q0: U32, +q1: U32, +q2: U32, +x: Maybe<&2, Nat>, +req: U32, +l: {U32.is_lt(q0, 65536) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, h: Kept(n, most, q0, q1, q2)) -> Kept(n, most, Sv.Spirv.grown(x, q0, req, most), q1, q2):
  (g, t) = h
  (Od.le.trans(n, q0, Sv.Spirv.grown(x, q0, req, most), g, K.p2.fst({U32.is_le(q0, Sv.Spirv.grown(x, q0, req, most)) == True{} : Bool}, {U32.is_lt(Sv.Spirv.grown(x, q0, req, most), 65536) == True{} : Bool}, Bt.grown.ge.lt(x, q0, req, most, l, hm))), t)

def slices.facts(forks: Bool, +on: Bool, +nn: Re.Nums, +most: U32, +n: U32, +all: U32, +q0: U32, +q1: U32, +q2: U32, +a: U32, +gs: Ln.Grants(), +l: {U32.is_lt(q0, 65536) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +h: Kept(n, most, q0, q1, q2)) ->
  Facts(nn, n, all, most, Ln.Run(Slices(on, n, all, forks), nn, most, Known(nn, q0, q1, q2, a), gs)):
  match forks:
    case False{}: known.fine(nn, n, all, most, q0, q1, q2, a, h)
    case True{}:
      +q = Sv.Spirv.grown(Sv.Spirv.answer(gs), q0, U32.sub(all, n), most)
      +gs2 = Sv.Spirv.rest(Maybe<&2, Nat>, gs)
      +h2 = kept.more(n, most, q0, q1, q2, Sv.Spirv.answer(gs), U32.sub(all, n), l, hm, h)
      pick(r => Facts(nn, n, all, most, r), U32.is_lt(q, all), Bool.pick(Ln.Res, on, Ln.Ended{Known(nn, q, q1, q2, q), gs2}, Ln.Oom{}),
        Ln.Ended{Ln.State.put(Known(nn, q, q1, q2, q), 26n, Re.Lo(nn, Cd.Const(1, 0)), Re.Hi(nn, Cd.Const(1, 0))), gs2},
        slices.refused(on, nn, most, n, all, Known(nn, q, q1, q2, q), gs2, known.fine(nn, n, all, most, q, q1, q2, q, h2)),
        e => known.wide(nn, n, all, most, q, q1, q2, q, h2, Oi.u32.lt_not_le(q, all, e)))

def bytes.facts(+forks: Bool, +on: Bool, +nn: Re.Nums, +most: U32, +n: U32, +all: U32, +q0: U32, +q1: U32, +a: U32, +gs: Ln.Grants(), +l: {U32.is_lt(q0, 65536) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +h0: {U32.is_le(n, q0) == True{} : Bool}, +h1: {U32.is_le(Pages(), q1) == True{} : Bool}, +g1: {U32.is_le(q1, most) == True{} : Bool}) ->
  Facts(nn, n, all, most, Ln.Run(Bytes(on, n, all, forks), nn, most, Ln.State{q0, q1, 0, a, [Ln.Reg{17n, q1, 0}, Const(nn, 16n, Pages()), Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]}, gs)):
  +q2 = Sv.Spirv.grown(Sv.Spirv.answer(gs), 0, 1, most)
  +gs2 = Sv.Spirv.rest(Maybe<&2, Nat>, gs)
  pick(r => Facts(nn, n, all, most, r), U32.is_lt(q2, 1), Ln.Oom{}, Ln.Run(Slices(on, n, all, forks), nn, most, Known(nn, q0, q1, q2, q2), gs2), Unit{},
    e => slices.facts(forks, on, nn, most, n, all, q0, q1, q2, q2, gs2, l, hm, (h0, (h1, (Oi.u32.lt_not_le(q2, 1, e), (g1, Bt.grown.le.most(Sv.Spirv.answer(gs), 0, 1, most, nothing(most))))))))

def cells.facts(+forks: Bool, +on: Bool, +nn: Re.Nums, +most: U32, +n: U32, +all: U32, +q0: U32, +a: U32, +gs: Ln.Grants(), +l: {U32.is_lt(q0, 65536) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +h0: {U32.is_le(n, q0) == True{} : Bool}) ->
  Facts(nn, n, all, most, Ln.Run(Cells(on, n, all, forks), nn, most, Ln.State{q0, 0, 0, a, [Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]}, gs)):
  +q1 = Sv.Spirv.grown(Sv.Spirv.answer(gs), 0, Pages(), most)
  +gs1 = Sv.Spirv.rest(Maybe<&2, Nat>, gs)
  pick(r => Facts(nn, n, all, most, r), U32.is_lt(q1, Pages()), Ln.Oom{}, Ln.Run(Bytes(on, n, all, forks), nn, most, Ln.State{q0, q1, 0, q1, [Ln.Reg{17n, q1, 0}, Const(nn, 16n, Pages()), Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]}, gs1), Unit{},
    e => bytes.facts(forks, on, nn, most, n, all, q0, q1, q1, gs1, l, hm, h0, Oi.u32.lt_not_le(q1, Pages(), e), Bt.grown.le.most(Sv.Spirv.answer(gs), 0, Pages(), most, nothing(most))))

def steps.pick(b: Bool, +forks: Bool, +on: Bool, +nn: Re.Nums, +most: U32, +n: U32, +all: U32, +a: U32, +gs: Ln.Grants(), +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +e: {U32.is_lt(1, n) == b : Bool}) ->
  Facts(nn, n, all, most, Ln.Run(Bool.pick(List<&2, Ln.Do>, b, Con{Ln.Do.ask{Ln.Buf.control{}, U32.sub(n, 1)}, Con{Ln.Do.less{n, False{}}, Cells(on, n, all, forks)}}, Cells(on, n, all, forks)), nn, most, Ln.State{1, 0, 0, a, [Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]}, gs)):
  match b e:
    case False{} e1: cells.facts(forks, on, nn, most, n, all, 1, a, gs, {==}, hm, Oi.u32.lt_not_le(1, n, e1))
    case True{} _:
      +q0 = Sv.Spirv.grown(Sv.Spirv.answer(gs), 1, U32.sub(n, 1), most)
      +gs1 = Sv.Spirv.rest(Maybe<&2, Nat>, gs)
      pick(r => Facts(nn, n, all, most, r), U32.is_lt(q0, n), Ln.Oom{}, Ln.Run(Cells(on, n, all, forks), nn, most, Ln.State{q0, 0, 0, q0, [Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]}, gs1), Unit{},
        e1 => cells.facts(forks, on, nn, most, n, all, q0, q0, gs1, K.p2.snd({U32.is_le(1, q0) == True{} : Bool}, {U32.is_lt(q0, 65536) == True{} : Bool}, Bt.grown.ge.lt(Sv.Spirv.answer(gs), 1, U32.sub(n, 1), most, {==}, hm)), hm, Oi.u32.lt_not_le(q0, n, e1)))

def steps.facts(+forks: Bool, +on: Bool, +nn: Re.Nums, +most: U32, +n: U32, +all: U32, +a: U32, +gs: Ln.Grants(), +hm: {U32.is_lt(most, 65536) == True{} : Bool}) ->
  Facts(nn, n, all, most, Ln.Run(Steps(on, n, all, forks), nn, most, Ln.State{1, 0, 0, a, [Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]}, gs)):
  steps.pick(U32.is_lt(1, n), forks, on, nn, most, n, all, a, gs, hm, {==})

# The state at the first turn
# ---------------------------

def konst(nn: Re.Nums, +x: U32, +i: Nat, +m: Mm.Buffers, h: W.Holds(m, 0, St.At(i), Re.Lo(nn, Cd.Const(x, 0)), Re.Hi(nn, Cd.Const(x, 0)))) -> W.Holds(m, 0, St.At(i), x, 0):
  match nn h:
    case Re.Nums{_, _, _} g: g

def words(ws: List<&2, Nt.Wd>, +i: Nat, +nn: Re.Nums, +rs: List<&2, Ln.Reg>, +m: Mm.Buffers, ok: Bt.AllOk(ws, nn), +h: Ln.Held(rs, m), f: Filled(ws, i, nn, rs)) -> St.Words(ws, nn, m, 0, i):
  match ws ok f:
    case Nil{} _ _: Unit{}
    case Con{+w, +rest} Tuple{+a, b} Tuple{e, t}:
      ((Re.Lo(nn, Cd.Wd.ref(w)), (Re.Hi(nn, Cd.Wd.ref(w)), (Hd.whole.is(nn, w, Re.Lo(nn, Cd.Wd.ref(w)), Re.Hi(nn, Cd.Wd.ref(w)), (a, ({==}, {==}))), held.find(rs, i, Of(nn, i, w), m, h, e)))), words(rest, 1n+i, nn, rs, m, b, h, t))

def counts(+m: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, +q: U32, +back: {U32.to_nat(U32.from_nat(p)) == p : Nat}, +le: {U32.is_le(U32.from_nat(p), q) == True{} : Bool}, z: Ln.Pages(m, b, q), hp: W.Holds(m, 0, St.At(i), U32.from_nat(p), 0), +hq: W.Holds(m, 0, St.At(1n+i), q, 0)) -> St.Counts(True{}, m, b, i, p):
  (+sz, +l) = z
  +e = U321.back(q)
  (U32.to_nat(q), ((%back : {Nat.is_le(_, U32.to_nat(q)) == True{} : Bool}; Q.le.nat(U32.from_nat(p), q, le)), (Q.lt.nat(q, 65536, l),
    ((%Equal.sym(U32, U32.from_nat(U32.to_nat(q)), q, e) : {W.Size(m, b) == Some{U32.mul(_, 16384)} : Maybe<&2, U32>}; sz), (hp, (%Equal.sym(U32, U32.from_nat(U32.to_nat(q)), q, e) : W.Holds(m, 0, St.At(1n+i), _, 0); hq))))))

def oks.more(+nn: Re.Nums, h: Bt.AllOk(Regs(), nn)) -> K.P2(Bt.AllOk([First(), Old()], nn), Bt.AllOk([Lim()], nn)):
  (+a, (+b, (+d, _))) = h
  ((a, (d, Unit{})), (b, Unit{}))

def room(+m: Mm.Buffers, +top: Nat, +two: U32, +q: U32, z: Ln.Pages(m, 0, q), +le: {U32.is_le(Bg.Slice.pages(U32.from_nat(top)), q) == True{} : Bool}, +t24: {N.fits(Nms.n24(), top) == True{} : Bool}, +e2: {two == U32.from_nat(Nat.double(top)) : U32}, calm: Aw.Calm(m, two)) -> Fr.Room(m, top):
  (+sz, +l) = z
  +f = Bg.Slice.pages(U32.from_nat(top))
  Fr.room.pages(m, top, U32.to_nat(q), (%Equal.sym(U32, U32.from_nat(U32.to_nat(q)), q, U321.back(q)) : {W.Size(m, 0) == Some{U32.mul(_, 16384)} : Maybe<&2, U32>}; sz), Bt.u32.lt_most.fits16(q, l),
    K.le.trans(Fr.Frame.end(top), Q.times2(13n, U32.to_nat(f)), Q.times2(13n, U32.to_nat(q)), Sp1.frames(top, t24),
      (%Fr.mul.times2(13n, U32.to_nat(f)) : Li.Le(_, Q.times2(13n, U32.to_nat(q))); %Fr.mul.times2(13n, U32.to_nat(q)) : Li.Le(Nat.mul(U32.to_nat(f), Q.times2(13n, 1n)), _);
       Fr.mul.le.l(U32.to_nat(f), U32.to_nat(q), Q.times2(13n, 1n), Q.le.nat(f, q, le)))), Bt.calm.frames(m, top, two, e2, calm))

def wide(+nn: Re.Nums, +m: Mm.Buffers, +all: U32, +q: U32, +rs: List<&2, Ln.Reg>, +sz: {W.Size(m, 0) == Some{U32.mul(q, 16384)} : Maybe<&2, U32>}, +h: Ln.Held(rs, m),
  w: Either<&2, &2, Has(rs, 26n, Ln.Reg{26n, 0, 0}), K.P2(Has(rs, 26n, Const(nn, 26n, 1)), {U32.is_le(all, q) == True{} : Bool})>) -> Wide(m, all):
  match w:
    case Inl{e}: Inl{held.find(rs, 26n, Ln.Reg{26n, 0, 0}, m, h, e)}
    case Inr{Tuple{e, le}}: Inr{(konst(nn, 1, 26n, m, held.find(rs, 26n, Const(nn, 26n, 1), m, h, e)), (q, (sz, le)))}

def ready.of(+q0: U32, +q1: U32, +q2: U32, +ans: U32, +rs: List<&2, Ln.Reg>, +nn: Re.Nums, +top: Nat, +two: U32, +turn: U32, +max: Nat, +oks: List<&2, Bool>, +all: U32, +c: Md.Cfg, +m: Mm.Buffers, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +gs: Ln.Grants(),
  +hw: {Re.Nums.has_host(nn) == True{} : Bool}, +e2: {two == U32.from_nat(Nat.double(top)) : U32}, +t24: {N.fits(Nms.n24(), top) == True{} : Bool}, +k: Nat, +m2: Mm.Buffers, hk: L.Le(k, 90n), s3: Bl.Same3(m, m2), s2: Bf.SameBuf2(m, m2),
  g: Ln.Means(Ln.State{q0, q1, q2, ans, rs}, two, m2), f: Fine(nn, Bg.Slice.pages(U32.from_nat(top)), all, most, Ln.State{q0, q1, q2, ans, rs}), o: K.P2(Bt.AllOk([First(), Old()], nn), Bt.AllOk([Lim()], nn)),
  hat: Aw.At(Sure.Steps(k, c, most), m2, U32.add(turn, 1), U32.from_nat(Fr.Alt(0n, top, False{})), 64, 0, two, 4294967295, gs, xs, qs)) -> Done(90n, nn, top, two, turn, max, oks, all, c, m, xs, qs, most, gs):
  (+calm, (r5, (_, ((+z0, (+z1, +z2)), +h)))) = g
  ((+l0, (+l1, (+l2, (+g1, +g2)))), ((h16, (h17, (h18, h19))), (f8, (f20, (f25, (f27, w)))))) = f
  (+o1, +o2) = o
  (k, (m2, ((hk, (s3, (s2, ((q1, (K.p2.fst({W.Size(m2, 1) == Some{U32.mul(q1, 16384)} : Maybe<&2, U32>}, {U32.is_lt(q1, 65536) == True{} : Bool}, z1), g1)), ((q2, (K.p2.fst({W.Size(m2, 2) == Some{U32.mul(q2, 16384)} : Maybe<&2, U32>}, {U32.is_lt(q2, 65536) == True{} : Bool}, z2), g2)), (r5,
    ((calm, (room(m2, top, two, q0, z0, l0, t24, e2, calm), ((words(Regs(), 8n, nn, rs, m2, Bt.start.regs.ok(nn), h, f8), (Unit{},
      (St.counts.own(Re.Nums.has_host(nn), hw, m2, 1, 16n, Rt.Start.pages(~Tune.layout()), counts(m2, 1, 16n, Rt.Start.pages(~Tune.layout()), q1, {==}, l1, z1, konst(nn, Pages(), 16n, m2, held.find(rs, 16n, Const(nn, 16n, Pages()), m2, h, h16)), held.find(rs, 17n, Ln.Reg{17n, q1, 0}, m2, h, h17))), (Unit{},
        St.counts.own(Re.Nums.has_host(nn), hw, m2, 2, 18n, 1n, counts(m2, 2, 18n, 1n, q2, {==}, l2, z2, konst(nn, 1, 18n, m2, held.find(rs, 18n, Const(nn, 18n, 1), m2, h, h18)), held.find(rs, 19n, Ln.Reg{19n, q2, 0}, m2, h, h19))))))), (Unit{}, Unit{})))), hat))))))),
    (words(Firsts(), 20n, nn, rs, m2, firsts.ok(nn, o1), h, f20), (words([Lim()], 25n, nn, rs, m2, o2, h, f25), (words([First(), Old()], 27n, nn, rs, m2, o1, h, f27),
      wide(nn, m2, all, q0, rs, K.p2.fst({W.Size(m2, 0) == Some{U32.mul(q0, 16384)} : Maybe<&2, U32>}, {U32.is_lt(q0, 65536) == True{} : Bool}, z0), h, w)))))))

# the registers of the steps are those of a program
def cells.good(+on: Bool, +n: U32, +all: U32, forks: Bool, +two: U32) -> Ln.Good(Cells(on, n, all, forks), two):
  match forks:
    case True{}: (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, ({==}, ({==}, ({==}, {==})))), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, ({==}, ({==}, ({==}, {==})))), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), Unit{}))))))))))))))))))
    case False{}: (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, ({==}, ({==}, ({==}, {==})))), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, ({==}, ({==}, ({==}, {==})))), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), (({==}, (({==}, ({==}, ({==}, {==}))), Unit{})), Unit{})))))))))))))))))

def steps.good(b: Bool, +on: Bool, +n: U32, +all: U32, +forks: Bool, +two: U32) -> Ln.Good(Bool.pick(List<&2, Ln.Do>, b, Con{Ln.Do.ask{Ln.Buf.control{}, U32.sub(n, 1)}, Con{Ln.Do.less{n, False{}}, Cells(on, n, all, forks)}}, Cells(on, n, all, forks)), two):
  match b:
    case True{}: cells.good(on, n, all, forks, two)
    case False{}: cells.good(on, n, all, forks, two)

def steps.bound(b: Bool, +on: Bool, +n: U32, +all: U32, forks: Bool) -> L.Le(Ln.Bound(Bool.pick(List<&2, Ln.Do>, b, Con{Ln.Do.ask{Ln.Buf.control{}, U32.sub(n, 1)}, Con{Ln.Do.less{n, False{}}, Cells(on, n, all, forks)}}, Cells(on, n, all, forks))), 90n):
  match b forks:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def pages.most(+q1: U32, +most: U32, +n: U32, +q0: U32, +q2: U32, h: Kept(n, most, q0, q1, q2)) -> {U32.is_le(Pages(), most) == True{} : Bool}:
  (_, (a, (_, (b, _)))) = h
  Ow.le.trans(Pages(), q1, most, a, b)

def ends(r: Ln.Res, +nn: Re.Nums, +top: Nat, +two: U32, +turn: U32, +max: Nat, +oks: List<&2, Bool>, +all: U32, +c: Md.Cfg, +m: Mm.Buffers, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(nn) == True{} : Bool}, +e2: {two == U32.from_nat(Nat.double(top)) : U32}, +t24: {N.fits(Nms.n24(), top) == True{} : Bool}, f: Facts(nn, Bg.Slice.pages(U32.from_nat(top)), all, most, r),
  h: Ln.Reach(r, 90n, c, m, two, U32.from_nat(Fr.Alt(0n, top, False{})), turn, xs, qs, most)) -> Ends(r, nn, top, two, turn, max, oks, all, c, m, xs, qs, most):
  match r f h:
    case Ln.Oom{} _ g: Inl{(g, Unit{})}
    case Ln.Ended{Ln.State{+q0, +q1, +q2, +ans, +rs}, +gs} +g Tuple{+k, Tuple{+m2, Tuple{hk, Tuple{s3, Tuple{s2, Tuple{means, hat}}}}}}:
      Inr{(gs, (({==}, pages.most(q1, most, Bg.Slice.pages(U32.from_nat(top)), q0, q2, K.p2.fst(Kept(Bg.Slice.pages(U32.from_nat(top)), most, q0, q1, q2), Knows(nn, all, q0, q1, q2, rs), g))), ready.of(q0, q1, q2, ans, rs, nn, top, two, turn, max, oks, all, c, m, xs, qs, most, gs, hw, e2, t24, k, m2, hk, s3, s2, means, g, oks.more(nn, Bt.start.regs.ok(nn)), hat)))}

# LAW: the machine at the steps of the start is out of memory, or it comes to the first turn
def runs(+on: Bool, +forks: Bool, +a: U32, +pc: U32, +kc: U32, +gs: Ln.Grants(), +nn: Re.Nums, +top: Nat, +two: U32, +turn: U32, +max: Nat, +oks: List<&2, Bool>, +all: U32, +c: Md.Cfg, +m: Mm.Buffers, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hq: {Sure.is.none(qs) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +hp: Re.Place.at(nn, Lk.Fn.turn(), turn), +hw: {Re.Nums.has_host(nn) == True{} : Bool}, +e2: {two == U32.from_nat(Nat.double(top)) : U32}, +t24: {N.fits(Nms.n24(), top) == True{} : Bool}, g: Ln.Means(Ln.State{1, 0, 0, a, [Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]}, two, m),
  hbl: Bl.Block(Ln.Lines(Steps(on, Bg.Slice.pages(U32.from_nat(top)), all, forks)), nn, m, pc, kc), hat: Aw.At(c, m, pc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, gs, xs, qs)) -> Ends(Ln.Run(Steps(on, Bg.Slice.pages(U32.from_nat(top)), all, forks), nn, most, Ln.State{1, 0, 0, a, [Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]}, gs), nn, top, two, turn, max, oks, all, c, m, xs, qs, most):
  +n = Bg.Slice.pages(U32.from_nat(top))
  +ds = Steps(on, n, all, forks)
  +alt = U32.from_nat(Fr.Alt(0n, top, False{}))
  +r = Ln.Run(ds, nn, most, Ln.State{1, 0, 0, a, [Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]}, gs)
  ends(r, nn, top, two, turn, max, oks, all, c, m, xs, qs, most, hw, e2, t24, steps.facts(forks, on, nn, most, n, all, a, gs, hm),
    Ln.reach.more(r, Ln.Bound(ds), 90n, c, nn, m, two, alt, turn, xs, qs, most, steps.bound(U32.is_lt(1, n), on, n, all, forks),
      Ln.goes(ds, nn, two, alt, turn, xs, qs, most, hq, hm, hp, steps.good(U32.is_lt(1, n), on, n, all, forks, two))(Ln.State{1, 0, 0, a, [Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]})(gs)(c)(m)(pc)(kc)(g)(hbl)(hat)))

# The entry
# ---------

# the code of a program, whose first instruction goes over the table of the collector
def Code(two: U32, linked: List<&2, U32>) -> List<&2, U32>:
  Bg.Code.skip(Bg.Code.head(Bt.EntryCode(two, linked)))

def Entered(+two: U32, +linked: List<&2, U32>, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +ins: Md.Bytes(), +most: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, m => K.P2(Bl.Same3(Sv.Spirv.first(Code(two, linked)), m), K.P2(Bf.SameBuf2(Sv.Spirv.first(Code(two, linked)), m),
    K.P2(Ln.Means(Ln.State{1, 0, 0, 0, [Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]}, two, m), K.P2(De.Code(linked, m, 5),
      Aw.At(Sure.Step(Md.Start(Code(two, linked), rounds, grows, ins), most), m, 89, 64, U32.add(64, O.Right(two, 1n)), 0, two, 4294967295, grows, ins, Nil{})))))>

def entry.zero(+code: List<&2, U32>, +t: Nat, +i: U32, +g: Lo.Big(Sv.Spirv.first(code)), a: Ov.Yes(W.Apart(0, 0, 0, i)), b: Ov.Yes(W.Apart(0, 2, 0, i)), l: {U32.is_lt(i, 16384) == True{} : Bool}) -> Ov.Reads(Md.Ready(Sv.Spirv.first(code), t), 0, i, 0):
  Ov.after(Sv.Spirv.first(code), t, i, 0, g, a, b, Bt.first.read0(code, i, l))

def entry.of(+x: U32, +y: U32, +tl: List<&2, U32>, +two: U32, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +ins: Md.Bytes(), +most: U32, +m: Mm.Buffers, +em: {m == Md.Ready(Sv.Spirv.first(Code(two, Con{x, Con{y, tl}})), Sv.Spirv.turn(rounds)) : Mm.Buffers},
  +lr: Lo.Lows(Ov.Given(Sv.Spirv.turn(rounds)), Sv.Spirv.first(Code(two, Con{x, Con{y, tl}})), m), h: De.Code(Code(two, Con{x, Con{y, tl}}), m, 0)) -> Entered(two, Con{x, Con{y, tl}}, rounds, grows, ins, most):
  (+h0, (+h1, (h2, (h3, (+h4, (+h5, (+h6, +h7))))))) = h
  +code = Code(two, Con{x, Con{y, tl}})
  +m0 = Sv.Spirv.first(code)
  +t = Sv.Spirv.turn(rounds)
  +g0 : Lo.Big(m0) = (16384, ({==}, {==}))
  +em2 = Equal.sym(Mm.Buffers, m, Md.Ready(m0, t), em)
  +alt = U32.add(64, O.Right(two, 1n))
  +calm : Aw.Calm(m, two) = (%em2 : Aw.Calm(_, two); Sp.calm.ready(m0, t, two, g0, Bt.first.read0(code, 1, {==}), (%em : Ov.Reads(_, 3, 4, two); h4)))
  +r2 : Ov.Reads(m, 0, 2, U32.from_nat(t)) = (%em2 : Ov.Reads(_, 0, 2, U32.from_nat(t)); Ov.turns(m0, t, g0))
  +r4 : Ov.Reads(m, 0, 4, 0) = (%em2 : Ov.Reads(_, 0, 4, 0); entry.zero(code, t, 4, g0, {==}, {==}, {==}))
  +r5 : Ov.Reads(m, 0, 5, 0) = (%em2 : Ov.Reads(_, 0, 5, 0); entry.zero(code, t, 5, g0, {==}, {==}, {==}))
  +r6 : Ov.Reads(m, 0, 6, 0) = (%em2 : Ov.Reads(_, 0, 6, 0); entry.zero(code, t, 6, g0, {==}, {==}, {==}))
  +r7 : Ov.Reads(m, 0, 7, 0) = (%em2 : Ov.Reads(_, 0, 7, 0); entry.zero(code, t, 7, g0, {==}, {==}, {==}))
  +r8 : Ov.Reads(m, 0, 8, 0) = (%em2 : Ov.Reads(_, 0, 8, 0); entry.zero(code, t, 8, g0, {==}, {==}, {==}))
  +r9 : Ov.Reads(m, 0, 9, 0) = (%em2 : Ov.Reads(_, 0, 9, 0); entry.zero(code, t, 9, g0, {==}, {==}, {==}))
  +r10 : Ov.Reads(m, 0, 10, 0) = (%em2 : Ov.Reads(_, 0, 10, 0); entry.zero(code, t, 10, g0, {==}, {==}, {==}))
  +r44 : Ov.Reads(m, 0, 44, 0) = (%em2 : Ov.Reads(_, 0, 44, 0); entry.zero(code, t, 44, g0, {==}, {==}, {==}))
  +r45 : Ov.Reads(m, 0, 45, 0) = (%em2 : Ov.Reads(_, 0, 45, 0); entry.zero(code, t, 45, g0, {==}, {==}, {==}))
  +r46 : Ov.Reads(m, 0, 46, 0) = (%em2 : Ov.Reads(_, 0, 46, 0); entry.zero(code, t, 46, g0, {==}, {==}, {==}))
  +r47 : Ov.Reads(m, 0, 47, 0) = (%em2 : Ov.Reads(_, 0, 47, 0); entry.zero(code, t, 47, g0, {==}, {==}, {==}))
  +r48 : Ov.Reads(m, 0, 48, 0) = (%em2 : Ov.Reads(_, 0, 48, 0); entry.zero(code, t, 48, g0, {==}, {==}, {==}))
  +r49 : Ov.Reads(m, 0, 49, 0) = (%em2 : Ov.Reads(_, 0, 49, 0); entry.zero(code, t, 49, g0, {==}, {==}, {==}))
  +r52 : Ov.Reads(m, 0, 52, 0) = (%em2 : Ov.Reads(_, 0, 52, 0); entry.zero(code, t, 52, g0, {==}, {==}, {==}))
  +r53 : Ov.Reads(m, 0, 53, 0) = (%em2 : Ov.Reads(_, 0, 53, 0); entry.zero(code, t, 53, g0, {==}, {==}, {==}))
  +hload = Bt.load.start(m, U32.from_nat(t), two, r2, h4, r6, r7, r8, r9, r10)
  +live : Lv.Live(Md.Start(code, rounds, grows, ins), T.Kept{1, U32.from_nat(t), 0, 64, alt, 0, two, 4294967295, m}, 1n+t, Ov.Later(rounds, grows, ins, Nil{})) =
    (%em : Lv.Live(Md.On(Md.Load(_), 1n+t, Ov.Later(rounds, grows, ins, Nil{})), T.Kept{1, U32.from_nat(t), 0, 64, alt, 0, two, 4294967295, m}, 1n+t, Ov.Later(rounds, grows, ins, Nil{}));
     %Equal.sym(Maybe<&2, Me.St>, Md.Load(m), Some{Me.St{Bt.FirstVars(U32.from_nat(t), two), m}}, hload) :
      Lv.Live(Md.On(_, 1n+t, Ov.Later(rounds, grows, ins, Nil{})), T.Kept{1, U32.from_nat(t), 0, 64, alt, 0, two, 4294967295, m}, 1n+t, Ov.Later(rounds, grows, ins, Nil{}));
     (Lv.Other{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, {==}))
  +up : Aw.Up(Md.Start(code, rounds, grows, ins), m, U32.from_nat(t), 0, 64, alt, 0, two, 4294967295, 1n+t, Ov.Later(rounds, grows, ins, Nil{})) = (live, Na.bits.le(t))
  +i0 : S.Ins(two, m, 0, 64, 61, 0, 89, x, y, 1341, 5) = (1341, (5, (0, (O.Mode.const{}, (O.Mode.const{}, ((h0, (h1, (h2, h3))), (({==}, ({==}, ({==}, {==}))), ((h5, h6), (h0, h1)))))))))
  hturn = D.none(61, two, 0, 64, alt, 0, 4294967295, 0, 89, x, y, 1341, 5, m, False{}, 89, 64, alt, 0, 4294967295, 89, x, y, 64, m, i0, Ch.go(two, 0, 64, alt, 0, 4294967295, 0, 89, x, y, 1341, 5, m), ({==}, {==}))
  +hat = Aw.going(Md.Start(code, rounds, grows, ins), U32.from_nat(t), two, 0, 64, alt, 0, 4294967295, m, 89, 64, alt, 0, 4294967295, m, 1n+t, Sv.Spirv.rest(Sv.Spirv.Round, rounds), grows, ins, Nil{}, most, up, hturn)
  (m, (Bl.same3.low(Ov.Given(t), m0, m, lr), (Bf.same2.low(Ov.Given(t), m0, m, lr), ((calm, (r5, (r4, (((Lo.size(Ov.Given(t), m0, m, 0, lr), {==}), ((Lo.size(Ov.Given(t), m0, m, 1, lr), {==}), (Lo.size(Ov.Given(t), m0, m, 2, lr), {==}))), (({==}, ({==}, (r52, r53))), (({==}, ({==}, (r44, r45))), (({==}, ({==}, (r46, r47))), (({==}, ({==}, (r48, r49))), Unit{})))))))), ((h5, (h6, h7)), hat)))))

def entry(+x: U32, +y: U32, +tl: List<&2, U32>, +two: U32, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +ins: Md.Bytes(), +most: U32, +lim: U32, +hl: {Bt.u32.hi30(lim) == Word.zero(2n) : Word(2n)},
  +hlim: {Nat.is_le(List.length(&2, U32, Code(two, Con{x, Con{y, tl}})), U32.to_nat(lim)) == True{} : Bool}) -> Entered(two, Con{x, Con{y, tl}}, rounds, grows, ins, most):
  +code = Code(two, Con{x, Con{y, tl}})
  +m0 = Sv.Spirv.first(code)
  +t = Sv.Spirv.turn(rounds)
  +g0 : Lo.Big(m0) = (16384, ({==}, {==}))
  +lr = Ov.ready(m0, t, g0)
  entry.of(x, y, tl, two, rounds, grows, ins, most, Md.Ready(m0, t), {==}, lr, Bl.code.same3(code, m0, Md.Ready(m0, t), 0, Bl.same3.low(Ov.Given(t), m0, Md.Ready(m0, t), lr), Bt.first.code(code, lim, hl, hlim)))

# The start
# ---------

# no jump of the start has a mark: the turn is not a function of a def
def lines.here(ds: List<&2, Ln.Do>, +nn: Re.Nums) -> {Re.Instrs.here(nn, Ln.Lines(ds)) == Ln.Lines(ds) : List<&2, Cd.Instr>}:
  match ds:
    case Nil{}: {==}
    case Con{Ln.Do.ask{+b, +r}, +rest}: Equal.cong(List<&2, Cd.Instr>, List<&2, Cd.Instr>, xs => Con{Ln.Ins(Ln.Do.ask{b, r}, U32.from_nat(2n+Ln.Len(rest))), xs}, Re.Instrs.here(nn, Ln.Lines(rest)), Ln.Lines(rest), lines.here(rest, nn))
    case Con{Ln.Do.less{+k, +on}, +rest}: Equal.cong(List<&2, Cd.Instr>, List<&2, Cd.Instr>, xs => Con{Ln.Ins(Ln.Do.less{k, on}, U32.from_nat(2n+Ln.Len(rest))), xs}, Re.Instrs.here(nn, Ln.Lines(rest)), Ln.Lines(rest), lines.here(rest, nn))
    case Con{Ln.Do.set{+i, +x}, +rest}: Equal.cong(List<&2, Cd.Instr>, List<&2, Cd.Instr>, xs => Con{Ln.Ins(Ln.Do.set{i, x}, U32.from_nat(2n+Ln.Len(rest))), xs}, Re.Instrs.here(nn, Ln.Lines(rest)), Ln.Lines(rest), lines.here(rest, nn))
    case Con{Ln.Do.said{+i}, +rest}: Equal.cong(List<&2, Cd.Instr>, List<&2, Cd.Instr>, xs => Con{Ln.Ins(Ln.Do.said{i}, U32.from_nat(2n+Ln.Len(rest))), xs}, Re.Instrs.here(nn, Ln.Lines(rest)), Ln.Lines(rest), lines.here(rest, nn))

# the code of the start in the memory gives its steps
def block.of(+n: U32, +all: U32, +forks: Bool, +nn: Re.Nums, +m: Mm.Buffers, +at: U32, h: De.Code(De.Link.words(Re.Body.here(nn, La.Body.ws(Cd.Out.body(Bg.Boot.out(n, all, forks), Lk.Fn.boot(), 0n))), nn, Nil{}), m, at)) ->
  Sigma<&2, &2, U32, kc => Bl.Block(Ln.Lines(Steps(On(), n, all, forks)), nn, m, U32.add(at, 1), kc)>:
  +ds = Steps(On(), n, all, forks)
  +o = {Cd.Out{U32.from_nat(2n+Ln.Len(ds)), 0n, Ln.Lines(ds)} : Cd.Out}
  +e = Equal.trans(Cd.Out, Bg.Boot.out(n, all, forks), Ln.Line(ds), o, boot.is(n, all, forks), Ln.line.is(ds))
  +r = La.out.body.block(U32.from_nat(2n+Ln.Len(ds)), 0n, Ln.Lines(ds), Lk.Fn.boot(), 0n, nn, m, at,
    Equal.cong(Nat, U32, x => U32.from_nat(x), 2n+Ln.Len(ds), List.length(&2, Cd.Instr, Ln.Lines(ds)), Equal.sym(Nat, List.length(&2, Cd.Instr, Ln.Lines(ds)), 2n+Ln.Len(ds), Ln.lines.len(ds))),
    (%Equal.sym(List<&2, Cd.Instr>, Re.Instrs.here(nn, Ln.Lines(ds)), Ln.Lines(ds), lines.here(ds, nn)) : De.Code(De.Link.words(Re.Body.here(nn, La.Body.ws(Cd.Out.body(Cd.Out{U32.from_nat(2n+Ln.Len(ds)), 0n, _}, Lk.Fn.boot(), 0n))), nn, Nil{}), m, at);
     %e : De.Code(De.Link.words(Re.Body.here(nn, La.Body.ws(Cd.Out.body(_, Lk.Fn.boot(), 0n))), nn, Nil{}), m, at); h))
  +kc = U32.add(U32.add(at, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ln.Lines(ds))), 2n))
  (kc, K.p2.snd(F.At(m, 3, at, 0), Bl.Block(Ln.Lines(ds), nn, m, U32.add(at, 1), kc), r))

# what holds of a memory with the same code and the same rows of flat words holds of the first one
def Started(+r: Ln.Res, +nn: Re.Nums, +top: Nat, +two: U32, +turn: U32, +max: Nat, +oks: List<&2, Bool>, +all: U32, -c: Md.Cfg, +m: Mm.Buffers, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  Either<&2, &2, K.P2(Bt.BootOom.of(91n, c, qs, most), Is.oom(r)), Sigma<&2, &2, Ln.Grants(), gs => K.P2(Said(r, gs, most), Done(91n, nn, top, two, turn, max, oks, all, c, m, xs, qs, most, gs))>>

def ends.after(+r: Ln.Res, +nn: Re.Nums, +top: Nat, +two: U32, +turn: U32, +max: Nat, +oks: List<&2, Bool>, +all: U32, +k: Nat, +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m1), +s2: Bf.SameBuf2(m, m1), h: Ends(r, nn, top, two, turn, max, oks, all, Sure.Steps(k, c, most), m1, xs, qs, most)) -> Started(r, nn, top, two, turn, max, oks, all, c, m, xs, qs, most):
  match h:
    case Inl{Tuple{Tuple{+j, Tuple{hj, e}}, no}}: Inl{((Nat.add(k, j), (Bt.le.add(k, 1n, j, 90n, hk, hj), Hs.stop.after(k, j, c, Oc.Outcome.out_of_memory{}, qs, most, e))), no)}
    case Inr{Tuple{+gs, Tuple{sd, Tuple{+j, Tuple{+m2, Tuple{Tuple{hj, Tuple{t3, Tuple{t2, Tuple{z1, Tuple{z2, Tuple{r5, Tuple{inv, hat}}}}}}}, more}}}}}}:
      Inr{(gs, (sd, (Nat.add(k, j), (m2, ((Bt.le.add(k, 1n, j, 90n, hk, hj), (Bf.trans(3, m2, m1, m, t3, s3), (Bf.same2.trans(m, m1, m2, s2, t2), (z1, (z2, (r5, (inv,
        %Equal.sym(Md.Cfg, Sure.Steps(Nat.add(k, j), c, most), Sure.Steps(j, Sure.Steps(k, c, most), most), Hs.steps.add(k, j, c, most)) : Aw.At(_, m2, U32.add(turn, 1), U32.from_nat(Fr.Fp(0n, top, True{})), U32.from_nat(Fr.Alt(0n, top, True{})), 0, two, 4294967295, gs, xs, qs);
        hat))))))), more)))))}

def start.block(+forks: Bool, +nn: Re.Nums, +top: Nat, +two: U32, +turn: U32, +max: Nat, +oks: List<&2, Bool>, +all: U32, +linked: List<&2, U32>, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +ins: Md.Bytes(), +most: U32, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +hp: Re.Place.at(nn, Lk.Fn.turn(), turn), +hw: {Re.Nums.has_host(nn) == True{} : Bool}, +e2: {two == U32.from_nat(Nat.double(top)) : U32}, +t24: {N.fits(Nms.n24(), top) == True{} : Bool},
  +m: Mm.Buffers, +s3: Bl.Same3(Sv.Spirv.first(Code(two, linked)), m), +s2: Bf.SameBuf2(Sv.Spirv.first(Code(two, linked)), m), means: Ln.Means(Ln.State{1, 0, 0, 0, [Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]}, two, m),
  hat: Aw.At(Sure.Step(Md.Start(Code(two, linked), rounds, grows, ins), most), m, 89, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, grows, ins, Nil{}),
  b: Sigma<&2, &2, U32, kc => Bl.Block(Ln.Lines(Steps(On(), Bg.Slice.pages(U32.from_nat(top)), all, forks)), nn, m, 89, kc)>) -> Started(Run0(forks, nn, top, all, most, grows), nn, top, two, turn, max, oks, all, Md.Start(Code(two, linked), rounds, grows, ins), Sv.Spirv.first(Code(two, linked)), ins, Nil{}, most):
  (+kc, bl) = b
  ends.after(Run0(forks, nn, top, all, most, grows), nn, top, two, turn, max, oks, all, 1n, Md.Start(Code(two, linked), rounds, grows, ins), Sv.Spirv.first(Code(two, linked)), m, ins, Nil{}, most, {==}, s3, s2,
    runs(On(), forks, 0, 89, kc, grows, nn, top, two, turn, max, oks, all, Sure.Steps(1n, Md.Start(Code(two, linked), rounds, grows, ins), most), m, ins, Nil{}, most, {==}, hm, hp, hw, e2, t24, means, bl, hat))

def start.of(+forks: Bool, +nn: Re.Nums, +top: Nat, +two: U32, +turn: U32, +max: Nat, +oks: List<&2, Bool>, +all: U32, +linked: List<&2, U32>, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +ins: Md.Bytes(), +most: U32, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +hp: Re.Place.at(nn, Lk.Fn.turn(), turn), +hw: {Re.Nums.has_host(nn) == True{} : Bool}, +e2: {two == U32.from_nat(Nat.double(top)) : U32}, +t24: {N.fits(Nms.n24(), top) == True{} : Bool},
  +ea: {U32.add(64, O.Right(two, 1n)) == U32.from_nat(Fr.Alt(0n, top, False{})) : U32},
  code: @+m: Mm.Buffers -> De.Code(linked, m, 5) -> De.Code(De.Link.words(Re.Body.here(nn, La.Body.ws(Cd.Out.body(Bg.Boot.out(Bg.Slice.pages(U32.from_nat(top)), all, forks), Lk.Fn.boot(), 0n))), nn, Nil{}), m, 88),
  h: Entered(two, linked, rounds, grows, ins, most)) -> Started(Run0(forks, nn, top, all, most, grows), nn, top, two, turn, max, oks, all, Md.Start(Code(two, linked), rounds, grows, ins), Sv.Spirv.first(Code(two, linked)), ins, Nil{}, most):
  (+m, (+s3, (+s2, (means, (l, hat))))) = h
  start.block(forks, nn, top, two, turn, max, oks, all, linked, rounds, grows, ins, most, hm, hp, hw, e2, t24, m, s3, s2, means,
    (%ea : Aw.At(Sure.Step(Md.Start(Code(two, linked), rounds, grows, ins), most), m, 89, 64, _, 0, two, 4294967295, grows, ins, Nil{}); hat), block.of(Bg.Slice.pages(U32.from_nat(top)), all, forks, nn, m, 88, code(m)(l)))

# LAW: a program of the compiler for lanes, whose table of the collector, start and turn are at their places, is out of memory in 91 steps, or it is at its first turn: with the memory that the session starts from,
# with the registers of the collector, and with 1 in the word 52 only when control has all pages that the slices need
def start(+forks: Bool, +nn: Re.Nums, +top: Nat, +turn: U32, +max: Nat, +oks: List<&2, Bool>, +all: U32, +x: U32, +y: U32, +tl: List<&2, U32>, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +ins: Md.Bytes(), +most: U32, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +hp: Re.Place.at(nn, Lk.Fn.turn(), turn), +hw: {Re.Nums.has_host(nn) == True{} : Bool}, +t24: {N.fits(Nms.n24(), top) == True{} : Bool},
  +lim: U32, +hl: {Bt.u32.hi30(lim) == Word.zero(2n) : Word(2n)}, +hlim: {Nat.is_le(List.length(&2, U32, Code(U32.mul(2, U32.from_nat(top)), Con{x, Con{y, tl}})), U32.to_nat(lim)) == True{} : Bool},
  code: @+m: Mm.Buffers -> De.Code(Con{x, Con{y, tl}}, m, 5) -> De.Code(De.Link.words(Re.Body.here(nn, La.Body.ws(Cd.Out.body(Bg.Boot.out(Bg.Slice.pages(U32.from_nat(top)), all, forks), Lk.Fn.boot(), 0n))), nn, Nil{}), m, 88)) ->
  Started(Run0(forks, nn, top, all, most, grows), nn, top, U32.mul(2, U32.from_nat(top)), turn, max, oks, all, Md.Start(Code(U32.mul(2, U32.from_nat(top)), Con{x, Con{y, tl}}), rounds, grows, ins), Sv.Spirv.first(Code(U32.mul(2, U32.from_nat(top)), Con{x, Con{y, tl}})), ins, Nil{}, most):
  start.of(forks, nn, top, U32.mul(2, U32.from_nat(top)), turn, max, oks, all, Con{x, Con{y, tl}}, rounds, grows, ins, most, hm, hp, hw, Bt.two.double(top), t24, Bt.alt.start.eq(top, t24), code,
    entry(x, y, tl, U32.mul(2, U32.from_nat(top)), rounds, grows, ins, most, lim, hl, hlim))
