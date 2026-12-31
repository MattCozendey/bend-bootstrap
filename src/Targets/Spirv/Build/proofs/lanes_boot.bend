import Base
import ../../../../Shared/proofs/kit.bend as K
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
import ../../Link/proofs/buffers.bend as Bf
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/head.bend as Hd
import ../../Link/proofs/state.bend as St
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/step.bend as Sp
import ../../Link/proofs/boot.bend as Bt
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

# LAW: the start is these steps. It stops when the host refuses the pages of the slices
def boot.is.of(b: Bool, +n: U32, +all: U32, forks: Bool) ->
  {Bool.pick(Cd.Out, b, Lk.Pages.ask(0, U32.sub(n, 1), n, Ln.Line(Cells(False{}, n, all, forks))), Ln.Line(Cells(False{}, n, all, forks))) ==
    Ln.Line(Bool.pick(List<&2, Ln.Do>, b, Con{Ln.Do.ask{Ln.Buf.control{}, U32.sub(n, 1)}, Con{Ln.Do.less{n, False{}}, Cells(False{}, n, all, forks)}}, Cells(False{}, n, all, forks))) : Cd.Out}:
  match b:
    case True{}: {==}
    case False{}: {==}

def boot.cells(+n: U32, +all: U32, forks: Bool) -> {Bg.Boot.out(n, all, forks) == Bool.pick(Cd.Out, U32.is_lt(1, n), Lk.Pages.ask(0, U32.sub(n, 1), n, Ln.Line(Cells(False{}, n, all, forks))), Ln.Line(Cells(False{}, n, all, forks))) : Cd.Out}:
  match forks:
    case True{}: {==}
    case False{}: {==}

def boot.is(+n: U32, +all: U32, +forks: Bool) -> {Bg.Boot.out(n, all, forks) == Ln.Line(Steps(False{}, n, all, forks)) : Cd.Out}:
  Equal.trans(Cd.Out, Bg.Boot.out(n, all, forks), Bool.pick(Cd.Out, U32.is_lt(1, n), Lk.Pages.ask(0, U32.sub(n, 1), n, Ln.Line(Cells(False{}, n, all, forks))), Ln.Line(Cells(False{}, n, all, forks))), Ln.Line(Steps(False{}, n, all, forks)),
    boot.cells(n, all, forks), boot.is.of(U32.is_lt(1, n), n, all, forks))

# What is there at the first turn
# -------------------------------

# the word 52: 1 when control has at least all pages, else 0
def Wide(+m: Mm.Buffers, +all: U32) -> Data:
  Either<&2, &2, W.Holds(m, 0, St.At(26n), 0, 0), K.P2(W.Holds(m, 0, St.At(26n), 1, 0), Sigma<&2, &2, U32, q => K.P2({W.Size(m, 0) == Some{U32.mul(q, 16384)} : Maybe<&2, U32>}, {U32.is_le(all, q) == True{} : Bool})>)>

def More(+n: Re.Nums, +m: Mm.Buffers, +all: U32) -> Data:
  K.P2(St.Words([First(), Old()], n, m, 0, 20n), K.P2(St.Words([Lim()], n, m, 0, 25n), K.P2(St.Words([First(), Old()], n, m, 0, 27n), Wide(m, all))))

# as BootDone.at of ../../Link/proofs/boot.bend, with More
def Done(+bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +turn: U32, +max: Nat, +oks: List<&2, Bool>, +all: U32, -c: Md.Cfg, +m: Mm.Buffers, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32, -gs: Ln.Grants()) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(K.P2(L.Le(k, bound), K.P2(Bl.Same3(m, m2), K.P2(Bf.SameBuf2(m, m2), K.P2(Bt.SizeMost(m2, 1, most), K.P2(Bt.SizeMost(m2, 2, most), K.P2(Ov.Reads(m2, 0, 5, 0),
      K.P2(Sp.Inv(n, top, two, Bt.Boot.state.of(Regs(), max, oks), Nil{}, Nil{}, True{}, m2),
        Aw.At(Sure.Steps(k, c, most), m2, U32.add(turn, 1), U32.from_nat(Fr.Fp(0n, top, True{})), U32.from_nat(Fr.Alt(0n, top, True{})), 0, two, 4294967295, gs, xs, qs)))))))), More(n, m2, all))>>

def Ends(+n: Re.Nums, +top: Nat, +two: U32, +turn: U32, +max: Nat, +oks: List<&2, Bool>, +all: U32, -c: Md.Cfg, +m: Mm.Buffers, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  Either<&2, &2, Bt.BootOom.of(90n, c, qs, most), Sigma<&2, &2, Ln.Grants(), gs => Done(90n, n, top, two, turn, max, oks, all, c, m, xs, qs, most, gs)>>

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
    K.P2(Filled(Regs(), 8n, nn, rs), K.P2(Filled([First(), Old()], 20n, nn, rs), K.P2(Filled([Lim()], 25n, nn, rs), K.P2(Filled([First(), Old()], 27n, nn, rs),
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
    Ln.Reg{19n, q2, 0}, Const(nn, 18n, 1), Ln.Reg{17n, q1, 0}, Const(nn, 16n, Pages()), Ln.Reg{26n, 0, 0}]}

def Kept(+n: U32, +most: U32, +q0: U32, +q1: U32, +q2: U32) -> Data:
  K.P2({U32.is_le(n, q0) == True{} : Bool}, K.P2({U32.is_le(Pages(), q1) == True{} : Bool}, K.P2({U32.is_le(1, q2) == True{} : Bool}, K.P2({U32.is_le(q1, most) == True{} : Bool}, {U32.is_le(q2, most) == True{} : Bool}))))

def known.fine(+nn: Re.Nums, +n: U32, +all: U32, +most: U32, +q0: U32, +q1: U32, +q2: U32, +a: U32, h: Kept(n, most, q0, q1, q2)) -> Fine(nn, n, all, most, Known(nn, q0, q1, q2, a)):
  (h, (({==}, ({==}, ({==}, {==}))), (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))), (({==}, ({==}, Unit{})), (({==}, Unit{}), (({==}, ({==}, Unit{})), Inl{{==}}))))))

def known.wide(+nn: Re.Nums, +n: U32, +all: U32, +most: U32, +q0: U32, +q1: U32, +q2: U32, +a: U32, h: Kept(n, most, q0, q1, q2), g: {U32.is_le(all, q0) == True{} : Bool}) ->
  Fine(nn, n, all, most, Ln.State.put(Known(nn, q0, q1, q2, a), 26n, Re.Lo(nn, Cd.Const(1, 0)), Re.Hi(nn, Cd.Const(1, 0)))):
  (h, (({==}, ({==}, ({==}, {==}))), (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))), (({==}, ({==}, Unit{})), (({==}, Unit{}), (({==}, ({==}, Unit{})), Inr{({==}, g)}))))))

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
  Facts(nn, n, all, most, Ln.Run(Bytes(on, n, all, forks), nn, most, Ln.State{q0, q1, 0, a, [Ln.Reg{17n, q1, 0}, Const(nn, 16n, Pages()), Ln.Reg{26n, 0, 0}]}, gs)):
  +q2 = Sv.Spirv.grown(Sv.Spirv.answer(gs), 0, 1, most)
  +gs2 = Sv.Spirv.rest(Maybe<&2, Nat>, gs)
  pick(r => Facts(nn, n, all, most, r), U32.is_lt(q2, 1), Ln.Oom{}, Ln.Run(Slices(on, n, all, forks), nn, most, Known(nn, q0, q1, q2, q2), gs2), Unit{},
    e => slices.facts(forks, on, nn, most, n, all, q0, q1, q2, q2, gs2, l, hm, (h0, (h1, (Oi.u32.lt_not_le(q2, 1, e), (g1, Bt.grown.le.most(Sv.Spirv.answer(gs), 0, 1, most, nothing(most))))))))

def cells.facts(+forks: Bool, +on: Bool, +nn: Re.Nums, +most: U32, +n: U32, +all: U32, +q0: U32, +a: U32, +gs: Ln.Grants(), +l: {U32.is_lt(q0, 65536) == True{} : Bool}, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +h0: {U32.is_le(n, q0) == True{} : Bool}) ->
  Facts(nn, n, all, most, Ln.Run(Cells(on, n, all, forks), nn, most, Ln.State{q0, 0, 0, a, [Ln.Reg{26n, 0, 0}]}, gs)):
  +q1 = Sv.Spirv.grown(Sv.Spirv.answer(gs), 0, Pages(), most)
  +gs1 = Sv.Spirv.rest(Maybe<&2, Nat>, gs)
  pick(r => Facts(nn, n, all, most, r), U32.is_lt(q1, Pages()), Ln.Oom{}, Ln.Run(Bytes(on, n, all, forks), nn, most, Ln.State{q0, q1, 0, q1, [Ln.Reg{17n, q1, 0}, Const(nn, 16n, Pages()), Ln.Reg{26n, 0, 0}]}, gs1), Unit{},
    e => bytes.facts(forks, on, nn, most, n, all, q0, q1, q1, gs1, l, hm, h0, Oi.u32.lt_not_le(q1, Pages(), e), Bt.grown.le.most(Sv.Spirv.answer(gs), 0, Pages(), most, nothing(most))))

def steps.pick(b: Bool, +forks: Bool, +on: Bool, +nn: Re.Nums, +most: U32, +n: U32, +all: U32, +a: U32, +gs: Ln.Grants(), +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +e: {U32.is_lt(1, n) == b : Bool}) ->
  Facts(nn, n, all, most, Ln.Run(Bool.pick(List<&2, Ln.Do>, b, Con{Ln.Do.ask{Ln.Buf.control{}, U32.sub(n, 1)}, Con{Ln.Do.less{n, False{}}, Cells(on, n, all, forks)}}, Cells(on, n, all, forks)), nn, most, Ln.State{1, 0, 0, a, [Ln.Reg{26n, 0, 0}]}, gs)):
  match b e:
    case False{} e1: cells.facts(forks, on, nn, most, n, all, 1, a, gs, {==}, hm, Oi.u32.lt_not_le(1, n, e1))
    case True{} _:
      +q0 = Sv.Spirv.grown(Sv.Spirv.answer(gs), 1, U32.sub(n, 1), most)
      +gs1 = Sv.Spirv.rest(Maybe<&2, Nat>, gs)
      pick(r => Facts(nn, n, all, most, r), U32.is_lt(q0, n), Ln.Oom{}, Ln.Run(Cells(on, n, all, forks), nn, most, Ln.State{q0, 0, 0, q0, [Ln.Reg{26n, 0, 0}]}, gs1), Unit{},
        e1 => cells.facts(forks, on, nn, most, n, all, q0, q0, gs1, K.p2.snd({U32.is_le(1, q0) == True{} : Bool}, {U32.is_lt(q0, 65536) == True{} : Bool}, Bt.grown.ge.lt(Sv.Spirv.answer(gs), 1, U32.sub(n, 1), most, {==}, hm)), hm, Oi.u32.lt_not_le(q0, n, e1)))

def steps.facts(+forks: Bool, +on: Bool, +nn: Re.Nums, +most: U32, +n: U32, +all: U32, +a: U32, +gs: Ln.Grants(), +hm: {U32.is_lt(most, 65536) == True{} : Bool}) ->
  Facts(nn, n, all, most, Ln.Run(Steps(on, n, all, forks), nn, most, Ln.State{1, 0, 0, a, [Ln.Reg{26n, 0, 0}]}, gs)):
  steps.pick(U32.is_lt(1, n), forks, on, nn, most, n, all, a, gs, hm, {==})
