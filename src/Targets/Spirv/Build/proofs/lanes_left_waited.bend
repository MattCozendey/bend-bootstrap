import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides.bend as Ds
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/leave_end.bend as Ld
import ../../Machine/proofs/leave_end_text.bend as Lt
import ../../Machine/proofs/left_rests.bend as Lr
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/work_start_text.bend as Wt
import ./lanes_decide_left.bend as Dl
import ./lanes_left_pass.bend as Lp
import ./lanes_left_quiet.bend as Lq
import ./lanes_left_same.bend as Sm
import ./lanes_left_waits.bend as Lw
import ./lanes_state.bend as S
import ./lanes_steps.bend as Ns

# A lane that left, and waits on: its pass writes nothing
# =======================================================
#
# ./lanes_left_same.bend says that each word stays. Here the run itself: the memory after the pass is the one before it, no put is in the way that the lane takes. So the arrays are the same buffers, and what the lane has in its
# variables is known: the machine as it was, the entries as they were, and which results are there.

def Xs() -> Data:
  List<&2, U32>

def Out() -> Data:
  Maybe<&2, Me.St>

def Rs(+links: Nat, +o: Nat) -> A.Areas():
  Lt.Areas(links, o)

# the variables that change behind the first part
def Sets() -> V.Facts():
  [V.Fact{Ma.Run(), A.Num{0}}, V.Fact{G.T(), A.Ptr{2n, 0}}]

def sure(+vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +lf: Bool, +y: U32, +t: U32, +ha: L.Has.all(V.Un(Lr.None.facts(s, b, n, me), Rs(links, o)), vs), +al: V.All(Lt.Words(n, b, 4, 0, y, Me.Bit(lf), t), Rs(links, o), s, bs)) ->
  R.Sure([V.Fact{G.T(), A.Ptr{2n, 0}}], vs, Lr.None.facts(s, b, n, me), Lt.Words(n, b, 4, 0, y, Me.Bit(lf), t), bs, Rs(links, o), s):
  (ha, ({==}, (V.known(Lr.None.facts(s, b, n, me), vs, G.Base(), A.Num{s}, Rs(links, o), ha, {==}), al)))

# it does not look for its own place, which it has: it is no first lane
def Look() -> Sh.Exp:
  Ma.And(Ma.And(Ma.Ne(G.V(G.Aside()), G.K(0)), Ma.Eq(G.V(G.Fail()), G.K(0))), Ma.Join(Ma.Eq(G.V(Ma.Run()), G.K(0)), G.V(G.Wish())))

def Works() -> Sh.Code:
  Ma.Let(Ma.Run(), Ma.Eq(G.M(G.K(17)), G.K(1)), G.When(Look(), G.Park.look()))

def Drops() -> Sh.Code:
  G.When(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(9), G.V(G.Bank()))), G.Hold(G.K(17), G.K(5), Ma.Let(G.Fail(), G.K(1), Ma.End())))

def part.is() -> {Wt.Part() == G.Seq(G.When(Ma.Eq(G.M(G.K(17)), G.K(1)), Drops()), Works()) : Sh.Code}:
  {==}

def looks(+l: U32, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +r: L.Room(vs), +ha: L.Has.all(V.Un(Lr.None.facts(s, b, n, me), Rs(links, o)), vs)) -> {V.Num(Look(), l, L.Puts(V.Un(Sets(), Rs(links, o)), vs), bs) == Some{0} : Maybe<&2, U32>}:
  +rs = Rs(links, o)
  +us = V.Un(Sets(), rs)
  +ws = L.Puts(us, vs)
  +a0 = {L.knows(us, vs, G.Aside(), 0, r, {==}, V.known(Lr.None.facts(s, b, n, me), vs, G.Aside(), A.Num{0}, rs, ha, {==})) : Bt.Vars.has(ws, G.Aside(), 0)}
  +f0 = {L.knows(us, vs, G.Fail(), 0, r, {==}, V.known(Lr.None.facts(s, b, n, me), vs, G.Fail(), A.Num{0}, rs, ha, {==})) : Bt.Vars.has(ws, G.Fail(), 0)}
  +w0 = {L.knows(us, vs, G.Wish(), 0, r, {==}, V.known(Lr.None.facts(s, b, n, me), vs, G.Wish(), A.Num{0}, rs, ha, {==})) : Bt.Vars.has(ws, G.Wish(), 0)}
  +r0 = {L.knows(us, vs, Ma.Run(), 0, r, {==}, {==}) : Bt.Vars.has(ws, Ma.Run(), 0)}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Aside(), 0), Some{0}, a0) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.ne{}, a, 0)), +x => Maybe.bind(&2, U32, U32, V.Num(Ma.Eq(G.V(G.Fail()), G.K(0)), l, ws, bs), y => Me.Bin.eval(Sh.Bin.and{}, x, y))), +x => Maybe.bind(&2, U32, U32, V.Num(Ma.Join(Ma.Eq(G.V(Ma.Run()), G.K(0)), G.V(G.Wish())), l, ws, bs), y => Me.Bin.eval(Sh.Bin.and{}, x, y))) == Some{0} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Fail(), 0), Some{0}, f0) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.eq{}, a, 0)), y => Me.Bin.eval(Sh.Bin.and{}, 0, y)), +x => Maybe.bind(&2, U32, U32, V.Num(Ma.Join(Ma.Eq(G.V(Ma.Run()), G.K(0)), G.V(G.Wish())), l, ws, bs), y => Me.Bin.eval(Sh.Bin.and{}, x, y))) == Some{0} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, Ma.Run(), 0), Some{0}, r0) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.eq{}, a, 0)), +x => Maybe.bind(&2, U32, U32, V.Num(G.V(G.Wish()), l, ws, bs), y => Me.Bin.eval(Sh.Bin.or{}, x, y))), y => Me.Bin.eval(Sh.Bin.and{}, 0, y)) == Some{0} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Wish(), 0), Some{0}, w0) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, y => Me.Bin.eval(Sh.Bin.or{}, 1, y)), y => Me.Bin.eval(Sh.Bin.and{}, 0, y)) == Some{0} : Maybe<&2, U32>}
  {==}

def works(+l: U32, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +lf: Bool, +y: U32, +t: U32, +r: L.Room(vs), +fi: A.Areas.fine(Rs(links, o)), +ha: L.Has.all(V.Un(Lr.None.facts(s, b, n, me), Rs(links, o)), vs), +al: V.All(Lt.Words(n, b, 4, 0, y, Me.Bit(lf), t), Rs(links, o), s, bs)) ->
  {T.Code(Works(), l, L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Rs(links, o)), vs), bs) == Some{Me.St{L.Puts(V.Un(Sets(), Rs(links, o)), vs), bs}} : Out()}:
  +rs = Rs(links, o)
  +vz = L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], rs), vs)
  +ws = L.Puts(V.Un(Sets(), rs), vs)
  Equal.trans(Out(), T.Code(Works(), l, vz, bs), T.Code(G.When(Look(), G.Park.look()), l, ws, bs), Some{Me.St{ws, bs}},
    Ds.sets(Ma.Run(), Ma.Eq(G.M(G.K(17)), G.K(1)), G.When(Look(), G.Park.look()), l, vz, bs, 0, R.value(Ma.Eq(G.M(G.K(17)), G.K(1)), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, Lr.None.facts(s, b, n, me), Lt.Words(n, b, 4, 0, y, Me.Bit(lf), t), bs, rs, s, A.Num{0}, r, fi, sure(vs, bs, links, o, s, n, b, me, lf, y, t, ha, al), {==})),
    Ws.when(Look(), G.Park.look(), l, ws, bs, 0, False{}, looks(l, vs, bs, links, o, s, n, b, me, r, ha), {==}))

def part(+l: U32, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +lf: Bool, +y: U32, +t: U32, +r: L.Room(vs), +fi: A.Areas.fine(Rs(links, o)), +ha: L.Has.all(V.Un(Lr.None.facts(s, b, n, me), Rs(links, o)), vs), +al: V.All(Lt.Words(n, b, 4, 0, y, Me.Bit(lf), t), Rs(links, o), s, bs)) ->
  {T.Code(Wt.Part(), l, L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Rs(links, o)), vs), bs) == Some{Me.St{L.Puts(V.Un(Sets(), Rs(links, o)), vs), bs}} : Out()}:
  +rs = Rs(links, o)
  +vz = L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], rs), vs)
  +ws = L.Puts(V.Un(Sets(), rs), vs)
  %Equal.sym(Sh.Code, Wt.Part(), G.Seq(G.When(Ma.Eq(G.M(G.K(17)), G.K(1)), Drops()), Works()), part.is()) : {T.Code(_, l, vz, bs) == Some{Me.St{ws, bs}} : Out()}
  Equal.trans(Out(), T.Goes(T.Code(G.When(Ma.Eq(G.M(G.K(17)), G.K(1)), Drops()), l, vz, bs), Works(), l), T.Code(Works(), l, vz, bs), Some{Me.St{ws, bs}},
    Equal.cong(Out(), Out(), m => T.Goes(m, Works(), l), T.Code(G.When(Ma.Eq(G.M(G.K(17)), G.K(1)), Drops()), l, vz, bs), Some{Me.St{vz, bs}},
      Ws.when(Ma.Eq(G.M(G.K(17)), G.K(1)), Drops(), l, vz, bs, 0, False{}, R.value(Ma.Eq(G.M(G.K(17)), G.K(1)), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, Lr.None.facts(s, b, n, me), Lt.Words(n, b, 4, 0, y, Me.Bit(lf), t), bs, rs, s, A.Num{0}, r, fi, sure(vs, bs, links, o, s, n, b, me, lf, y, t, ha, al), {==}), {==})),
    works(l, vs, bs, links, o, s, n, b, me, lf, y, t, r, fi, ha, al))

# Leave.end, when it hears nothing, or only in one bank that nobody wants the result
def leave(+l: U32, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +q: {(Lt.Here(me, w) && lf) == False{} : Bool}, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(Lt.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +r: L.Room(vs), +fi: A.Areas.fine(Rs(links, o)),
  +ha: L.Has.all(V.Un(Lt.Facts(s, b, n, me), Rs(links, o)), vs), +al: V.All(Lt.Words(n, b, 4, 0, y, Me.Bit(lf), t), Rs(links, o), s, bs)) -> {T.Code(G.Leave.end(), l, vs, bs) == Some{Me.St{L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], Rs(links, o)), vs), bs}} : Out()}:
  %q : {T.Code(G.Leave.end(), l, vs, bs) == R.Run(Ld.Act(Lt.Heard.none{}, _), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, Rs(links, o)) : Out()}
  Ld.all(vs, bs, links, o, s, l, n, b, Lt.Heard.none{}, me, w, lf, 4, y, t, h1, h8, hw, fi, r, ha, al)

def tail(+fs: V.Facts(), +links: Nat, +o: Nat, +vs: Xs(), h: L.Has.all(V.Un(Con{V.Fact{G.Aside(), A.Num{0}}, Con{V.Fact{G.Fail(), A.Num{0}}, Con{V.Fact{G.Wish(), A.Num{0}}, fs}}}, Rs(links, o)), vs)) -> L.Has.all(V.Un(fs, Rs(links, o)), vs):
  (_, (_, (_, g))) = h
  g

def second(+l: U32, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +hz: {Wt.Is.lent(me, 0) == True{} : Bool}, +q: {(Lt.Here(me, w) && lf) == False{} : Bool}, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(Lt.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +r: L.Room(vs), +fi: A.Areas.fine(Rs(links, o)),
  +ha: L.Has.all(V.Un(Lr.None.facts(s, b, n, me), Rs(links, o)), vs), +al: V.All(Lt.Words(n, b, 4, 0, y, Me.Bit(lf), t), Rs(links, o), s, bs)) -> {T.Code(Wt.Second(), l, vs, bs) == Some{Me.St{L.Puts(V.Un(Sets(), Rs(links, o)), vs), bs}} : Out()}:
  +rs = Rs(links, o)
  +fs = Lr.None.facts(s, b, n, me)
  +ps = Lt.Words(n, b, 4, 0, y, Me.Bit(lf), t)
  +vz = L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], rs), vs)
  +su = {(ha, ({==}, (V.known(fs, vs, G.Base(), A.Num{s}, rs, ha, {==}), al))) : R.Sure(Nil{}, vs, fs, ps, bs, rs, s)}
  Equal.trans(Out(), T.Code(Wt.Second(), l, vs, bs), T.Code(T.Then(G.Leave.end(), Wt.Part()), l, vs, bs), Some{Me.St{L.Puts(V.Un(Sets(), rs), vs), bs}},
    Ws.left.up(vs, bs, l, me, 0, V.known(fs, vs, G.Me(), A.Num{me}, rs, ha, {==}), V.known(fs, vs, G.Aside(), A.Num{0}, rs, ha, {==}), hz, R.value(Ma.Eq(G.M(G.K(17)), G.K(4)), l, Nil{}, vs, fs, ps, bs, rs, s, A.Num{1}, r, fi, su, {==})),
    Equal.trans(Out(), T.Code(T.Then(G.Leave.end(), Wt.Part()), l, vs, bs), T.Goes(T.Code(G.Leave.end(), l, vs, bs), Wt.Part(), l), Some{Me.St{L.Puts(V.Un(Sets(), rs), vs), bs}}, T.then(G.Leave.end(), Wt.Part(), l, vs, bs, {==}),
      Equal.trans(Out(), T.Goes(T.Code(G.Leave.end(), l, vs, bs), Wt.Part(), l), T.Code(Wt.Part(), l, vz, bs), Some{Me.St{L.Puts(V.Un(Sets(), rs), vs), bs}},
        Equal.cong(Out(), Out(), m => T.Goes(m, Wt.Part(), l), T.Code(G.Leave.end(), l, vs, bs), Some{Me.St{vz, bs}}, leave(l, vs, bs, links, o, s, n, b, me, w, lf, y, t, q, h1, h8, hw, r, fi, tail(Lt.Facts(s, b, n, me), links, o, vs, ha), al)),
        part(l, vs, bs, links, o, s, n, b, me, lf, y, t, r, fi, ha, al))))

# From Work.start on. v0: before the first part. sa: the start of the room of the lane
def ends(+l: U32, +v0: Xs(), +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +sa: U32, +e: {T.Code(X.First(), l, v0, bs) == Some{Me.St{vs, bs}} : Out()}, +hz: {Wt.Is.lent(me, 0) == True{} : Bool}, +q: {(Lt.Here(me, w) && lf) == False{} : Bool}, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(Lt.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +r: L.Room(vs), +fi: A.Areas.fine(Rs(links, o)),
  +hs: Bt.Vars.has(vs, G.Stage(), 0), +ha: L.Has.all(V.Un(Lr.None.facts(s, b, n, me), Rs(links, o)), vs), +al: V.All(Lt.Words(n, b, 4, 0, y, Me.Bit(lf), t), Rs(links, o), s, bs), +re: {Me.Read(bs, 0, U32.add(s, G.Reg.start())) == Some{sa} : Maybe<&2, U32>}) -> {T.Code(Dt.Rest(), l, v0, bs) == Some{Me.St{L.Puts(V.Un(Sets(), Rs(links, o)), vs), bs}} : Out()}:
  +rs = Rs(links, o)
  +us = V.Un(Sets(), rs)
  +ws = L.Puts(us, vs)
  Equal.trans(Out(), T.Code(Dt.Rest(), l, v0, bs), T.Code(Dt.Last(), l, ws, bs), Some{Me.St{ws, bs}},
    Equal.cong(Out(), Out(), m => T.Goes(m, Dt.Last(), l), T.Code(G.Work.start(), l, v0, bs), Some{Me.St{ws, bs}},
      Equal.trans(Out(), T.Code(G.Work.start(), l, v0, bs), T.Code(Wt.Second(), l, vs, bs), Some{Me.St{ws, bs}}, Ws.goes.of(v0, bs, vs, bs, l, e), second(l, vs, bs, links, o, s, n, b, me, w, lf, y, t, hz, q, h1, h8, hw, r, fi, ha, al))),
    Lr.over(l, ws, bs, s, sa, L.knows(us, vs, G.Stage(), 0, r, {==}, hs), L.knows(us, vs, Ma.Run(), 0, r, {==}, {==}), L.knows(us, vs, G.Base(), s, r, {==}, V.known(Lr.None.facts(s, b, n, me), vs, G.Base(), A.Num{s}, rs, ha, {==})), re))

# The pass
# --------

# the machine in the variables, as they are in vs
def Regs(+vs: Xs(), +rest: L.Sets()) -> L.Sets():
  Con{L.Known{Ma.Pc(), Ns.D(vs, Ma.Pc())}, Con{L.Known{Ma.Fp(), Ns.D(vs, Ma.Fp())}, Con{L.Known{Ma.Alt(), Ns.D(vs, Ma.Alt())}, Con{L.Known{Ma.Sp(), Ns.D(vs, Ma.Sp())}, Con{L.Known{Ma.Acc(), Ns.D(vs, Ma.Acc())}, Con{L.Known{G.Vars(), Ns.D(vs, G.Vars())}, rest}}}}}}

# what is known of the variables before Work.start goes on: ws. The run ends with ws, with Run 0 and T
def Ends.at(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +kn: L.Sets(), +fc: U32, +rs: A.Areas(), +ws: Xs()) -> Data:
  Gc.And(L.Has.all(Regs(vs, kn), ws), Gc.And(Bt.Vars.has(ws, G.Fc(), fc), Gc.And(Gc.And(Le.Enough(vs), {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}), {Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(Sets(), rs), ws), bs}} : Out()})))

def Ends(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      Hp.Ex(Xs(), ws => Ends.at(Gr.U(l), vs, bs, Lp.Then(two, l, tn, b, p, m, jo, se, rp, Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7), Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o)), Gr.U(fc), Lt.Areas(Y.Halves(two), o), ws))

def drop(+vs: Xs(), +kn: L.Sets(), +ws: Xs(), h: L.Has.all(Regs(vs, kn), ws)) -> L.Has.all(kn, ws):
  (_, (_, (_, (_, (_, (_, g)))))) = h
  g

def rested(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rp: U32, +rv: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +o: Nat, +sa: U32, +vz: Xs(), +ws: Xs(), +bs: Mm.Buffers, +e: {T.Code(X.First(), Gr.U(l), vz, bs) == Some{Me.St{ws, bs}} : Out()}, +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +q: {(Lt.Here(Gr.U(l), w) && lf) == False{} : Bool}, +fi: A.Areas.fine(Y.Areas(two)), +fa: A.Areas.fine(Lt.Areas(Y.Halves(two), o)), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +h1: L.Yes(Nat.is_le(1n, m)), +h8: L.Yes(Nat.is_le(m, 8n)),
  +al: V.All(Lt.Words(m, b, 4, 0, y, Me.Bit(lf), t), Lt.Areas(Y.Halves(two), o), Lw.At(l, two), bs), +re: {Me.Read(bs, 0, U32.add(Lw.At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}, +rw: L.Room(ws), +ht: L.Has.all(Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o)), ws), g: K.P2(Bt.Vars.has(ws, G.Stage(), 0), L.Has.all(V.Un(Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o)), ws))) ->
    {T.Code(Dt.Rest(), Gr.U(l), vz, bs) == Some{Me.St{L.Puts(V.Un(Sets(), Lt.Areas(Y.Halves(two), o)), ws), bs}} : Out()}:
  match g:
    case Tuple{+st, Tuple{+a0, Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, Tuple{+a5, +more}}}}}}}:
      ends(Gr.U(l), vz, ws, bs, Y.Halves(two), o, Lw.At(l, two), m, b, Gr.U(l), w, lf, y, t, sa, e, Lp.lent(Gr.U(l), ne), q, h1, h8, Lp.told(Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l)), ws, bs, two, l, b, w, fi, rw, a3, a4, a5, hw), rw, fa, st, (a0, (a1, (a2, (a3, (a4, (a5, more)))))), al, re)

def after(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +o: Nat, +rv: U32, +q: {(Lt.Here(Gr.U(l), w) && lf) == False{} : Bool}, +vs: Xs(), +bs: Mm.Buffers, +sa: U32, +one: {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == T.Code(Dt.Rest(), Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs) : Out()}, +en: Le.Enough(vs), +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +fi: A.Areas.fine(Y.Areas(two)), +fa: A.Areas.fine(Lt.Areas(Y.Halves(two), o)),
  +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +h1: L.Yes(Nat.is_le(1n, m)), +h8: L.Yes(Nat.is_le(m, 8n)), +al: V.All(Lt.Words(m, b, 4, 0, y, Me.Bit(lf), t), Lt.Areas(Y.Halves(two), o), Lw.At(l, two), bs), +re: {Me.Read(bs, 0, U32.add(Lw.At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>},
  k: Lq.Ends(Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs, Regs(vs, Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o))), Gr.U(fc))) ->
    Hp.Ex(Xs(), ws => Ends.at(Gr.U(l), vs, bs, Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o)), Gr.U(fc), Lt.Areas(Y.Halves(two), o), ws)):
  match k:
    case Tuple{+ws, Tuple{+e, Tuple{+n, Tuple{+hf, +hk}}}}:
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      +fs = Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l))
      +rs = Lt.Areas(Y.Halves(two), o)
      +kn = Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, fs, rs)
      +ht = {drop(vs, kn, ws, hk) : L.Has.all(kn, ws)}
      +len = {Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vz), List.length(&2, U32, vs), n, Lp.length(us, vs)) : {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}}
      +rw = {Lp.many(vs, ws, en, len) : L.Room(ws)}
      (ws, (hk, (hf, ((en, len), Equal.trans(Out(), Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), T.Code(Dt.Rest(), Gr.U(l), vz, bs), Some{Me.St{L.Puts(V.Un(Sets(), rs), ws), bs}}, one, rested(two, l, tn, b, p, m, jo, se, rp, rv, w, lf, y, t, o, sa, vz, ws, bs, e, ne, q, fi, fa, hw, h1, h8, al, re, rw, ht, Lw.drop(two, l, tn, b, p, m, jo, se, rp, rv, fs, rs, ws, ht)))))))

# LEMMA. The pass, whole
def passes(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +hv: Bt.Vars.has(vs, G.Vars(), Ns.D(vs, G.Vars())), h: Lw.Found(i, vs, bs), wa: Sm.Waits(i)) -> Ends(i, vs, bs):
  match i h wa:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{Tuple{+en, Tuple{+sl, +ne}}, Tuple{+ha, Tuple{Tuple{+fi, +fa}, Tuple{+tl, Tuple{+bo, Tuple{+hw, Tuple{Tuple{+h1, +h8}, Tuple{+al, +re}}}}}}}} +q:
      +r = Le.room(vs, en)
      +kk = Dl.Sets(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp)
      +rv = Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7)
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      +kt = Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o))
      +kn = Regs(vs, kt)
      +one = Equal.trans(Out(), Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, vs, bs), T.Code(Dt.Rest(), Gr.U(l), vz, bs), Dl.nine(Gr.U(l), vs, bs, r, Lp.nine.has(vs, two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, ha)),
        (%L.selfs(kk, vs, ha) : {Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, _, bs) == T.Code(Dt.Rest(), Gr.U(l), vz, bs) : Out()}; Dl.met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, vs, bs, Lp.nz(Gr.U(l), ne), fi, r, tl)))
      after(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, lf, y, t, o, rv, q, vs, bs, sa, one, en, ne, fi, fa, hw, h1, h8, al, re, Lp.quiet(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, rv, vs, bs, bw, e, xs, kn, r, sl, L.looks(kn, us, vs, r, {==}, (Ns.held(vs, Ma.Pc(), r, {==}), (Ns.held(vs, Ma.Fp(), r, {==}), (Ns.held(vs, Ma.Alt(), r, {==}), (Ns.held(vs, Ma.Sp(), r, {==}), (Ns.held(vs, Ma.Acc(), r, {==}), (hv,
        ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))), bo))
