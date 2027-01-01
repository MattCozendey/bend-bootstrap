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
import ./lanes_steps.bend as Ns
import ./lanes_left_waited.bend as Wd
import ./lanes_state.bend as S
import ../../Machine/proofs/search.bend as Se

# The whole pass of a lane that has no work
# =========================================
#
# As ./lanes_left_waited.bend, for a lane whose link 17 is 0: it does not leave, and it does no work. So the pass only reads. Run is 0 after it, and no other variable that the save needs is new.

def Xs() -> Data:
  List<&2, U32>

def Out() -> Data:
  Maybe<&2, Me.St>

def Facts(+s: U32, +b: Bool, +me: U32) -> V.Facts():
  [V.Fact{G.Aside(), A.Num{0}}, V.Fact{G.Fail(), A.Num{0}}, V.Fact{G.Wish(), A.Num{0}}, V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}, V.Fact{G.Me(), A.Num{me}}]

def Words() -> V.Cells():
  [V.Cell{1n, 17, A.Num{0}}]

def Idle(+vs: Xs()) -> Xs():
  L.Puts([L.Known{Ma.Run(), 0}], vs)

def Has(+vs: Xs(), +links: Nat, +s: U32, +b: Bool, +me: U32) -> Data:
  L.Has.all(V.Un(Facts(s, b, me), Wt.Areas(links)), vs)

def looks(+l: U32, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +s: U32, +b: Bool, +me: U32, +r: L.Room(vs), +ha: Has(vs, links, s, b, me)) -> {V.Num(Wd.Look(), l, Idle(vs), bs) == Some{0} : Maybe<&2, U32>}:
  +rs = Wt.Areas(links)
  +us = {[L.Known{Ma.Run(), 0}] : L.Sets()}
  +ws = Idle(vs)
  +a0 = {L.knows(us, vs, G.Aside(), 0, r, {==}, V.known(Facts(s, b, me), vs, G.Aside(), A.Num{0}, rs, ha, {==})) : Bt.Vars.has(ws, G.Aside(), 0)}
  +f0 = {L.knows(us, vs, G.Fail(), 0, r, {==}, V.known(Facts(s, b, me), vs, G.Fail(), A.Num{0}, rs, ha, {==})) : Bt.Vars.has(ws, G.Fail(), 0)}
  +w0 = {L.knows(us, vs, G.Wish(), 0, r, {==}, V.known(Facts(s, b, me), vs, G.Wish(), A.Num{0}, rs, ha, {==})) : Bt.Vars.has(ws, G.Wish(), 0)}
  +r0 = {L.knows(us, vs, Ma.Run(), 0, r, {==}, {==}) : Bt.Vars.has(ws, Ma.Run(), 0)}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Aside(), 0), Some{0}, a0) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.ne{}, a, 0)), +x => Maybe.bind(&2, U32, U32, V.Num(Ma.Eq(G.V(G.Fail()), G.K(0)), l, ws, bs), y => Me.Bin.eval(Sh.Bin.and{}, x, y))), +x => Maybe.bind(&2, U32, U32, V.Num(Ma.Join(Ma.Eq(G.V(Ma.Run()), G.K(0)), G.V(G.Wish())), l, ws, bs), y => Me.Bin.eval(Sh.Bin.and{}, x, y))) == Some{0} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Fail(), 0), Some{0}, f0) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.eq{}, a, 0)), y => Me.Bin.eval(Sh.Bin.and{}, 0, y)), +x => Maybe.bind(&2, U32, U32, V.Num(Ma.Join(Ma.Eq(G.V(Ma.Run()), G.K(0)), G.V(G.Wish())), l, ws, bs), y => Me.Bin.eval(Sh.Bin.and{}, x, y))) == Some{0} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, Ma.Run(), 0), Some{0}, r0) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.eq{}, a, 0)), +x => Maybe.bind(&2, U32, U32, V.Num(G.V(G.Wish()), l, ws, bs), y => Me.Bin.eval(Sh.Bin.or{}, x, y))), y => Me.Bin.eval(Sh.Bin.and{}, 0, y)) == Some{0} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Wish(), 0), Some{0}, w0) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, y => Me.Bin.eval(Sh.Bin.or{}, 1, y)), y => Me.Bin.eval(Sh.Bin.and{}, 0, y)) == Some{0} : Maybe<&2, U32>}
  {==}

# the link 17 is 0
def asks(+l: U32, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +s: U32, +b: Bool, +me: U32, +r: L.Room(vs), +fi: A.Areas.fine(Wt.Areas(links)), +ha: Has(vs, links, s, b, me), +al: V.All(Words(), Wt.Areas(links), s, bs)) -> {V.Num(Ma.Eq(G.M(G.K(17)), G.K(1)), l, vs, bs) == Some{0} : Maybe<&2, U32>}:
  +rs = Wt.Areas(links)
  R.value(Ma.Eq(G.M(G.K(17)), G.K(1)), l, Nil{}, vs, Facts(s, b, me), Words(), bs, rs, s, A.Num{0}, r, fi, (ha, ({==}, (V.known(Facts(s, b, me), vs, G.Base(), A.Num{s}, rs, ha, {==}), al))), {==})

def part(+l: U32, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +s: U32, +b: Bool, +me: U32, +r: L.Room(vs), +fi: A.Areas.fine(Wt.Areas(links)), +ha: Has(vs, links, s, b, me), +al: V.All(Words(), Wt.Areas(links), s, bs)) -> {T.Code(Wt.Part(), l, vs, bs) == Some{Me.St{Idle(vs), bs}} : Out()}:
  +ws = Idle(vs)
  +as = asks(l, vs, bs, links, s, b, me, r, fi, ha, al)
  %Equal.sym(Sh.Code, Wt.Part(), G.Seq(G.When(Ma.Eq(G.M(G.K(17)), G.K(1)), Wd.Drops()), Wd.Works()), Wd.part.is()) : {T.Code(_, l, vs, bs) == Some{Me.St{ws, bs}} : Out()}
  Equal.trans(Out(), T.Goes(T.Code(G.When(Ma.Eq(G.M(G.K(17)), G.K(1)), Wd.Drops()), l, vs, bs), Wd.Works(), l), T.Code(Wd.Works(), l, vs, bs), Some{Me.St{ws, bs}},
    Equal.cong(Out(), Out(), m => T.Goes(m, Wd.Works(), l), T.Code(G.When(Ma.Eq(G.M(G.K(17)), G.K(1)), Wd.Drops()), l, vs, bs), Some{Me.St{vs, bs}}, Ws.when(Ma.Eq(G.M(G.K(17)), G.K(1)), Wd.Drops(), l, vs, bs, 0, False{}, as, {==})),
    Equal.trans(Out(), T.Code(Wd.Works(), l, vs, bs), T.Code(G.When(Wd.Look(), G.Park.look()), l, ws, bs), Some{Me.St{ws, bs}},
      Ds.sets(Ma.Run(), Ma.Eq(G.M(G.K(17)), G.K(1)), G.When(Wd.Look(), G.Park.look()), l, vs, bs, 0, as), Ws.when(Wd.Look(), G.Park.look(), l, ws, bs, 0, False{}, looks(l, vs, bs, links, s, b, me, r, ha), {==})))

def few(+vs: Xs(), +links: Nat, +s: U32, +b: Bool, +me: U32, h: Has(vs, links, s, b, me)) -> L.Has.all(V.Un(Wt.Facts(s, me, 0), Wt.Areas(links)), vs):
  (a, (_, (_, (c, (d, (_, (e, _))))))) = h
  (c, (d, (e, (a, Unit{}))))

# From Work.start on. v0: before the first part. sa: the start of the room of the lane
def ends(+l: U32, +v0: Xs(), +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +s: U32, +b: Bool, +me: U32, +sa: U32, +e: {T.Code(X.First(), l, v0, bs) == Some{Me.St{vs, bs}} : Out()}, +hz: {Wt.Is.lent(me, 0) == True{} : Bool}, +r: L.Room(vs), +fi: A.Areas.fine(Wt.Areas(links)), +hs: Bt.Vars.has(vs, G.Stage(), 0), +ha: Has(vs, links, s, b, me), +al: V.All(Words(), Wt.Areas(links), s, bs),
  +re: {Me.Read(bs, 0, U32.add(s, G.Reg.start())) == Some{sa} : Maybe<&2, U32>}) -> {T.Code(Dt.Rest(), l, v0, bs) == Some{Me.St{Idle(vs), bs}} : Out()}:
  +us = {[L.Known{Ma.Run(), 0}] : L.Sets()}
  +ws = Idle(vs)
  Equal.trans(Out(), T.Code(Dt.Rest(), l, v0, bs), T.Code(Dt.Last(), l, ws, bs), Some{Me.St{ws, bs}},
    Equal.cong(Out(), Out(), m => T.Goes(m, Dt.Last(), l), T.Code(G.Work.start(), l, v0, bs), Some{Me.St{ws, bs}},
      Equal.trans(Out(), T.Code(G.Work.start(), l, v0, bs), T.Code(Wt.Second(), l, vs, bs), Some{Me.St{ws, bs}}, Ws.goes.of(v0, bs, vs, bs, l, e),
        Equal.trans(Out(), T.Code(Wt.Second(), l, vs, bs), T.Code(Wt.Part(), l, vs, bs), Some{Me.St{ws, bs}}, Ws.stays.of(vs, bs, links, s, l, me, 0, 0, hz, {==}, fi, r, few(vs, links, s, b, me, ha), al), part(l, vs, bs, links, s, b, me, r, fi, ha, al)))),
    Lr.over(l, ws, bs, s, sa, L.knows(us, vs, G.Stage(), 0, r, {==}, hs), L.knows(us, vs, Ma.Run(), 0, r, {==}, {==}), L.knows(us, vs, G.Base(), s, r, {==}, V.known(Facts(s, b, me), vs, G.Base(), A.Num{s}, Wt.Areas(links), ha, {==})), re))

# The pass
# --------

# the variables before Work.start goes on
def Then(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rp: U32, +rv: U32) -> L.Sets():
  Con{L.Known{G.Ent(), U32.from_nat(m)}, Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, Facts(Lp.At(l, two), b, Gr.U(l)), Wt.Areas(Y.Halves(two)))}

def drop(+vs: Xs(), +two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rp: U32, +rv: U32, +ws: Xs(), h: L.Has.all(Wd.Regs(vs, Then(two, l, tn, b, p, m, jo, se, rp, rv)), ws)) -> K.P2(Bt.Vars.has(ws, G.Stage(), 0), Has(ws, Y.Halves(two), Lp.At(l, two), b, Gr.U(l))):
  (_, (_, (_, (_, (_, (_, (_, g))))))) = h
  Lp.drop(two, l, tn, b, p, m, jo, se, rp, rv, Facts(Lp.At(l, two), b, Gr.U(l)), Wt.Areas(Y.Halves(two)), ws, g)

# ws: the variables before Work.start goes on
def Ends(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +kn: L.Sets(), +fc: U32) -> Data:
  Hp.Ex(Xs(), ws => Gc.And(L.Has.all(Wd.Regs(vs, kn), ws), Gc.And(Bt.Vars.has(ws, G.Fc(), fc), Gc.And(Gc.And(Le.Enough(vs), {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}), {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{Idle(ws), bs}} : Out()}))))

def rested(+two: Nat, +l: Nat, +b: Bool, +sa: U32, +vz: Xs(), +ws: Xs(), +bs: Mm.Buffers, +e: {T.Code(X.First(), Gr.U(l), vz, bs) == Some{Me.St{ws, bs}} : Out()}, +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +fi: A.Areas.fine(Wt.Areas(Y.Halves(two))), +al: V.All(Words(), Wt.Areas(Y.Halves(two)), Lp.At(l, two), bs), +re: {Me.Read(bs, 0, U32.add(Lp.At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>},
  +rw: L.Room(ws), g: K.P2(Bt.Vars.has(ws, G.Stage(), 0), Has(ws, Y.Halves(two), Lp.At(l, two), b, Gr.U(l)))) -> {T.Code(Dt.Rest(), Gr.U(l), vz, bs) == Some{Me.St{Idle(ws), bs}} : Out()}:
  (st, ha) = g
  ends(Gr.U(l), vz, ws, bs, Y.Halves(two), Lp.At(l, two), b, Gr.U(l), sa, e, Lp.lent(Gr.U(l), ne), rw, fi, st, ha, al, re)

def after(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +sa: U32, +one: {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == T.Code(Dt.Rest(), Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs) : Out()}, +en: Le.Enough(vs), +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool},
  +fi: A.Areas.fine(Wt.Areas(Y.Halves(two))), +al: V.All(Words(), Wt.Areas(Y.Halves(two)), Lp.At(l, two), bs), +re: {Me.Read(bs, 0, U32.add(Lp.At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>},
  k: Lq.Ends(Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs, Wd.Regs(vs, Then(two, l, tn, b, p, m, jo, se, rp, rv)), Gr.U(fc))) -> Ends(vs, bs, l, Then(two, l, tn, b, p, m, jo, se, rp, rv), Gr.U(fc)):
  match k:
    case Tuple{+ws, Tuple{+e, Tuple{+n, Tuple{+hf, +hk}}}}:
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      +len = {Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vz), List.length(&2, U32, vs), n, Lp.length(us, vs)) : {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}}
      +rw = {Lp.many(vs, ws, en, len) : L.Room(ws)}
      (ws, (hk, (hf, ((en, len), Equal.trans(Out(), Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), T.Code(Dt.Rest(), Gr.U(l), vz, bs), Some{Me.St{Idle(ws), bs}}, one, rested(two, l, b, sa, vz, ws, bs, e, ne, fi, al, re, rw, drop(vs, two, l, tn, b, p, m, jo, se, rp, rv, ws, hk)))))))

# LEMMA. The pass, whole
def passes(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +bw: U32, +w: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +e: U32, +xs: Xs(), +sa: U32, +vs: Xs(), +bs: Mm.Buffers, +hv: Bt.Vars.has(vs, G.Vars(), Ns.D(vs, G.Vars())), +en: Le.Enough(vs), +sl: Se.Small(l), +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +ha: L.Has.all(Dl.Sets(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp), vs), +fi: A.Areas.fine(Y.Areas(two)),
  +tl: Dl.Told(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, bs), +bo: Lp.Board(two, l, b, bw, e, xs, vs, bs), +al: V.All(Words(), Wt.Areas(Y.Halves(two)), Lp.At(l, two), bs), +re: {Me.Read(bs, 0, U32.add(Lp.At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}) -> Ends(vs, bs, l, Then(two, l, tn, b, p, m, jo, se, rp, Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7)), Gr.U(fc)):
  +r = Le.room(vs, en)
  +kk = Dl.Sets(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp)
  +rv = Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7)
  +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
  +vz = L.Puts(us, vs)
  +kn = Wd.Regs(vs, Then(two, l, tn, b, p, m, jo, se, rp, rv))
  +one = Equal.trans(Out(), Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, vs, bs), T.Code(Dt.Rest(), Gr.U(l), vz, bs), Dl.nine(Gr.U(l), vs, bs, r, Lp.nine.has(vs, two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, ha)),
    (%L.selfs(kk, vs, ha) : {Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, _, bs) == T.Code(Dt.Rest(), Gr.U(l), vz, bs) : Out()}; Dl.met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, vs, bs, Lp.nz(Gr.U(l), ne), fi, r, tl)))
  after(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, rv, vs, bs, sa, one, en, ne, fi, al, re, Lp.quiet(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, rv, vs, bs, bw, e, xs, kn, r, sl, L.looks(kn, us, vs, r, {==}, (Ns.held(vs, Ma.Pc(), r, {==}), (Ns.held(vs, Ma.Fp(), r, {==}), (Ns.held(vs, Ma.Alt(), r, {==}), (Ns.held(vs, Ma.Sp(), r, {==}), (Ns.held(vs, Ma.Acc(), r, {==}), (hv,
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))), bo))
