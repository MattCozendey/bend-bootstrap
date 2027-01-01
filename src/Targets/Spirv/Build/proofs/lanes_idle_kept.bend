import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U3
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_idle_save.bend as Iv
import ../../Machine/proofs/passes.bend as Pa
import ./lanes_idle_state.bend as Is
import ./lanes_idle_vars.bend as Ia
import ./lanes_kept_back.bend as Kb
import ./lanes_kept_same.bend as Ks
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_pass.bend as Lp
import ./lanes_lane.bend as La
import ./lanes_ready_save.bend as Sv
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rests_regs.bend as Rr
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_waits_done.bend as Do
import ./lanes_waits_save.bend as Ws
import ./lanes_waits_vars.bend as Wv

# The variables that the save of an idle lane needs
# =================================================
#
# zs: the variables after its pass. The premises of LEMMA saves of ./lanes_idle_save.bend: LEMMAs stay and rests.

def Xs() -> Data:
  List<&2, U32>

def same(+vs: Xs(), +zs: Xs(), +i: U32, +x: U32, +a: {T.D(vs, i) == x : U32}, +b: Bt.Vars.has(zs, i, x)) -> {T.D(vs, i) == T.D(zs, i) : U32}:
  Equal.trans(U32, T.D(vs, i), x, T.D(zs, i), a, Equal.sym(U32, T.D(zs, i), x, Ws.d(zs, i, x, b)))

def control(+v: Mm.Buffers, +vs: Xs(), +zs: Xs(), +z: S.Cpu, c: S.Cpu.saved(z, v), r: Rr.Two.regs(z, vs), +hp: Bt.Vars.has(zs, Ma.Pc(), T.D(vs, Ma.Pc())), +hs: Bt.Vars.has(zs, Ma.Sp(), T.D(vs, Ma.Sp()))) -> Gc.And(S.Control.is(v, 9, T.D(zs, Ma.Sp())), S.Control.is(v, 6, T.D(zs, Ma.Pc()))):
  match z c r:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+a6, Tuple{_, Tuple{_, Tuple{+a9, _}}}} Tuple{+g6, +g9}:
      (Ws.val(Me.Read(v, 0, 9), zs, Ma.Sp(), sp, Ws.left(vs, zs, Ma.Sp(), sp, g9, hs), a9), Ws.val(Me.Read(v, 0, 6), zs, Ma.Pc(), pc, Ws.left(vs, zs, Ma.Pc(), pc, g6, hp), a6))

# LEMMA. l: the lane
def stay(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +rv: U32, +vs: Xs(), +zs: Xs(), +v: Mm.Buffers, +ba: Is.Bare(vs), +z: S.Cpu, +sv: S.Cpu.saved(z, v), +rg: Rr.Two.regs(z, vs), h: L.Has.all(Wv.Fin(1n+k, two, tn, b, p, Ia.Ents(vs), T.D(vs, G.Join()), T.D(vs, G.Spec()), 0, rv, 0, vs), zs)) -> Iv.Stay(vs, zs, v):
  match ba h:
    case Tuple{+f0, +p0} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+en, Tuple{+hf, Tuple{+hj, Tuple{_, Tuple{+hr, Tuple{_, Tuple{+pc, Tuple{_, Tuple{_, Tuple{+sp, _}}}}}}}}}}}}}}}}}}}}}}:
      ((same(vs, zs, G.Fc(), 0, Ws.d(vs, G.Fc(), 0, f0), hf), (same(vs, zs, G.Join(), T.D(vs, G.Join()), {==}, hj), (same(vs, zs, G.Ent(), U32.from_nat(Ia.Ents(vs)), Equal.sym(U32, U32.from_nat(Ia.Ents(vs)), T.D(vs, G.Ent()), U3.back(T.D(vs, G.Ent()))), en), same(vs, zs, G.Ripe(), 0, Ws.d(vs, G.Ripe(), 0, p0), hr)))),
        control(v, vs, zs, z, sv, rg, pc, sp))

# LEMMA
def rests(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rv: U32, +vs: Xs(), +zs: Xs(), +r: L.Room(zs), h: L.Has.all(Wv.Fin(1n+k, two, tn, b, p, m, jo, se, 0, rv, 0, vs), zs)) -> Sv.Rests(two, 1n+k, zs):
  match h:
    case Tuple{_, Tuple{+ba, Tuple{_, Tuple{_, Tuple{+re, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+fa, Tuple{_, Tuple{+hf, Tuple{_, Tuple{_, Tuple{+hr, _}}}}}}}}}}}}}}}}}:
      (r, ((fa, re), (ba, Ws.asks(zs, 0, 0, hf, hr, {==}))))

# What is there after the pass and the save. us: the memory after Kept.code
def Kept(+g: N.Prog, +k: Nat, +tn: U32, +b: Bool, +cl: S.Cells, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers) -> Data:
  Hp.Ex(U32, p => Hp.Ex(U32, rv => Hp.Ex(Xs(), zs => Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), U32.add(G.At.pieces(), Me.Bit(b)), p), {Me.Code.run(Pa.Pass(), Gr.U(1n+k), 0, 0, vs, bs) == Some{Me.St{zs, bs}} : Maybe<&2, Me.St>}),
    Gc.And(Gc.And(Bt.Vars.has(zs, Ma.Run(), 0), {List.length(&2, U32, zs) == List.length(&2, U32, vs) : Nat}), Gc.And(L.Has.all(Wv.Fin(1n+k, N.Prog.two(g), tn, b, p, Ia.Ents(vs), T.D(vs, G.Join()), T.D(vs, G.Spec()), 0, rv, 0, vs), zs), Iv.Gives(g, k, cl, zs, bs, us)))))))

def kept.of(+g: N.Prog, +k: Nat, +tn: U32, +b: Bool, +cl: S.Cells, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +us: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +hl: Gc.Le(2n+k, 64n), +sa: Kb.Saves(1n+k, N.Prog.two(g), Gr.U(1n+k), vs, bs, v, ws, us), +sm: Sw.Small(N.Prog.two(g)), +vw: S.View.of(bs, 1n+k, N.Prog.two(g), v), +s0: S.Control.is(v, 0, 0), +ba: Is.Bare(vs), +c4: {Me.Read(bs, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Maybe<&2, U32>}, +wh: L.Has.all(Lv.Where(1n+k, N.Prog.two(g), tn), vs),
    +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs), c: Hp.Ex(S.Cpu, z => S.Cpu.saved(z, v)), h: Ia.Ran(k, N.Prog.two(g), tn, b, vs, bs)) -> Kept(g, k, tn, b, cl, vs, bs, us):
  match c h:
    case Tuple{+z, +sv} Tuple{+p, Tuple{+rv, Tuple{+hp, Tuple{+zs, Tuple{+go, Tuple{Tuple{+en, Tuple{+r0, +ln}}, +fn}}}}}}:
      +two = N.Prog.two(g)
      +rg = {Do.low(z, k, two, tn, vs, bs, Ws.reads(z, two, 1n+k, bs, bs, v, K.p2.fst(Ks.Same(bs, bs), Sc.Shared.same(bs, bs), Iv.self(bs)), vw, sv), rs, ((en, c4), Do.base(1n+k, two, tn, vs, wh))) : Rr.Two.regs(z, vs)}
      (p, (rv, (zs, ((hp, go), ((r0, ln), (fn, Iv.saves(g, k, cl, vs, zs, bs, v, ws, us, hl, ro, sa, s0, stay(k, two, tn, b, p, rv, vs, zs, v, ba, z, sv, rg, fn), rests(k, two, tn, b, p, Ia.Ents(vs), T.D(vs, G.Join()), T.D(vs, G.Spec()), rv, vs, zs, Lp.many(vs, zs, en, ln), fn), (sm, vw))))))))

# LEMMA
def kept(+g: N.Prog, +k: Nat, +tn: U32, +b: Bool, +e: U32, +cl: S.Cells, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +us: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +s0: S.Control.is(v, 0, 0), +ba: Is.Bare(vs), +c4: {Me.Read(bs, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Maybe<&2, U32>}, +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs),
    vq: K.P2(Sw.Small(N.Prog.two(g)), S.View.of(bs, 1n+k, N.Prog.two(g), v)), h: Is.Base(k, N.Prog.two(g), tn, b, e, vs, bs, v, ws, us), +ra: Ia.Ran(k, N.Prog.two(g), tn, b, vs, bs)) -> Kept(g, k, tn, b, cl, vs, bs, us):
  match vq h:
    case Tuple{+sm, +vw} Tuple{_, Tuple{Tuple{+sa, +hl}, Tuple{Tuple{+wh, _}, _}}}:
      kept.of(g, k, tn, b, cl, vs, bs, v, ws, us, ro, hl, sa, sm, vw, s0, ba, c4, wh, rs, Do.saved(N.Prog.two(g), 1n+k, bs, v, sm, vw), ra)
