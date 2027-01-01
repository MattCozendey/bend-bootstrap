# What the whole pass of a jump writes, with the saves before and behind it
# ========================================================================
#
# The two zone sets that the state asks for (Stays of ./lanes_joins_lane.bend), from chain and keeps of ./lanes_behind_keeps.bend: the words that the jump writes in the slice are in the frames of the lane (Frame).
# LEMMA ran: the buffers behind the operation and at the end of the pass, once, for both sets. LEMMA stays: with the saves

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/passes.bend as Pa
import ../../../../Shared/proofs/u32.bend as U
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_last_jump.bend as Lj
import ./lanes_pops_turn.bend as Pt
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_pass_behind.bend as Bh
import ./lanes_on_view.bend as V
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/keeps.bend as Ke
import ../../Machine/proofs/stores.bend as Ts
import ../../../../Shared/proofs/u32_group.bend as Gu
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/lets.bend as Le
import ./lanes_saved.bend as Sa
import ./lanes_turn_keeps.bend as Tk
import ./lanes_known_on.bend as Ko
import ./lanes_joins_keeps.bend as Jk
import ./lanes_save_keeps.bend as Sk
import ./lanes_jump_steps.bend as Js
import ../../Machine/proofs/group.bend as Sl
import ./lanes_rest.bend as Re
import ./lanes_joins_slice.bend as Jz
import ./lanes_joins_lane.bend as Jl
import ./lanes_quits_wide.bend as Qw
import ./lanes_now.bend as N
import ./lanes_behind_keeps.bend as Kp

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Ms() -> Data:
  Maybe<&2, Me.St>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The words of the frames
# -----------------------

def Frame(js: Vs(), +two: Nat) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      Gc.And(Hp.Ex(Nat, i => Gc.And({Gu.U(i) == j : U32}, Gc.And(Gc.Le(66n, i), Gc.Le(1n+i, Sl.Slice.links(two))))), Frame(rest, two))

def thin.at(+l: Nat, +two: Nat, +j: U32, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), h: Hp.Ex(Nat, i => Gc.And({Gu.U(i) == j : U32}, Gc.And(Gc.Le(66n, i), Gc.Le(1n+i, Sl.Slice.links(two)))))) -> Yes(Tt.Writes(Jk.Thin(Jk.Start(l, two), two), 0, U32.add(Ko.Start(l, two), j))):
  (+i, (+e, (a, b))) = h
  %e : Yes(Tt.Writes(Jk.Thin(Jk.Start(l, two), two), 0, U32.add(Ko.Start(l, two), _)))
  Jk.thin.in(l, two, i, hl, ro, a, b)

def thin(js: Vs(), +l: Nat, +two: Nat, +ys: Zo.Zones(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), h: Frame(js, two)) -> Tk.Control.in(js, List.append(&2, Zo.Zone, Jk.Thin(Jk.Start(l, two), two), ys), Ko.Start(l, two)):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{+j, +rest} Tuple{a, r}:
      (Qw.more(Jk.Thin(Jk.Start(l, two), two), ys, 0, U32.add(Ko.Start(l, two), j), thin.at(l, two, j, hl, ro, a)), thin(rest, l, two, ys, hl, ro, r))

def low.at(+l: Nat, +two: Nat, +zs: Zo.Zones(), +j: U32, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), z: Jk.Low(l, two, zs), h: Hp.Ex(Nat, i => Gc.And({Gu.U(i) == j : U32}, Gc.And(Gc.Le(66n, i), Gc.Le(1n+i, Sl.Slice.links(two)))))) -> Yes(Tt.Writes(zs, 0, U32.add(Ko.Start(l, two), j))):
  (c, _) = z
  (+i, (+e, (a, b))) = h
  %e : Yes(Tt.Writes(zs, 0, U32.add(Ko.Start(l, two), _)))
  Jk.low(l, two, zs, i, K.le.trans(6n, 66n, i, K.le.add(6n, 60n), a), b, hl, ro, c)

def low(js: Vs(), +l: Nat, +two: Nat, +zs: Zo.Zones(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +z: Jk.Low(l, two, zs), h: Frame(js, two)) -> Tk.Control.in(js, zs, Ko.Start(l, two)):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{+j, +rest} Tuple{a, r}:
      (low.at(l, two, zs, j, hl, ro, z, a), low(rest, l, two, zs, hl, ro, z, r))

# what each lane saves, in the fewer zones with others
def spots(xs: Ke.Spots(), +zs: Zo.Zones(), +ys: Zo.Zones(), +s: U32, +h: U32, i: Sk.Spots.in(xs, zs, s, h)) -> Sk.Spots.in(xs, List.append(&2, Zo.Zone, zs, ys), s, h):
  match xs i:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, r}:
      (Qw.more(zs, ys, 0, Ke.At(x, s, h), a), spots(rest, zs, ys, s, h, r))

# The pass, once
# --------------

def Ran(+n: U32, +x: Me.St, +ps: Vs(), +u: Mm.Buffers, +qs: Vs(), +u2: Mm.Buffers, +start: U32, +size: Nat, +b4: Mm.Buffers, +b5: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.And({Lc.Behind(n, x) == Me.St{ps, b4} : Me.St}, {L.Run(Pa.Pass(), n, x) == L.Does(Lc.After.code(), n, Lc.Behind(n, x)) : Ms()}), V.Sees(ps, u, b4, start, size)), Gc.And({L.Does(Lc.Quiet.code(), n, Me.St{ps, b4}) == Some{Me.St{qs, b5}} : Ms()}, V.Sees(qs, u2, b5, start, size)))

def bufs(+x: Me.St, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +a: {x == Me.St{vs, bs} : Me.St}, +b: {x == Me.St{ws, cs} : Me.St}) -> {bs == cs : Mm.Buffers}:
  Equal.cong(Me.St, Mm.Buffers, t => C.St.bs(t), Me.St{vs, bs}, Me.St{ws, cs}, Equal.trans(Me.St, Me.St{vs, bs}, x, Me.St{ws, cs}, Equal.sym(Me.St, x, Me.St{vs, bs}, a), b))

def same.end(+n: U32, +ps: Vs(), +qs: Vs(), +b4: Mm.Buffers, +b5: Mm.Buffers, +c4: Mm.Buffers, +c5: Mm.Buffers, +e: {c4 == b4 : Mm.Buffers}, +a: {L.Does(Lc.Quiet.code(), n, Me.St{ps, b4}) == Some{Me.St{qs, b5}} : Ms()}, +b: {L.Does(Lc.Quiet.code(), n, Me.St{ps, c4}) == Some{Me.St{qs, c5}} : Ms()}) -> {c5 == b5 : Mm.Buffers}:
  Equal.cong(Me.St, Mm.Buffers, t => C.St.bs(t), Me.St{qs, c5}, Me.St{qs, b5}, K.some.inj(Me.St, Me.St{qs, c5}, Me.St{qs, b5}, Equal.trans(Ms(), Some{Me.St{qs, c5}}, L.Does(Lc.Quiet.code(), n, Me.St{ps, b4}), Some{Me.St{qs, b5}},
    Equal.sym(Ms(), L.Does(Lc.Quiet.code(), n, Me.St{ps, b4}), Some{Me.St{qs, c5}}, (%e : {L.Does(Lc.Quiet.code(), n, Me.St{ps, _}) == Some{Me.St{qs, c5}} : Ms()}; b)), a)))

def both(+n: U32, +x: Me.St, +ps: Vs(), +u: Mm.Buffers, +qs: Vs(), +u2: Mm.Buffers, +start: U32, +size: Nat, +zs: Zo.Zones(), +ys: Zo.Zones(), h: Kp.Passed(n, x, ps, u, qs, u2, start, size, zs), g: Kp.Passed(n, x, ps, u, qs, u2, start, size, ys)) ->
  Hp.Ex(Mm.Buffers, b4 => Hp.Ex(Mm.Buffers, b5 => Gc.And(Ran(n, x, ps, u, qs, u2, start, size, b4, b5), Gc.And(Sa.Like(zs, C.St.bs(x), b5), Sa.Like(ys, C.St.bs(x), b5))))):
  match h g:
    case Tuple{+b4, Tuple{+b5, Tuple{Tuple{Tuple{+a, +r}, +s}, Tuple{Tuple{+d, +t}, +k}}}} Tuple{+c4, Tuple{+c5, Tuple{Tuple{Tuple{+a2, _}, _}, Tuple{Tuple{+d2, _}, +k2}}}}:
      (b4, (b5, ((((a, r), s), (d, t)), (k, (%same.end(n, ps, qs, b4, b5, c4, c5, bufs(Lc.Behind(n, x), ps, c4, ps, b4, a2, a), d, d2) : Sa.Like(ys, C.St.bs(x), _); k2)))))

def Zs(+g: N.Prog, +l: Nat, +cs: S.Cells) -> Zo.Zones():
  Re.Zones(g, l, cs, Nil{}, Nil{}, Nil{})

def Ys(+g: N.Prog, +l: Nat, +gs: Re.Spots()) -> Zo.Zones():
  Jz.Zones(Jk.Start(l, N.Prog.two(g)), N.Prog.two(g), gs)

# the end of the pass as chain wants it. gs: the places in the memory that it writes
def Wrote(+g: N.Prog, +l: Nat, +cs: S.Cells, +gs: Re.Spots(), +v: Mm.Buffers, +ps: Vs(), +u: Mm.Buffers, +qs: Vs(), +u2: Mm.Buffers, +js: Vs(), +ks: Vs(), +js2: Vs(), +ks2: Vs()) -> Data:
  Gc.And(J.Runs(Lc.Quiet.code(), ps, u, qs, u2), Gc.And(Gc.And(Gc.And(J.Writes(v, u, js, ks), Frame(js, N.Prog.two(g))), Gc.And(Tk.Cells.in(ks, Zs(g, l, cs)), Tk.Cells.in(ks, Ys(g, l, gs)))), Gc.And(Gc.And(J.Writes(u, u2, js2, ks2), Frame(js2, N.Prog.two(g))), Gc.And(Tk.Cells.in(ks2, Zs(g, l, cs)), Tk.Cells.in(ks2, Ys(g, l, gs))))))

def slice.on(+g: N.Prog, +l: Nat, +cs: S.Cells) -> Yes(Sa.Zones.on(Zs(g, l, cs), 0)):
  {==}

# LEMMA
def ran(+o: Bh.Jump, +g: N.Prog, +l: Nat, +cs: S.Cells, +gs: Re.Spots(), +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +xs: Vs(), +c: U32, +k: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +qs: Vs(), +u2: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +lx: Pt.Long(xs), +s: V.Sees(vs, v, bs, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g))), +f: Js.Four(o, vs, v, xs, c, k, a, ws, u, ps),
  +js: Vs(), +ks: Vs(), +js2: Vs(), +ks2: Vs(), en: Wrote(g, l, cs, gs, v, ps, u, qs, u2, js, ks, js2, ks2)) -> Hp.Ex(Mm.Buffers, b4 => Hp.Ex(Mm.Buffers, b5 => Gc.And(Ran(Gu.U(l), Me.St{vs, bs}, ps, u, qs, u2, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g)), b4, b5), Gc.And(Sa.Like(Zs(g, l, cs), bs, b5), Sa.Like(Ys(g, l, gs), bs, b5))))):
  match en:
    case Tuple{+ru, Tuple{Tuple{Tuple{+w1, +f1}, Tuple{+a1, +b1}}, Tuple{Tuple{+w2, +f2}, Tuple{+a2, +b2}}}}:
      +two = N.Prog.two(g)
      +zs = Zs(g, l, cs)
      +ys = Ys(g, l, gs)
      +lo = {Jk.step(g, l, cs, Nil{}, Nil{}, Nil{}) : Jk.Low(l, two, zs)}
      both(Gu.U(l), Me.St{vs, bs}, ps, u, qs, u2, Ko.Start(l, two), Ko.Size(two), zs, ys,
        Kp.chain(o, Gu.U(l), vs, v, bs, xs, c, k, a, ws, u, ps, qs, u2, Ko.Start(l, two), Ko.Size(two), zs, lx, s, f, js, ks, js2, ks2, (ru, ((w1, (low(js, l, two, zs, hl, ro, lo, f1), a1)), (w2, (low(js2, l, two, zs, hl, ro, lo, f2), a2)))), slice.on(g, l, cs)),
        Kp.chain(o, Gu.U(l), vs, v, bs, xs, c, k, a, ws, u, ps, qs, u2, Ko.Start(l, two), Ko.Size(two), ys, lx, s, f, js, ks, js2, ks2, (ru, ((w1, (thin(js, l, two, Sa.Spots(gs), hl, ro, f1), b1)), (w2, (thin(js2, l, two, Sa.Spots(gs), hl, ro, f2), b2)))), {==}))

# LEMMA. u0, w0: the saves before the pass and at its end
def stays(+g: N.Prog, +l: Nat, +cs: S.Cells, +gs: Re.Spots(), +vs: Vs(), +bs: Mm.Buffers, +qs: Vs(), +ds: Mm.Buffers, +u0: Me.St, +w0: Me.St, +v: Mm.Buffers, +v2: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +r: Le.Room(vs), +r2: Le.Room(qs), +h1: Ke.Has(vs, G.Rel(), Ko.Rel(N.Prog.two(g))), +h2: Ke.Has(qs, G.Rel(), Ko.Rel(N.Prog.two(g))),
  +s1: V.Sees(vs, v, bs, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g))), +s2: V.Sees(qs, v2, ds, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g))), lk: Gc.And(Sa.Like(Zs(g, l, cs), bs, ds), Sa.Like(Ys(g, l, gs), bs, ds)), +su: {L.Does(L.Save.code(), Gu.U(l), Me.St{vs, bs}) == Some{u0} : Ms()}, +sw: {L.Does(L.Save.code(), Gu.U(l), Me.St{qs, ds}) == Some{w0} : Ms()}, +c1: Jk.Calm(vs, v), +c2: Jk.Calm(qs, v2)) -> Jl.Stays(g, l, gs, cs, C.St.bs(u0), C.St.bs(w0)):
  (+a, +b) = lk
  +two = N.Prog.two(g)
  (Kp.keeps(l, two, Ys(g, l, gs), vs, bs, qs, ds, u0, w0, v, v2, spots(Sk.Saved(), Jk.Thin(Jk.Start(l, two), two), Sa.Spots(gs), Ko.Start(l, two), Ko.Rel(two), Jk.thin.saved(l, two, hl, ro)), r, r2, h1, h2, s1, s2, b, su, sw, c1, c2),
    Kp.keeps(l, two, Zs(g, l, cs), vs, bs, qs, ds, u0, w0, v, v2, Jk.saved(l, two, Zs(g, l, cs), hl, ro, Jk.step(g, l, cs, Nil{}, Nil{}, Nil{})), r, r2, h1, h2, s1, s2, a, su, sw, c1, c2))
