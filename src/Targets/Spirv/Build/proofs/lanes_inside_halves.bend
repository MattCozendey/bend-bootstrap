# The forks that the lane notes in its turn
# =========================================
#
# After a turn that made a frame the lane looks at the flags of this frame, and notes it when one of them says so (N.Turn.half of ./lanes_now.bend). The walk may look there too (Fork of ./lanes_inside_more.bend), so the lane sees the same flags. LEMMA halves: both note the same.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_view.bend as O
import ./lanes_own_notes.bend as On
import ./lanes_own_rule.bend as Os
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_track.bend as Tr
import ./lanes_walk_turn.bend as Wt
import ./lanes_inside_store.bend as Sr
import ./lanes_inside_more.bend as Mr
import ./lanes_inside_headed.bend as Hx
import ./lanes_inside_flags.bend as Fl
import ./lanes_inside_ended.bend as En
import ./lanes_sprung.bend as Spr
import ../../Link/proofs/cells.bend as Ce
import ../../Machine/proofs/stores_both.bend as Bo2

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The size of control
# -------------------

def noted.size(+ys: N.Halfs(), +n: Nat, +s: S.Space, +u: Mm.Buffers, +t: Mm.Buffers, h: Hp.Ex(O.Ps(), ps => Gc.And(Wt.Kept(ys, n, s, ps), {O.Puts(ps, u) == Some{t} : Maybe<&2, Mm.Buffers>}))) -> {W.Size(t, 0) == W.Size(u, 0) : Mu()}:
  (+ps, (_, +e)) = h
  Wt.puts.size(ps, 0, u, t, e)

def size.seen(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, h: Wt.Sees(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, w, t, v)) -> {W.Size(t, 0) == W.Size(w, 0) : Mu()}:
  (_, (+kp, _)) = h
  noted.size(ys, n, s, w, t, Wt.kept.to(ys, n, s, w, t, kp))

def size.both(+w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +a: {W.Size(v, 0) == W.Size(w, 0) : Mu()}, +b: {W.Size(t, 0) == W.Size(w, 0) : Mu()}, +c: {W.Size(t2, 0) == W.Size(u, 0) : Mu()}, h: K.P2({W.Size(t2, 0) == W.Size(t, 0) : Mu()}, {W.Size(v2, 0) == W.Size(v, 0) : Mu()})) -> {W.Size(v2, 0) == W.Size(u, 0) : Mu()}:
  (+d, +e) = h
  K.trans3(Mu(), W.Size(v2, 0), W.Size(v, 0), W.Size(w, 0), W.Size(u, 0), e, a, K.trans3(Mu(), W.Size(w, 0), W.Size(t, 0), W.Size(t2, 0), W.Size(u, 0), Equal.sym(Mu(), W.Size(t, 0), W.Size(w, 0), b), Equal.sym(Mu(), W.Size(t2, 0), W.Size(t, 0), d), c))

# No new frame: no fork
# ---------------------

def Both(a: Mu(), +b: Mu()) -> Mu():
  Maybe.bind(&2, U32, U32, a, +i => Maybe.bind(&2, U32, U32, b, j => Me.Bin.eval(Sh.Bin.and{}, i, j)))

def none.num(+a: U32, +b: U32, +f: U32, +e: {U32.and(a, b) == 0 : U32}) -> {U32.is_eq(U32.and(U32.and(a, U32.and(b, f)), 1), 1) == False{} : Bool}:
  %Ce.u32.and.assoc(a, b, f) : {U32.is_eq(U32.and(_, 1), 1) == False{} : Bool}
  %Equal.sym(U32, U32.and(a, b), 0, e) : {U32.is_eq(U32.and(U32.and(_, f), 1), 1) == False{} : Bool}
  %Equal.sym(U32, U32.and(0, f), 0, Spr.zero.and(f)) : {U32.is_eq(U32.and(_, 1), 1) == False{} : Bool}
  {==}

def none.of(a: Mu(), b: Mu(), f: Mu(), h: {Both(a, b) == Some{0} : Mu()}) -> {N.Turn.is_fork(Both(a, Both(b, f))) == False{} : Bool}:
  match a b f:
    case None{} _ _:
      {==}
    case Some{_} None{} _:
      {==}
    case Some{_} Some{_} None{}:
      {==}
    case Some{+a} Some{+b} Some{+f}:
      none.num(a, b, f, K.some.inj(U32, U32.and(a, b), 0, h))

def Code() -> Sh.Exp:
  Ma.Eq(Ma.V(Ma.Code()), Ma.K(Ma.Op.number(Ma.Op.new{})))

def Frame() -> Sh.Exp:
  G.IsFrame(Ma.V(Ma.RH()))

def none(+ws: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +h: R.Is(Mr.New(), ws, u, 0)) -> {N.Turn.half(ws, v) == Nil{} : N.Halfs()}:
  +e = {none.of(Me.Exp.eval(Code(), 0, ws, v), Me.Exp.eval(Frame(), 0, ws, v), Me.Exp.eval(G.Flags(Ma.V(Ma.RL())), 0, ws, v), h) : {N.Turn.is_fork(Me.Exp.eval(N.Turn.forks(), 0, ws, v)) == False{} : Bool}}
  %Equal.sym(Bool, N.Turn.is_fork(Me.Exp.eval(N.Turn.forks(), 0, ws, v)), False{}, e) : {N.Half.if(_, ws) == Nil{} : N.Halfs()}
  {==}

# The flags of the new frame are the same in both
# -----------------------------------------------

def same(+ws: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, h: Hp.Ex(U32, x => Gc.And(R.Is(G.Flags(Ma.V(Ma.RL())), ws, u, x), R.Is(G.Flags(Ma.V(Ma.RL())), ws, v, x)))) -> {N.Turn.half(ws, v) == N.Turn.half(ws, u) : N.Halfs()}:
  (+x, (+a, +b)) = h
  +f = G.Flags(Ma.V(Ma.RL()))
  %Equal.trans(Mu(), Me.Exp.eval(f, 0, ws, u), Some{x}, Me.Exp.eval(f, 0, ws, v), a, Equal.sym(Mu(), Me.Exp.eval(f, 0, ws, v), Some{x}, b)) : {N.Half.if(N.Turn.is_fork(Both(Me.Exp.eval(Code(), 0, ws, v), Both(Me.Exp.eval(Frame(), 0, ws, v), _))), ws) == N.Turn.half(ws, u) : N.Halfs()}
  {==}

def halves.of(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +ws: Vs(), +u1: Mm.Buffers, +t3: Mm.Buffers, +v3: Mm.Buffers, +full: Gt.Full(ws), +z0: {W.Size(v3, 0) == W.Size(u1, 0) : Mu()}, +st: Sr.Stand(n9, g, x, l, cs, m, ks, s, p), +se: Wt.Sees(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), False{}, u1, t3, v3), h: Mr.Fork(Kr.Rule(n9, x, p), On.Notes(ys, n, s), ws, u1)) -> {N.Turn.half(ws, v3) == N.Turn.half(ws, u1) : N.Halfs()}:
  match h:
    case Inl{+e}:
      Equal.trans(N.Halfs(), N.Turn.half(ws, v3), Nil{}, N.Turn.half(ws, u1), none(ws, u1, v3, e), Equal.sym(N.Halfs(), N.Turn.half(ws, u1), Nil{}, none(ws, u1, u1, e)))
    case Inr{r}:
      same(ws, u1, v3, Fl.look(n9, g, x, l, cs, m, ks, s, p, ys, n, False{}, Ma.RL(), ws, t3, v3, u1, full, z0, st, se, r))

# LEMMA. The lane notes what the walk notes
def halves(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +more: Vs(), +ws: Vs(), +u1: Mm.Buffers, +us: Vs(), +v3: Mm.Buffers, +t3: Mm.Buffers, +ts: T.Touches(), +full: Gt.Full(ws), f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), h: Mr.More(l, N.Prog.two(g), Kr.Rule(n9, x, p), On.Notes(ys, n, s), vs, w, ws, u1), dn: En.Done(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1, us, v3, t3, ts)) -> {N.Turn.half(us, v3) == N.Turn.half(ws, u1) : N.Halfs()}:
  ((+z0, +st), ((_, +se), _)) = f
  (_, ((_, fk), _)) = h
  ((_, +al), (+se2, (+sm, _))) = dn
  +q = size.both(w, t, v, u1, t3, v3, z0, size.seen(n9, g, x, l, cs, m, ks, s, p, ys, n, last, w, t, v, se), size.seen(n9, g, x, l, cs, m, ks, s, p, ys, n, False{}, u1, t3, v3, se2), Bo2.sizes(t, v, ts, t3, v3, 0, sm))
  Equal.trans(N.Halfs(), N.Turn.half(us, v3), N.Turn.half(ws, v3), N.Turn.half(ws, u1), Equal.sym(N.Halfs(), N.Turn.half(ws, v3), N.Turn.half(us, v3), Tr.half.same(ws, us, v3, al)), halves.of(n9, g, x, l, cs, m, ks, s, p, ys, n, last, ws, u1, t3, v3, full, q, st, se2, fk))
