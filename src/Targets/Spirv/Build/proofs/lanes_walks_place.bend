# The machine goes on to the call
# ==============================
#
# It is 1 + p turns before the call, or p turns after this one: each place of the way back of ./lanes_now.bend has its instruction, and ./lanes_walks_loads.bend has the turn of each.
#
# LEMMA turned: so from any place that is no start of a call.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah2
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Code/impl.bend as Cd
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/step.bend as Sp
import ../../Machine/proofs/tail.bend as Tl
import ../../Machine/proofs/fetch.bend as Fe
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/block.bend as Bl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_steps.bend as T
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_ticks.bend as Ti
import ./lanes_loads.bend as Lo
import ./lanes_loads_turns.bend as Lt
import ./lanes_loads_proof.bend as Lp
import ./lanes_placed.bend as Pd
import ./lanes_inside_slice.bend as Is
import ./lanes_inside_links.bend as Il
import ./lanes_inside_save.bend as Sv
import ./lanes_inside_ahead.bend as Ah
import ./lanes_mark_chosen.bend as Mc
import ./lanes_boots_act.bend as Ba
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_jumps.bend as J
import ./lanes_frame.bend as Le
import ./lanes_walks_head.bend as Hd
import ./lanes_walks_puts.bend as Pu
import ./lanes_walks_view.bend as Vw
import ./lanes_walks_loads.bend as Wl

def Vs() -> Data:
  List<&2, U32>

def Code.xs() -> Data:
  List<&2, Cd.Instr>

# What a code begins with
# -----------------------

def Pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def Tail(xs: Code.xs()) -> Code.xs():
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# the word that a move takes
def Which(xs: Code.xs()) -> Nat:
  match xs:
    case Con{Cd.Instr{_, Cd.Ref.cell{_, i}, _, _, _}, _}:
      i
    case _:
      0n

def Op(xs: Code.xs()) -> U32:
  match xs:
    case Con{Cd.Instr{o, _, _, _, _}, _}:
      Ma.Op.number(o)
    case _:
      0

def no.move(-X: Type, +h: Nat, +xs: Code.xs(), +i: Nat, +rest: Code.xs(), e: {Con{Lo.Moves(h), xs} == Con{Cd.Instr{Ma.Op.arg{}, Cd.Ref.cell{0n, i}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest} : Code.xs()}) -> X:
  K.ft(X, Equal.cong(Code.xs(), Bool, l => U32.is_eq(Op(l), Ma.Op.number(Ma.Op.move{})), Con{Lo.Moves(h), xs}, Con{Cd.Instr{Ma.Op.arg{}, Cd.Ref.cell{0n, i}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, e))

def up(+i: Nat, +n: Nat, +ar: Nat, +e: {Nat.add(n, i) == ar : Nat}) -> Gc.Le(i, ar):
  %e : Gc.Le(i, _)
  K.le.right(n, i)

def fewer(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +vs: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +pc: U32, +n: Nat, +lt: Gc.Le(n, U32.to_nat(ar)), h: Wl.Known(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc)) -> Gc.Le(n, tp):
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{Tuple{_, Tuple{+tl, _}}, _}}, _}, _}:
      K.le.trans(n, U32.to_nat(ar), tp, lt, tl)

def far.eq(+j: Nat, +i: Nat, +ar: Nat, e: {Nat.add(2n+j, 1n+i) == ar : Nat}) -> {Nat.add(j, 3n+i) == ar : Nat}:
  Equal.trans(Nat, Nat.add(j, 3n+i), 2n+Nat.add(j, 1n+i), ar, Equal.trans(Nat, Nat.add(j, 3n+i), 1n+Nat.add(j, 2n+i), 2n+Nat.add(j, 1n+i), K.add.succ(j, 2n+i), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(j, 2n+i), 1n+Nat.add(j, 1n+i), K.add.succ(j, 1n+i))), e)

def far.le(+j: Nat, +i: Nat, +ar: Nat, e: {Nat.add(2n+j, 1n+i) == ar : Nat}) -> Gc.Le(2n+i, ar):
  K.le.trans(2n+i, 3n+i, ar, K.le.right(1n, 2n+i), up(3n+i, j, ar, far.eq(j, i, ar, e)))

# All of the next instructions are there
# --------------------------------------

def begins(k: Nat, +bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +vs: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +pc: U32, +more: Vs(), +x: S.Cpu, +p: Nat, +i: Nat, +kc: U32, +kn: Wl.Known(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc), +ei: {Nat.add(k, 1n+i) == U32.to_nat(ar) : Nat}, +wd: Ls.Words(Hp.Mem.words(i, m, a), nn, u, 0, Lo.A(tp)), e: {1n+p == 2n+k : Nat}, +b: Bl.Block(Lo.Code(k, i, ar), nn, u, pc, kc)) -> Ah.Came(1n+p, N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, c, w, S.Cells{m, shown, ns, ss}, s, x, u, vs, more, v):
  match k:
    case 0n:
      +lt = {up(1n+i, 0n, U32.to_nat(ar), ei) : Gc.Le(1n+i, U32.to_nat(ar))}
      Wl.move(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, more, x, p, 0n, i, i, kc, [Cd.Instr{Ma.Op.goto_one{}, Cd.Ref.local{1n}, Cd.Ref.local{2n}, U32.from_nat(i), Cd.Word32.k{ar}}], kn, lt, ei, fewer(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, 1n+i, lt, kn), Equal.cong(Nat, Nat, n => Pred(n), 1n+p, 2n, e), {==}, wd, b)
    case 1n:
      +lt = {up(1n+i, 1n, U32.to_nat(ar), ei) : Gc.Le(1n+i, U32.to_nat(ar))}
      Wl.arg(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, more, x, p, 1n, i, i, kc, Lo.Code(0n, 1n+i, ar), kn, lt, ei, fewer(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, 1n+i, lt, kn), Equal.cong(Nat, Nat, n => Pred(n), 1n+p, 3n, e), {==}, wd, b)
    case 2n+(+j):
      +lt = {far.le(j, i, U32.to_nat(ar), ei) : Gc.Le(2n+i, U32.to_nat(ar))}
      +lt1 = {K.le.trans(1n+i, 2n+i, U32.to_nat(ar), K.le.right(1n, 1n+i), lt) : Gc.Le(1n+i, U32.to_nat(ar))}
      Wl.move(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, more, x, p, 2n+j, i, 1n+i, kc, Con{Cd.Instr{Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, 0, Cd.Word32.k{U32.from_nat(i)}}, Lo.Code(j, 2n+i, ar)}, kn, lt, ei, fewer(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, 1n+i, lt1, kn), Equal.cong(Nat, Nat, n => Pred(n), 1n+p, 4n+j, e), {==}, wd, b)

# The local 2 has its word
# ------------------------

def word.is(+h: Nat, +i: Nat, +m: H.Mem(), +a: Nat, +nn: Lr.Nums, +u: Mm.Buffers, +tp: Nat, +e: {h == i : Nat}, x: Ls.Has(nn, Nt.Mem.get(m, Nat.add(h, a)), u, 0, 2n+Lo.F(tp))) -> Ls.Has(nn, Nt.Mem.get(m, Nat.add(i, a)), u, 0, 2n+Lo.F(tp)):
  %e : Ls.Has(nn, Nt.Mem.get(m, Nat.add(_, a)), u, 0, 2n+Lo.F(tp))
  x

def holds(k: Nat, +bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +vs: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +pc: U32, +more: Vs(), +x: S.Cpu, +p: Nat, +i: Nat, +kc: U32, +xs: Code.xs(), +h: Nat, +kn: Wl.Known(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc), +ei: {Nat.add(k, 1n+i) == U32.to_nat(ar) : Nat}, +wd: Ls.Words(Hp.Mem.words(i, m, a), nn, u, 0, Lo.A(tp)), +e: {1n+p == 1n+k : Nat}, +ec: {Con{Lo.Moves(h), xs} == Lo.Code(k, i, ar) : Code.xs()}, +b: Bl.Block(xs, nn, u, pc, kc), +x0: Ls.Has(nn, Nt.Mem.get(m, Nat.add(h, a)), u, 0, 2n+Lo.F(tp))) -> Ah.Came(1n+p, N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, c, w, S.Cells{m, shown, ns, ss}, s, x, u, vs, more, v):
  match k:
    case 0n:
      +lt = {up(1n+i, 0n, U32.to_nat(ar), ei) : Gc.Le(1n+i, U32.to_nat(ar))}
      %Equal.sym(Nat, p, 0n, Equal.cong(Nat, Nat, n => Pred(n), 1n+p, 1n, e)) : Ah.Came(1n+_, N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, c, w, S.Cells{m, shown, ns, ss}, s, x, u, vs, more, v)
      Wl.goto.has(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, more, x, i, kc, kn, lt, ei, fewer(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, 1n+i, lt, kn), wd, (%Equal.cong(List<&2, Cd.Instr>, List<&2, Cd.Instr>, l => Tail(l), Con{Lo.Moves(h), xs}, Lo.Code(0n, i, ar), ec) : Bl.Block(_, nn, u, pc, kc); b), word.is(h, i, m, a, nn, u, tp, Equal.cong(Code.xs(), Nat, l => Which(l), Con{Lo.Moves(h), xs}, Lo.Code(0n, i, ar), ec), x0))
    case 1n:
      no.move(Ah.Came(1n+p, N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, c, w, S.Cells{m, shown, ns, ss}, s, x, u, vs, more, v), h, xs, i, Lo.Code(0n, 1n+i, ar), ec)
    case 2n+(+j):
      +lt = {far.le(j, i, U32.to_nat(ar), ei) : Gc.Le(2n+i, U32.to_nat(ar))}
      +lt1 = {K.le.trans(1n+i, 2n+i, U32.to_nat(ar), K.le.right(1n, 1n+i), lt) : Gc.Le(1n+i, U32.to_nat(ar))}
      Wl.two.has(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, more, x, p, j, i, kc, Lo.Code(j, 2n+i, ar), kn, lt, lt1, far.eq(j, i, U32.to_nat(ar), ei), fewer(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, 1n+i, lt1, kn), fewer(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, 2n+i, lt, kn), Equal.cong(Nat, Nat, n => Pred(n), 1n+p, 3n+j, e), {==}, wd, (%Equal.cong(List<&2, Cd.Instr>, List<&2, Cd.Instr>, l => Tail(l), Con{Lo.Moves(h), xs}, Lo.Code(2n+j, i, ar), ec) : Bl.Block(_, nn, u, pc, kc); b), Wl.word.u(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, i, lt1, kn),
        word.is(h, 1n+i, m, a, nn, u, tp, Equal.cong(Code.xs(), Nat, l => Which(l), Con{Lo.Moves(h), xs}, Lo.Code(2n+j, i, ar), ec), x0))

# Any place
# ---------

def place(+k: Nat, +bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +vs: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +pc: U32, +more: Vs(), +x: S.Cpu, +p: Nat, +i: Nat, +kc: U32, +xs: Code.xs(), +kn: Wl.Known(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc), +ei: {Nat.add(k, 1n+i) == U32.to_nat(ar) : Nat}, +wd: Ls.Words(Hp.Mem.words(i, m, a), nn, u, 0, Lo.A(tp)), +b: Bl.Block(xs, nn, u, pc, kc), pl: N.Loads.place(1n+p, k, i, ar, xs, nn, m, tp, a, u)) -> Ah.Came(1n+p, N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, c, w, S.Cells{m, shown, ns, ss}, s, x, u, vs, more, v):
  match pl:
    case Inl{Tuple{+e, +ex}}:
      begins(k, bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, more, x, p, i, kc, kn, ei, wd, e, (%ex : Bl.Block(_, nn, u, pc, kc); b))
    case Inr{Tuple{+e, Tuple{+h, Tuple{+ec, +x0}}}}:
      holds(k, bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, more, x, p, i, kc, xs, h, kn, ei, wd, e, ec, b, x0)

# LEMMA
def turned(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +x: S.Cpu, +vs: Vs(), +more: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +p: Nat, +rm: Wl.Room(two, v, q), +ba: Wl.Base(N.Prog{bs, nn, y, tp, two, ms}, S.Cells{m, shown, ns, ss}, u, v), +ro: Wl.Lane(N.Prog{bs, nn, y, tp, two, ms}, vs, x, v), h: N.Loads.at(1n+p, nn, ms, tp, two, c, w, x, u, S.Cells{m, shown, ns, ss}, s)) -> Ah.Came(1n+p, N.Prog{bs, nn, y, tp, two, ms}, c, w, S.Cells{m, shown, ns, ss}, s, x, u, vs, more, v):
  match rm ba ro h:
    case +rm Tuple{Tuple{Tuple{+me, Tuple{+b2, Tuple{+b3, +ct}}}, +sc}, +rest} +ro Tuple{+a, Tuple{+fw, Tuple{+hf, Tuple{+ar, Tuple{+k, Tuple{+i, Tuple{+pc, Tuple{+xs, Tuple{+kc, Tuple{Tuple{+ex, +wp}, Tuple{Tuple{+e2, Tuple{+t3, Tuple{+tl, Tuple{+l41, Tuple{+ei, +fa}}}}}, Tuple{Tuple{+ho, +tf}, Tuple{+kp, Tuple{+wd, Tuple{+b, +pl}}}}}}}}}}}}}}}:
      +ba = {(((me, (b2, (b3, ct))), sc), rest) : Wl.Base(N.Prog{bs, nn, y, tp, two, ms}, S.Cells{m, shown, ns, ss}, u, v)}
      +z = {S.Cpu{pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, 4294967295} : S.Cpu}
      %Equal.sym(Nat, two, Nat.double(tp), e2) : Ah.Came(1n+p, N.Prog{bs, nn, y, tp, _, ms}, c, w, S.Cells{m, shown, ns, ss}, s, x, u, vs, more, v)
      place(k, bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, more, x, p, i, kc, xs,
        (((wp, ((t3, (tl, (l41, fa))), (ho, tf))), ((kp, ((%e2 : Vw.Ctl(_, u, v); ct), (me, b3))), (%e2 : Wl.Room(_, v, q); rm))), ((%e2 : Wl.Base(N.Prog{bs, nn, y, tp, _, ms}, S.Cells{m, shown, ns, ss}, u, v); ba), (%ex : Wl.Lane(N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, vs, _, v); %e2 : Wl.Lane(N.Prog{bs, nn, y, tp, _, ms}, vs, x, v); ro))),
        ei, wd, b, pl)
