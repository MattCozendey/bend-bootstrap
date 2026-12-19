import Base
import ../../../Wasm/impl.bend as Wa
import ../../need_big.bend as N
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_expr.bend as E
import ../../Cir/simulation_write_frame.bend as F
import ./impl.bend as V
import ./code.bend as C
import ./proof.bend as P

def shift(+i: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +h: N.Le(1n+N.D(2n, U32.to_nat(i)), W)) ->
  {U32.to_nat(U32.shln(i, 2n)) == N.D(2n, U32.to_nat(i)) : Nat}:
  match i:
    case U32{+w}:
      Q.shlj.ex(2n, 32n, w, N.le_rw_r(1n+N.D(2n, Word.to_nat(32n, w)), W, Z.H.W(32n), hW, h))

# The index shift and base addition agree with the cursor even at the
# last legal word. The region owner must exclude wrapping before the access.
def addr(+a: U32, +i: U32,
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +h: N.Le(1n+V.Vec.pos(U32.to_nat(i), U32.to_nat(a)), W)) ->
  {U32.add(C.address(a, i), 0) == U32.from_nat(V.Vec.pos(U32.to_nat(i), U32.to_nat(a))) : U32}:
  +A = U32.to_nat(a)
  +I = U32.to_nat(i)
  +D = N.D(2n, I)
  +x = V.Vec.pos(I, A)
  +e = Equal.trans(Nat, x, Nat.add(D, A), Nat.add(A, D), P.pos(I, A), Z.add.comm(D, A))
  +hd = N.le_trans(1n+D, 1n+Nat.add(A, D), W, N.le_add_l(A, D),
    N.le_rw_l(1n+x, 1n+Nat.add(A, D), W, Equal.cong(Nat, Nat, y => 1n+y, x, Nat.add(A, D), e), h))
  +b = U32.shln(i, 2n)
  +y = Nat.add(A, U32.to_nat(b))
  +ey = Equal.trans(Nat, y, Nat.add(A, D), x,
    Equal.cong(Nat, Nat, t => Nat.add(A, t), U32.to_nat(b), D, shift(i, W, hW, hd)),
    Equal.sym(Nat, x, Nat.add(A, D), e))
  +z = C.address(a, i)
  +ez = Equal.trans(Nat, U32.to_nat(z), y, x,
    Z.u32.add_ex(a, b, W, hW, N.le_rw_l(1n+x, 1n+y, W,
      Equal.cong(Nat, Nat, t => 1n+t, x, y, Equal.sym(Nat, y, x, ey)), h)), ey)
  Equal.trans(U32, U32.add(z, 0), z, U32.from_nat(x), Y.U32.add_zero(z),
    Equal.trans(U32, z, U32.from_nat(U32.to_nat(z)), U32.from_nat(x),
      Equal.sym(U32, U32.from_nat(U32.to_nat(z)), z, Z.from.to(z)),
      Equal.cong(Nat, U32, t => U32.from_nat(t), U32.to_nat(z), x, ez)))

def read(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +a: U32, +i: U32,
  +k: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +r: Nat, +stk: List<&2, U32>,
  +loc: List<&2, U32>, +cs: List<&2, Wa.Wasm.Frame>, +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +h: N.Le(1n+V.Vec.pos(U32.to_nat(i), U32.to_nat(a)), W),
  inside: {Wa.Wasm.inside(pg, C.address(a, i), 0, 4) == True{} : Bool}) ->
  {S.msteps(4n, ts, fs, Q.Cfg(C.emit(C.Access.read{}, k), ls, r, i <> a <> stk, loc, cs, Wa.Wasm.Memory{pg, lim, gs, m})) ==
    Q.Cfg(k, ls, r, V.Vec.read(m, U32.to_nat(a), U32.to_nat(i)) <> stk, loc, cs, Wa.Wasm.Memory{pg, lim, gs, m}) : S.MStep}:
  +x = V.Vec.pos(U32.to_nat(i), U32.to_nat(a))
  +mem : Wa.Wasm.Memory = Wa.Wasm.Memory{pg, lim, gs, m}
  +in0 = Q.Cfg(C.emit(C.Access.read{}, k), ls, r, i <> a <> stk, loc, cs, mem)
  %Equal.sym(U32, V.Vec.load(m, x), Y.V32(m, U32.from_nat(x)), P.load(m, x)) :
    {S.msteps(4n, ts, fs, in0) == Q.Cfg(k, ls, r, _ <> stk, loc, cs, mem) : S.MStep}
  %addr(a, i, W, hW, h) :
    {S.msteps(4n, ts, fs, in0) == Q.Cfg(k, ls, r, Y.V32(m, _) <> stk, loc, cs, mem) : S.MStep}
  E.load.step(ts, fs, 0, C.address(a, i), k, ls, r, stk, loc, cs, pg, lim, gs, m, inside)

def write(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +a: U32, +i: U32, +v: U32,
  +k: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +r: Nat, +stk: List<&2, U32>,
  +loc: List<&2, U32>, +cs: List<&2, Wa.Wasm.Frame>, +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +h: N.Le(1n+V.Vec.pos(U32.to_nat(i), U32.to_nat(a)), W),
  inside: {Wa.Wasm.inside(pg, C.address(a, i), 0, 4) == True{} : Bool}) ->
  {S.msteps(5n, ts, fs, Q.Cfg(C.emit(C.Access.write{}, k), ls, r, i <> a <> stk, v <> loc, cs, Wa.Wasm.Memory{pg, lim, gs, m})) ==
    Q.Cfg(k, ls, r, stk, v <> loc, cs, Wa.Wasm.Memory{pg, lim, gs, V.Vec.write(m, U32.to_nat(a), U32.to_nat(i), v)}) : S.MStep}:
  +in0 = Q.Cfg(C.emit(C.Access.write{}, k), ls, r, i <> a <> stk, v <> loc, cs, Wa.Wasm.Memory{pg, lim, gs, m})
  %addr(a, i, W, hW, h) :
    {S.msteps(5n, ts, fs, in0) == Q.Cfg(k, ls, r, stk, v <> loc, cs, Wa.Wasm.Memory{pg, lim, gs, Wa.Wasm.write32(m, _, v)}) : S.MStep}
  F.store.step(ts, fs, 0, C.address(a, i), v, k, ls, r, stk, v <> loc, cs, pg, lim, gs, m, inside)
