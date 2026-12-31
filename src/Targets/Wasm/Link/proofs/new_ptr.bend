# Link: the pointer to a new cell
# ===============================
#
# pointer: the code that adds the address of the room for cells to the constant of the pointer.

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./sim_op.bend as Op
import ./ops_tag.bend as Ot
import ./sim_read.bend as Sr
import ../../../../Book/impl.bend as Bk
import ../../../../Shared/proofs/eight.bend as Ei
import ./new_args.bend as Ar
import ../../../../Shared/proofs/nums.bend as Nms

# Halves
# ------

def zero.add(+x: U32) -> {U32.add(0, x) == x : U32}:
  Equal.trans(U32, U32.add(0, x), U32.add(x, 0), x, U32.add_comm(0, x), H.u32.add.zero(x))

# the address a and i words more, with the high half x of a pointer
def halves(+x: U32, +i: Nat, +a: Nat, +f: {N.fits(Nms.n32(), Q.times2(3n, Nat.add(i, a))) == True{} : Bool}) -> K.P2({H.plus(Op.Ah(a), x, H.carry(Op.Al(a), Ar.Off(i))) == x : U32}, {U32.add(Op.Al(a), Ar.Off(i)) == Op.Al(Nat.add(i, a)) : U32}):
  +u = Q.times2(3n, a)
  +v = Q.times2(3n, i)
  +e = {Equal.trans(Nat, Q.times2(3n, Nat.add(i, a)), Nat.add(v, u), Nat.add(u, v), A.times2.add(3n, i, a), K.add.comm(v, u)) : {Q.times2(3n, Nat.add(i, a)) == Nat.add(u, v) : Nat}}
  +g = {(%e : {N.fits(Nms.n32(), _) == True{} : Bool}; f : {N.fits(Nms.n32(), Nat.add(u, v)) == True{} : Bool}) : {N.fits(Nms.n32(), Nat.add(u, v)) == True{} : Bool}}
  +fu = N.fits.add(Nms.n32(), u, v, g)
  +fv = N.fits.part(u, Nms.n32(), v, g)
  +s = {Ei.small(a, fu) : K.P2({Op.Ah(a) == 0 : U32}, {Op.Al(a) == U.U(u) : U32})}
  +s2 = {Ei.small(Nat.add(i, a), f) : K.P2({Op.Ah(Nat.add(i, a)) == 0 : U32}, {Op.Al(Nat.add(i, a)) == U.U(Q.times2(3n, Nat.add(i, a))) : U32})}
  +hi = {K.p2.fst({Op.Ah(a) == 0 : U32}, {Op.Al(a) == U.U(u) : U32}, s) : {Op.Ah(a) == 0 : U32}}
  +lo = {K.p2.snd({Op.Ah(a) == 0 : U32}, {Op.Al(a) == U.U(u) : U32}, s) : {Op.Al(a) == U.U(u) : U32}}
  +cy = {Equal.trans(Bool, H.carry(U.U(u), U.U(v)), Bool.not(N.fits(Nms.n32(), Nat.add(u, v))), False{}, U.carry(u, v, fu, fv), Equal.cong(Bool, Bool, b => Bool.not(b), N.fits(Nms.n32(), Nat.add(u, v)), True{}, g)) : {H.carry(U.U(u), U.U(v)) == False{} : Bool}}
  ((%Equal.sym(U32, Op.Al(a), U.U(u), lo) : {H.plus(Op.Ah(a), x, H.carry(_, Ar.Off(i))) == x : U32};
    %Equal.sym(Bool, H.carry(U.U(u), U.U(v)), False{}, cy) : {H.plus(Op.Ah(a), x, _) == x : U32};
    %Equal.sym(U32, Op.Ah(a), 0, hi) : {H.plus(_, x, False{}) == x : U32};
    Equal.trans(U32, H.plus(0, x, False{}), U32.add(0, x), x, H.plus.f(0, x), zero.add(x))
    : {H.plus(Op.Ah(a), x, H.carry(Op.Al(a), Ar.Off(i))) == x : U32}),
   (%Equal.sym(U32, Op.Al(a), U.U(u), lo) : {U32.add(_, Ar.Off(i)) == Op.Al(Nat.add(i, a)) : U32};
    %Equal.sym(U32, Op.Al(Nat.add(i, a)), U.U(Q.times2(3n, Nat.add(i, a))), K.p2.snd({Op.Ah(Nat.add(i, a)) == 0 : U32}, {Op.Al(Nat.add(i, a)) == U.U(Q.times2(3n, Nat.add(i, a))) : U32}, s2)) : {U32.add(U.U(u), Ar.Off(i)) == _ : U32};
    %Equal.sym(Nat, Q.times2(3n, Nat.add(i, a)), Nat.add(u, v), e) : {U32.add(U.U(u), Ar.Off(i)) == U.U(_) : U32};
    U.add(u, v)
    : {U32.add(Op.Al(a), Ar.Off(i)) == Op.Al(Nat.add(i, a)) : U32}))

# The code
# --------

# the constant for a cell of the kind t, then the sum
def sum(t: Nt.Cell, +d: Bool, +p: Pc.Pl, +i: Nat, +a: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) ->
  Pc.Runs(p, Em.Ptr.put(t, d, True{}, Ar.Off(i), Em.Put.add(ps)), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, ps, Con{Fg.El.w{H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, Nat.add(i, a), True{}}), H.carry(Op.Al(a), Ar.Off(i))), U32.add(Op.Al(a), Ar.Off(i))}, st}):
  match t:
    case Nt.Cell.ctor{+k, +m}:
      Pc.frag(p, Em.Ptr.put(Nt.Cell.ctor{k, m}, d, True{}, Ar.Off(i), Em.Put.add(ps)), ps, [Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), U32.or(64, Em.Wd.ptr.flags(d, m))), Ar.Off(i)}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}], Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, Con{Fg.El.w{H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, Nat.add(i, a), True{}}), H.carry(Op.Al(a), Ar.Off(i))), U32.add(Op.Al(a), Ar.Off(i))}, st}, h, l, r, {==}, {==})
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      Pc.frag(p, Em.Ptr.put(Nt.Cell.pair{Bk.Quan.Q0{}}, d, True{}, Ar.Off(i), Em.Put.add(ps)), ps, [Fg.Fr.as{C.As.i64{Em.Hi(Em.Kind.pair(Bk.Quan.Q0{}), U32.or(64, Em.Wd.ptr.flags(d, 2n))), Ar.Off(i)}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}], Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, Con{Fg.El.w{H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, Nat.add(i, a), True{}}), H.carry(Op.Al(a), Ar.Off(i))), U32.add(Op.Al(a), Ar.Off(i))}, st}, h, l, r, {==}, {==})
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      Pc.frag(p, Em.Ptr.put(Nt.Cell.pair{Bk.Quan.Q1{}}, d, True{}, Ar.Off(i), Em.Put.add(ps)), ps, [Fg.Fr.as{C.As.i64{Em.Hi(Em.Kind.pair(Bk.Quan.Q1{}), U32.or(64, Em.Wd.ptr.flags(d, 2n))), Ar.Off(i)}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}], Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, Con{Fg.El.w{H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, Nat.add(i, a), True{}}), H.carry(Op.Al(a), Ar.Off(i))), U32.add(Op.Al(a), Ar.Off(i))}, st}, h, l, r, {==}, {==})
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      Pc.frag(p, Em.Ptr.put(Nt.Cell.pair{Bk.Quan.Q2{}}, d, True{}, Ar.Off(i), Em.Put.add(ps)), ps, [Fg.Fr.as{C.As.i64{Em.Hi(Em.Kind.pair(Bk.Quan.Q2{}), U32.or(64, Em.Wd.ptr.flags(d, 2n))), Ar.Off(i)}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}], Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, Con{Fg.El.w{H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, Nat.add(i, a), True{}}), H.carry(Op.Al(a), Ar.Off(i))), U32.add(Op.Al(a), Ar.Off(i))}, st}, h, l, r, {==}, {==})
    case Nt.Cell.con{}:
      Pc.frag(p, Em.Ptr.put(Nt.Cell.con{}, d, True{}, Ar.Off(i), Em.Put.add(ps)), ps, [Fg.Fr.as{C.As.i64{Em.Hi(Em.Kind.con(), U32.or(64, Em.Wd.ptr.flags(d, 2n))), Ar.Off(i)}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}], Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, Con{Fg.El.w{H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.con{}, d, Nat.add(i, a), True{}}), H.carry(Op.Al(a), Ar.Off(i))), U32.add(Op.Al(a), Ar.Off(i))}, st}, h, l, r, {==}, {==})
    case Nt.Cell.fun{}:
      Pc.frag(p, Em.Ptr.put(Nt.Cell.fun{}, d, True{}, Ar.Off(i), Em.Put.add(ps)), ps, [Fg.Fr.as{C.As.i64{Em.Hi(Em.Kind.fun(), U32.or(64, Em.Wd.ptr.flags(d, 0n))), Ar.Off(i)}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}], Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, Con{Fg.El.w{H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.fun{}, d, Nat.add(i, a), True{}}), H.carry(Op.Al(a), Ar.Off(i))), U32.add(Op.Al(a), Ar.Off(i))}, st}, h, l, r, {==}, {==})
    case Nt.Cell.exp{}:
      Pc.frag(p, Em.Ptr.put(Nt.Cell.exp{}, d, True{}, Ar.Off(i), Em.Put.add(ps)), ps, [Fg.Fr.as{C.As.i64{Em.Hi(Em.Kind.exp(), U32.or(64, Em.Wd.ptr.flags(d, 0n))), Ar.Off(i)}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}], Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, Con{Fg.El.w{H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.exp{}, d, Nat.add(i, a), True{}}), H.carry(Op.Al(a), Ar.Off(i))), U32.add(Op.Al(a), Ar.Off(i))}, st}, h, l, r, {==}, {==})
    case Nt.Cell.frame{}:
      Pc.frag(p, Em.Ptr.put(Nt.Cell.frame{}, d, True{}, Ar.Off(i), Em.Put.add(ps)), ps, [Fg.Fr.as{C.As.i64{Em.Hi(Em.Kind.frame(), U32.or(64, Em.Wd.ptr.flags(d, 0n))), Ar.Off(i)}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}], Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, Con{Fg.El.w{H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.frame{}, d, Nat.add(i, a), True{}}), H.carry(Op.Al(a), Ar.Off(i))), U32.add(Op.Al(a), Ar.Off(i))}, st}, h, l, r, {==}, {==})

# the code pushes the pointer to the cell at the address i + a, when the address a is in the local j
def pointer(+t: Nt.Cell, +d: Bool, +p: Pc.Pl, +j: U32, +i: Nat, +a: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +at: Sa.At(Pc.Pl.ls(p), U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +ap: {Nat.is_eq(U32.to_nat(Pc.Pl.t(p)), U32.to_nat(j)) == False{} : Bool}, +f: {N.fits(Nms.n32(), Q.times2(3n, Nat.add(i, a))) == True{} : Bool}) -> Pc.Runs(p, Em.Put.get(j, Em.Ptr.put(t, d, True{}, Ar.Off(i), Em.Put.add(ps))), st, h, l, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, Nat.add(i, a), True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, Nat.add(i, a), True{}})}, st}):
  +s = {halves(Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, Nat.add(i, a), True{}}), i, a, f) : K.P2({H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, Nat.add(i, a), True{}}), H.carry(Op.Al(a), Ar.Off(i))) == Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, Nat.add(i, a), True{}}) : U32}, {U32.add(Op.Al(a), Ar.Off(i)) == Op.Al(Nat.add(i, a)) : U32})}
  %K.p2.fst({H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, Nat.add(i, a), True{}}), H.carry(Op.Al(a), Ar.Off(i))) == Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, Nat.add(i, a), True{}}) : U32}, {U32.add(Op.Al(a), Ar.Off(i)) == Op.Al(Nat.add(i, a)) : U32}, s) : Pc.Runs(p, Em.Put.get(j, Em.Ptr.put(t, d, True{}, Ar.Off(i), Em.Put.add(ps))), st, h, l, ps, Con{Fg.El.w{_, Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, Nat.add(i, a), True{}})}, st})
  %Equal.trans(U32, U32.add(Op.Al(a), Ar.Off(i)), Op.Al(Nat.add(i, a)), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, Nat.add(i, a), True{}}), K.p2.snd({H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, Nat.add(i, a), True{}}), H.carry(Op.Al(a), Ar.Off(i))) == Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, Nat.add(i, a), True{}}) : U32}, {U32.add(Op.Al(a), Ar.Off(i)) == Op.Al(Nat.add(i, a)) : U32}, s), Equal.sym(U32, Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, Nat.add(i, a), True{}}), Op.Al(Nat.add(i, a)), Ot.cell.lo(t, d, Nat.add(i, a), True{}, Pc.Pl.n(p)))) : Pc.Runs(p, Em.Put.get(j, Em.Ptr.put(t, d, True{}, Ar.Off(i), Em.Put.add(ps))), st, h, l, ps, Con{Fg.El.w{H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, Nat.add(i, a), True{}}), H.carry(Op.Al(a), Ar.Off(i))), _}, st})
  Pc.then(p, Em.Put.get(j, Em.Ptr.put(t, d, True{}, Ar.Off(i), Em.Put.add(ps))), st, h, l, Em.Ptr.put(t, d, True{}, Ar.Off(i), Em.Put.add(ps)), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, ps, Con{Fg.El.w{H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, Nat.add(i, a), True{}}), H.carry(Op.Al(a), Ar.Off(i))), U32.add(Op.Al(a), Ar.Off(i))}, st}, Sr.get.reg(p, j, Em.Ptr.put(t, d, True{}, Ar.Off(i), Em.Put.add(ps)), st, h, l, Op.Ah(a), Op.Al(a), ap, at), h2 => l2 => sum(t, d, p, i, a, ps, st, h2, l2, r))
