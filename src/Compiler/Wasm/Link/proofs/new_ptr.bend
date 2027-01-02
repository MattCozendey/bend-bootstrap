# Link: the pointer to a new cell
# ===============================
#
# pointer: the code that adds the address of the room for cells to the constant of the pointer.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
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
import ../../../../Shared/proofs/double.bend as Dou
import ./terms.bend as Te

# Halves
# ------

# the address a and i words more, with the high half x of a pointer

# the code pushes the pointer to the cell at the address i + a, when the address a is in the local j
def pointer(+t: Nt.Cell, +d: Bool, +p: Pc.Pl, +j: U32, +i: Nat, +a: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +at: Sa.At(Pc.Pl.ls(p), U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +ap: K.No(Nat.is_eq(U32.to_nat(Pc.Pl.t(p)), U32.to_nat(j))), +f: K.Yes(N.fits(32n, Q.times2(3n, Nat.add(i, a))))) -> Pc.Runs(p, Em.Put.get(j, Em.Ptr.put(t, d, True{}, Ar.Off(i), Em.Put.add(ps))), st, h, l, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Te.ptr.of2(t, d, i, a)), Re.Lw(Pc.Pl.n(p), Te.ptr.of2(t, d, i, a))}, st}):
  +t11 = Em.Wd.ptr.flags(d, 0n)
  +t10 = Em.Wd.ptr.flags(d, 2n)
  -t9 = Op.Al(Nat.add(i, a))
  -t8 = Re.Lw(Pc.Pl.n(p), Te.ptr.of2(t, d, i, a))
  +t7 = Em.Put.add(ps)
  +t6 = Re.Hi(Pc.Pl.n(p), Te.ptr.of2(t, d, i, a))
  +t5 = Em.Ptr.put(t, d, True{}, Ar.Off(i), t7)
  +t4: Fg.El = Fg.El.w{Op.Ah(a), Op.Al(a)}
  +t3 = H.carry(Op.Al(a), Ar.Off(i))
  -t1 = H.plus(Op.Ah(a), t6, t3)
  +s = {(-t3 = U.U(Q.times2(3n, Nat.add(i, a))); -t2 = Op.Al(Nat.add(i, a)); +u = Q.times2(3n, a); +v = Q.times2(3n, i); -t4 = H.carry(U.U(u), U.U(v)); -t1 = N.fits(32n, Nat.add(u, v)); +e = {Equal.trans(Nat, Q.times2(3n, Nat.add(i, a)), Nat.add(v, u), Nat.add(u, v), Dou.times2.sum(3n, i, a), K.add.comm(v, u)) : {Q.times2(3n, Nat.add(i, a)) == Nat.add(u, v) : Nat}}; +g = {(%e : K.Yes(N.fits(32n, _)); f : K.Yes(t1)) : K.Yes(t1)}; +fu = N.fits.add(32n, u, v, g); +fv = N.fits.part(u, 32n, v, g); +s = {Ei.small(a, fu) : K.P2({Op.Ah(a) == 0 : U32}, {Op.Al(a) == U.U(u) : U32})}; +s2 = {Ei.small(Nat.add(i, a), f) : K.P2({Op.Ah(Nat.add(i, a)) == 0 : U32}, {t2 == t3 : U32})}; +hi = {K.p2.fst({Op.Ah(a) == 0 : U32}, {Op.Al(a) == U.U(u) : U32}, s) : {Op.Ah(a) == 0 : U32}}; +lo = {K.p2.snd({Op.Ah(a) == 0 : U32}, {Op.Al(a) == U.U(u) : U32}, s) : {Op.Al(a) == U.U(u) : U32}}; +cy = {Equal.trans(Bool, t4, Bool.not(t1), False{}, U.carry(u, v, fu, fv), (%g : {Bool.not(t1) == Bool.not(_) : Bool}; {==})) : K.No(t4)}; ((%Equal.sym(U32, Op.Al(a), U.U(u), lo) : {H.plus(Op.Ah(a), t6, H.carry(_, Ar.Off(i))) == t6 : U32}; %Equal.sym(Bool, t4, False{}, cy) : {H.plus(Op.Ah(a), t6, _) == t6 : U32}; %Equal.sym(U32, Op.Ah(a), 0, hi) : {H.plus(_, t6, False{}) == t6 : U32}; %H.u32.add.zero(t6) : {H.plus(0, t6, False{}) == _ : U32}; %U32.add_comm(0, t6) : {H.plus(0, t6, False{}) == _ : U32}; H.plus.f(0, t6) : {H.plus(Op.Ah(a), t6, H.carry(Op.Al(a), Ar.Off(i))) == t6 : U32}), (%Equal.sym(U32, Op.Al(a), U.U(u), lo) : {U32.add(_, Ar.Off(i)) == t2 : U32}; %Equal.sym(U32, t2, t3, K.p2.snd({Op.Ah(Nat.add(i, a)) == 0 : U32}, {t2 == t3 : U32}, s2)) : {U32.add(U.U(u), Ar.Off(i)) == _ : U32}; %Equal.sym(Nat, Q.times2(3n, Nat.add(i, a)), Nat.add(u, v), e) : {U32.add(U.U(u), Ar.Off(i)) == U.U(_) : U32}; U.add(u, v) : {U32.add(Op.Al(a), Ar.Off(i)) == t2 : U32}))) : K.P2({t1 == t6 : U32}, {U32.add(Op.Al(a), Ar.Off(i)) == t9 : U32})}
  %K.p2.fst({t1 == t6 : U32}, {U32.add(Op.Al(a), Ar.Off(i)) == t9 : U32}, s) : Pc.Runs(p, Em.Put.get(j, t5), st, h, l, ps, Con{Fg.El.w{_, t8}, st})
  %Equal.trans(U32, U32.add(Op.Al(a), Ar.Off(i)), t9, t8, K.p2.snd({t1 == t6 : U32}, {U32.add(Op.Al(a), Ar.Off(i)) == t9 : U32}, s), Equal.sym(U32, t8, t9, Ot.cell.lo(t, d, Nat.add(i, a), True{}, Pc.Pl.n(p)))) : Pc.Runs(p, Em.Put.get(j, t5), st, h, l, ps, Con{Fg.El.w{t1, _}, st})
  Pc.then(p, Em.Put.get(j, t5), st, h, l, t5, Con{t4, st}, ps, Con{Fg.El.w{t1, U32.add(Op.Al(a), Ar.Off(i))}, st}, Sr.get.reg(p, j, t5, st, h, l, Op.Ah(a), Op.Al(a), ap, at), +h2 => +l2 => {\{Nt.Cell.ctor: +k => +m => Pc.frag(p, Em.Ptr.put(Nt.Cell.ctor{k, m}, d, True{}, Ar.Off(i), t7), ps, [Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), U32.or(64, Em.Wd.ptr.flags(d, m))), Ar.Off(i)}}, Fg.as.add()], Con{t4, st}, h2, l2, Con{Fg.El.w{H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, Nat.add(i, a), True{}}), t3), U32.add(Op.Al(a), Ar.Off(i))}, st}, h2, l2, r, {==}, {==}); \{Nt.Cell.pair: \{Bk.Quan.Q0: Pc.frag(p, Em.Ptr.put(Nt.Cell.pair{Bk.Quan.Q0{}}, d, True{}, Ar.Off(i), t7), ps, [Fg.Fr.as{C.As.i64{Em.Hi(Em.Kind.pair(Bk.Quan.Q0{}), U32.or(64, t10)), Ar.Off(i)}}, Fg.as.add()], Con{t4, st}, h2, l2, Con{Fg.El.w{H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, Nat.add(i, a), True{}}), t3), U32.add(Op.Al(a), Ar.Off(i))}, st}, h2, l2, r, {==}, {==}); \{Bk.Quan.Q1: Pc.frag(p, Em.Ptr.put(Nt.Cell.pair{Bk.Quan.Q1{}}, d, True{}, Ar.Off(i), t7), ps, [Fg.Fr.as{C.As.i64{Em.Hi(Em.Kind.pair(Bk.Quan.Q1{}), U32.or(64, t10)), Ar.Off(i)}}, Fg.as.add()], Con{t4, st}, h2, l2, Con{Fg.El.w{H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, Nat.add(i, a), True{}}), t3), U32.add(Op.Al(a), Ar.Off(i))}, st}, h2, l2, r, {==}, {==}); \{Bk.Quan.Q2: Pc.frag(p, Em.Ptr.put(Nt.Cell.pair{Bk.Quan.Q2{}}, d, True{}, Ar.Off(i), t7), ps, [Fg.Fr.as{C.As.i64{Em.Hi(Em.Kind.pair(Bk.Quan.Q2{}), U32.or(64, t10)), Ar.Off(i)}}, Fg.as.add()], Con{t4, st}, h2, l2, Con{Fg.El.w{H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, Nat.add(i, a), True{}}), t3), U32.add(Op.Al(a), Ar.Off(i))}, st}, h2, l2, r, {==}, {==}); \{}}}}; \{Nt.Cell.con: Pc.frag(p, Em.Ptr.put(Nt.Cell.con{}, d, True{}, Ar.Off(i), t7), ps, [Fg.Fr.as{C.As.i64{Em.Hi(Em.Kind.con(), U32.or(64, t10)), Ar.Off(i)}}, Fg.as.add()], Con{t4, st}, h2, l2, Con{Fg.El.w{H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.con{}, d, Nat.add(i, a), True{}}), t3), U32.add(Op.Al(a), Ar.Off(i))}, st}, h2, l2, r, {==}, {==}); \{Nt.Cell.fun: Pc.frag(p, Em.Ptr.put(Nt.Cell.fun{}, d, True{}, Ar.Off(i), t7), ps, [Fg.Fr.as{C.As.i64{Em.Hi(Em.Kind.fun(), U32.or(64, t11)), Ar.Off(i)}}, Fg.as.add()], Con{t4, st}, h2, l2, Con{Fg.El.w{H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.fun{}, d, Nat.add(i, a), True{}}), t3), U32.add(Op.Al(a), Ar.Off(i))}, st}, h2, l2, r, {==}, {==}); \{Nt.Cell.exp: Pc.frag(p, Em.Ptr.put(Nt.Cell.exp{}, d, True{}, Ar.Off(i), t7), ps, [Fg.Fr.as{C.As.i64{Em.Hi(Em.Kind.exp(), U32.or(64, t11)), Ar.Off(i)}}, Fg.as.add()], Con{t4, st}, h2, l2, Con{Fg.El.w{H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.exp{}, d, Nat.add(i, a), True{}}), t3), U32.add(Op.Al(a), Ar.Off(i))}, st}, h2, l2, r, {==}, {==}); \{Nt.Cell.frame: Pc.frag(p, Em.Ptr.put(Nt.Cell.frame{}, d, True{}, Ar.Off(i), t7), ps, [Fg.Fr.as{C.As.i64{Em.Hi(Em.Kind.frame(), U32.or(64, t11)), Ar.Off(i)}}, Fg.as.add()], Con{t4, st}, h2, l2, Con{Fg.El.w{H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.frame{}, d, Nat.add(i, a), True{}}), t3), U32.add(Op.Al(a), Ar.Off(i))}, st}, h2, l2, r, {==}, {==}); \{}}}}}}} : @t2: Nt.Cell -> Pc.Runs(p, Em.Ptr.put(t2, d, True{}, Ar.Off(i), t7), Con{t4, st}, h2, l2, ps, Con{Fg.El.w{H.plus(Op.Ah(a), Re.Hi(Pc.Pl.n(p), Te.ptr.of2(t2, d, i, a)), t3), U32.add(Op.Al(a), Ar.Off(i))}, st})}(t))
