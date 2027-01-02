# selection: the code of a block does what Flow does
# ==================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_layout.bend as Y
import ./valid.bend as Vd
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_atoms.bend as Sa
import ./sim_test.bend as St
import ./sim_two.bend as Sw
import ./sim_pair.bend as Sr
import ./sim_arm.bend as Sm
import ./valid_fun.bend as Vf
import ./sim_local.bend as Sl2
import ./sim_op.bend as So
import ./sim_ctor.bend as Sc
import ./sim_prim.bend as Su
import ./sim_tail.bend as Tl
import ./sim_min.bend as Mn
import ./sim_tree.bend as Tr
import ./sim_whole.bend as Wh
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/arith.bend as A
import ../../../Shared/proofs/lin.bend as Slin
import ./terms.bend as Te

# Room
# ----

# a point with room for b words has room for less
def at.less(-x: Ss.Fix, p: Sp.Pt, +a: Nat, +b: Nat, +le: Gc.Le(a, b), at: Sp.At(x, p, b)) -> Sp.At(x, p, a):
  match p at:
    case Sp.Pt{_, _, _, _, +h, _, _} Tuple{live, Tuple{room, more}}:
      (live, ({\{Ss.Here: _ => +r => _ => _ => _ => room2 => Sh.room.sum(r, a, Nat.sub(b, a), (%Equal.sym(Nat, Nat.add(a, Nat.sub(b, a)), b, K.le.sub(a, b, le)) : Gc.Regs.room(r, _); room2)); \{}} : @h2: Ss.Here -> @room2: Ss.Here.room(h2, b) -> Ss.Here.room(h2, a)}(h, room), more))

def less.r(-x: Ss.Fix, p: Sp.Pt, +d: Fl.Code, +h: Fl.Code, at: Sp.At(x, p, Te.max.room(h, d))) -> Sp.At(x, ( p), ( Fl.Code.room(d))):
  at.less(x, p, Fl.Code.room(d), Te.max.room(h, d), A.max.r(Fl.Code.room(h), Fl.Code.room(d)), at)


def less.room(-x: Ss.Fix, p: Sp.Pt, +h: Fl.Code, +d: Fl.Code, at: Sp.At(x, p, Te.max.room(h, d))) -> Sp.At(x, ( p), ( Fl.Code.room(h))):
  at.less(x, p, Fl.Code.room(h), Te.max.room(h, d), A.max.l(Fl.Code.room(h), Fl.Code.room(d)), at)


# Codes
# -----

# LAW: the code c, from the point p on
def code.sim(c: Fl.Code, +left: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fits: K.Yes(Fl.Code.fits(c, left)), +p: Sp.Pt, +at: Sp.At(x, p, Fl.Code.room(c))) -> Sn.Sim(x, n, c, p):
  match c:
    case Fl.Code.op{Fl.Op.tup{+q1, +a, +b}, +d}:
      +t1: Fl.Op = Fl.Op.tup{q1, a, b}
      -t2 = Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(t1)))
      So.sim.tup(x, fine, n, q1, a, b, d, Fl.Code.room(d), p, at, K.and.l(Fl.Op.fits(t1), Nat.is_le(Fl.Op.room(t1), left), K.and.l(Fl.Op.fits(t1) && Nat.is_le(Fl.Op.room(t1), left), t2, fits)), q => at2 => code.sim(d, Nat.sub(left, Fl.Op.room(t1)), x, fine, n, K.and.r(Fl.Op.fits(t1) && Nat.is_le(Fl.Op.room(t1), left), t2, fits), q, at2))
    case Fl.Code.op{Fl.Op.whole{+a}, +d}:
      +t3: Fl.Op = Fl.Op.whole{a}
      -t4 = Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(t3)))
      Wh.sim.whole(x, fine, n, a, d, Fl.Code.room(d), p, at, K.and.l(Fl.Op.fits(t3), Nat.is_le(Fl.Op.room(t3), left), K.and.l(Fl.Op.fits(t3) && Nat.is_le(Fl.Op.room(t3), left), t4, fits)), q => at2 => code.sim(d, Nat.sub(left, Fl.Op.room(t3)), x, fine, n, K.and.r(Fl.Op.fits(t3) && Nat.is_le(Fl.Op.room(t3), left), t4, fits), q, at2))
    case Fl.Code.op{Fl.Op.con{+a, +b}, +d}:
      +t5: Fl.Op = Fl.Op.con{a, b}
      -t6 = Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(t5)))
      Sc.sim.con(x, fine, n, a, b, d, Fl.Code.room(d), p, at, K.and.l(Fl.Op.fits(t5), Nat.is_le(Fl.Op.room(t5), left), K.and.l(Fl.Op.fits(t5) && Nat.is_le(Fl.Op.room(t5), left), t6, fits)), q => at2 => code.sim(d, Nat.sub(left, Fl.Op.room(t5)), x, fine, n, K.and.r(Fl.Op.fits(t5) && Nat.is_le(Fl.Op.room(t5), left), t6, fits), q, at2))
    case Fl.Code.op{Fl.Op.ctor{+k0, +as}, +d}:
      +t7: Fl.Op = Fl.Op.ctor{k0, as}
      -t8 = Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(t7)))
      Sc.sim.ctor(x, fine, n, k0, as, d, Fl.Code.room(d), p, at, K.and.l(Fl.Op.fits(t7), Nat.is_le(Fl.Op.room(t7), left), K.and.l(Fl.Op.fits(t7) && Nat.is_le(Fl.Op.room(t7), left), t8, fits)), q => at2 => code.sim(d, Nat.sub(left, Fl.Op.room(t7)), x, fine, n, K.and.r(Fl.Op.fits(t7) && Nat.is_le(Fl.Op.room(t7), left), t8, fits), q, at2))
    case Fl.Code.op{Fl.Op.fun{+f, +as}, +d}:
      +t9: Fl.Op = Fl.Op.fun{f, as}
      -t10 = Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(t9)))
      So.sim.fun(x, fine, n, f, as, d, Fl.Code.room(d), p, at, K.and.l(Fl.Op.fits(t9), Nat.is_le(Fl.Op.room(t9), left), K.and.l(Fl.Op.fits(t9) && Nat.is_le(Fl.Op.room(t9), left), t10, fits)), q => at2 => code.sim(d, Nat.sub(left, Fl.Op.room(t9)), x, fine, n, K.and.r(Fl.Op.fits(t9) && Nat.is_le(Fl.Op.room(t9), left), t10, fits), q, at2))
    case Fl.Code.op{Fl.Op.exp{+f, +as}, +d}:
      +t11: Fl.Op = Fl.Op.exp{f, as}
      -t12 = Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(t11)))
      So.sim.exp(x, fine, n, f, as, d, Fl.Code.room(d), p, at, K.and.l(Fl.Op.fits(t11), Nat.is_le(Fl.Op.room(t11), left), K.and.l(Fl.Op.fits(t11) && Nat.is_le(Fl.Op.room(t11), left), t12, fits)), q => at2 => code.sim(d, Nat.sub(left, Fl.Op.room(t11)), x, fine, n, K.and.r(Fl.Op.fits(t11) && Nat.is_le(Fl.Op.room(t11), left), t12, fits), q, at2))
    case Fl.Code.op{Fl.Op.prim{+p0, +a, +b}, +d}:
      +t13: Fl.Op = Fl.Op.prim{p0, a, b}
      -t14 = Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(t13)))
      Su.sim.prim(x, fine, n, p0, a, b, d, Fl.Code.room(d), p, at, K.and.l(Fl.Op.fits(t13), Nat.is_le(Fl.Op.room(t13), left), K.and.l(Fl.Op.fits(t13) && Nat.is_le(Fl.Op.room(t13), left), t14, fits)), q => at2 => code.sim(d, Nat.sub(left, Fl.Op.room(t13)), x, fine, n, K.and.r(Fl.Op.fits(t13) && Nat.is_le(Fl.Op.room(t13), left), t14, fits), q, at2))
    case Fl.Code.op{Fl.Op.pick{+r, +a, +b, +y1, +y2}, +d}:
      +t15: Fl.Op = Fl.Op.pick{r, a, b, y1, y2}
      -t16 = Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(t15)))
      Su.sim.pick(x, fine, n, r, a, b, y1, y2, d, Fl.Code.room(d), p, at, K.and.l(Fl.Op.fits(t15), Nat.is_le(Fl.Op.room(t15), left), K.and.l(Fl.Op.fits(t15) && Nat.is_le(Fl.Op.room(t15), left), t16, fits)), q => at2 => code.sim(d, Nat.sub(left, Fl.Op.room(t15)), x, fine, n, K.and.r(Fl.Op.fits(t15) && Nat.is_le(Fl.Op.room(t15), left), t16, fits), q, at2))
    case Fl.Code.push{+f, +as, +d}:
      -t17 = Fl.Code.fits(d, Nat.sub(left, Fl.Frame.room(as)))
      So.sim.push(x, fine, n, f, as, d, Fl.Code.room(d), p, at, K.and.l(Fl.Atoms.hold(as, 2n), Nat.is_le(Fl.Frame.room(as), left), K.and.l(Fl.Atoms.hold(as, 2n) && Nat.is_le(Fl.Frame.room(as), left), t17, fits)),
        q => at2 => code.sim(d, Nat.sub(left, Fl.Frame.room(as)), x, fine, n, K.and.r(Fl.Atoms.hold(as, 2n) && Nat.is_le(Fl.Frame.room(as), left), t17, fits), q, at2))
    case Fl.Code.open{+a, +d}:
      Sr.sim.open(x, fine, n, a, d, Fl.Code.room(d), p, at, K.and.l(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), q => at2 => code.sim(d, left, x, fine, n, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), q, at2))
    case Fl.Code.split{+q1, +a, +d}:
      -t18 = Fl.Code.fits(d, Nat.sub(left, Fl.Split.room()))
      Sr.sim.split(x, fine, n, q1, a, d, Fl.Code.room(d), p, at, K.and.l(Fl.Atom.fits(a), Te.is_le.of5(left), K.and.l(Fl.Atom.fits(a) && Te.is_le.of5(left), t18, fits)), q => at2 => code.sim(d, Nat.sub(left, Fl.Split.room()), x, fine, n, K.and.r(Fl.Atom.fits(a) && Te.is_le.of5(left), t18, fits), q, at2))
    case Fl.Code.unpair{+a, +d}:
      -t19 = Fl.Code.fits(d, Nat.sub(left, Fl.Split.room()))
      Sr.sim.unpair(x, fine, n, a, d, Fl.Code.room(d), p, at, K.and.l(Fl.Atom.fits(a), Te.is_le.of5(left), K.and.l(Fl.Atom.fits(a) && Te.is_le.of5(left), t19, fits)), q => at2 => code.sim(d, Nat.sub(left, Fl.Split.room()), x, fine, n, K.and.r(Fl.Atom.fits(a) && Te.is_le.of5(left), t19, fits), q, at2))
    case Fl.Code.pair{+q1, +a, +d}:
      Sr.sim.pair(x, fine, n, q1, a, d, Fl.Code.room(d), p, at, K.and.l(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), q => at2 => code.sim(d, left, x, fine, n, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), q, at2))
    case Fl.Code.norm{+a, +d}:
      -t20 = Fl.Code.fits(d, Nat.sub(left, Fl.Norm.room()))
      Sr.sim.norm(x, fine, n, a, d, Fl.Code.room(d), p, at, K.and.l(Fl.Atom.fits(a), Nat.is_le(Fl.Norm.room(), left), K.and.l(Fl.Atom.fits(a) && Nat.is_le(Fl.Norm.room(), left), t20, fits)), q => at2 => code.sim(d, Nat.sub(left, Fl.Norm.room()), x, fine, n, K.and.r(Fl.Atom.fits(a) && Nat.is_le(Fl.Norm.room(), left), t20, fits), q, at2))
    case Fl.Code.data{+a, +d}:
      St.sim.data(x, fine, n, a, d, Fl.Code.room(d), p, at, K.and.l(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), code.sim(d, left, x, fine, n, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), p, at))
    case Fl.Code.rfl{+a, +d}:
      St.sim.rfl(x, fine, n, a, d, Fl.Code.room(d), p, at, K.and.l(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), code.sim(d, left, x, fine, n, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), p, at))
    case Fl.Code.mat{+a, +j, +h, +d}:
      +t21 = Fl.Code.fits(h, left)
      +t22 = K.and.l(Fl.Atom.fits(a) && t21, Fl.Code.fits(d, left), fits)
      St.sim.mat(x, fine, n, a, j, h, d, Te.max.room(h, d), p, at, K.and.l(Fl.Atom.fits(a), t21, t22),
        code.sim(h, left, x, fine, n, K.and.r(Fl.Atom.fits(a), t21, t22), p, less.room(x, p, h, d, at)),
        code.sim(d, left, x, fine, n, K.and.r(Fl.Atom.fits(a) && t21, Fl.Code.fits(d, left), fits), p, less.r(x, p, d, h, at)))
    case Fl.Code.more{+a, +h, +d}:
      +t23 = Fl.Code.fits(h, left)
      +t24 = K.and.l(Fl.Atom.fits(a) && t23, Fl.Code.fits(d, left), fits)
      St.sim.more(x, fine, n, a, h, d, Te.max.room(h, d), p, at, K.and.l(Fl.Atom.fits(a), t23, t24),
        code.sim(h, left, x, fine, n, K.and.r(Fl.Atom.fits(a), t23, t24), p, less.room(x, p, h, d, at)),
        code.sim(d, left, x, fine, n, K.and.r(Fl.Atom.fits(a) && t23, Fl.Code.fits(d, left), fits), p, less.r(x, p, d, h, at)))
    case Fl.Code.num{+t, +a, +h, +d}:
      +t28 = Fl.Atom.fits(a)
      +t27 = Fl.Code.fits(h, left)
      +t26 = Nt.Num.is_valid(t)
      +t25 = K.and.l(t26 && t28 && t27, Fl.Code.fits(d, left), fits)
      Sl2.sim.num(x, fine, n, t, a, h, d, Te.max.room(h, d), p, at, K.and.r(t26, t28, K.and.l(t26 && t28, t27, t25)),
        +q => +at2 => code.sim(h, left, x, fine, n, K.and.r(t26 && t28, t27, t25), q, less.room(x, q, h, d, at2)),
        +q => at2 => code.sim(d, left, x, fine, n, K.and.r(t26 && t28 && t27, Fl.Code.fits(d, left), fits), q, less.r(x, q, d, h, at2)))
    case Fl.Code.test{+r, +a, +b, +h, +d}:
      +t32 = Fl.Code.fits(h, left)
      +t31 = Fl.Atom.fits(b)
      +t30 = Fl.Atom.fits(a)
      +t29 = K.and.l(t30 && t31 && t32, Fl.Code.fits(d, left), fits)
      Sw.sim.test(x, fine, n, r, a, b, h, d, Te.max.room(h, d), p, at, K.and.l(t30, t31, K.and.l(t30 && t31, t32, t29)), K.and.r(t30, t31, K.and.l(t30 && t31, t32, t29)),
        code.sim(h, left, x, fine, n, K.and.r(t30 && t31, t32, t29), p, less.room(x, p, h, d, at)),
        code.sim(d, left, x, fine, n, K.and.r(t30 && t31 && t32, Fl.Code.fits(d, left), fits), p, less.r(x, p, d, h, at)))
    case Fl.Code.arm{+a, +j, +r, +h, +o, +d}:
      +t38 = Fl.Code.fits(o, left)
      +t37 = A.max.r(Nat.add(Fl.Arm.room(j, r), Fl.Code.room(h)), Te.max.room(o, d))
      +t36 = Fl.Atom.fits(a)
      +t33 = Fl.Code.fits(h, Nat.sub(left, Fl.Arm.room(j, r)))
      +t34 = K.and.l(t36 && Nat.is_le(Fl.Arm.room(j, r), left) && t33 && t38, Fl.Code.fits(d, left), fits)
      +t35 = K.and.l(t36 && Nat.is_le(Fl.Arm.room(j, r), left) && t33, t38, t34)
      +most = Nat.max(Nat.add(Fl.Arm.room(j, r), Fl.Code.room(h)), Te.max.room(o, d))
      +big = {at.less(x, p, Nat.add(Fl.Arm.room(j, r), Fl.Code.room(h)), most, A.max.l(Nat.add(Fl.Arm.room(j, r), Fl.Code.room(h)), Te.max.room(o, d)), at) : Sp.At(x, p, Nat.add(Fl.Arm.room(j, r), Fl.Code.room(h)))}
      Sm.sim.arm(x, fine, n, a, j, r, h, o, d, Fl.Code.room(h), p, at.less(x, p, Fl.Code.room(h), Nat.add(Fl.Arm.room(j, r), Fl.Code.room(h)), Slin.le.right(0n, Fl.Arm.room(j, r), Fl.Code.room(h), By.nat(Fl.Arm.room(j, r), a2 => Gc.Le(0n, a2), {==}, _ => {==})), big),
        (%Equal.sym(Nat, Vf.Tree.room(Sl.Tree.of(j, r)), Fl.Arm.room(j, r), Vf.tree.room(j, r)) : Sp.At(x, p, Nat.add(_, Fl.Code.room(h))); big), K.and.l(t36, Nat.is_le(Fl.Arm.room(j, r), left), K.and.l(t36 && Nat.is_le(Fl.Arm.room(j, r), left), t33, t35)),
        q => at2 => code.sim(h, Nat.sub(left, Fl.Arm.room(j, r)), x, fine, n, K.and.r(t36 && Nat.is_le(Fl.Arm.room(j, r), left), t33, t35), q, at2),
        code.sim(o, left, x, fine, n, K.and.r(t36 && Nat.is_le(Fl.Arm.room(j, r), left) && t33, t38, t34), p, at.less(x, p, Fl.Code.room(o), most, K.le.trans(Fl.Code.room(o), Te.max.room(o, d), most, A.max.l(Fl.Code.room(o), Fl.Code.room(d)), t37), at)),
        code.sim(d, left, x, fine, n, K.and.r(t36 && Nat.is_le(Fl.Arm.room(j, r), left) && t33 && t38, Fl.Code.fits(d, left), fits), p, at.less(x, p, Fl.Code.room(d), most, K.le.trans(Fl.Code.room(d), Te.max.room(o, d), most, A.max.r(Fl.Code.room(o), Fl.Code.room(d)), t37), at)))
    case Fl.Code.len{+a, +h, +d}:
      +t39 = Fl.Code.fits(h, left)
      +t40 = K.and.l(Fl.Atom.fits(a) && t39, Fl.Code.fits(d, left), fits)
      Tr.sim.len(x, fine, n, a, h, d, Te.max.room(h, d), p, at, K.and.l(Fl.Atom.fits(a), t39, t40),
        +q => +at2 => code.sim(h, left, x, fine, n, K.and.r(Fl.Atom.fits(a), t39, t40), q, less.room(x, q, h, d, at2)),
        +q => at2 => code.sim(d, left, x, fine, n, K.and.r(Fl.Atom.fits(a) && t39, Fl.Code.fits(d, left), fits), q, less.r(x, q, d, h, at2)))
    case Fl.Code.at{+a, +b, +i, +h, +d}:
      +t47 = Te.fits.room2(h, left)
      +t46 = Te.is_le.of4(left)
      +t45 = Fl.Atom.fits(i)
      +t44 = Fl.Atom.fits(b)
      +t43 = Fl.Atom.fits(a)
      +t42 = K.and.l(t43 && t44 && t45 && t46 && t47, Te.fits.room2(d, left), fits)
      +t41 = K.and.l(t43 && t44 && t45, t46, K.and.l(t43 && t44 && t45 && t46, t47, t42))
      Tr.sim.at(x, fine, n, a, b, i, h, d, Te.max.room(h, d), p, at, K.and.l(t43, t44, K.and.l(t43 && t44, t45, t41)), K.and.r(t43, t44, K.and.l(t43 && t44, t45, t41)), K.and.r(t43 && t44, t45, t41),
        +q => +at2 => code.sim(h, Nat.sub(left, Fl.Row.room()), x, fine, n, K.and.r(t43 && t44 && t45 && t46, t47, t42), q, less.room(x, q, h, d, at2)),
        +q => at2 => code.sim(d, Nat.sub(left, Fl.Row.room()), x, fine, n, K.and.r(t43 && t44 && t45 && t46 && t47, Te.fits.room2(d, left), fits), q, less.r(x, q, d, h, at2)))
    case Fl.Code.put{+a, +b, +i, +y, +h, +d}:
      +t56 = Te.fits.room(h, left)
      +t55 = Te.is_le.of2(left)
      +t53 = Fl.Atom.fits(y)
      +t51 = Fl.Atom.fits(i)
      +t50 = Fl.Atom.fits(b)
      +t49 = Fl.Atom.fits(a)
      +t52 = K.and.l(t49 && t50 && t51 && t53 && t55 && t56, Te.fits.room(d, left), fits)
      +t48 = K.and.l(t49 && t50 && t51 && t53, t55, K.and.l(t49 && t50 && t51 && t53 && t55, t56, t52))
      +t54 = K.and.l(t49 && t50 && t51, t53, t48)
      Tr.sim.put(x, fine, n, a, b, i, y, h, d, Te.max.room(h, d), p, at, K.and.l(t49, t50, K.and.l(t49 && t50, t51, t54)), K.and.r(t49, t50, K.and.l(t49 && t50, t51, t54)), K.and.r(t49 && t50, t51, t54), K.and.r(t49 && t50 && t51, t53, t48),
        +q => +at2 => code.sim(h, Nat.sub(left, Fl.Put.room()), x, fine, n, K.and.r(t49 && t50 && t51 && t53 && t55, t56, t52), q, less.room(x, q, h, d, at2)),
        +q => at2 => code.sim(d, Nat.sub(left, Fl.Put.room()), x, fine, n, K.and.r(t49 && t50 && t51 && t53 && t55 && t56, Te.fits.room(d, left), fits), q, less.r(x, q, d, h, at2)))
    case Fl.Code.ret{+a}:
      Tl.sim.ret(x, fine, n, a, 0n, p, at, fits)
    case Fl.Code.eval{+a}:
      Tl.sim.eval(x, fine, n, a, 0n, p, at, fits)
    case Fl.Code.app{+d0, +a, +b}:
      Tl.sim.app(x, fine, n, d0, a, b, 0n, p, at, fits)
    case Fl.Code.apply{+t0, +a, +b}:
      Tl.sim.apply(x, fine, n, t0, a, b, 0n, p, at, fits)
    case Fl.Code.jump{+f, +as}:
      Tl.sim.jump(x, fine, n, f, as, 0n, p, at, fits)
    case Fl.Code.min{+a, +b}:
      Mn.sim.min(x, fine, n, a, b, 0n, p, at, fits)
    case Fl.Code.stuck{}:
      Tl.sim.stuck(x, fine, n, 0n, p, at)
