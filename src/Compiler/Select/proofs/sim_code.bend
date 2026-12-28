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

# Room
# ----

def max.l(a: Nat, b: Nat) -> Gc.Le(a, Nat.max(a, b)):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+(+p) 0n:
      K.le.refl(1n+p)
    case 1n+p 1n+q:
      max.l(p, q)

def max.r(a: Nat, b: Nat) -> Gc.Le(b, Nat.max(a, b)):
  match a b:
    case 0n +b0:
      K.le.refl(b0)
    case 1n+(+p) 0n:
      {==}
    case 1n+p 1n+q:
      max.r(p, q)

def room.less(h: Ss.Here, +a: Nat, +b: Nat, +le: Gc.Le(a, b), room: Ss.Here.room(h, b)) -> Ss.Here.room(h, a):
  match h:
    case Ss.Here{_, +r, _, _, _}:
      Sa.room.of(r, a, Nat.sub(b, a), (%Equal.sym(Nat, Nat.add(a, Nat.sub(b, a)), b, K.le.sub(a, b, le)) : Gc.Regs.room(r, _); room))

# a point with room for b words has room for less
def at.less(-x: Ss.Fix, p: Sp.Pt, +a: Nat, +b: Nat, +le: Gc.Le(a, b), at: Sp.At(x, p, b)) -> Sp.At(x, p, a):
  match p at:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs} Tuple{live, Tuple{room, more}}:
      (live, (room.less(h, a, b, le, room), more))

def le.zero(a: Nat) -> Gc.Le(0n, a):
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def le.after(+a: Nat, +c: Nat) -> Gc.Le(c, Nat.add(a, c)):
  Y.le.right(0n, a, c, le.zero(a))

# Codes
# -----

def and.l(a: Bool, -b: Bool, h: Ss.T(Bool.and(a, b))) -> Ss.T(a):
  K.and.l(a, b, h)

def and.r(a: Bool, -b: Bool, h: Ss.T(Bool.and(a, b))) -> Ss.T(b):
  K.and.r(a, b, h)

# LAW: the code c, from the point p on
def code.sim(c: Fl.Code, +left: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fits: Ss.T(Fl.Code.fits(c, left)), +p: Sp.Pt, +at: Sp.At(x, p, Fl.Code.room(c))) -> Sn.Sim(x, n, c, p):
  match c:
    case Fl.Code.op{Fl.Op.tup{+q1, +a, +b}, +d}:
      So.sim.tup(x, fine, n, q1, a, b, d, Fl.Code.room(d), p, at, and.l(Fl.Op.fits(Fl.Op.tup{q1, a, b}), Nat.is_le(Fl.Op.room(Fl.Op.tup{q1, a, b}), left), and.l(Fl.Op.fits(Fl.Op.tup{q1, a, b}) && Nat.is_le(Fl.Op.room(Fl.Op.tup{q1, a, b}), left), Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(Fl.Op.tup{q1, a, b}))), fits)), +q => +at2 => code.sim(d, Nat.sub(left, Fl.Op.room(Fl.Op.tup{q1, a, b})), x, fine, n, and.r(Fl.Op.fits(Fl.Op.tup{q1, a, b}) && Nat.is_le(Fl.Op.room(Fl.Op.tup{q1, a, b}), left), Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(Fl.Op.tup{q1, a, b}))), fits), q, at2))
    case Fl.Code.op{Fl.Op.whole{+a}, +d}:
      Wh.sim.whole(x, fine, n, a, d, Fl.Code.room(d), p, at, and.l(Fl.Op.fits(Fl.Op.whole{a}), Nat.is_le(Fl.Op.room(Fl.Op.whole{a}), left), and.l(Fl.Op.fits(Fl.Op.whole{a}) && Nat.is_le(Fl.Op.room(Fl.Op.whole{a}), left), Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(Fl.Op.whole{a}))), fits)), +q => +at2 => code.sim(d, Nat.sub(left, Fl.Op.room(Fl.Op.whole{a})), x, fine, n, and.r(Fl.Op.fits(Fl.Op.whole{a}) && Nat.is_le(Fl.Op.room(Fl.Op.whole{a}), left), Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(Fl.Op.whole{a}))), fits), q, at2))
    case Fl.Code.op{Fl.Op.con{+a, +b}, +d}:
      Sc.sim.con(x, fine, n, a, b, d, Fl.Code.room(d), p, at, and.l(Fl.Op.fits(Fl.Op.con{a, b}), Nat.is_le(Fl.Op.room(Fl.Op.con{a, b}), left), and.l(Fl.Op.fits(Fl.Op.con{a, b}) && Nat.is_le(Fl.Op.room(Fl.Op.con{a, b}), left), Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(Fl.Op.con{a, b}))), fits)), +q => +at2 => code.sim(d, Nat.sub(left, Fl.Op.room(Fl.Op.con{a, b})), x, fine, n, and.r(Fl.Op.fits(Fl.Op.con{a, b}) && Nat.is_le(Fl.Op.room(Fl.Op.con{a, b}), left), Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(Fl.Op.con{a, b}))), fits), q, at2))
    case Fl.Code.op{Fl.Op.ctor{+k0, +as}, +d}:
      Sc.sim.ctor(x, fine, n, k0, as, d, Fl.Code.room(d), p, at, and.l(Fl.Op.fits(Fl.Op.ctor{k0, as}), Nat.is_le(Fl.Op.room(Fl.Op.ctor{k0, as}), left), and.l(Fl.Op.fits(Fl.Op.ctor{k0, as}) && Nat.is_le(Fl.Op.room(Fl.Op.ctor{k0, as}), left), Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(Fl.Op.ctor{k0, as}))), fits)), +q => +at2 => code.sim(d, Nat.sub(left, Fl.Op.room(Fl.Op.ctor{k0, as})), x, fine, n, and.r(Fl.Op.fits(Fl.Op.ctor{k0, as}) && Nat.is_le(Fl.Op.room(Fl.Op.ctor{k0, as}), left), Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(Fl.Op.ctor{k0, as}))), fits), q, at2))
    case Fl.Code.op{Fl.Op.fun{+f, +as}, +d}:
      So.sim.fun(x, fine, n, f, as, d, Fl.Code.room(d), p, at, and.l(Fl.Op.fits(Fl.Op.fun{f, as}), Nat.is_le(Fl.Op.room(Fl.Op.fun{f, as}), left), and.l(Fl.Op.fits(Fl.Op.fun{f, as}) && Nat.is_le(Fl.Op.room(Fl.Op.fun{f, as}), left), Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(Fl.Op.fun{f, as}))), fits)), +q => +at2 => code.sim(d, Nat.sub(left, Fl.Op.room(Fl.Op.fun{f, as})), x, fine, n, and.r(Fl.Op.fits(Fl.Op.fun{f, as}) && Nat.is_le(Fl.Op.room(Fl.Op.fun{f, as}), left), Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(Fl.Op.fun{f, as}))), fits), q, at2))
    case Fl.Code.op{Fl.Op.exp{+f, +as}, +d}:
      So.sim.exp(x, fine, n, f, as, d, Fl.Code.room(d), p, at, and.l(Fl.Op.fits(Fl.Op.exp{f, as}), Nat.is_le(Fl.Op.room(Fl.Op.exp{f, as}), left), and.l(Fl.Op.fits(Fl.Op.exp{f, as}) && Nat.is_le(Fl.Op.room(Fl.Op.exp{f, as}), left), Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(Fl.Op.exp{f, as}))), fits)), +q => +at2 => code.sim(d, Nat.sub(left, Fl.Op.room(Fl.Op.exp{f, as})), x, fine, n, and.r(Fl.Op.fits(Fl.Op.exp{f, as}) && Nat.is_le(Fl.Op.room(Fl.Op.exp{f, as}), left), Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(Fl.Op.exp{f, as}))), fits), q, at2))
    case Fl.Code.op{Fl.Op.prim{+p0, +a, +b}, +d}:
      Su.sim.prim(x, fine, n, p0, a, b, d, Fl.Code.room(d), p, at, and.l(Fl.Op.fits(Fl.Op.prim{p0, a, b}), Nat.is_le(Fl.Op.room(Fl.Op.prim{p0, a, b}), left), and.l(Fl.Op.fits(Fl.Op.prim{p0, a, b}) && Nat.is_le(Fl.Op.room(Fl.Op.prim{p0, a, b}), left), Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(Fl.Op.prim{p0, a, b}))), fits)), +q => +at2 => code.sim(d, Nat.sub(left, Fl.Op.room(Fl.Op.prim{p0, a, b})), x, fine, n, and.r(Fl.Op.fits(Fl.Op.prim{p0, a, b}) && Nat.is_le(Fl.Op.room(Fl.Op.prim{p0, a, b}), left), Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(Fl.Op.prim{p0, a, b}))), fits), q, at2))
    case Fl.Code.op{Fl.Op.pick{+r, +a, +b, +y1, +y2}, +d}:
      Su.sim.pick(x, fine, n, r, a, b, y1, y2, d, Fl.Code.room(d), p, at, and.l(Fl.Op.fits(Fl.Op.pick{r, a, b, y1, y2}), Nat.is_le(Fl.Op.room(Fl.Op.pick{r, a, b, y1, y2}), left), and.l(Fl.Op.fits(Fl.Op.pick{r, a, b, y1, y2}) && Nat.is_le(Fl.Op.room(Fl.Op.pick{r, a, b, y1, y2}), left), Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(Fl.Op.pick{r, a, b, y1, y2}))), fits)), +q => +at2 => code.sim(d, Nat.sub(left, Fl.Op.room(Fl.Op.pick{r, a, b, y1, y2})), x, fine, n, and.r(Fl.Op.fits(Fl.Op.pick{r, a, b, y1, y2}) && Nat.is_le(Fl.Op.room(Fl.Op.pick{r, a, b, y1, y2}), left), Fl.Code.fits(d, Nat.sub(left, Fl.Op.room(Fl.Op.pick{r, a, b, y1, y2}))), fits), q, at2))
    case Fl.Code.push{+f, +as, +d}:
      So.sim.push(x, fine, n, f, as, d, Fl.Code.room(d), p, at, and.l(Fl.Atoms.hold(as, 2n), Nat.is_le(Fl.Frame.room(as), left), and.l(Fl.Atoms.hold(as, 2n) && Nat.is_le(Fl.Frame.room(as), left), Fl.Code.fits(d, Nat.sub(left, Fl.Frame.room(as))), fits)),
        +q => +at2 => code.sim(d, Nat.sub(left, Fl.Frame.room(as)), x, fine, n, and.r(Fl.Atoms.hold(as, 2n) && Nat.is_le(Fl.Frame.room(as), left), Fl.Code.fits(d, Nat.sub(left, Fl.Frame.room(as))), fits), q, at2))
    case Fl.Code.open{+a, +d}:
      Sr.sim.open(x, fine, n, a, d, Fl.Code.room(d), p, at, and.l(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), +q => +at2 => code.sim(d, left, x, fine, n, and.r(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), q, at2))
    case Fl.Code.split{+q1, +a, +d}:
      Sr.sim.split(x, fine, n, q1, a, d, Fl.Code.room(d), p, at, and.l(Fl.Atom.fits(a), Nat.is_le(Fl.Split.room(), left), and.l(Fl.Atom.fits(a) && Nat.is_le(Fl.Split.room(), left), Fl.Code.fits(d, Nat.sub(left, Fl.Split.room())), fits)), +q => +at2 => code.sim(d, Nat.sub(left, Fl.Split.room()), x, fine, n, and.r(Fl.Atom.fits(a) && Nat.is_le(Fl.Split.room(), left), Fl.Code.fits(d, Nat.sub(left, Fl.Split.room())), fits), q, at2))
    case Fl.Code.unpair{+a, +d}:
      Sr.sim.unpair(x, fine, n, a, d, Fl.Code.room(d), p, at, and.l(Fl.Atom.fits(a), Nat.is_le(Fl.Split.room(), left), and.l(Fl.Atom.fits(a) && Nat.is_le(Fl.Split.room(), left), Fl.Code.fits(d, Nat.sub(left, Fl.Split.room())), fits)), +q => +at2 => code.sim(d, Nat.sub(left, Fl.Split.room()), x, fine, n, and.r(Fl.Atom.fits(a) && Nat.is_le(Fl.Split.room(), left), Fl.Code.fits(d, Nat.sub(left, Fl.Split.room())), fits), q, at2))
    case Fl.Code.pair{+q1, +a, +d}:
      Sr.sim.pair(x, fine, n, q1, a, d, Fl.Code.room(d), p, at, and.l(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), +q => +at2 => code.sim(d, left, x, fine, n, and.r(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), q, at2))
    case Fl.Code.norm{+a, +d}:
      Sr.sim.norm(x, fine, n, a, d, Fl.Code.room(d), p, at, and.l(Fl.Atom.fits(a), Nat.is_le(Fl.Norm.room(), left), and.l(Fl.Atom.fits(a) && Nat.is_le(Fl.Norm.room(), left), Fl.Code.fits(d, Nat.sub(left, Fl.Norm.room())), fits)), +q => +at2 => code.sim(d, Nat.sub(left, Fl.Norm.room()), x, fine, n, and.r(Fl.Atom.fits(a) && Nat.is_le(Fl.Norm.room(), left), Fl.Code.fits(d, Nat.sub(left, Fl.Norm.room())), fits), q, at2))
    case Fl.Code.data{+a, +d}:
      St.sim.data(x, fine, n, a, d, Fl.Code.room(d), p, at, and.l(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), code.sim(d, left, x, fine, n, and.r(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), p, at))
    case Fl.Code.rfl{+a, +d}:
      St.sim.rfl(x, fine, n, a, d, Fl.Code.room(d), p, at, and.l(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), code.sim(d, left, x, fine, n, and.r(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), p, at))
    case Fl.Code.mat{+a, +j, +h, +d}:
      St.sim.mat(x, fine, n, a, j, h, d, Nat.max(Fl.Code.room(h), Fl.Code.room(d)), p, at, and.l(Fl.Atom.fits(a), Fl.Code.fits(h, left), and.l(Fl.Atom.fits(a) && Fl.Code.fits(h, left), Fl.Code.fits(d, left), fits)),
        code.sim(h, left, x, fine, n, and.r(Fl.Atom.fits(a), Fl.Code.fits(h, left), and.l(Fl.Atom.fits(a) && Fl.Code.fits(h, left), Fl.Code.fits(d, left), fits)), p, at.less(x, p, Fl.Code.room(h), Nat.max(Fl.Code.room(h), Fl.Code.room(d)), max.l(Fl.Code.room(h), Fl.Code.room(d)), at)),
        code.sim(d, left, x, fine, n, and.r(Fl.Atom.fits(a) && Fl.Code.fits(h, left), Fl.Code.fits(d, left), fits), p, at.less(x, p, Fl.Code.room(d), Nat.max(Fl.Code.room(h), Fl.Code.room(d)), max.r(Fl.Code.room(h), Fl.Code.room(d)), at)))
    case Fl.Code.more{+a, +h, +d}:
      St.sim.more(x, fine, n, a, h, d, Nat.max(Fl.Code.room(h), Fl.Code.room(d)), p, at, and.l(Fl.Atom.fits(a), Fl.Code.fits(h, left), and.l(Fl.Atom.fits(a) && Fl.Code.fits(h, left), Fl.Code.fits(d, left), fits)),
        code.sim(h, left, x, fine, n, and.r(Fl.Atom.fits(a), Fl.Code.fits(h, left), and.l(Fl.Atom.fits(a) && Fl.Code.fits(h, left), Fl.Code.fits(d, left), fits)), p, at.less(x, p, Fl.Code.room(h), Nat.max(Fl.Code.room(h), Fl.Code.room(d)), max.l(Fl.Code.room(h), Fl.Code.room(d)), at)),
        code.sim(d, left, x, fine, n, and.r(Fl.Atom.fits(a) && Fl.Code.fits(h, left), Fl.Code.fits(d, left), fits), p, at.less(x, p, Fl.Code.room(d), Nat.max(Fl.Code.room(h), Fl.Code.room(d)), max.r(Fl.Code.room(h), Fl.Code.room(d)), at)))
    case Fl.Code.num{+t, +a, +h, +d}:
      Sl2.sim.num(x, fine, n, t, a, h, d, Nat.max(Fl.Code.room(h), Fl.Code.room(d)), p, at, and.r(Nt.Num.is_valid(t), Fl.Atom.fits(a), and.l(Nt.Num.is_valid(t) && Fl.Atom.fits(a), Fl.Code.fits(h, left), and.l(Nt.Num.is_valid(t) && Fl.Atom.fits(a) && Fl.Code.fits(h, left), Fl.Code.fits(d, left), fits))),
        +q => +at2 => code.sim(h, left, x, fine, n, and.r(Nt.Num.is_valid(t) && Fl.Atom.fits(a), Fl.Code.fits(h, left), and.l(Nt.Num.is_valid(t) && Fl.Atom.fits(a) && Fl.Code.fits(h, left), Fl.Code.fits(d, left), fits)), q, at.less(x, q, Fl.Code.room(h), Nat.max(Fl.Code.room(h), Fl.Code.room(d)), max.l(Fl.Code.room(h), Fl.Code.room(d)), at2)),
        +q => +at2 => code.sim(d, left, x, fine, n, and.r(Nt.Num.is_valid(t) && Fl.Atom.fits(a) && Fl.Code.fits(h, left), Fl.Code.fits(d, left), fits), q, at.less(x, q, Fl.Code.room(d), Nat.max(Fl.Code.room(h), Fl.Code.room(d)), max.r(Fl.Code.room(h), Fl.Code.room(d)), at2)))
    case Fl.Code.test{+r, +a, +b, +h, +d}:
      Sw.sim.test(x, fine, n, r, a, b, h, d, Nat.max(Fl.Code.room(h), Fl.Code.room(d)), p, at, and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Code.fits(h, left), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Code.fits(h, left), Fl.Code.fits(d, left), fits))), and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Code.fits(h, left), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Code.fits(h, left), Fl.Code.fits(d, left), fits))),
        code.sim(h, left, x, fine, n, and.r(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Code.fits(h, left), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Code.fits(h, left), Fl.Code.fits(d, left), fits)), p, at.less(x, p, Fl.Code.room(h), Nat.max(Fl.Code.room(h), Fl.Code.room(d)), max.l(Fl.Code.room(h), Fl.Code.room(d)), at)),
        code.sim(d, left, x, fine, n, and.r(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Code.fits(h, left), Fl.Code.fits(d, left), fits), p, at.less(x, p, Fl.Code.room(d), Nat.max(Fl.Code.room(h), Fl.Code.room(d)), max.r(Fl.Code.room(h), Fl.Code.room(d)), at)))
    case Fl.Code.arm{+a, +j, +r, +h, +o, +d}:
      +most = Nat.max(Nat.add(Fl.Arm.room(j, r), Fl.Code.room(h)), Nat.max(Fl.Code.room(o), Fl.Code.room(d)))
      +big = {at.less(x, p, Nat.add(Fl.Arm.room(j, r), Fl.Code.room(h)), most, max.l(Nat.add(Fl.Arm.room(j, r), Fl.Code.room(h)), Nat.max(Fl.Code.room(o), Fl.Code.room(d))), at) : Sp.At(x, p, Nat.add(Fl.Arm.room(j, r), Fl.Code.room(h)))}
      Sm.sim.arm(x, fine, n, a, j, r, h, o, d, Fl.Code.room(h), p, at.less(x, p, Fl.Code.room(h), Nat.add(Fl.Arm.room(j, r), Fl.Code.room(h)), le.after(Fl.Arm.room(j, r), Fl.Code.room(h)), big),
        (%Equal.sym(Nat, Vf.Tree.room(Sl.Tree.of(j, r)), Fl.Arm.room(j, r), Vf.tree.room(j, r)) : Sp.At(x, p, Nat.add(_, Fl.Code.room(h))); big), and.l(Fl.Atom.fits(a), Nat.is_le(Fl.Arm.room(j, r), left), and.l(Fl.Atom.fits(a) && Nat.is_le(Fl.Arm.room(j, r), left), Fl.Code.fits(h, Nat.sub(left, Fl.Arm.room(j, r))), and.l(Fl.Atom.fits(a) && Nat.is_le(Fl.Arm.room(j, r), left) && Fl.Code.fits(h, Nat.sub(left, Fl.Arm.room(j, r))), Fl.Code.fits(o, left), and.l(Fl.Atom.fits(a) && Nat.is_le(Fl.Arm.room(j, r), left) && Fl.Code.fits(h, Nat.sub(left, Fl.Arm.room(j, r))) && Fl.Code.fits(o, left), Fl.Code.fits(d, left), fits)))),
        +q => +at2 => code.sim(h, Nat.sub(left, Fl.Arm.room(j, r)), x, fine, n, and.r(Fl.Atom.fits(a) && Nat.is_le(Fl.Arm.room(j, r), left), Fl.Code.fits(h, Nat.sub(left, Fl.Arm.room(j, r))), and.l(Fl.Atom.fits(a) && Nat.is_le(Fl.Arm.room(j, r), left) && Fl.Code.fits(h, Nat.sub(left, Fl.Arm.room(j, r))), Fl.Code.fits(o, left), and.l(Fl.Atom.fits(a) && Nat.is_le(Fl.Arm.room(j, r), left) && Fl.Code.fits(h, Nat.sub(left, Fl.Arm.room(j, r))) && Fl.Code.fits(o, left), Fl.Code.fits(d, left), fits))), q, at2),
        code.sim(o, left, x, fine, n, and.r(Fl.Atom.fits(a) && Nat.is_le(Fl.Arm.room(j, r), left) && Fl.Code.fits(h, Nat.sub(left, Fl.Arm.room(j, r))), Fl.Code.fits(o, left), and.l(Fl.Atom.fits(a) && Nat.is_le(Fl.Arm.room(j, r), left) && Fl.Code.fits(h, Nat.sub(left, Fl.Arm.room(j, r))) && Fl.Code.fits(o, left), Fl.Code.fits(d, left), fits)), p, at.less(x, p, Fl.Code.room(o), most, K.le.trans(Fl.Code.room(o), Nat.max(Fl.Code.room(o), Fl.Code.room(d)), most, max.l(Fl.Code.room(o), Fl.Code.room(d)), max.r(Nat.add(Fl.Arm.room(j, r), Fl.Code.room(h)), Nat.max(Fl.Code.room(o), Fl.Code.room(d)))), at)),
        code.sim(d, left, x, fine, n, and.r(Fl.Atom.fits(a) && Nat.is_le(Fl.Arm.room(j, r), left) && Fl.Code.fits(h, Nat.sub(left, Fl.Arm.room(j, r))) && Fl.Code.fits(o, left), Fl.Code.fits(d, left), fits), p, at.less(x, p, Fl.Code.room(d), most, K.le.trans(Fl.Code.room(d), Nat.max(Fl.Code.room(o), Fl.Code.room(d)), most, max.r(Fl.Code.room(o), Fl.Code.room(d)), max.r(Nat.add(Fl.Arm.room(j, r), Fl.Code.room(h)), Nat.max(Fl.Code.room(o), Fl.Code.room(d)))), at)))
    case Fl.Code.len{+a, +h, +d}:
      Tr.sim.len(x, fine, n, a, h, d, Nat.max(Fl.Code.room(h), Fl.Code.room(d)), p, at, and.l(Fl.Atom.fits(a), Fl.Code.fits(h, left), and.l(Fl.Atom.fits(a) && Fl.Code.fits(h, left), Fl.Code.fits(d, left), fits)),
        +q => +at2 => code.sim(h, left, x, fine, n, and.r(Fl.Atom.fits(a), Fl.Code.fits(h, left), and.l(Fl.Atom.fits(a) && Fl.Code.fits(h, left), Fl.Code.fits(d, left), fits)), q, at.less(x, q, Fl.Code.room(h), Nat.max(Fl.Code.room(h), Fl.Code.room(d)), max.l(Fl.Code.room(h), Fl.Code.room(d)), at2)),
        +q => +at2 => code.sim(d, left, x, fine, n, and.r(Fl.Atom.fits(a) && Fl.Code.fits(h, left), Fl.Code.fits(d, left), fits), q, at.less(x, q, Fl.Code.room(d), Nat.max(Fl.Code.room(h), Fl.Code.room(d)), max.r(Fl.Code.room(h), Fl.Code.room(d)), at2)))
    case Fl.Code.at{+a, +b, +i, +h, +d}:
      Tr.sim.at(x, fine, n, a, b, i, h, d, Nat.max(Fl.Code.room(h), Fl.Code.room(d)), p, at, and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Atom.fits(i), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i), Nat.is_le(Fl.Row.room(), left), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Nat.is_le(Fl.Row.room(), left), Fl.Code.fits(h, Nat.sub(left, Fl.Row.room())), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Nat.is_le(Fl.Row.room(), left) && Fl.Code.fits(h, Nat.sub(left, Fl.Row.room())), Fl.Code.fits(d, Nat.sub(left, Fl.Row.room())), fits))))), and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Atom.fits(i), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i), Nat.is_le(Fl.Row.room(), left), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Nat.is_le(Fl.Row.room(), left), Fl.Code.fits(h, Nat.sub(left, Fl.Row.room())), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Nat.is_le(Fl.Row.room(), left) && Fl.Code.fits(h, Nat.sub(left, Fl.Row.room())), Fl.Code.fits(d, Nat.sub(left, Fl.Row.room())), fits))))), and.r(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Atom.fits(i), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i), Nat.is_le(Fl.Row.room(), left), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Nat.is_le(Fl.Row.room(), left), Fl.Code.fits(h, Nat.sub(left, Fl.Row.room())), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Nat.is_le(Fl.Row.room(), left) && Fl.Code.fits(h, Nat.sub(left, Fl.Row.room())), Fl.Code.fits(d, Nat.sub(left, Fl.Row.room())), fits)))),
        +q => +at2 => code.sim(h, Nat.sub(left, Fl.Row.room()), x, fine, n, and.r(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Nat.is_le(Fl.Row.room(), left), Fl.Code.fits(h, Nat.sub(left, Fl.Row.room())), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Nat.is_le(Fl.Row.room(), left) && Fl.Code.fits(h, Nat.sub(left, Fl.Row.room())), Fl.Code.fits(d, Nat.sub(left, Fl.Row.room())), fits)), q, at.less(x, q, Fl.Code.room(h), Nat.max(Fl.Code.room(h), Fl.Code.room(d)), max.l(Fl.Code.room(h), Fl.Code.room(d)), at2)),
        +q => +at2 => code.sim(d, Nat.sub(left, Fl.Row.room()), x, fine, n, and.r(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Nat.is_le(Fl.Row.room(), left) && Fl.Code.fits(h, Nat.sub(left, Fl.Row.room())), Fl.Code.fits(d, Nat.sub(left, Fl.Row.room())), fits), q, at.less(x, q, Fl.Code.room(d), Nat.max(Fl.Code.room(h), Fl.Code.room(d)), max.r(Fl.Code.room(h), Fl.Code.room(d)), at2)))
    case Fl.Code.put{+a, +b, +i, +y, +h, +d}:
      Tr.sim.put(x, fine, n, a, b, i, y, h, d, Nat.max(Fl.Code.room(h), Fl.Code.room(d)), p, at, and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Atom.fits(i), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i), Fl.Atom.fits(y), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Fl.Atom.fits(y), Nat.is_le(Fl.Put.room(), left), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Fl.Atom.fits(y) && Nat.is_le(Fl.Put.room(), left), Fl.Code.fits(h, Nat.sub(left, Fl.Put.room())), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Fl.Atom.fits(y) && Nat.is_le(Fl.Put.room(), left) && Fl.Code.fits(h, Nat.sub(left, Fl.Put.room())), Fl.Code.fits(d, Nat.sub(left, Fl.Put.room())), fits)))))), and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Atom.fits(i), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i), Fl.Atom.fits(y), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Fl.Atom.fits(y), Nat.is_le(Fl.Put.room(), left), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Fl.Atom.fits(y) && Nat.is_le(Fl.Put.room(), left), Fl.Code.fits(h, Nat.sub(left, Fl.Put.room())), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Fl.Atom.fits(y) && Nat.is_le(Fl.Put.room(), left) && Fl.Code.fits(h, Nat.sub(left, Fl.Put.room())), Fl.Code.fits(d, Nat.sub(left, Fl.Put.room())), fits)))))), and.r(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Atom.fits(i), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i), Fl.Atom.fits(y), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Fl.Atom.fits(y), Nat.is_le(Fl.Put.room(), left), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Fl.Atom.fits(y) && Nat.is_le(Fl.Put.room(), left), Fl.Code.fits(h, Nat.sub(left, Fl.Put.room())), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Fl.Atom.fits(y) && Nat.is_le(Fl.Put.room(), left) && Fl.Code.fits(h, Nat.sub(left, Fl.Put.room())), Fl.Code.fits(d, Nat.sub(left, Fl.Put.room())), fits))))), and.r(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i), Fl.Atom.fits(y), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Fl.Atom.fits(y), Nat.is_le(Fl.Put.room(), left), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Fl.Atom.fits(y) && Nat.is_le(Fl.Put.room(), left), Fl.Code.fits(h, Nat.sub(left, Fl.Put.room())), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Fl.Atom.fits(y) && Nat.is_le(Fl.Put.room(), left) && Fl.Code.fits(h, Nat.sub(left, Fl.Put.room())), Fl.Code.fits(d, Nat.sub(left, Fl.Put.room())), fits)))),
        +q => +at2 => code.sim(h, Nat.sub(left, Fl.Put.room()), x, fine, n, and.r(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Fl.Atom.fits(y) && Nat.is_le(Fl.Put.room(), left), Fl.Code.fits(h, Nat.sub(left, Fl.Put.room())), and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Fl.Atom.fits(y) && Nat.is_le(Fl.Put.room(), left) && Fl.Code.fits(h, Nat.sub(left, Fl.Put.room())), Fl.Code.fits(d, Nat.sub(left, Fl.Put.room())), fits)), q, at.less(x, q, Fl.Code.room(h), Nat.max(Fl.Code.room(h), Fl.Code.room(d)), max.l(Fl.Code.room(h), Fl.Code.room(d)), at2)),
        +q => +at2 => code.sim(d, Nat.sub(left, Fl.Put.room()), x, fine, n, and.r(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(i) && Fl.Atom.fits(y) && Nat.is_le(Fl.Put.room(), left) && Fl.Code.fits(h, Nat.sub(left, Fl.Put.room())), Fl.Code.fits(d, Nat.sub(left, Fl.Put.room())), fits), q, at.less(x, q, Fl.Code.room(d), Nat.max(Fl.Code.room(h), Fl.Code.room(d)), max.r(Fl.Code.room(h), Fl.Code.room(d)), at2)))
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
