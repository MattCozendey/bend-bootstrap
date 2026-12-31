# tree_walk.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ./tree_job.bend as JbQ
import ./tree_down.bend as DnQ
import ../tree_walk.bend as Me9
import ./tree_set.bend as SeQ
import ../../../Runtime/proofs/arr_spec.bend as A
import ../sim_spec.bend as Ss
import ../../../../Shared/leaf.bend as Lf
import ../../../Flow/impl.bend as Fl
import ../../../Native/impl.bend as Nt
import ../tree_set.bend as Se
import ../walk_val.bend as W
import ../tree_kit.bend as Tk
import ../../impl.bend as Sl
import ../../../Runtime/impl.bend as Rt
import ../walk_test.bend as Wx
import ../walk_fast.bend as Fa
import ../tree_job.bend as Jb
import ../sim_node.bend as Nd
import ../tree_num.bend as Tn
import ../../../Runtime/proofs/arr_els.bend as Ae
import ../tree_at.bend as Ta
import ../tree_run.bend as Tu
import ../sim_pt.bend as Sp
import ../sim_val.bend as Sv
import ../rel.bend as Re
import ../tree_look.bend as Lk
import ../../../../Shared/proofs/kit.bend as K
import ../tree_view.bend as Tv
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../tree_down.bend as Dn
import ../tree_flow.bend as Tf
import ./tree_view.bend as TvQ
import ./sim_pt.bend as SpQ
import ./sim_node.bend as NdQ
import ./tree_kit.bend as TkQ
import ./tree_run.bend as TuQ
import ./tree_at.bend as TaQ
import ./tree_call.bend as ClQ

def flat.kept(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, Jb.J.h(j), ds), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, +o: Fa.Opened(Jb.J.v(j), ds, p, s, k, sh, es, t), +ist: Ss.T(W.Tr.is(k, t)), +ea: {Jb.J.v(j) == W.Tr.val(t) : Fl.Val}, +ew: {Jb.J.w(j) == Nt.Wd.arr{p, s, k, uw} : Nt.Wd}, +en: {Jb.J.n(j) == W.Size(k) : Nat}, +lt: Tn.Lt(Jb.J.i(j), W.Size(k)), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: DnQ.Below(e, x), z: Wx.Says(Wx.Keep(Jb.J.u(j), Some{Nt.Wd.rfl{}}), Some{Nt.Wd.rfl{}}, Wx.Kept(Jb.J.y(j), Jb.J.u(j))), +g: {Nt.State.exp(Ss.Here.state(Jb.J.h(j)), Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Jb.Args(j)) == Wx.Keep(Jb.J.u(j), Some{Nt.Wd.rfl{}}) : Maybe<&2, Nt.Wd>}) ->
  JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Me9.Up.code(), Jb.Args(j), Jb.J.h(j))):
  match z:
    case Inl{+e1}:
      Tk.one(r => JbQ.Want(x, j, r), x, Jb.J.q(j), True{}, Nt.Test.nil{}, Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Rt.Tree.split(5n), Se.Set.code(), Jb.Args(j), Jb.J.h(j), Nt.Wd.nil{}, (%e1 : {Nt.State.exp(Ss.Here.state(Jb.J.h(j)), Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Jb.Args(j)) == _ : Maybe<&2, Nt.Wd>}; g), {==},
        DnQ.split(k, t, x, fine, j, ok, ist, ea, p, s, k, uw, ew, en, lt, True{}, Nt.Wd.nil{}, e, ee, ih))
    case Inr{Tuple{+kept, e0}}:
      +e1 = {e0 : {Wx.Keep(Jb.J.u(j), Some{Nt.Wd.rfl{}}) == Some{Nt.Wd.rfl{}} : Maybe<&2, Nt.Wd>}}
      Tk.one(r => JbQ.Want(x, j, r), x, Jb.J.q(j), False{}, Nt.Test.nil{}, Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Rt.Tree.split(5n), Se.Set.code(), Jb.Args(j), Jb.J.h(j), Nt.Wd.rfl{}, (%e1 : {Nt.State.exp(Ss.Here.state(Jb.J.h(j)), Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Jb.Args(j)) == _ : Maybe<&2, Nt.Wd>}; g), {==},
        SeQ.call(x, fine, j, ok, ds, f, p, s, k, uw, sh, es, t, o, ew, en, lt, kept, h2 => ok2 => DnQ.split(k, t, x, fine, Jb.J.at(j, h2), ok2, ist, ea, p, s, k, uw, ew, en, lt, False{}, Nt.Wd.none{}, e, ee, ih)))

def flat.lt(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, Jb.J.h(j), ds), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, +o: Fa.Opened(Jb.J.v(j), ds, p, s, k, sh, es, t), +ist: Ss.T(W.Tr.is(k, t)), +ea: {Jb.J.v(j) == W.Tr.val(t) : Fl.Val}, +ew: {Jb.J.w(j) == Nt.Wd.arr{p, s, k, uw} : Nt.Wd}, +en: {Jb.J.n(j) == W.Size(k) : Nat}, +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: DnQ.Below(e, x), z: Ae.Known(Nat.is_lt(Jb.J.i(j), W.Size(k)))) ->
  JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Me9.In.code(), Jb.Args(j), Jb.J.h(j))):
  match z:
    case Inl{+lt}:
      Tk.two(r => JbQ.Want(x, j, r), x, Jb.J.q(j), True{}, Ta.Lt.test(), Rt.L(2n), Rt.L(1n), Me9.Up.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.i(j)), Tn.Wn(Jb.J.n(j)), Me9.loc2(j), Me9.loc1(j), Ta.lt.is(Jb.J.i(j), Jb.J.n(j), JbQ.ok.fi(x, j, ok), JbQ.ok.fn(x, j, ok), True{}, (%Equal.sym(Nat, Jb.J.n(j), W.Size(k), en) : {Nat.is_lt(Jb.J.i(j), _) == True{} : Bool}; lt)),
        flat.kept(x, fine, j, ok, ds, f, p, s, k, uw, sh, es, t, o, ist, ea, ew, en, lt, e, ee, ih, Me9.flat.keep(j, JbQ.ok.fy(x, j, ok), JbQ.ok.y(x, j, ok), Sv.tree.word(Re.Tree.of(Jb.J.y(j)), Jb.J.h(j), Jb.J.u(j), Sp.tree.value(Jb.J.y(j)), JbQ.ok.y(x, j, ok))), Me9.kept.exp(j)))
    case Inr{+no}:
      Tk.two(r => JbQ.Want(x, j, r), x, Jb.J.q(j), False{}, Ta.Lt.test(), Rt.L(2n), Rt.L(1n), Me9.Up.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.i(j)), Tn.Wn(Jb.J.n(j)), Me9.loc2(j), Me9.loc1(j), Ta.lt.is(Jb.J.i(j), Jb.J.n(j), JbQ.ok.fi(x, j, ok), JbQ.ok.fn(x, j, ok), False{}, (%Equal.sym(Nat, Jb.J.n(j), W.Size(k), en) : {Nat.is_lt(Jb.J.i(j), _) == False{} : Bool}; no)),
        JbQ.none(x, j, ok, Jb.J.q(j), Jb.Args(j), (%Equal.sym(Fl.Val, Jb.J.v(j), W.Tr.val(t), ea) : {Fl.Val.write(_, Jb.J.n(j), Jb.J.i(j), Jb.J.y(j)) == None{} : Maybe<&2, Fl.Val>}; %Equal.sym(Nat, Jb.J.n(j), W.Size(k), en) : {Fl.Val.write(W.Tr.val(t), _, Jb.J.i(j), Jb.J.y(j)) == None{} : Maybe<&2, Fl.Val>}; Lk.put.out(k, t, ist, Jb.J.i(j), Jb.J.y(j), no))))

def flat.eq(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, Jb.J.h(j), ds), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, +o: Fa.Opened(Jb.J.v(j), ds, p, s, k, sh, es, t), +ist: Ss.T(W.Tr.is(k, t)), +ea: {Jb.J.v(j) == W.Tr.val(t) : Fl.Val}, +ew: {Jb.J.w(j) == Nt.Wd.arr{p, s, k, uw} : Nt.Wd}, +fk: W.Fits(W.Size(k)), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: DnQ.Below(e, x), +gc: Tk.Exp.is(Jb.J.h(j), Sl.Exp.count(Rt.L(0n)), Jb.Args(j), Tn.Wn(W.Size(k))), z: Ae.Known(Nat.is_eq(Jb.J.n(j), W.Size(k)))) ->
  JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Me9.Flat.code(), Jb.Args(j), Jb.J.h(j))):
  match z:
    case Inl{+eq}:
      Tk.two(r => JbQ.Want(x, j, r), x, Jb.J.q(j), True{}, Ta.Eq.test(), Rt.L(1n), Sl.Exp.count(Rt.L(0n)), Me9.In.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.n(j)), Tn.Wn(W.Size(k)), Me9.loc1(j), gc, Ta.eq.is(Jb.J.n(j), W.Size(k), JbQ.ok.fn(x, j, ok), fk, True{}, eq),
        flat.lt(x, fine, j, ok, ds, f, p, s, k, uw, sh, es, t, o, ist, ea, ew, K.eq.nat(Jb.J.n(j), W.Size(k), eq), e, ee, ih, Ae.known(Nat.is_lt(Jb.J.i(j), W.Size(k)))))
    case Inr{+no}:
      Tk.two(r => JbQ.Want(x, j, r), x, Jb.J.q(j), False{}, Ta.Eq.test(), Rt.L(1n), Sl.Exp.count(Rt.L(0n)), Me9.In.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.n(j)), Tn.Wn(W.Size(k)), Me9.loc1(j), gc, Ta.eq.is(Jb.J.n(j), W.Size(k), JbQ.ok.fn(x, j, ok), fk, False{}, no),
        JbQ.none(x, j, ok, Jb.J.q(j), Jb.Args(j), (%Equal.sym(Fl.Val, Jb.J.v(j), W.Tr.val(t), ea) : {Fl.Val.write(_, Jb.J.n(j), Jb.J.i(j), Jb.J.y(j)) == None{} : Maybe<&2, Fl.Val>}; Lk.put.size(k, t, ist, Jb.J.n(j), Jb.J.i(j), Jb.J.y(j), no))))

def flat(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: DnQ.Below(e, x), g: Tv.Flat(x, Jb.J.h(j), Jb.J.v(j), Jb.J.w(j))) -> JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Me9.Code(), Jb.Args(j), Jb.J.h(j))):
  match g:
    case Tuple{+ds, Tuple{+f, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+uw, Tuple{+ew, Tuple{+sh, Tuple{+es, Tuple{+t, Tuple{+sees, Tuple{+len, Tuple{+deep, Tuple{+el, Tuple{+ea, Tuple{+ist, tree0}}}}}}}}}}}}}}}}:
      +tree = {tree0 : {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree}}
      +w1 = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}
      +g0 = {(%ew : Tk.Exp.is(Jb.J.h(j), Rt.L(0n), Jb.Args(j), _); Me9.loc0(j)) : Tk.Exp.is(Jb.J.h(j), Rt.L(0n), Jb.Args(j), w1)}
      Tk.one(r => JbQ.Want(x, j, r), x, Jb.J.q(j), True{}, Nt.Test.arr{}, Rt.L(0n), Me9.Flat.code(), Me9.Cell.code(), Jb.Args(j), Jb.J.h(j), w1, g0, {==},
        flat.eq(x, fine, j, ok, ds, f, p, s, k, uw, sh, es, t, (sees, (len, (deep, (el, (ea, (ist, tree)))))), ist, ea, ew, Tn.fits.pow(k, Tv.deep.lt(k, deep)), e, ee, ih, Tk.count(Jb.J.h(j), Rt.L(0n), Jb.Args(j), p, s, k, uw, g0), Ae.known(Nat.is_eq(Jb.J.n(j), W.Size(k)))))

def one.in(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), +u: Fl.Val, +ev: {Jb.J.v(j) == W.Leaf(u) : Fl.Val}, +e1: {Nat.is_eq(Jb.J.n(j), 1n) == True{} : Bool}, z: Ae.Known(Nat.is_eq(Jb.J.i(j), 0n))) -> JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Me9.Leaf.in(), Jb.Args(j), Jb.J.h(j))):
  match z:
    case Inl{+e2}:
      Tk.two(r => JbQ.Want(x, j, r), x, Jb.J.q(j), True{}, Ta.Eq.test(), Rt.L(2n), Rt.W(Tn.Wn(0n)), Rt.Tree.leaf(5n), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.i(j)), Tn.Wn(0n), Me9.loc2(j), Tk.imm(Jb.J.h(j), Tn.Wn(0n), Jb.Args(j)), Ta.eq.is(Jb.J.i(j), 0n, JbQ.ok.fi(x, j, ok), {==}, True{}, e2),
        DnQ.leaf.at(True{}, x, fine, j, ok, Nt.Wd.nil{}, Dn.pos.one(Jb.J.e(j), Jb.J.n(j), JbQ.ok.fe(x, j, ok), K.eq.nat(Jb.J.n(j), 1n, e1)), Me9.one.write(j, u, ev, Some{W.Leaf(Jb.J.y(j))},
          (%Equal.sym(Bool, Nat.is_eq(Jb.J.n(j), 1n), True{}, e1) : {Fl.Val.when(_ && Nat.is_eq(Jb.J.i(j), 0n), Some{W.Leaf(Jb.J.y(j))}) == Some{W.Leaf(Jb.J.y(j))} : Maybe<&2, Fl.Val>}; %Equal.sym(Bool, Nat.is_eq(Jb.J.i(j), 0n), True{}, e2) : {Fl.Val.when(_, Some{W.Leaf(Jb.J.y(j))}) == Some{W.Leaf(Jb.J.y(j))} : Maybe<&2, Fl.Val>}; {==}))))
    case Inr{+e2}:
      Tk.two(r => JbQ.Want(x, j, r), x, Jb.J.q(j), False{}, Ta.Eq.test(), Rt.L(2n), Rt.W(Tn.Wn(0n)), Rt.Tree.leaf(5n), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.i(j)), Tn.Wn(0n), Me9.loc2(j), Tk.imm(Jb.J.h(j), Tn.Wn(0n), Jb.Args(j)), Ta.eq.is(Jb.J.i(j), 0n, JbQ.ok.fi(x, j, ok), {==}, False{}, e2),
        JbQ.none(x, j, ok, Jb.J.q(j), Jb.Args(j), Me9.one.write(j, u, ev, None{}, (%Equal.sym(Bool, Nat.is_eq(Jb.J.i(j), 0n), False{}, e2) : {Fl.Val.when(Nat.is_eq(Jb.J.n(j), 1n) && _, Some{W.Leaf(Jb.J.y(j))}) == None{} : Maybe<&2, Fl.Val>}; Me9.off(Nat.is_eq(Jb.J.n(j), 1n), Some{W.Leaf(Jb.J.y(j))})))))

def one(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), +u: Fl.Val, +ev: {Jb.J.v(j) == W.Leaf(u) : Fl.Val}, z: Ae.Known(Nat.is_eq(Jb.J.n(j), 1n))) -> JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Me9.Leaf.code(), Jb.Args(j), Jb.J.h(j))):
  match z:
    case Inl{+e1}:
      Tk.two(r => JbQ.Want(x, j, r), x, Jb.J.q(j), True{}, Ta.Eq.test(), Rt.L(1n), Rt.One(), Me9.Leaf.in(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.n(j)), Tn.Wn(1n), Me9.loc1(j), Tk.imm(Jb.J.h(j), Tn.Wn(1n), Jb.Args(j)), Ta.eq.is(Jb.J.n(j), 1n, JbQ.ok.fn(x, j, ok), {==}, True{}, e1),
        one.in(x, fine, j, ok, u, ev, e1, Ae.known(Nat.is_eq(Jb.J.i(j), 0n))))
    case Inr{+e1}:
      Tk.two(r => JbQ.Want(x, j, r), x, Jb.J.q(j), False{}, Ta.Eq.test(), Rt.L(1n), Rt.One(), Me9.Leaf.in(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.n(j)), Tn.Wn(1n), Me9.loc1(j), Tk.imm(Jb.J.h(j), Tn.Wn(1n), Jb.Args(j)), Ta.eq.is(Jb.J.n(j), 1n, JbQ.ok.fn(x, j, ok), {==}, False{}, e1),
        JbQ.none(x, j, ok, Jb.J.q(j), Jb.Args(j), Me9.one.write(j, u, ev, None{}, (%Equal.sym(Bool, Nat.is_eq(Jb.J.n(j), 1n), False{}, e1) : {Fl.Val.when(_ && Nat.is_eq(Jb.J.i(j), 0n), Some{W.Leaf(Jb.J.y(j))}) == None{} : Maybe<&2, Fl.Val>}; {==}))))

def cell.of(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), +deep: Tv.Deep(Jb.J.w(j)), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: DnQ.Below(e, x), s: Tk.Sort(Jb.J.v(j), Jb.J.w(j))) -> JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Me9.Cell.code(), Jb.Args(j), Jb.J.h(j))):
  match s:
    case Inl{Tuple{Tuple{+u, ev0}, t}}:
      +ev = {ev0 : {Jb.J.v(j) == W.Leaf(u) : Fl.Val}}
      Tk.one(r => JbQ.Want(x, j, r), x, Jb.J.q(j), True{}, Tk.Leaf.test(), Rt.L(0n), Me9.Leaf.code(), Me9.Node.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), Me9.loc0(j), t, one(x, fine, j, ok, u, ev, Ae.known(Nat.is_eq(Jb.J.n(j), 1n))))
    case Inr{Tuple{no, Inl{Tuple{Tuple{+a, Tuple{+c, ev0}}, t}}}}:
      +ev = {ev0 : {Jb.J.v(j) == W.Node(a, c) : Fl.Val}}
      Tk.one(r => JbQ.Want(x, j, r), x, Jb.J.q(j), False{}, Tk.Leaf.test(), Rt.L(0n), Me9.Leaf.code(), Me9.Node.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), Me9.loc0(j), no,
        Tk.one(r => JbQ.Want(x, j, r), x, Jb.J.q(j), True{}, Tk.Node.test(), Rt.L(0n), Me9.Half.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), Me9.loc0(j), t,
          DnQ.node(x, fine, j, ok, a, c, Dn.split.good(Jb.J.v(j), W.Node(a, c), JbQ.ok.fv(x, j, ok), ev), ev, True{}, Nt.Wd.nil{}, Nt.Exp.load{Rt.L(0n), 0n}, Nt.Exp.load{Rt.L(0n), 1n},
            d => more => k2 => live => after => DnQ.cell.halves(x, fine, j, ok, a, c, ev, deep, d, more, k2, live, after),
            d => more => k2 => live => after => DnQ.cell.halves(x, fine, j, ok, a, c, ev, deep, d, more, k2, live, after), e, ee, ih)))
    case Inr{Tuple{no, Inr{Tuple{no2, Tuple{f1, f2}}}}}:
      Tk.one(r => JbQ.Want(x, j, r), x, Jb.J.q(j), False{}, Tk.Leaf.test(), Rt.L(0n), Me9.Leaf.code(), Me9.Node.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), Me9.loc0(j), no,
        Tk.one(r => JbQ.Want(x, j, r), x, Jb.J.q(j), False{}, Tk.Node.test(), Rt.L(0n), Me9.Half.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), Me9.loc0(j), no2,
          JbQ.none(x, j, ok, Jb.J.q(j), Jb.Args(j), Tf.none.write(Jb.J.v(j), Jb.J.n(j), Jb.J.i(j), Jb.J.y(j), f1, f2))))

def view(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), +term: Ss.T(Fl.Val.is_term(Jb.J.v(j))), +good: Ss.T(Re.Val.is_good(Jb.J.v(j), Re.Place.value{})), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: DnQ.Below(e, x), z: Tv.View(x, Jb.J.h(j), Jb.J.v(j), Jb.J.w(j))) -> JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Me9.Code(), Jb.Args(j), Jb.J.h(j))):
  match z:
    case Inl{+deep}:
      Tk.one(r => JbQ.Want(x, j, r), x, Jb.J.q(j), False{}, Nt.Test.arr{}, Rt.L(0n), Me9.Flat.code(), Me9.Cell.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), Me9.loc0(j), deep,
        cell.of(x, fine, j, ok, deep, e, ee, ih, Tk.kind(Jb.J.h(j), Jb.J.v(j), Jb.J.w(j), term, good, deep, JbQ.ok.v(x, j, ok))))
    case Inr{g}:
      flat(x, fine, j, ok, e, ee, ih, g)

def step(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), f: Tk.Fine(Jb.J.v(j)), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: DnQ.Below(e, x)) -> JbQ.Go(x, j):
  match f:
    case Tuple{+term, +good}:
      Tk.fun(r => JbQ.Want(x, j, r), x, Jb.J.q(j), Rt.Rt.tree.down(), 5n, Me9.Code(), Jb.Args(j), Jb.J.h(j), Tk.down.found(x), {==},
        view(x, fine, j, ok, term, good, e, ee, ih, TvQ.view(x, Jb.J.h(j), JbQ.ok.live(x, j, ok), Jb.J.v(j), term, good, Jb.J.w(j), JbQ.ok.v(x, j, ok))))

def walk(e: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), +ee: {Jb.J.e(j) == e : Nat}) -> JbQ.Go(x, j):
  match e:
    case 0n:
      step(x, fine, j, ok, JbQ.ok.fv(x, j, ok), 0n, ee, Unit{})
    case 1n+(+p):
      step(x, fine, j, ok, JbQ.ok.fv(x, j, ok), 1n+p, ee, j2 => ok2 => ee2 => walk(p, x, fine, j2, ok2, ee2))

def JbQ.down(x, fine, j, ok):
  walk(Jb.J.e(j), x, fine, j, ok, {==})
