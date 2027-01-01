# tree_walk.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./own_tree_kit.bend as TkQ0
import ../../../../../Compiler/Select/proofs/tree_job.bend as Jb
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/tree_num.bend as Tn
import ./own_tree_down.bend as DnQ0
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./own_tree_set.bend as SeQ0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Select/proofs/walk_fast.bend as Fa
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/own/tree_job.bend as JbQ
import ../../../../../Shared/leaf.bend as Lf
import ../../../../../Compiler/Select/proofs/tree_walk.bend as Me9
import ../../../../../Compiler/Select/proofs/own/sim_node.bend as NdQ
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/tree_set.bend as Se
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/walk_val.bend as W
import ../../../../../Compiler/Select/proofs/walk_test.bend as Wx
import ./own_walk_test.bend as WxQ0
import ../../../../../Compiler/Select/proofs/own/tree_walk.bend as Me0
import ./own_tree_job.bend as JbQ0
import ../../../../../Compiler/Runtime/proofs/arr_els.bend as Ae
import ../../../../../Compiler/Select/proofs/tree_look.bend as Lk
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_val.bend as SvQ
import ../../../../../Compiler/Select/proofs/tree_at.bend as Ta
import ../../../../../Compiler/Select/proofs/tree_run.bend as Tu
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/tree_view.bend as Tv
import ../../../../../Compiler/Select/proofs/own/tree_view.bend as TvQ
import ../../../../../Compiler/Select/proofs/tree_down.bend as Dn
import ../../../../../Compiler/Select/proofs/tree_flow.bend as Tf
import ../../../../../Compiler/Select/proofs/tree_kit.bend as Tk
import ../../../../../Compiler/Select/proofs/own/tree_kit.bend as TkQ

def loc0(+own9: Ow.Own, +j: Jb.Job) -> TkQ0.Exp.is(own9, Jb.J.h(j), Rt.L(0n), Jb.Args(j), Jb.J.w(j)):
  TkQ0.loc(own9, Jb.J.h(j), 0n, Jb.Args(j), Jb.J.w(j), {==})

def loc1(+own9: Ow.Own, +j: Jb.Job) -> TkQ0.Exp.is(own9, Jb.J.h(j), Rt.L(1n), Jb.Args(j), Tn.Wn(Jb.J.n(j))):
  TkQ0.loc(own9, Jb.J.h(j), 1n, Jb.Args(j), Tn.Wn(Jb.J.n(j)), {==})

def loc2(+own9: Ow.Own, +j: Jb.Job) -> TkQ0.Exp.is(own9, Jb.J.h(j), Rt.L(2n), Jb.Args(j), Tn.Wn(Jb.J.i(j))):
  TkQ0.loc(own9, Jb.J.h(j), 2n, Jb.Args(j), Tn.Wn(Jb.J.i(j)), {==})

def flat.kept(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +j: Jb.Job, +ok: JbQ.Ok(own9, x, j), +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, Jb.J.h(j), ds), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, +o: Fa.Opened(Jb.J.v(j), ds, p, s, k, sh, es, t), +ist: Ss.T(W.Tr.is(k, t)), +ea: {Jb.J.v(j) == W.Tr.val(t) : Fl.Val}, +ew: {Jb.J.w(j) == Nt.Wd.arr{p, s, k, uw} : Nt.Wd}, +en: {Jb.J.n(j) == W.Size(k) : Nat}, +lt: Tn.Lt(Jb.J.i(j), W.Size(k)), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: DnQ0.Below(own9, e, x), z: Wx.Says(Wx.Keep(Jb.J.u(j), Some{Nt.Wd.rfl{}}), Some{Nt.Wd.rfl{}}, Wx.Kept(Jb.J.y(j), Jb.J.u(j))), +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, Jb.J.h(j)), Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Jb.Args(j)) == Wx.Keep(Jb.J.u(j), Some{Nt.Wd.rfl{}}) : Maybe<&2, Nt.Wd>}) ->
  JbQ.Want(own9, x, j, TkQ0.Run(own9, x, Jb.J.q(j), Me9.Up.code(), Jb.Args(j), Jb.J.h(j))):
  match z:
    case Inl{+e1}:
      TkQ0.one(own9, r => JbQ.Want(own9, x, j, r), x, Jb.J.q(j), True{}, Nt.Test.nil{}, Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Rt.Tree.split(5n), Se.Set.code(), Jb.Args(j), Jb.J.h(j), Nt.Wd.nil{}, (%e1 : {Gv9.State.exp(own9, SsQ.Here.state(own9, Jb.J.h(j)), Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Jb.Args(j)) == _ : Maybe<&2, Nt.Wd>}; g), {==},
        DnQ0.split(own9, k, t, x, fine, j, ok, ist, ea, p, s, k, uw, ew, en, lt, True{}, Nt.Wd.nil{}, e, ee, ih))
    case Inr{Tuple{+kept, e0}}:
      +e1 = {e0 : {Wx.Keep(Jb.J.u(j), Some{Nt.Wd.rfl{}}) == Some{Nt.Wd.rfl{}} : Maybe<&2, Nt.Wd>}}
      TkQ0.one(own9, r => JbQ.Want(own9, x, j, r), x, Jb.J.q(j), False{}, Nt.Test.nil{}, Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Rt.Tree.split(5n), Se.Set.code(), Jb.Args(j), Jb.J.h(j), Nt.Wd.rfl{}, (%e1 : {Gv9.State.exp(own9, SsQ.Here.state(own9, Jb.J.h(j)), Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Jb.Args(j)) == _ : Maybe<&2, Nt.Wd>}; g), {==},
        SeQ0.call(own9, x, fine, j, ok, ds, f, p, s, k, uw, sh, es, t, o, ew, en, lt, kept, h2 => ok2 => DnQ0.split(own9, k, t, x, fine, Jb.J.at(j, h2), ok2, ist, ea, p, s, k, uw, ew, en, lt, False{}, Nt.Wd.none{}, e, ee, ih)))

def kept.exp(+own9: Ow.Own, +j: Jb.Job) -> {Gv9.State.exp(own9, SsQ.Here.state(own9, Jb.J.h(j)), Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Jb.Args(j)) == Wx.Keep(Jb.J.u(j), Some{Nt.Wd.rfl{}}) : Maybe<&2, Nt.Wd>}:
  %TkQ0.imm(own9, Jb.J.h(j), Nt.Wd.rfl{}, Jb.Args(j)) : {Gv9.State.exp(own9, SsQ.Here.state(own9, Jb.J.h(j)), Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Jb.Args(j)) == Wx.Keep(Jb.J.u(j), _) : Maybe<&2, Nt.Wd>}
  WxQ0.kept.exp(own9, Jb.J.h(j), Rt.L(3n), Rt.W(Nt.Wd.rfl{}), Jb.Args(j), Jb.J.u(j), TkQ0.loc(own9, Jb.J.h(j), 3n, Jb.Args(j), Jb.J.u(j), {==}))

def flat.lt(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +j: Jb.Job, +ok: JbQ.Ok(own9, x, j), +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, Jb.J.h(j), ds), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, +o: Fa.Opened(Jb.J.v(j), ds, p, s, k, sh, es, t), +ist: Ss.T(W.Tr.is(k, t)), +ea: {Jb.J.v(j) == W.Tr.val(t) : Fl.Val}, +ew: {Jb.J.w(j) == Nt.Wd.arr{p, s, k, uw} : Nt.Wd}, +en: {Jb.J.n(j) == W.Size(k) : Nat}, +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: DnQ0.Below(own9, e, x), z: Ae.Known(Nat.is_lt(Jb.J.i(j), W.Size(k)))) ->
  JbQ.Want(own9, x, j, TkQ0.Run(own9, x, Jb.J.q(j), Me9.In.code(), Jb.Args(j), Jb.J.h(j))):
  match z:
    case Inl{+lt}:
      TkQ0.two(own9, r => JbQ.Want(own9, x, j, r), x, Jb.J.q(j), True{}, Ta.Lt.test(), Rt.L(2n), Rt.L(1n), Me9.Up.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.i(j)), Tn.Wn(Jb.J.n(j)), loc2(own9, j), loc1(own9, j), Ta.lt.is(Jb.J.i(j), Jb.J.n(j), JbQ.ok.fi(own9, x, j, ok), JbQ.ok.fn(own9, x, j, ok), True{}, (%Equal.sym(Nat, Jb.J.n(j), W.Size(k), en) : {Nat.is_lt(Jb.J.i(j), _) == True{} : Bool}; lt)),
        flat.kept(own9, x, fine, j, ok, ds, f, p, s, k, uw, sh, es, t, o, ist, ea, ew, en, lt, e, ee, ih, Me0.flat.keep(own9, j, JbQ.ok.fy(own9, x, j, ok), JbQ.ok.y(own9, x, j, ok), SvQ.tree.word(own9, Re.Tree.of(Jb.J.y(j)), Jb.J.h(j), Jb.J.u(j), Sp.tree.value(Jb.J.y(j)), JbQ.ok.y(own9, x, j, ok))), kept.exp(own9, j)))
    case Inr{+no}:
      TkQ0.two(own9, r => JbQ.Want(own9, x, j, r), x, Jb.J.q(j), False{}, Ta.Lt.test(), Rt.L(2n), Rt.L(1n), Me9.Up.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.i(j)), Tn.Wn(Jb.J.n(j)), loc2(own9, j), loc1(own9, j), Ta.lt.is(Jb.J.i(j), Jb.J.n(j), JbQ.ok.fi(own9, x, j, ok), JbQ.ok.fn(own9, x, j, ok), False{}, (%Equal.sym(Nat, Jb.J.n(j), W.Size(k), en) : {Nat.is_lt(Jb.J.i(j), _) == False{} : Bool}; no)),
        JbQ0.none(own9, x, j, ok, Jb.J.q(j), Jb.Args(j), (%Equal.sym(Fl.Val, Jb.J.v(j), W.Tr.val(t), ea) : {Fl.Val.write(_, Jb.J.n(j), Jb.J.i(j), Jb.J.y(j)) == None{} : Maybe<&2, Fl.Val>}; %Equal.sym(Nat, Jb.J.n(j), W.Size(k), en) : {Fl.Val.write(W.Tr.val(t), _, Jb.J.i(j), Jb.J.y(j)) == None{} : Maybe<&2, Fl.Val>}; Lk.put.out(k, t, ist, Jb.J.i(j), Jb.J.y(j), no))))

def flat.eq(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +j: Jb.Job, +ok: JbQ.Ok(own9, x, j), +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, Jb.J.h(j), ds), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, +o: Fa.Opened(Jb.J.v(j), ds, p, s, k, sh, es, t), +ist: Ss.T(W.Tr.is(k, t)), +ea: {Jb.J.v(j) == W.Tr.val(t) : Fl.Val}, +ew: {Jb.J.w(j) == Nt.Wd.arr{p, s, k, uw} : Nt.Wd}, +fk: W.Fits(W.Size(k)), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: DnQ0.Below(own9, e, x), +gc: TkQ0.Exp.is(own9, Jb.J.h(j), Sl.Exp.count(Rt.L(0n)), Jb.Args(j), Tn.Wn(W.Size(k))), z: Ae.Known(Nat.is_eq(Jb.J.n(j), W.Size(k)))) ->
  JbQ.Want(own9, x, j, TkQ0.Run(own9, x, Jb.J.q(j), Me9.Flat.code(), Jb.Args(j), Jb.J.h(j))):
  match z:
    case Inl{+eq}:
      TkQ0.two(own9, r => JbQ.Want(own9, x, j, r), x, Jb.J.q(j), True{}, Ta.Eq.test(), Rt.L(1n), Sl.Exp.count(Rt.L(0n)), Me9.In.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.n(j)), Tn.Wn(W.Size(k)), loc1(own9, j), gc, Ta.eq.is(Jb.J.n(j), W.Size(k), JbQ.ok.fn(own9, x, j, ok), fk, True{}, eq),
        flat.lt(own9, x, fine, j, ok, ds, f, p, s, k, uw, sh, es, t, o, ist, ea, ew, K.eq.nat(Jb.J.n(j), W.Size(k), eq), e, ee, ih, Ae.known(Nat.is_lt(Jb.J.i(j), W.Size(k)))))
    case Inr{+no}:
      TkQ0.two(own9, r => JbQ.Want(own9, x, j, r), x, Jb.J.q(j), False{}, Ta.Eq.test(), Rt.L(1n), Sl.Exp.count(Rt.L(0n)), Me9.In.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.n(j)), Tn.Wn(W.Size(k)), loc1(own9, j), gc, Ta.eq.is(Jb.J.n(j), W.Size(k), JbQ.ok.fn(own9, x, j, ok), fk, False{}, no),
        JbQ0.none(own9, x, j, ok, Jb.J.q(j), Jb.Args(j), (%Equal.sym(Fl.Val, Jb.J.v(j), W.Tr.val(t), ea) : {Fl.Val.write(_, Jb.J.n(j), Jb.J.i(j), Jb.J.y(j)) == None{} : Maybe<&2, Fl.Val>}; Lk.put.size(k, t, ist, Jb.J.n(j), Jb.J.i(j), Jb.J.y(j), no))))

def flat(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +j: Jb.Job, +ok: JbQ.Ok(own9, x, j), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: DnQ0.Below(own9, e, x), g: TvQ.Flat(own9, x, Jb.J.h(j), Jb.J.v(j), Jb.J.w(j))) -> JbQ.Want(own9, x, j, TkQ0.Run(own9, x, Jb.J.q(j), Me9.Code(), Jb.Args(j), Jb.J.h(j))):
  match g:
    case Tuple{+ds, Tuple{+f, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+uw, Tuple{+ew, Tuple{+sh, Tuple{+es, Tuple{+t, Tuple{+sees, Tuple{+len, Tuple{+deep, Tuple{+el, Tuple{+ea, Tuple{+ist, tree0}}}}}}}}}}}}}}}}:
      +tree = {tree0 : {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree}}
      +w1 = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}
      +g0 = {(%ew : TkQ0.Exp.is(own9, Jb.J.h(j), Rt.L(0n), Jb.Args(j), _); loc0(own9, j)) : TkQ0.Exp.is(own9, Jb.J.h(j), Rt.L(0n), Jb.Args(j), w1)}
      TkQ0.one(own9, r => JbQ.Want(own9, x, j, r), x, Jb.J.q(j), True{}, Nt.Test.arr{}, Rt.L(0n), Me9.Flat.code(), Me9.Cell.code(), Jb.Args(j), Jb.J.h(j), w1, g0, {==},
        flat.eq(own9, x, fine, j, ok, ds, f, p, s, k, uw, sh, es, t, (sees, (len, (deep, (el, (ea, (ist, tree)))))), ist, ea, ew, Tn.fits.pow(k, Tv.deep.lt(k, deep)), e, ee, ih, TkQ0.count(own9, Jb.J.h(j), Rt.L(0n), Jb.Args(j), p, s, k, uw, g0), Ae.known(Nat.is_eq(Jb.J.n(j), W.Size(k)))))

def one.in(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +j: Jb.Job, +ok: JbQ.Ok(own9, x, j), +u: Fl.Val, +ev: {Jb.J.v(j) == W.Leaf(u) : Fl.Val}, +e1: {Nat.is_eq(Jb.J.n(j), 1n) == True{} : Bool}, z: Ae.Known(Nat.is_eq(Jb.J.i(j), 0n))) -> JbQ.Want(own9, x, j, TkQ0.Run(own9, x, Jb.J.q(j), Me9.Leaf.in(), Jb.Args(j), Jb.J.h(j))):
  match z:
    case Inl{+e2}:
      TkQ0.two(own9, r => JbQ.Want(own9, x, j, r), x, Jb.J.q(j), True{}, Ta.Eq.test(), Rt.L(2n), Rt.W(Tn.Wn(0n)), Rt.Tree.leaf(5n), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.i(j)), Tn.Wn(0n), loc2(own9, j), TkQ0.imm(own9, Jb.J.h(j), Tn.Wn(0n), Jb.Args(j)), Ta.eq.is(Jb.J.i(j), 0n, JbQ.ok.fi(own9, x, j, ok), {==}, True{}, e2),
        DnQ0.leaf.at(own9, True{}, x, fine, j, ok, Nt.Wd.nil{}, Dn.pos.one(Jb.J.e(j), Jb.J.n(j), JbQ.ok.fe(own9, x, j, ok), K.eq.nat(Jb.J.n(j), 1n, e1)), Me9.one.write(j, u, ev, Some{W.Leaf(Jb.J.y(j))},
          (%Equal.sym(Bool, Nat.is_eq(Jb.J.n(j), 1n), True{}, e1) : {Fl.Val.when(_ && Nat.is_eq(Jb.J.i(j), 0n), Some{W.Leaf(Jb.J.y(j))}) == Some{W.Leaf(Jb.J.y(j))} : Maybe<&2, Fl.Val>}; %Equal.sym(Bool, Nat.is_eq(Jb.J.i(j), 0n), True{}, e2) : {Fl.Val.when(_, Some{W.Leaf(Jb.J.y(j))}) == Some{W.Leaf(Jb.J.y(j))} : Maybe<&2, Fl.Val>}; {==}))))
    case Inr{+e2}:
      TkQ0.two(own9, r => JbQ.Want(own9, x, j, r), x, Jb.J.q(j), False{}, Ta.Eq.test(), Rt.L(2n), Rt.W(Tn.Wn(0n)), Rt.Tree.leaf(5n), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.i(j)), Tn.Wn(0n), loc2(own9, j), TkQ0.imm(own9, Jb.J.h(j), Tn.Wn(0n), Jb.Args(j)), Ta.eq.is(Jb.J.i(j), 0n, JbQ.ok.fi(own9, x, j, ok), {==}, False{}, e2),
        JbQ0.none(own9, x, j, ok, Jb.J.q(j), Jb.Args(j), Me9.one.write(j, u, ev, None{}, (%Equal.sym(Bool, Nat.is_eq(Jb.J.i(j), 0n), False{}, e2) : {Fl.Val.when(Nat.is_eq(Jb.J.n(j), 1n) && _, Some{W.Leaf(Jb.J.y(j))}) == None{} : Maybe<&2, Fl.Val>}; Me9.off(Nat.is_eq(Jb.J.n(j), 1n), Some{W.Leaf(Jb.J.y(j))})))))

def one(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +j: Jb.Job, +ok: JbQ.Ok(own9, x, j), +u: Fl.Val, +ev: {Jb.J.v(j) == W.Leaf(u) : Fl.Val}, z: Ae.Known(Nat.is_eq(Jb.J.n(j), 1n))) -> JbQ.Want(own9, x, j, TkQ0.Run(own9, x, Jb.J.q(j), Me9.Leaf.code(), Jb.Args(j), Jb.J.h(j))):
  match z:
    case Inl{+e1}:
      TkQ0.two(own9, r => JbQ.Want(own9, x, j, r), x, Jb.J.q(j), True{}, Ta.Eq.test(), Rt.L(1n), Rt.One(), Me9.Leaf.in(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.n(j)), Tn.Wn(1n), loc1(own9, j), TkQ0.imm(own9, Jb.J.h(j), Tn.Wn(1n), Jb.Args(j)), Ta.eq.is(Jb.J.n(j), 1n, JbQ.ok.fn(own9, x, j, ok), {==}, True{}, e1),
        one.in(own9, x, fine, j, ok, u, ev, e1, Ae.known(Nat.is_eq(Jb.J.i(j), 0n))))
    case Inr{+e1}:
      TkQ0.two(own9, r => JbQ.Want(own9, x, j, r), x, Jb.J.q(j), False{}, Ta.Eq.test(), Rt.L(1n), Rt.One(), Me9.Leaf.in(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.n(j)), Tn.Wn(1n), loc1(own9, j), TkQ0.imm(own9, Jb.J.h(j), Tn.Wn(1n), Jb.Args(j)), Ta.eq.is(Jb.J.n(j), 1n, JbQ.ok.fn(own9, x, j, ok), {==}, False{}, e1),
        JbQ0.none(own9, x, j, ok, Jb.J.q(j), Jb.Args(j), Me9.one.write(j, u, ev, None{}, (%Equal.sym(Bool, Nat.is_eq(Jb.J.n(j), 1n), False{}, e1) : {Fl.Val.when(_ && Nat.is_eq(Jb.J.i(j), 0n), Some{W.Leaf(Jb.J.y(j))}) == None{} : Maybe<&2, Fl.Val>}; {==}))))

def cell.of(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +j: Jb.Job, +ok: JbQ.Ok(own9, x, j), +deep: Tv.Deep(Jb.J.w(j)), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: DnQ0.Below(own9, e, x), s: Tk.Sort(Jb.J.v(j), Jb.J.w(j))) -> JbQ.Want(own9, x, j, TkQ0.Run(own9, x, Jb.J.q(j), Me9.Cell.code(), Jb.Args(j), Jb.J.h(j))):
  match s:
    case Inl{Tuple{Tuple{+u, ev0}, t}}:
      +ev = {ev0 : {Jb.J.v(j) == W.Leaf(u) : Fl.Val}}
      TkQ0.one(own9, r => JbQ.Want(own9, x, j, r), x, Jb.J.q(j), True{}, Tk.Leaf.test(), Rt.L(0n), Me9.Leaf.code(), Me9.Node.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), loc0(own9, j), t, one(own9, x, fine, j, ok, u, ev, Ae.known(Nat.is_eq(Jb.J.n(j), 1n))))
    case Inr{Tuple{no, Inl{Tuple{Tuple{+a, Tuple{+c, ev0}}, t}}}}:
      +ev = {ev0 : {Jb.J.v(j) == W.Node(a, c) : Fl.Val}}
      TkQ0.one(own9, r => JbQ.Want(own9, x, j, r), x, Jb.J.q(j), False{}, Tk.Leaf.test(), Rt.L(0n), Me9.Leaf.code(), Me9.Node.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), loc0(own9, j), no,
        TkQ0.one(own9, r => JbQ.Want(own9, x, j, r), x, Jb.J.q(j), True{}, Tk.Node.test(), Rt.L(0n), Me9.Half.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), loc0(own9, j), t,
          DnQ0.node(own9, x, fine, j, ok, a, c, Dn.split.good(Jb.J.v(j), W.Node(a, c), JbQ.ok.fv(own9, x, j, ok), ev), ev, True{}, Nt.Wd.nil{}, Nt.Exp.load{Rt.L(0n), 0n}, Nt.Exp.load{Rt.L(0n), 1n},
            d => more => k2 => live => after => DnQ0.cell.halves(own9, x, fine, j, ok, a, c, ev, deep, d, more, k2, live, after),
            d => more => k2 => live => after => DnQ0.cell.halves(own9, x, fine, j, ok, a, c, ev, deep, d, more, k2, live, after), e, ee, ih)))
    case Inr{Tuple{no, Inr{Tuple{no2, Tuple{f1, f2}}}}}:
      TkQ0.one(own9, r => JbQ.Want(own9, x, j, r), x, Jb.J.q(j), False{}, Tk.Leaf.test(), Rt.L(0n), Me9.Leaf.code(), Me9.Node.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), loc0(own9, j), no,
        TkQ0.one(own9, r => JbQ.Want(own9, x, j, r), x, Jb.J.q(j), False{}, Tk.Node.test(), Rt.L(0n), Me9.Half.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), loc0(own9, j), no2,
          JbQ0.none(own9, x, j, ok, Jb.J.q(j), Jb.Args(j), Tf.none.write(Jb.J.v(j), Jb.J.n(j), Jb.J.i(j), Jb.J.y(j), f1, f2))))

def view(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +j: Jb.Job, +ok: JbQ.Ok(own9, x, j), +term: Ss.T(Fl.Val.is_term(Jb.J.v(j))), +good: Ss.T(Re.Val.is_good(Jb.J.v(j), Re.Place.value{})), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: DnQ0.Below(own9, e, x), z: TvQ.View(own9, x, Jb.J.h(j), Jb.J.v(j), Jb.J.w(j))) -> JbQ.Want(own9, x, j, TkQ0.Run(own9, x, Jb.J.q(j), Me9.Code(), Jb.Args(j), Jb.J.h(j))):
  match z:
    case Inl{+deep}:
      TkQ0.one(own9, r => JbQ.Want(own9, x, j, r), x, Jb.J.q(j), False{}, Nt.Test.arr{}, Rt.L(0n), Me9.Flat.code(), Me9.Cell.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), loc0(own9, j), deep,
        cell.of(own9, x, fine, j, ok, deep, e, ee, ih, TkQ.kind(own9, Jb.J.h(j), Jb.J.v(j), Jb.J.w(j), term, good, deep, JbQ.ok.v(own9, x, j, ok))))
    case Inr{g}:
      flat(own9, x, fine, j, ok, e, ee, ih, g)

def step(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +j: Jb.Job, +ok: JbQ.Ok(own9, x, j), f: Tk.Fine(Jb.J.v(j)), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: DnQ0.Below(own9, e, x)) -> JbQ0.Go(own9, x, j):
  match f:
    case Tuple{+term, +good}:
      TkQ0.free.fun(own9, r => JbQ.Want(own9, x, j, r), x, Jb.J.q(j), Rt.Rt.tree.down(), 5n, Me9.Code(), Jb.Args(j), Jb.J.h(j), Tk.down.found(x), {==},
        view(own9, x, fine, j, ok, term, good, e, ee, ih, TvQ.view(own9, x, Jb.J.h(j), JbQ.ok.live(own9, x, j, ok), Jb.J.v(j), term, good, Jb.J.w(j), JbQ.ok.v(own9, x, j, ok))), {==})

def walk(+own9: Ow.Own, e: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +j: Jb.Job, +ok: JbQ.Ok(own9, x, j), +ee: {Jb.J.e(j) == e : Nat}) -> JbQ0.Go(own9, x, j):
  match e:
    case 0n:
      step(own9, x, fine, j, ok, JbQ.ok.fv(own9, x, j, ok), 0n, ee, Unit{})
    case 1n+(+p):
      step(own9, x, fine, j, ok, JbQ.ok.fv(own9, x, j, ok), 1n+p, ee, j2 => ok2 => ee2 => walk(own9, p, x, fine, j2, ok2, ee2))

def JbQ0.down(own9, x, fine, j, ok):
  walk(own9, Jb.J.e(j), x, fine, j, ok, {==})
