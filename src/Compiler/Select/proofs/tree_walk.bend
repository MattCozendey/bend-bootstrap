# selection: Rt.tree.down, from its first test on
# ===============================================
#
# The word is a flat array (it gets one version more, or it splits), or the cell of one element or
# of two halves (tree_down.bend). This file fills the law of tree_job.bend.

import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/impl.bend as Rt
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_els.bend as Ae
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_pt.bend as Sp
import ./sim_val.bend as Sv
import ./sim_node.bend as Nd
import ./walk_val.bend as W
import ./walk_test.bend as Wx
import ./walk_fast.bend as Fa
import ./tree_num.bend as Tn
import ./tree_flow.bend as Tf
import ./tree_view.bend as Tv
import ./tree_look.bend as Lk
import ./tree_kit.bend as Tk
import ./tree_run.bend as Tu
import ./tree_at.bend as Ta
import ./tree_job.bend as Jb
import ./tree_set.bend as Se
import ./tree_down.bend as Dn
import ./tree_call.bend as Cl

# A flat array
# ------------

def Up.code() -> Nt.Ins:
  Rt.If1(Nt.Test.nil{}, Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Rt.Tree.split(5n), Se.Set.code())

def In.code() -> Nt.Ins:
  Rt.If.rel(Nt.Rel.lt{}, Rt.L(2n), Rt.L(1n), Up.code(), Tu.None.code())

def Flat.code() -> Nt.Ins:
  Rt.If.rel(Nt.Rel.eq{}, Rt.L(1n), Sl.Exp.count(Rt.L(0n)), In.code(), Tu.None.code())

def Leaf.in() -> Nt.Ins:
  Rt.If.rel(Nt.Rel.eq{}, Rt.L(2n), Rt.W(Tn.Wn(0n)), Rt.Tree.leaf(5n), Tu.None.code())

def Leaf.code() -> Nt.Ins:
  Rt.If.rel(Nt.Rel.eq{}, Rt.L(1n), Rt.One(), Leaf.in(), Tu.None.code())

def Half.code() -> Nt.Ins:
  Rt.Tree.half(Rt.L(1n), 5n, Rt.Tree.push(5n, Nt.Exp.load{Rt.L(0n), 0n}, Nt.Exp.load{Rt.L(0n), 1n}))

def Node.code() -> Nt.Ins:
  Rt.If1(Tk.Node.test(), Rt.L(0n), Half.code(), Tu.None.code())

def Cell.code() -> Nt.Ins:
  Rt.If1(Tk.Leaf.test(), Rt.L(0n), Leaf.code(), Node.code())

def Code() -> Nt.Ins:
  Rt.If1(Nt.Test.arr{}, Rt.L(0n), Flat.code(), Cell.code())

def loc0(+j: Jb.Job) -> Tk.Exp.is(Jb.J.h(j), Rt.L(0n), Jb.Args(j), Jb.J.w(j)):
  Tk.loc(Jb.J.h(j), 0n, Jb.Args(j), Jb.J.w(j), {==})

def loc1(+j: Jb.Job) -> Tk.Exp.is(Jb.J.h(j), Rt.L(1n), Jb.Args(j), Tn.Wn(Jb.J.n(j))):
  Tk.loc(Jb.J.h(j), 1n, Jb.Args(j), Tn.Wn(Jb.J.n(j)), {==})

def loc2(+j: Jb.Job) -> Tk.Exp.is(Jb.J.h(j), Rt.L(2n), Jb.Args(j), Tn.Wn(Jb.J.i(j))):
  Tk.loc(Jb.J.h(j), 2n, Jb.Args(j), Tn.Wn(Jb.J.i(j)), {==})

def flat.kept(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, Jb.J.h(j), ds), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, +o: Fa.Opened(Jb.J.v(j), ds, p, s, k, sh, es, t), +ist: Ss.T(W.Tr.is(k, t)), +ea: {Jb.J.v(j) == W.Tr.val(t) : Fl.Val}, +ew: {Jb.J.w(j) == Nt.Wd.arr{p, s, k, uw} : Nt.Wd}, +en: {Jb.J.n(j) == W.Size(k) : Nat}, +lt: Tn.Lt(Jb.J.i(j), W.Size(k)), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: Dn.Below(e, x), z: Wx.Says(Wx.Keep(Jb.J.u(j), Some{Nt.Wd.rfl{}}), Some{Nt.Wd.rfl{}}, Wx.Kept(Jb.J.y(j), Jb.J.u(j))), +g: {Nt.State.exp(Ss.Here.state(Jb.J.h(j)), Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Jb.Args(j)) == Wx.Keep(Jb.J.u(j), Some{Nt.Wd.rfl{}}) : Maybe<&2, Nt.Wd>}) ->
  Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Up.code(), Jb.Args(j), Jb.J.h(j))):
  match z:
    case Inl{+e1}:
      Tk.one(r => Jb.Want(x, j, r), x, Jb.J.q(j), True{}, Nt.Test.nil{}, Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Rt.Tree.split(5n), Se.Set.code(), Jb.Args(j), Jb.J.h(j), Nt.Wd.nil{}, (%e1 : {Nt.State.exp(Ss.Here.state(Jb.J.h(j)), Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Jb.Args(j)) == _ : Maybe<&2, Nt.Wd>}; g), {==},
        Dn.split(k, t, x, fine, j, ok, ist, ea, p, s, k, uw, ew, en, lt, True{}, Nt.Wd.nil{}, e, ee, ih))
    case Inr{Tuple{+kept, e0}}:
      +e1 = {e0 : {Wx.Keep(Jb.J.u(j), Some{Nt.Wd.rfl{}}) == Some{Nt.Wd.rfl{}} : Maybe<&2, Nt.Wd>}}
      Tk.one(r => Jb.Want(x, j, r), x, Jb.J.q(j), False{}, Nt.Test.nil{}, Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Rt.Tree.split(5n), Se.Set.code(), Jb.Args(j), Jb.J.h(j), Nt.Wd.rfl{}, (%e1 : {Nt.State.exp(Ss.Here.state(Jb.J.h(j)), Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Jb.Args(j)) == _ : Maybe<&2, Nt.Wd>}; g), {==},
        Se.call(x, fine, j, ok, ds, f, p, s, k, uw, sh, es, t, o, ew, en, lt, kept, h2 => ok2 => Dn.split(k, t, x, fine, Jb.J.at(j, h2), ok2, ist, ea, p, s, k, uw, ew, en, lt, False{}, Nt.Wd.none{}, e, ee, ih)))

def flat.keep(+x: Ss.Fix, +j: Jb.Job, fy: Tk.Fine(Jb.J.y(j)), +hy: Ss.Here.holds(Jb.J.h(j), Re.Tree.of(Jb.J.y(j)), Jb.J.u(j)), i: Hp.Ex(Sv.Ad, a => {Jb.J.u(j) == Sv.Val.word(Jb.J.y(j), a) : Nt.Wd})) -> Wx.Says(Wx.Keep(Jb.J.u(j), Some{Nt.Wd.rfl{}}), Some{Nt.Wd.rfl{}}, Wx.Kept(Jb.J.y(j), Jb.J.u(j))):
  match fy i:
    case Tuple{+term, good} Tuple{+a, eu}:
      Wx.keep(Jb.J.y(j), Jb.J.u(j), Jb.J.h(j), a, eu, hy, term, good, Some{Nt.Wd.rfl{}})

def kept.exp(+j: Jb.Job) -> {Nt.State.exp(Ss.Here.state(Jb.J.h(j)), Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Jb.Args(j)) == Wx.Keep(Jb.J.u(j), Some{Nt.Wd.rfl{}}) : Maybe<&2, Nt.Wd>}:
  %Tk.imm(Jb.J.h(j), Nt.Wd.rfl{}, Jb.Args(j)) : {Nt.State.exp(Ss.Here.state(Jb.J.h(j)), Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Jb.Args(j)) == Wx.Keep(Jb.J.u(j), _) : Maybe<&2, Nt.Wd>}
  Wx.kept.exp(Jb.J.h(j), Rt.L(3n), Rt.W(Nt.Wd.rfl{}), Jb.Args(j), Jb.J.u(j), Tk.loc(Jb.J.h(j), 3n, Jb.Args(j), Jb.J.u(j), {==}))

def flat.lt(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, Jb.J.h(j), ds), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, +o: Fa.Opened(Jb.J.v(j), ds, p, s, k, sh, es, t), +ist: Ss.T(W.Tr.is(k, t)), +ea: {Jb.J.v(j) == W.Tr.val(t) : Fl.Val}, +ew: {Jb.J.w(j) == Nt.Wd.arr{p, s, k, uw} : Nt.Wd}, +en: {Jb.J.n(j) == W.Size(k) : Nat}, +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: Dn.Below(e, x), z: Ae.Known(Nat.is_lt(Jb.J.i(j), W.Size(k)))) ->
  Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), In.code(), Jb.Args(j), Jb.J.h(j))):
  match z:
    case Inl{+lt}:
      Tk.two(r => Jb.Want(x, j, r), x, Jb.J.q(j), True{}, Ta.Lt.test(), Rt.L(2n), Rt.L(1n), Up.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.i(j)), Tn.Wn(Jb.J.n(j)), loc2(j), loc1(j), Ta.lt.is(Jb.J.i(j), Jb.J.n(j), Jb.ok.fi(x, j, ok), Jb.ok.fn(x, j, ok), True{}, (%Equal.sym(Nat, Jb.J.n(j), W.Size(k), en) : {Nat.is_lt(Jb.J.i(j), _) == True{} : Bool}; lt)),
        flat.kept(x, fine, j, ok, ds, f, p, s, k, uw, sh, es, t, o, ist, ea, ew, en, lt, e, ee, ih, flat.keep(x, j, Jb.ok.fy(x, j, ok), Jb.ok.y(x, j, ok), Sv.tree.word(Re.Tree.of(Jb.J.y(j)), Jb.J.h(j), Jb.J.u(j), Sp.tree.value(Jb.J.y(j)), Jb.ok.y(x, j, ok))), kept.exp(j)))
    case Inr{+no}:
      Tk.two(r => Jb.Want(x, j, r), x, Jb.J.q(j), False{}, Ta.Lt.test(), Rt.L(2n), Rt.L(1n), Up.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.i(j)), Tn.Wn(Jb.J.n(j)), loc2(j), loc1(j), Ta.lt.is(Jb.J.i(j), Jb.J.n(j), Jb.ok.fi(x, j, ok), Jb.ok.fn(x, j, ok), False{}, (%Equal.sym(Nat, Jb.J.n(j), W.Size(k), en) : {Nat.is_lt(Jb.J.i(j), _) == False{} : Bool}; no)),
        Jb.none(x, j, ok, Jb.J.q(j), Jb.Args(j), (%Equal.sym(Fl.Val, Jb.J.v(j), W.Tr.val(t), ea) : {Fl.Val.write(_, Jb.J.n(j), Jb.J.i(j), Jb.J.y(j)) == None{} : Maybe<&2, Fl.Val>}; %Equal.sym(Nat, Jb.J.n(j), W.Size(k), en) : {Fl.Val.write(W.Tr.val(t), _, Jb.J.i(j), Jb.J.y(j)) == None{} : Maybe<&2, Fl.Val>}; Lk.put.out(k, t, ist, Jb.J.i(j), Jb.J.y(j), no))))

def flat.eq(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, Jb.J.h(j), ds), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, +o: Fa.Opened(Jb.J.v(j), ds, p, s, k, sh, es, t), +ist: Ss.T(W.Tr.is(k, t)), +ea: {Jb.J.v(j) == W.Tr.val(t) : Fl.Val}, +ew: {Jb.J.w(j) == Nt.Wd.arr{p, s, k, uw} : Nt.Wd}, +fk: W.Fits(W.Size(k)), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: Dn.Below(e, x), +gc: Tk.Exp.is(Jb.J.h(j), Sl.Exp.count(Rt.L(0n)), Jb.Args(j), Tn.Wn(W.Size(k))), z: Ae.Known(Nat.is_eq(Jb.J.n(j), W.Size(k)))) ->
  Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Flat.code(), Jb.Args(j), Jb.J.h(j))):
  match z:
    case Inl{+eq}:
      Tk.two(r => Jb.Want(x, j, r), x, Jb.J.q(j), True{}, Ta.Eq.test(), Rt.L(1n), Sl.Exp.count(Rt.L(0n)), In.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.n(j)), Tn.Wn(W.Size(k)), loc1(j), gc, Ta.eq.is(Jb.J.n(j), W.Size(k), Jb.ok.fn(x, j, ok), fk, True{}, eq),
        flat.lt(x, fine, j, ok, ds, f, p, s, k, uw, sh, es, t, o, ist, ea, ew, K.eq.nat(Jb.J.n(j), W.Size(k), eq), e, ee, ih, Ae.known(Nat.is_lt(Jb.J.i(j), W.Size(k)))))
    case Inr{+no}:
      Tk.two(r => Jb.Want(x, j, r), x, Jb.J.q(j), False{}, Ta.Eq.test(), Rt.L(1n), Sl.Exp.count(Rt.L(0n)), In.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.n(j)), Tn.Wn(W.Size(k)), loc1(j), gc, Ta.eq.is(Jb.J.n(j), W.Size(k), Jb.ok.fn(x, j, ok), fk, False{}, no),
        Jb.none(x, j, ok, Jb.J.q(j), Jb.Args(j), (%Equal.sym(Fl.Val, Jb.J.v(j), W.Tr.val(t), ea) : {Fl.Val.write(_, Jb.J.n(j), Jb.J.i(j), Jb.J.y(j)) == None{} : Maybe<&2, Fl.Val>}; Lk.put.size(k, t, ist, Jb.J.n(j), Jb.J.i(j), Jb.J.y(j), no))))

def flat(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: Dn.Below(e, x), g: Tv.Flat(x, Jb.J.h(j), Jb.J.v(j), Jb.J.w(j))) -> Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Code(), Jb.Args(j), Jb.J.h(j))):
  match g:
    case Tuple{+ds, Tuple{+f, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+uw, Tuple{+ew, Tuple{+sh, Tuple{+es, Tuple{+t, Tuple{+sees, Tuple{+len, Tuple{+deep, Tuple{+el, Tuple{+ea, Tuple{+ist, tree0}}}}}}}}}}}}}}}}:
      +tree = {tree0 : {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree}}
      +w1 = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}
      +g0 = {(%ew : Tk.Exp.is(Jb.J.h(j), Rt.L(0n), Jb.Args(j), _); loc0(j)) : Tk.Exp.is(Jb.J.h(j), Rt.L(0n), Jb.Args(j), w1)}
      Tk.one(r => Jb.Want(x, j, r), x, Jb.J.q(j), True{}, Nt.Test.arr{}, Rt.L(0n), Flat.code(), Cell.code(), Jb.Args(j), Jb.J.h(j), w1, g0, {==},
        flat.eq(x, fine, j, ok, ds, f, p, s, k, uw, sh, es, t, (sees, (len, (deep, (el, (ea, (ist, tree)))))), ist, ea, ew, Tn.fits.pow(k, Tv.deep.lt(k, deep)), e, ee, ih, Tk.count(Jb.J.h(j), Rt.L(0n), Jb.Args(j), p, s, k, uw, g0), Ae.known(Nat.is_eq(Jb.J.n(j), W.Size(k)))))

# An array that is no flat one
# ----------------------------

def off(b: Bool, +o: Maybe<&2, Fl.Val>) -> {Fl.Val.when(b && False{}, o) == None{} : Maybe<&2, Fl.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def one.write(+j: Jb.Job, +u: Fl.Val, +ev: {Jb.J.v(j) == W.Leaf(u) : Fl.Val}, +r: Maybe<&2, Fl.Val>, g: {Fl.Val.when(Nat.is_eq(Jb.J.n(j), 1n) && Nat.is_eq(Jb.J.i(j), 0n), Some{W.Leaf(Jb.J.y(j))}) == r : Maybe<&2, Fl.Val>}) -> {Jb.J.write(j) == r : Maybe<&2, Fl.Val>}:
  %Equal.sym(Fl.Val, Jb.J.v(j), W.Leaf(u), ev) : {Fl.Val.write(_, Jb.J.n(j), Jb.J.i(j), Jb.J.y(j)) == r : Maybe<&2, Fl.Val>}
  g

def one.in(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +u: Fl.Val, +ev: {Jb.J.v(j) == W.Leaf(u) : Fl.Val}, +e1: {Nat.is_eq(Jb.J.n(j), 1n) == True{} : Bool}, z: Ae.Known(Nat.is_eq(Jb.J.i(j), 0n))) -> Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Leaf.in(), Jb.Args(j), Jb.J.h(j))):
  match z:
    case Inl{+e2}:
      Tk.two(r => Jb.Want(x, j, r), x, Jb.J.q(j), True{}, Ta.Eq.test(), Rt.L(2n), Rt.W(Tn.Wn(0n)), Rt.Tree.leaf(5n), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.i(j)), Tn.Wn(0n), loc2(j), Tk.imm(Jb.J.h(j), Tn.Wn(0n), Jb.Args(j)), Ta.eq.is(Jb.J.i(j), 0n, Jb.ok.fi(x, j, ok), {==}, True{}, e2),
        Dn.leaf.at(True{}, x, fine, j, ok, Nt.Wd.nil{}, Dn.pos.one(Jb.J.e(j), Jb.J.n(j), Jb.ok.fe(x, j, ok), K.eq.nat(Jb.J.n(j), 1n, e1)), one.write(j, u, ev, Some{W.Leaf(Jb.J.y(j))},
          (%Equal.sym(Bool, Nat.is_eq(Jb.J.n(j), 1n), True{}, e1) : {Fl.Val.when(_ && Nat.is_eq(Jb.J.i(j), 0n), Some{W.Leaf(Jb.J.y(j))}) == Some{W.Leaf(Jb.J.y(j))} : Maybe<&2, Fl.Val>}; %Equal.sym(Bool, Nat.is_eq(Jb.J.i(j), 0n), True{}, e2) : {Fl.Val.when(_, Some{W.Leaf(Jb.J.y(j))}) == Some{W.Leaf(Jb.J.y(j))} : Maybe<&2, Fl.Val>}; {==}))))
    case Inr{+e2}:
      Tk.two(r => Jb.Want(x, j, r), x, Jb.J.q(j), False{}, Ta.Eq.test(), Rt.L(2n), Rt.W(Tn.Wn(0n)), Rt.Tree.leaf(5n), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.i(j)), Tn.Wn(0n), loc2(j), Tk.imm(Jb.J.h(j), Tn.Wn(0n), Jb.Args(j)), Ta.eq.is(Jb.J.i(j), 0n, Jb.ok.fi(x, j, ok), {==}, False{}, e2),
        Jb.none(x, j, ok, Jb.J.q(j), Jb.Args(j), one.write(j, u, ev, None{}, (%Equal.sym(Bool, Nat.is_eq(Jb.J.i(j), 0n), False{}, e2) : {Fl.Val.when(Nat.is_eq(Jb.J.n(j), 1n) && _, Some{W.Leaf(Jb.J.y(j))}) == None{} : Maybe<&2, Fl.Val>}; off(Nat.is_eq(Jb.J.n(j), 1n), Some{W.Leaf(Jb.J.y(j))})))))

def one(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +u: Fl.Val, +ev: {Jb.J.v(j) == W.Leaf(u) : Fl.Val}, z: Ae.Known(Nat.is_eq(Jb.J.n(j), 1n))) -> Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Leaf.code(), Jb.Args(j), Jb.J.h(j))):
  match z:
    case Inl{+e1}:
      Tk.two(r => Jb.Want(x, j, r), x, Jb.J.q(j), True{}, Ta.Eq.test(), Rt.L(1n), Rt.One(), Leaf.in(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.n(j)), Tn.Wn(1n), loc1(j), Tk.imm(Jb.J.h(j), Tn.Wn(1n), Jb.Args(j)), Ta.eq.is(Jb.J.n(j), 1n, Jb.ok.fn(x, j, ok), {==}, True{}, e1),
        one.in(x, fine, j, ok, u, ev, e1, Ae.known(Nat.is_eq(Jb.J.i(j), 0n))))
    case Inr{+e1}:
      Tk.two(r => Jb.Want(x, j, r), x, Jb.J.q(j), False{}, Ta.Eq.test(), Rt.L(1n), Rt.One(), Leaf.in(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.n(j)), Tn.Wn(1n), loc1(j), Tk.imm(Jb.J.h(j), Tn.Wn(1n), Jb.Args(j)), Ta.eq.is(Jb.J.n(j), 1n, Jb.ok.fn(x, j, ok), {==}, False{}, e1),
        Jb.none(x, j, ok, Jb.J.q(j), Jb.Args(j), one.write(j, u, ev, None{}, (%Equal.sym(Bool, Nat.is_eq(Jb.J.n(j), 1n), False{}, e1) : {Fl.Val.when(_ && Nat.is_eq(Jb.J.i(j), 0n), Some{W.Leaf(Jb.J.y(j))}) == None{} : Maybe<&2, Fl.Val>}; {==}))))

def cell.of(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +deep: Tv.Deep(Jb.J.w(j)), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: Dn.Below(e, x), s: Tk.Sort(Jb.J.v(j), Jb.J.w(j))) -> Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Cell.code(), Jb.Args(j), Jb.J.h(j))):
  match s:
    case Inl{Tuple{Tuple{+u, ev0}, t}}:
      +ev = {ev0 : {Jb.J.v(j) == W.Leaf(u) : Fl.Val}}
      Tk.one(r => Jb.Want(x, j, r), x, Jb.J.q(j), True{}, Tk.Leaf.test(), Rt.L(0n), Leaf.code(), Node.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), loc0(j), t, one(x, fine, j, ok, u, ev, Ae.known(Nat.is_eq(Jb.J.n(j), 1n))))
    case Inr{Tuple{no, Inl{Tuple{Tuple{+a, Tuple{+c, ev0}}, t}}}}:
      +ev = {ev0 : {Jb.J.v(j) == W.Node(a, c) : Fl.Val}}
      Tk.one(r => Jb.Want(x, j, r), x, Jb.J.q(j), False{}, Tk.Leaf.test(), Rt.L(0n), Leaf.code(), Node.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), loc0(j), no,
        Tk.one(r => Jb.Want(x, j, r), x, Jb.J.q(j), True{}, Tk.Node.test(), Rt.L(0n), Half.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), loc0(j), t,
          Dn.node(x, fine, j, ok, a, c, Dn.split.good(Jb.J.v(j), W.Node(a, c), Jb.ok.fv(x, j, ok), ev), ev, True{}, Nt.Wd.nil{}, Nt.Exp.load{Rt.L(0n), 0n}, Nt.Exp.load{Rt.L(0n), 1n},
            d => more => k2 => live => after => Dn.cell.halves(x, fine, j, ok, a, c, ev, deep, d, more, k2, live, after),
            d => more => k2 => live => after => Dn.cell.halves(x, fine, j, ok, a, c, ev, deep, d, more, k2, live, after), e, ee, ih)))
    case Inr{Tuple{no, Inr{Tuple{no2, Tuple{f1, f2}}}}}:
      Tk.one(r => Jb.Want(x, j, r), x, Jb.J.q(j), False{}, Tk.Leaf.test(), Rt.L(0n), Leaf.code(), Node.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), loc0(j), no,
        Tk.one(r => Jb.Want(x, j, r), x, Jb.J.q(j), False{}, Tk.Node.test(), Rt.L(0n), Half.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), loc0(j), no2,
          Jb.none(x, j, ok, Jb.J.q(j), Jb.Args(j), Tf.none.write(Jb.J.v(j), Jb.J.n(j), Jb.J.i(j), Jb.J.y(j), f1, f2))))

# The function
# ------------

def view(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +term: Ss.T(Fl.Val.is_term(Jb.J.v(j))), +good: Ss.T(Re.Val.is_good(Jb.J.v(j), Re.Place.value{})), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: Dn.Below(e, x), z: Tv.View(x, Jb.J.h(j), Jb.J.v(j), Jb.J.w(j))) -> Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Code(), Jb.Args(j), Jb.J.h(j))):
  match z:
    case Inl{+deep}:
      Tk.one(r => Jb.Want(x, j, r), x, Jb.J.q(j), False{}, Nt.Test.arr{}, Rt.L(0n), Flat.code(), Cell.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), loc0(j), deep,
        cell.of(x, fine, j, ok, deep, e, ee, ih, Tk.kind(Jb.J.h(j), Jb.J.v(j), Jb.J.w(j), term, good, deep, Jb.ok.v(x, j, ok))))
    case Inr{g}:
      flat(x, fine, j, ok, e, ee, ih, g)

def step(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), f: Tk.Fine(Jb.J.v(j)), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: Dn.Below(e, x)) -> Jb.Go(x, j):
  match f:
    case Tuple{+term, +good}:
      Tk.fun(r => Jb.Want(x, j, r), x, Jb.J.q(j), Rt.Rt.tree.down(), 5n, Code(), Jb.Args(j), Jb.J.h(j), Tk.down.found(x), {==},
        view(x, fine, j, ok, term, good, e, ee, ih, Tv.view(x, Jb.J.h(j), Jb.ok.live(x, j, ok), Jb.J.v(j), term, good, Jb.J.w(j), Jb.ok.v(x, j, ok))))

def walk(e: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +ee: {Jb.J.e(j) == e : Nat}) -> Jb.Go(x, j):
  match e:
    case 0n:
      step(x, fine, j, ok, Jb.ok.fv(x, j, ok), 0n, ee, Unit{})
    case 1n+(+p):
      step(x, fine, j, ok, Jb.ok.fv(x, j, ok), 1n+p, ee, j2 => ok2 => ee2 => walk(p, x, fine, j2, ok2, ee2))

def Jb.down(x, fine, j, ok):
  walk(Jb.J.e(j), x, fine, j, ok, {==})
