# selection: Rt.tree.down, from its first test on
# ===============================================
#
# The word is a flat array (it gets one version more, or it splits), or the cell of one element or
# of two halves (tree_down.bend). This file fills the law of tree_job.bend.

import Base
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
import ../../../Shared/proofs/split.bend as By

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

def kept.exp(+j: Jb.Job) -> {Nt.State.exp(Ss.Here.state(Jb.J.h(j)), Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Jb.Args(j)) == Wx.Keep(Jb.J.u(j), Some{Nt.Wd.rfl{}}) : Maybe<&2, Nt.Wd>}:
  %Tk.imm(Jb.J.h(j), Nt.Wd.rfl{}, Jb.Args(j)) : {Nt.State.exp(Ss.Here.state(Jb.J.h(j)), Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Jb.Args(j)) == Wx.Keep(Jb.J.u(j), _) : Maybe<&2, Nt.Wd>}
  Wx.kept.exp(Jb.J.h(j), Rt.L(3n), Rt.W(Nt.Wd.rfl{}), Jb.Args(j), Jb.J.u(j), Tk.loc(Jb.J.h(j), 3n, Jb.Args(j), Jb.J.u(j), {==}))

def one.write(+j: Jb.Job, +u: Fl.Val, +ev: {Jb.J.v(j) == W.Leaf(u) : Fl.Val}, +r: Maybe<&2, Fl.Val>, g: {Fl.Val.when(Nat.is_eq(Jb.J.n(j), 1n) && Nat.is_eq(Jb.J.i(j), 0n), Some{W.Leaf(Jb.J.y(j))}) == r : Maybe<&2, Fl.Val>}) -> {Jb.J.write(j) == r : Maybe<&2, Fl.Val>}:
  %Equal.sym(Fl.Val, Jb.J.v(j), W.Leaf(u), ev) : {Fl.Val.write(_, Jb.J.n(j), Jb.J.i(j), Jb.J.y(j)) == r : Maybe<&2, Fl.Val>}
  g

def one(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +u: Fl.Val, +ev: {Jb.J.v(j) == W.Leaf(u) : Fl.Val}, z: Ae.Known(Nat.is_eq(Jb.J.n(j), 1n))) -> Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Leaf.code(), Jb.Args(j), Jb.J.h(j))):
  match z:
    case Inl{+e1}:
      Tk.two(r => Jb.Want(x, j, r), x, Jb.J.q(j), True{}, Ta.Eq.test(), Rt.L(1n), Rt.One(), Leaf.in(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.n(j)), Tn.Wn(1n), loc1(j), Tk.imm(Jb.J.h(j), Tn.Wn(1n), Jb.Args(j)), Ta.eq.is(Jb.J.n(j), 1n, Jb.ok.fn(x, j, ok), {==}, True{}, e1),
        {\{Inl: +e2 => Tk.two(r2 => Jb.Want(x, j, r2), x, Jb.J.q(j), True{}, Ta.Eq.test(), Rt.L(2n), Rt.W(Tn.Wn(0n)), Rt.Tree.leaf(5n), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.i(j)), Tn.Wn(0n), loc2(j), Tk.imm(Jb.J.h(j), Tn.Wn(0n), Jb.Args(j)), Ta.eq.is(Jb.J.i(j), 0n, Jb.ok.fi(x, j, ok), {==}, True{}, e2), Dn.leaf.at(True{}, x, fine, j, ok, Nt.Wd.nil{}, Dn.pos.one(Jb.J.e(j), Jb.J.n(j), Jb.ok.fe(x, j, ok), K.eq.nat(Jb.J.n(j), 1n, e1)), one.write(j, u, ev, Some{W.Leaf(Jb.J.y(j))}, (%Equal.sym(Bool, Nat.is_eq(Jb.J.n(j), 1n), True{}, e1) : {Fl.Val.when(_ && Nat.is_eq(Jb.J.i(j), 0n), Some{W.Leaf(Jb.J.y(j))}) == Some{W.Leaf(Jb.J.y(j))} : Maybe<&2, Fl.Val>}; %Equal.sym(Bool, Nat.is_eq(Jb.J.i(j), 0n), True{}, e2) : {Fl.Val.when(_, Some{W.Leaf(Jb.J.y(j))}) == Some{W.Leaf(Jb.J.y(j))} : Maybe<&2, Fl.Val>}; {==})))); \{Inr: +e2 => Tk.two(r2 => Jb.Want(x, j, r2), x, Jb.J.q(j), False{}, Ta.Eq.test(), Rt.L(2n), Rt.W(Tn.Wn(0n)), Rt.Tree.leaf(5n), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.i(j)), Tn.Wn(0n), loc2(j), Tk.imm(Jb.J.h(j), Tn.Wn(0n), Jb.Args(j)), Ta.eq.is(Jb.J.i(j), 0n, Jb.ok.fi(x, j, ok), {==}, False{}, e2), Jb.none(x, j, ok, Jb.J.q(j), Jb.Args(j), one.write(j, u, ev, None{}, (%Equal.sym(Bool, Nat.is_eq(Jb.J.i(j), 0n), False{}, e2) : {Fl.Val.when(Nat.is_eq(Jb.J.n(j), 1n) && _, Some{W.Leaf(Jb.J.y(j))}) == None{} : Maybe<&2, Fl.Val>}; By.bool(Nat.is_eq(Jb.J.n(j), 1n), b => {Fl.Val.when(b && False{}, Some{W.Leaf(Jb.J.y(j))}) == None{} : Maybe<&2, Fl.Val>}, {==}, {==}))))); \{}}} : @z2: Ae.Known(Nat.is_eq(Jb.J.i(j), 0n)) -> Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Leaf.in(), Jb.Args(j), Jb.J.h(j)))}(Ae.known(Nat.is_eq(Jb.J.i(j), 0n))))
    case Inr{+e1}:
      Tk.two(r => Jb.Want(x, j, r), x, Jb.J.q(j), False{}, Ta.Eq.test(), Rt.L(1n), Rt.One(), Leaf.in(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.n(j)), Tn.Wn(1n), loc1(j), Tk.imm(Jb.J.h(j), Tn.Wn(1n), Jb.Args(j)), Ta.eq.is(Jb.J.n(j), 1n, Jb.ok.fn(x, j, ok), {==}, False{}, e1),
        Jb.none(x, j, ok, Jb.J.q(j), Jb.Args(j), one.write(j, u, ev, None{}, (%Equal.sym(Bool, Nat.is_eq(Jb.J.n(j), 1n), False{}, e1) : {Fl.Val.when(_ && Nat.is_eq(Jb.J.i(j), 0n), Some{W.Leaf(Jb.J.y(j))}) == None{} : Maybe<&2, Fl.Val>}; {==}))))

def step(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), f: Tk.Fine(Jb.J.v(j)), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: Dn.Below(e, x)) -> Jb.Go(x, j):
  match f:
    case Tuple{+term, +good}:
      Tk.fun(r => Jb.Want(x, j, r), x, Jb.J.q(j), Rt.Rt.tree.down(), 5n, Code(), Jb.Args(j), Jb.J.h(j), Tk.down.found(x), {==},
        {\{Inl: +deep => Tk.one(r7 => Jb.Want(x, j, r7), x, Jb.J.q(j), False{}, Nt.Test.arr{}, Rt.L(0n), Flat.code(), Cell.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), loc0(j), deep, {\{Inl: \{Tuple: \{Tuple: +u => ev0 => t2 => (+ev = {ev0 : {Jb.J.v(j) == W.Leaf(u) : Fl.Val}}; Tk.one(r6 => Jb.Want(x, j, r6), x, Jb.J.q(j), True{}, Tk.Leaf.test(), Rt.L(0n), Leaf.code(), Node.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), loc0(j), t2, one(x, fine, j, ok, u, ev, Ae.known(Nat.is_eq(Jb.J.n(j), 1n))))); \{}}; \{}}; \{Inr: \{Tuple: no3 => \{Inl: \{Tuple: \{Tuple: +a3 => \{Tuple: +c => ev0 => t2 => (+ev = {ev0 : {Jb.J.v(j) == W.Node(a3, c) : Fl.Val}}; Tk.one(r6 => Jb.Want(x, j, r6), x, Jb.J.q(j), False{}, Tk.Leaf.test(), Rt.L(0n), Leaf.code(), Node.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), loc0(j), no3, Tk.one(r6 => Jb.Want(x, j, r6), x, Jb.J.q(j), True{}, Tk.Node.test(), Rt.L(0n), Half.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), loc0(j), t2, Dn.node(x, fine, j, ok, a3, c, Dn.split.good(Jb.J.v(j), W.Node(a3, c), Jb.ok.fv(x, j, ok), ev), ev, True{}, Nt.Wd.nil{}, Nt.Exp.load{Rt.L(0n), 0n}, Nt.Exp.load{Rt.L(0n), 1n}, d => more => k2 => live => after => Dn.cell.halves(x, fine, j, ok, a3, c, ev, deep, d, more, k2, live, after), d => more => k2 => live => after => Dn.cell.halves(x, fine, j, ok, a3, c, ev, deep, d, more, k2, live, after), e, ee, ih)))); \{}}; \{}}; \{}}; \{Inr: \{Tuple: no22 => \{Tuple: f1 => f2 => Tk.one(r6 => Jb.Want(x, j, r6), x, Jb.J.q(j), False{}, Tk.Leaf.test(), Rt.L(0n), Leaf.code(), Node.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), loc0(j), no3, Tk.one(r6 => Jb.Want(x, j, r6), x, Jb.J.q(j), False{}, Tk.Node.test(), Rt.L(0n), Half.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Jb.J.w(j), loc0(j), no22, Jb.none(x, j, ok, Jb.J.q(j), Jb.Args(j), Tf.none.write(Jb.J.v(j), Jb.J.n(j), Jb.J.i(j), Jb.J.y(j), f1, f2)))); \{}}; \{}}; \{}}}; \{}}; \{}}} : @s2: Tk.Sort(Jb.J.v(j), Jb.J.w(j)) -> Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Cell.code(), Jb.Args(j), Jb.J.h(j)))}(Tk.kind(Jb.J.h(j), Jb.J.v(j), Jb.J.w(j), term, good, deep, Jb.ok.v(x, j, ok)))); \{Inr: \{Tuple: +ds => \{Tuple: +f3 => \{Tuple: +p => \{Tuple: +s => \{Tuple: +k => \{Tuple: +uw => \{Tuple: +ew => \{Tuple: +sh => \{Tuple: +es => \{Tuple: +t => \{Tuple: +sees => \{Tuple: +len => \{Tuple: +deep2 => \{Tuple: +el => \{Tuple: +ea => \{Tuple: +ist => tree0 => (+tree = {tree0 : {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree}}; +w1 = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}; +g0 = {(%ew : Tk.Exp.is(Jb.J.h(j), Rt.L(0n), Jb.Args(j), _); loc0(j)) : Tk.Exp.is(Jb.J.h(j), Rt.L(0n), Jb.Args(j), w1)}; Tk.one(r5 => Jb.Want(x, j, r5), x, Jb.J.q(j), True{}, Nt.Test.arr{}, Rt.L(0n), Flat.code(), Cell.code(), Jb.Args(j), Jb.J.h(j), w1, g0, {==}, {\{Inl: +eq => Tk.two(r4 => Jb.Want(x, j, r4), x, Jb.J.q(j), True{}, Ta.Eq.test(), Rt.L(1n), Sl.Exp.count(Rt.L(0n)), In.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.n(j)), Tn.Wn(W.Size(k)), loc1(j), Tk.count(Jb.J.h(j), Rt.L(0n), Jb.Args(j), p, s, k, uw, g0), Ta.eq.is(Jb.J.n(j), W.Size(k), Jb.ok.fn(x, j, ok), Tn.fits.pow(k, Tv.deep.lt(k, deep2)), True{}, eq), {\{Inl: +lt => Tk.two(r3 => Jb.Want(x, j, r3), x, Jb.J.q(j), True{}, Ta.Lt.test(), Rt.L(2n), Rt.L(1n), Up.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.i(j)), Tn.Wn(Jb.J.n(j)), loc2(j), loc1(j), Ta.lt.is(Jb.J.i(j), Jb.J.n(j), Jb.ok.fi(x, j, ok), Jb.ok.fn(x, j, ok), True{}, (%Equal.sym(Nat, Jb.J.n(j), W.Size(k), K.eq.nat(Jb.J.n(j), W.Size(k), eq)) : {Nat.is_lt(Jb.J.i(j), _) == True{} : Bool}; lt)), {\{Inl: +e1 => Tk.one(r2 => Jb.Want(x, j, r2), x, Jb.J.q(j), True{}, Nt.Test.nil{}, Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Rt.Tree.split(5n), Se.Set.code(), Jb.Args(j), Jb.J.h(j), Nt.Wd.nil{}, (%e1 : {Nt.State.exp(Ss.Here.state(Jb.J.h(j)), Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Jb.Args(j)) == _ : Maybe<&2, Nt.Wd>}; kept.exp(j)), {==}, Dn.split(k, t, x, fine, j, ok, ist, ea, p, s, k, uw, ew, K.eq.nat(Jb.J.n(j), W.Size(k), eq), lt, True{}, Nt.Wd.nil{}, e, ee, ih)); \{Inr: \{Tuple: +kept => e0 => (+e1 = {e0 : {Wx.Keep(Jb.J.u(j), Some{Nt.Wd.rfl{}}) == Some{Nt.Wd.rfl{}} : Maybe<&2, Nt.Wd>}}; Tk.one(r2 => Jb.Want(x, j, r2), x, Jb.J.q(j), False{}, Nt.Test.nil{}, Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Rt.Tree.split(5n), Se.Set.code(), Jb.Args(j), Jb.J.h(j), Nt.Wd.rfl{}, (%e1 : {Nt.State.exp(Ss.Here.state(Jb.J.h(j)), Sl.Exp.kept(Rt.L(3n), Rt.W(Nt.Wd.rfl{})), Jb.Args(j)) == _ : Maybe<&2, Nt.Wd>}; kept.exp(j)), {==}, Se.call(x, fine, j, ok, ds, f3, p, s, k, uw, sh, es, t, (sees, (len, (deep2, (el, (ea, (ist, tree)))))), ew, K.eq.nat(Jb.J.n(j), W.Size(k), eq), lt, kept, h2 => ok2 => Dn.split(k, t, x, fine, Jb.J.at(j, h2), ok2, ist, ea, p, s, k, uw, ew, K.eq.nat(Jb.J.n(j), W.Size(k), eq), lt, False{}, Nt.Wd.none{}, e, ee, ih)))); \{}}; \{}}} : @z2: Wx.Says(Wx.Keep(Jb.J.u(j), Some{Nt.Wd.rfl{}}), Some{Nt.Wd.rfl{}}, Wx.Kept(Jb.J.y(j), Jb.J.u(j))) -> Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Up.code(), Jb.Args(j), Jb.J.h(j)))}({\{Tuple: +term2 => good2 => \{Tuple: +a => eu => Wx.keep(Jb.J.y(j), Jb.J.u(j), Jb.J.h(j), a, eu, Jb.ok.y(x, j, ok), term2, good2, Some{Nt.Wd.rfl{}}); \{}}; \{}} : @fy2: Tk.Fine(Jb.J.y(j)) -> @i2: Hp.Ex(Sv.Ad, a2 => {Jb.J.u(j) == Sv.Val.word(Jb.J.y(j), a2) : Nt.Wd}) -> Wx.Says(Wx.Keep(Jb.J.u(j), Some{Nt.Wd.rfl{}}), Some{Nt.Wd.rfl{}}, Wx.Kept(Jb.J.y(j), Jb.J.u(j)))}(Jb.ok.fy(x, j, ok), Sv.tree.word(Re.Tree.of(Jb.J.y(j)), Jb.J.h(j), Jb.J.u(j), Sp.tree.value(Jb.J.y(j)), Jb.ok.y(x, j, ok))))); \{Inr: +no2 => Tk.two(r3 => Jb.Want(x, j, r3), x, Jb.J.q(j), False{}, Ta.Lt.test(), Rt.L(2n), Rt.L(1n), Up.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.i(j)), Tn.Wn(Jb.J.n(j)), loc2(j), loc1(j), Ta.lt.is(Jb.J.i(j), Jb.J.n(j), Jb.ok.fi(x, j, ok), Jb.ok.fn(x, j, ok), False{}, (%Equal.sym(Nat, Jb.J.n(j), W.Size(k), K.eq.nat(Jb.J.n(j), W.Size(k), eq)) : {Nat.is_lt(Jb.J.i(j), _) == False{} : Bool}; no2)), Jb.none(x, j, ok, Jb.J.q(j), Jb.Args(j), (%Equal.sym(Fl.Val, Jb.J.v(j), W.Tr.val(t), ea) : {Fl.Val.write(_, Jb.J.n(j), Jb.J.i(j), Jb.J.y(j)) == None{} : Maybe<&2, Fl.Val>}; %Equal.sym(Nat, Jb.J.n(j), W.Size(k), K.eq.nat(Jb.J.n(j), W.Size(k), eq)) : {Fl.Val.write(W.Tr.val(t), _, Jb.J.i(j), Jb.J.y(j)) == None{} : Maybe<&2, Fl.Val>}; Lk.put.out(k, t, ist, Jb.J.i(j), Jb.J.y(j), no2)))); \{}}} : @z3: Ae.Known(Nat.is_lt(Jb.J.i(j), W.Size(k))) -> Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), In.code(), Jb.Args(j), Jb.J.h(j)))}(Ae.known(Nat.is_lt(Jb.J.i(j), W.Size(k))))); \{Inr: +no => Tk.two(r4 => Jb.Want(x, j, r4), x, Jb.J.q(j), False{}, Ta.Eq.test(), Rt.L(1n), Sl.Exp.count(Rt.L(0n)), In.code(), Tu.None.code(), Jb.Args(j), Jb.J.h(j), Tn.Wn(Jb.J.n(j)), Tn.Wn(W.Size(k)), loc1(j), Tk.count(Jb.J.h(j), Rt.L(0n), Jb.Args(j), p, s, k, uw, g0), Ta.eq.is(Jb.J.n(j), W.Size(k), Jb.ok.fn(x, j, ok), Tn.fits.pow(k, Tv.deep.lt(k, deep2)), False{}, no), Jb.none(x, j, ok, Jb.J.q(j), Jb.Args(j), (%Equal.sym(Fl.Val, Jb.J.v(j), W.Tr.val(t), ea) : {Fl.Val.write(_, Jb.J.n(j), Jb.J.i(j), Jb.J.y(j)) == None{} : Maybe<&2, Fl.Val>}; Lk.put.size(k, t, ist, Jb.J.n(j), Jb.J.i(j), Jb.J.y(j), no)))); \{}}} : @z4: Ae.Known(Nat.is_eq(Jb.J.n(j), W.Size(k))) -> Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Flat.code(), Jb.Args(j), Jb.J.h(j)))}(Ae.known(Nat.is_eq(Jb.J.n(j), W.Size(k)))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @z5: Tv.View(x, Jb.J.h(j), Jb.J.v(j), Jb.J.w(j)) -> Jb.Want(x, j, Tk.Run(x, Jb.J.q(j), Code(), Jb.Args(j), Jb.J.h(j)))}(Tv.view(x, Jb.J.h(j), Jb.ok.live(x, j, ok), Jb.J.v(j), term, good, Jb.J.w(j), Jb.ok.v(x, j, ok))))

def walk(e: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +ee: {Jb.J.e(j) == e : Nat}) -> Jb.Go(x, j):
  match e:
    case 0n:
      step(x, fine, j, ok, Jb.ok.fv(x, j, ok), 0n, ee, Unit{})
    case 1n+(+p):
      step(x, fine, j, ok, Jb.ok.fv(x, j, ok), 1n+p, ee, j2 => ok2 => ee2 => walk(p, x, fine, j2, ok2, ee2))

def Jb.down(x, fine, j, ok):
  walk(Jb.J.e(j), x, fine, j, ok, {==})
