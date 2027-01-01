# tree_call.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_tree_job.bend as JbQTz
import ../../../../../Compiler/Select/proofs/walk_fast.bend as Fa
import ../../../../../Compiler/Select/proofs/tree_job.bend as Jb
import ../../../../../Compiler/Select/proofs/tree_call.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/own/rt_kit.bend as RkQ
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/own/tree_kit.bend as TkQ
import ../../../../../Compiler/Select/proofs/tree_num.bend as Tn
import ../../../../../Shared/proofs/sums.bend as U
import ../../../../../Compiler/Select/proofs/walk_val.bend as W
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/tree_up.bend as Tup
import ./told_own_tree_hop.bend as ThQTz
import ./told_own_tree_down.bend as TdQTz
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/tree_hop.bend as Th
import ../../../../../Compiler/Select/proofs/own/tree_hop.bend as ThQ
import ../../../../../Compiler/Select/proofs/tree_kit.bend as Tk
import ./told_own_tree_set.bend as SeQTz
import ../../../../../Shared/proofs/kit.bend as K
import ./told_own_walk_runs.bend as RnQTz
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Shared/leaf.bend as Lf
import ../../../../../Compiler/Select/proofs/walk_tree.bend as Wt
import ./told_own_walk_row.bend as RwQTz
import ../../../../../Compiler/Runtime/proofs/arr_copy.bend as Ac
import ../../../../../Compiler/Runtime/proofs/arr_new.bend as An2
import ../../../../../Compiler/Runtime/proofs/arr_set.bend as As2
import ../../../../../Compiler/Runtime/proofs/arr_shape.bend as Ash
import ../../../../../Compiler/Select/proofs/own/sim_node.bend as NdQ
import ../../../../../Compiler/Select/proofs/own/walk_runs.bend as RnQ
import ../../../../../Compiler/Select/proofs/walk_row.bend as Rw
import ../../../../../Compiler/Select/proofs/sim_funs.bend as Sd
import ../../../../../Compiler/Select/proofs/walk_test.bend as Wx
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Select/proofs/tree_set.bend as Se
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr

def args(+own9: Ow.Own, +x: Ss.Fix, +j: Jb.Job, +ok: JbQTz.Ok(own9, x, j), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +ew: {Jb.J.w(j) == Nt.Wd.arr{p, s, k, uw} : Nt.Wd}) ->
  {Nt.State.exps(SsQ.Here.state(own9, Jb.J.h(j)), [Rt.L(0n), Sl.Exp.num(Rt.L(2n)), Rt.L(3n)], Jb.Args(j)) == Some{Me9.Get(j, p, s, k, uw)} : Maybe<&2, List<&2, Nt.Wd>>}:
  +h = Jb.J.h(j)
  +ls = Jb.Args(j)
  +i = Jb.J.i(j)
  +fi = {JbQTz.ok.fi(own9, x, j, ok) : W.Fits(i)}
  RkQ.exps.con(own9, h, Rt.L(0n), [Sl.Exp.num(Rt.L(2n)), Rt.L(3n)], ls, Nt.Wd.arr{p, s, k, uw}, [Nt.Wd.num{i}, Jb.J.u(j)], (%ew : TkQ.Exp.is(own9, h, Rt.L(0n), ls, _); TkQ.loc(own9, h, 0n, ls, Jb.J.w(j), {==})),
    RkQ.exps.con(own9, h, Sl.Exp.num(Rt.L(2n)), [Rt.L(3n)], ls, Nt.Wd.num{i}, [Jb.J.u(j)],
      RkQ.exp.op(own9, h, Nt.Op.num{}, Rt.L(2n), Sl.Exp.any(), ls, Tn.Wn(i), Nt.Wd.none{}, Some{Nt.Wd.num{i}}, TkQ.loc(own9, h, 2n, ls, Tn.Wn(i), {==}), RkQ.exp.imm(own9, h, Nt.Wd.none{}, ls), Fa.num.run(U.U(i), i, fi, Fa.to.fits(i, fi))),
      RkQ.exps.con(own9, h, Rt.L(3n), Nil{}, ls, Jb.J.u(j), Nil{}, TkQ.loc(own9, h, 3n, ls, Jb.J.u(j), {==}), RkQ.exps.nil(own9, h, ls))))

def ok.at(+own9: Ow.Own, +x: Ss.Fix, +j: Jb.Job, +ok: JbQTz.Ok(own9, x, j), +k: Ss.Here, +live: SsQTz.Here.live(own9, x, k), +after: SsQ.Here.after(own9, 0n, Jb.J.h(j), k)) -> JbQTz.Ok(own9, x, Jb.J.at(j, k)):
  +h = Jb.J.h(j)
  (live, (ShQ.keep(own9, 0n, h, k, after, Re.Tree.of(Jb.J.v(j)), Jb.J.w(j), JbQTz.ok.v(own9, x, j, ok)), (ShQ.keep(own9, 0n, h, k, after, Re.Tree.of(Jb.J.y(j)), Jb.J.u(j), JbQTz.ok.y(own9, x, j, ok)), (ShQ.keep(own9, 0n, h, k, after, Tup.Path.tree(Jb.J.ps(j)), Jb.J.p(j), JbQTz.ok.p(own9, x, j, ok)),
    (JbQTz.ok.fv(own9, x, j, ok), (JbQTz.ok.fy(own9, x, j, ok), (JbQTz.ok.fp(own9, x, j, ok), (JbQTz.ok.fe(own9, x, j, ok), (JbQTz.ok.fn(own9, x, j, ok), (JbQTz.ok.fi(own9, x, j, ok), (JbQTz.ok.steps(own9, x, j, ok), (JbQTz.ok.big(own9, x, j, ok), ShQ.room.after(own9, 0n, h, k, after, Jb.J.room(j), JbQTz.ok.room(own9, x, j, ok))))))))))))))

def some(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +j: Jb.Job, +ok: JbQTz.Ok(own9, x, j), +q: Nat, +eq: {Jb.J.q(j) == 1n+q : Nat}, +one: Gc.Le(1n, Jb.J.e(j)), +z: Fl.Val, +fz: Tk.Fine(z), +e: {Jb.J.write(j) == Some{z} : Maybe<&2, Fl.Val>}, +m: Ss.Here, +live: SsQTz.Here.live(own9, x, m), +after: SsQ.Here.after(own9, 0n, Jb.J.h(j), m), +a: Nat, +k: Nat, +holds: SsQ.Here.holds(own9, m, Re.Tree.of(z), Nt.Wd.arr{a, 0n, k, True{}})) ->
  JbQTz.Want(own9, x, j, TkQ.Run(own9, x, 1n+q, Me9.After(), Me9.Ls(j, Nt.Wd.arr{a, 0n, k, True{}}), m)):
  +w = {Nt.Wd.arr{a, 0n, k, True{}} : Nt.Wd}
  +ls = Me9.Ls(j, w)
  +h = Jb.J.h(j)
  +r = Tup.Path.room(Jb.J.ps(j))
  +room = {ShQ.room.after(own9, 0n, h, m, after, 8n, Jb.room.le(h, 8n, Jb.J.room(j), Me9.le.eight(Jb.J.e(j), r, one), JbQTz.ok.room(own9, x, j, ok))) : Ss.Here.room(m, 8n)}
  TkQ.one(own9, p => JbQTz.Want(own9, x, j, p), x, 1n+q, False{}, Nt.Test.none{}, Rt.L(5n), Rt.Tree.split(6n), Me9.Next(), ls, m, w, TkQ.loc(own9, m, 5n, ls, w, {==}), {==},
    Tk.res.same(p => JbQTz.Want(own9, x, j, p), TkQ.Run(own9, x, 1n+q, Me9.Next(), ls, m), TkQ.Run(own9, x, 1n+q, Me9.Up(), ls, Th.Hop(m)), ThQTz.hop.run(own9, x, fine, m, live, room, 1n+q, Me9.Up(), ls),
      TkQ.go(own9, p => JbQTz.Want(own9, x, j, p), x, q, Rt.Rt.tree.up(), [Rt.L(5n), Rt.L(4n)], ls, Th.Hop(m), [w, Jb.J.p(j)], RkQ.exps.two(own9, Th.Hop(m), Rt.L(5n), Rt.L(4n), ls, w, Jb.J.p(j), TkQ.loc(own9, Th.Hop(m), 5n, ls, w, {==}), TkQ.loc(own9, Th.Hop(m), 4n, ls, Jb.J.p(j), {==})),
        TdQTz.back(own9, x, fine, j, ok, Th.Hop(m), 8n, ThQTz.hop.live(own9, x, fine, m, live, room), RkQ.after.join(own9, 0n, 8n, h, m, Th.Hop(m), after, ThQ.hop.after(own9, m)), Me9.le.room(Jb.J.e(j), r, one), z, fz, w, ThQ.hop.holds(own9, m, Re.Tree.of(z), w, holds), q,
          Me9.le.len(Jb.J.e(j), Tup.Path.len(Jb.J.ps(j)), q, one, (%eq : Jb.Steps(Jb.J.e(j), Tup.Path.len(Jb.J.ps(j)), _); JbQTz.ok.steps(own9, x, j, ok))), e))))

def none(+own9: Ow.Own, +x: Ss.Fix, +j: Jb.Job, +ok: JbQTz.Ok(own9, x, j), +q: Nat, +eq: {Jb.J.q(j) == q : Nat}, split: SeQTz.Split(own9, x, j), +m: Ss.Here, +live: SsQTz.Here.live(own9, x, m), +after: SsQ.Here.after(own9, 0n, Jb.J.h(j), m)) ->
  JbQTz.Want(own9, x, j, TkQ.Run(own9, x, q, Me9.After(), Me9.Ls(j, Nt.Wd.none{}), m)):
  +ls = Me9.Ls(j, Nt.Wd.none{})
  +o = Tup.Plug.maybe(Jb.J.ps(j), Jb.J.write(j))
  TkQ.one(own9, p => JbQTz.Want(own9, x, j, p), x, q, True{}, Nt.Test.none{}, Rt.L(5n), Rt.Tree.split(6n), Me9.Next(), ls, m, Nt.Wd.none{}, TkQ.loc(own9, m, 5n, ls, Nt.Wd.none{}, {==}), {==},
    (%eq : JbQTz.Want(own9, x, j, TkQ.Run(own9, x, _, Rt.Tree.split(6n), ls, m));
      JbQTz.finds.after(own9, x, 0n, Jb.J.room(j), Jb.J.room(j), Jb.J.h(j), m, o, TkQ.Run(own9, x, Jb.J.q(j), Rt.Tree.split(6n), ls, m), after, K.le.refl(Jb.J.room(j)), split(m)(ok.at(own9, x, j, ok, m, live, after)))))

def tried(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +j: Jb.Job, +ok: JbQTz.Ok(own9, x, j), +q: Nat, +eq: {Jb.J.q(j) == 1n+q : Nat}, +one: Gc.Le(1n, Jb.J.e(j)), +z: Fl.Val, +fz: Tk.Fine(z), +e: {Jb.J.write(j) == Some{z} : Maybe<&2, Fl.Val>}, split: SeQTz.Split(own9, x, j), +r: Nt.Res, t: RnQTz.Tried(own9, x, Jb.J.h(j), Re.Tree.of(z), r)) ->
  JbQTz.Want(own9, x, j, Me9.Then(x, j, 1n+q, r)):
  match t:
    case Tuple{+m, Tuple{Tuple{live, after}, Inl{er}}}:
      %Equal.sym(Nt.Res, r, Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(own9, m)}, er) : JbQTz.Want(own9, x, j, Me9.Then(x, j, 1n+q, _))
      none(own9, x, j, ok, 1n+q, eq, split, m, live, after)
    case Tuple{+m, Tuple{Tuple{live, after}, Inr{Tuple{+a, Tuple{+k, Tuple{er, holds}}}}}}:
      %Equal.sym(Nt.Res, r, Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, SsQ.Here.state(own9, m)}, er) : JbQTz.Want(own9, x, j, Me9.Then(x, j, 1n+q, _))
      some(own9, x, fine, j, ok, q, eq, one, z, fz, e, m, live, after, a, k, holds)

def has.of(+own9: Ow.Own, +x: Ss.Fix, +j: Jb.Job, +ok: JbQTz.Ok(own9, x, j), +s: Nat, +k: Nat, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, +ev: {Jb.J.v(j) == W.Tr.val(t) : Fl.Val}, +ist: Ss.T(W.Tr.is(k, t)), +tree: {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree}, +data: Ss.T(Fl.Val.is_data(Jb.J.y(j)))) -> Wt.Has(k, W.Tr.put(k, t, Jb.J.i(j), Jb.J.y(j)), Me9.Put(j, k, sh, s, es)):
  +y = Jb.J.y(j)
  +v = Jb.J.v(j)
  +gv = {K.p2.snd(Ss.T(Fl.Val.is_term(v)), Ss.T(Re.Val.is_good(v, Re.Place.value{})), JbQTz.ok.fv(own9, x, j, ok)) : Ss.T(Re.Val.is_good(v, Re.Place.value{}))}
  +fy = {JbQTz.ok.fy(own9, x, j, ok) : Tk.Fine(y)}
  Wt.put.has(k, t, Jb.J.i(j), y, Re.Tree.of(y), sh, s, es, (ist, ((%ev : Ss.T(Re.Val.is_good(_, Re.Place.value{})); gv), tree)),
    Wt.leaf.has(y, Re.Tree.of(y), K.p2.fst(Ss.T(Fl.Val.is_term(y)), Ss.T(Re.Val.is_good(y, Re.Place.value{})), fy), data, K.p2.snd(Ss.T(Fl.Val.is_term(y)), Ss.T(Re.Val.is_good(y, Re.Place.value{})), fy), {==}))

def set.of(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +j: Jb.Job, +ok: JbQTz.Ok(own9, x, j), +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, Jb.J.h(j), ds), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +sees: A.Dir.sees(ds, p, sh, es), +good: As2.Set.good(sh, k, Jb.J.i(j), s, es), +kept: Wx.Kept(Jb.J.y(j), Jb.J.u(j)), +q: Nat, +big: Gc.Le(1n+Ac.Steps(Ss.Fix.max(x)), q)) ->
  RnQTz.Tried(own9, x, Jb.J.h(j), Me9.Put(j, k, sh, s, es), SsQ.Helper.run(own9, x, q, Sl.Rt.array.set(), Me9.Get(j, p, s, k, uw), Jb.J.h(j))):
  +h = Jb.J.h(j)
  +y = Jb.J.y(j)
  +u = Jb.J.u(j)
  +i = Jb.J.i(j)
  +live = {JbQTz.ok.live(own9, x, j, ok) : SsQTz.Here.live(own9, x, h)}
  +hy = {JbQTz.ok.y(own9, x, j, ok) : SsQ.Here.holds(own9, h, Re.Tree.of(y), u)}
  +st = SsQ.Here.state(own9, h)
  +more = {K.p2.snd(Ss.T(Fl.Val.is_data(y)), K.P2({Nt.Wd.is_data(u) == True{} : Bool}, Gc.Alt({A.Wd.is_scalar(u) == True{} : Bool}, Rw.Is.ptr(u))), kept) : K.P2({Nt.Wd.is_data(u) == True{} : Bool}, Gc.Alt({A.Wd.is_scalar(u) == True{} : Bool}, Rw.Is.ptr(u)))}
  +known = {RwQTz.known(own9, x, fine, h, live, y, u, K.p2.fst({Nt.Wd.is_data(u) == True{} : Bool}, Gc.Alt({A.Wd.is_scalar(u) == True{} : Bool}, Rw.Is.ptr(u)), more), hy, K.p2.snd({Nt.Wd.is_data(u) == True{} : Bool}, Gc.Alt({A.Wd.is_scalar(u) == True{} : Bool}, Rw.Is.ptr(u)), more)) : Ash.Known(st, u)}
  RnQTz.made.of(own9, x, fine, h, live, ds, f, y, u, hy, k, An2.Act.put{i, A.Els.tree(sh, k, s, es)}, SsQ.Helper.run(own9, x, q, Sl.Rt.array.set(), Me9.Get(j, p, s, k, uw), h),
    As2.set.run(q, p, s, k, uw, i, u, ds, sh, es, Ss.Fix.max(x), st, Nt.State.flat(st), Ss.Fix.fs(x), Sd.set.found(x), NdQ.flats.most(own9, x, h, ds, f), {==}, RnQ.max.now(own9, x, h, ds, f), RnQ.flat.now(own9, x, h, ds, f), good, sees, known, big))

def at(+own9: Ow.Own, q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +j: Jb.Job, +ok: JbQTz.Ok(own9, x, j), +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, Jb.J.h(j), ds), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, +sees: A.Dir.sees(ds, p, sh, es), +good: As2.Set.good(sh, k, Jb.J.i(j), s, es), +ev: {Jb.J.v(j) == W.Tr.val(t) : Fl.Val}, +ist: Ss.T(W.Tr.is(k, t)), +tree: {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree},
  +ew: {Jb.J.w(j) == Nt.Wd.arr{p, s, k, uw} : Nt.Wd}, +en: {Jb.J.n(j) == W.Size(k) : Nat}, +lt: Tn.Lt(Jb.J.i(j), W.Size(k)), +kept: Wx.Kept(Jb.J.y(j), Jb.J.u(j)), split: SeQTz.Split(own9, x, j), +eq: {Jb.J.q(j) == q : Nat}) -> JbQTz.Want(own9, x, j, TkQ.Run(own9, x, q, Se.Set.code(), Jb.Args(j), Jb.J.h(j))):
  match q:
    case 0n:
      K.ff(JbQTz.Want(own9, x, j, TkQ.Run(own9, x, 0n, Se.Set.code(), Jb.Args(j), Jb.J.h(j))), L.lin([Jb.J.e(j), Ac.Steps(Ss.Fix.max(x))], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.C{0n}}], ((%eq : Jb.Big(x, Jb.J.e(j), _); JbQTz.ok.big(own9, x, j, ok)), Unit{}), {==}))
    case 1n+(+q1):
      +i = Jb.J.i(j)
      +y = Jb.J.y(j)
      +h = Jb.J.h(j)
      +t2 = W.Tr.put(k, t, i, y)
      +z = W.Tr.val(t2)
      +has = {has.of(own9, x, j, ok, s, k, sh, es, t, ev, ist, tree, K.p2.fst(Ss.T(Fl.Val.is_data(y)), K.P2({Nt.Wd.is_data(Jb.J.u(j)) == True{} : Bool}, Gc.Alt({A.Wd.is_scalar(Jb.J.u(j)) == True{} : Bool}, Rw.Is.ptr(Jb.J.u(j)))), kept)) : Wt.Has(k, t2, Me9.Put(j, k, sh, s, es))}
      +r = SsQ.Helper.run(own9, x, q1, Sl.Rt.array.set(), Me9.Get(j, p, s, k, uw), h)
      +big = {Me9.le.set(Jb.J.e(j), Ac.Steps(Ss.Fix.max(x)), q1, (%eq : Jb.Big(x, Jb.J.e(j), _); JbQTz.ok.big(own9, x, j, ok))) : Gc.Le(1n+Ac.Steps(Ss.Fix.max(x)), q1)}
      Tk.res.same(a => JbQTz.Want(own9, x, j, a), TkQ.Run(own9, x, 1n+q1, Se.Set.code(), Jb.Args(j), h), Me9.Then(x, j, 1n+q1, r),
        Sr.run.call(q1, Sl.Rt.array.set(), [Rt.L(0n), Sl.Exp.num(Rt.L(2n)), Rt.L(3n)], Me9.After(), Jb.Args(j), SsQ.Here.state(own9, h), Ss.Fix.fs(x), Me9.Get(j, p, s, k, uw), r, args(own9, x, j, ok, p, s, k, uw, ew), {==}),
        tried(own9, x, fine, j, ok, q1, eq, Me9.pos(Jb.J.e(j), Jb.J.n(j), i, JbQTz.ok.fe(own9, x, j, ok), (%Equal.sym(Nat, Jb.J.n(j), W.Size(k), en) : Tn.Lt(i, _); lt)), z, Me9.fine.of(k, t2, Me9.Put(j, k, sh, s, es), has), Me9.put.is(j, k, t, ev, ist, en, lt), split, r,
          (%Equal.sym(Gc.Tree, Re.Tree.of(z), Me9.Put(j, k, sh, s, es), Me9.tree.of(k, t2, Me9.Put(j, k, sh, s, es), has)) : RnQTz.Tried(own9, x, h, _, r); set.of(own9, x, fine, j, ok, ds, f, p, s, k, uw, sh, es, sees, good, kept, q1, big))))

def SeQTz.call(own9, x, fine, j, ok, ds, f, p, s, k, uw, sh, es, t, o, ew, en, lt, kept, split):
  (sees, (len, (deep, (_, (ev, (ist, tree)))))) = o
  at(own9, Jb.J.q(j), x, fine, j, ok, ds, f, p, s, k, uw, sh, es, t, sees, (deep, (K.lt.le(Jb.J.i(j), W.Size(k), lt), len)), ev, ist, tree, ew, en, lt, kept, split, {==})
