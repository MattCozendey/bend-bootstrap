# tree_call.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./own_rt_kit.bend as RkQ0
import ./own_tree_kit.bend as TkQ0
import ../../../../../Compiler/Select/proofs/walk_fast.bend as Fa
import ../../../../../Compiler/Select/proofs/tree_job.bend as Jb
import ../../../../../Compiler/Select/proofs/own/tree_job.bend as JbQ
import ../../../../../Compiler/Select/proofs/tree_call.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/tree_num.bend as Tn
import ../../../../../Shared/proofs/sums.bend as U
import ../../../../../Compiler/Select/proofs/walk_val.bend as W
import ./own_tree_hop.bend as ThQ0
import ./own_tree_down.bend as TdQ0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/rt_kit.bend as RkQ
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/tree_hop.bend as Th
import ../../../../../Compiler/Select/proofs/own/tree_hop.bend as ThQ
import ../../../../../Compiler/Select/proofs/tree_kit.bend as Tk
import ../../../../../Compiler/Select/proofs/tree_up.bend as Tup
import ./own_tree_set.bend as SeQ0
import ../../../../../Compiler/Select/proofs/own/tree_call.bend as Me0
import ../../../../../Shared/proofs/kit.bend as K
import ./plain_tree_call.bend as Me90
import ../../../../../Compiler/Select/proofs/own/walk_runs.bend as RnQ
import ./own_sim_spec.bend as SsQ0
import ./own_walk_row.bend as RwQ0
import ./plain_arr_shape.bend as Ash0
import ./own_walk_runs.bend as RnQ0
import ./plain_arr_set.bend as As20
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_copy.bend as Ac
import ../../../../../Compiler/Runtime/proofs/arr_new.bend as An2
import ../../../../../Compiler/Runtime/proofs/arr_set.bend as As2
import ../../../../../Compiler/Select/proofs/own/sim_node.bend as NdQ
import ../../../../../Compiler/Select/proofs/walk_row.bend as Rw
import ../../../../../Compiler/Select/proofs/sim_funs.bend as Sd
import ../../../../../Compiler/Select/proofs/walk_test.bend as Wx
import ./plain_sim_run.bend as Sr0
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Shared/leaf.bend as Lf
import ../../../../../Compiler/Select/proofs/tree_set.bend as Se
import ../../../../../Compiler/Select/proofs/walk_tree.bend as Wt

def args(+own9: Ow.Own, +x: Ss.Fix, +j: Jb.Job, +ok: JbQ.Ok(own9, x, j), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +ew: {Jb.J.w(j) == Nt.Wd.arr{p, s, k, uw} : Nt.Wd}) ->
  {Gv9.State.exps(own9, SsQ.Here.state(own9, Jb.J.h(j)), [Rt.L(0n), Sl.Exp.num(Rt.L(2n)), Rt.L(3n)], Jb.Args(j)) == Some{Me9.Get(j, p, s, k, uw)} : Maybe<&2, List<&2, Nt.Wd>>}:
  +h = Jb.J.h(j)
  +ls = Jb.Args(j)
  +i = Jb.J.i(j)
  +fi = {JbQ.ok.fi(own9, x, j, ok) : W.Fits(i)}
  RkQ0.exps.con(own9, h, Rt.L(0n), [Sl.Exp.num(Rt.L(2n)), Rt.L(3n)], ls, Nt.Wd.arr{p, s, k, uw}, [Nt.Wd.num{i}, Jb.J.u(j)], (%ew : TkQ0.Exp.is(own9, h, Rt.L(0n), ls, _); TkQ0.loc(own9, h, 0n, ls, Jb.J.w(j), {==})),
    RkQ0.exps.con(own9, h, Sl.Exp.num(Rt.L(2n)), [Rt.L(3n)], ls, Nt.Wd.num{i}, [Jb.J.u(j)],
      RkQ0.exp.op(own9, h, Nt.Op.num{}, Rt.L(2n), Sl.Exp.any(), ls, Tn.Wn(i), Nt.Wd.none{}, Some{Nt.Wd.num{i}}, TkQ0.loc(own9, h, 2n, ls, Tn.Wn(i), {==}), RkQ0.exp.imm(own9, h, Nt.Wd.none{}, ls), Fa.num.run(U.U(i), i, fi, Fa.to.fits(i, fi))),
      RkQ0.exps.con(own9, h, Rt.L(3n), Nil{}, ls, Jb.J.u(j), Nil{}, TkQ0.loc(own9, h, 3n, ls, Jb.J.u(j), {==}), RkQ0.exps.nil(own9, h, ls))))

def some(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +j: Jb.Job, +ok: JbQ.Ok(own9, x, j), +q: Nat, +eq: {Jb.J.q(j) == 1n+q : Nat}, +one: Gc.Le(1n, Jb.J.e(j)), +z: Fl.Val, +fz: Tk.Fine(z), +e: {Jb.J.write(j) == Some{z} : Maybe<&2, Fl.Val>}, +m: Ss.Here, +live: SsQ.Here.live(own9, x, m), +after: SsQ.Here.after(own9, 0n, Jb.J.h(j), m), +a: Nat, +k: Nat, +holds: SsQ.Here.holds(own9, m, Re.Tree.of(z), Nt.Wd.arr{a, 0n, k, True{}})) ->
  JbQ.Want(own9, x, j, TkQ0.Run(own9, x, 1n+q, Me9.After(), Me9.Ls(j, Nt.Wd.arr{a, 0n, k, True{}}), m)):
  +w = {Nt.Wd.arr{a, 0n, k, True{}} : Nt.Wd}
  +ls = Me9.Ls(j, w)
  +h = Jb.J.h(j)
  +r = Tup.Path.room(Jb.J.ps(j))
  +room = {ShQ.room.after(own9, 0n, h, m, after, 8n, Jb.room.le(h, 8n, Jb.J.room(j), Me9.le.eight(Jb.J.e(j), r, one), JbQ.ok.room(own9, x, j, ok))) : Ss.Here.room(m, 8n)}
  TkQ0.one(own9, p => JbQ.Want(own9, x, j, p), x, 1n+q, False{}, Nt.Test.none{}, Rt.L(5n), Rt.Tree.split(6n), Me9.Next(), ls, m, w, TkQ0.loc(own9, m, 5n, ls, w, {==}), {==},
    Tk.res.same(p => JbQ.Want(own9, x, j, p), TkQ0.Run(own9, x, 1n+q, Me9.Next(), ls, m), TkQ0.Run(own9, x, 1n+q, Me9.Up(), ls, Th.Hop(m)), ThQ0.hop.run(own9, x, fine, m, live, room, 1n+q, Me9.Up(), ls),
      TkQ0.free.go(own9, p => JbQ.Want(own9, x, j, p), x, q, Rt.Rt.tree.up(), [Rt.L(5n), Rt.L(4n)], ls, Th.Hop(m), [w, Jb.J.p(j)], RkQ0.exps.two(own9, Th.Hop(m), Rt.L(5n), Rt.L(4n), ls, w, Jb.J.p(j), TkQ0.loc(own9, Th.Hop(m), 5n, ls, w, {==}), TkQ0.loc(own9, Th.Hop(m), 4n, ls, Jb.J.p(j), {==})),
        TdQ0.back(own9, x, fine, j, ok, Th.Hop(m), 8n, ThQ.hop.live(own9, x, fine, m, live, room), RkQ.after.join(own9, 0n, 8n, h, m, Th.Hop(m), after, ThQ.hop.after(own9, m)), Me9.le.room(Jb.J.e(j), r, one), z, fz, w, ThQ.hop.holds(own9, m, Re.Tree.of(z), w, holds), q,
          Me9.le.len(Jb.J.e(j), Tup.Path.len(Jb.J.ps(j)), q, one, (%eq : Jb.Steps(Jb.J.e(j), Tup.Path.len(Jb.J.ps(j)), _); JbQ.ok.steps(own9, x, j, ok))), e), {==})))

def none(+own9: Ow.Own, +x: Ss.Fix, +j: Jb.Job, +ok: JbQ.Ok(own9, x, j), +q: Nat, +eq: {Jb.J.q(j) == q : Nat}, split: SeQ0.Split(own9, x, j), +m: Ss.Here, +live: SsQ.Here.live(own9, x, m), +after: SsQ.Here.after(own9, 0n, Jb.J.h(j), m)) ->
  JbQ.Want(own9, x, j, TkQ0.Run(own9, x, q, Me9.After(), Me9.Ls(j, Nt.Wd.none{}), m)):
  +ls = Me9.Ls(j, Nt.Wd.none{})
  +o = Tup.Plug.maybe(Jb.J.ps(j), Jb.J.write(j))
  TkQ0.one(own9, p => JbQ.Want(own9, x, j, p), x, q, True{}, Nt.Test.none{}, Rt.L(5n), Rt.Tree.split(6n), Me9.Next(), ls, m, Nt.Wd.none{}, TkQ0.loc(own9, m, 5n, ls, Nt.Wd.none{}, {==}), {==},
    (%eq : JbQ.Want(own9, x, j, TkQ0.Run(own9, x, _, Rt.Tree.split(6n), ls, m));
      JbQ.finds.after(own9, x, 0n, Jb.J.room(j), Jb.J.room(j), Jb.J.h(j), m, o, TkQ0.Run(own9, x, Jb.J.q(j), Rt.Tree.split(6n), ls, m), after, K.le.refl(Jb.J.room(j)), split(m)(Me0.ok.at(own9, x, j, ok, m, live, after)))))

def tried(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +j: Jb.Job, +ok: JbQ.Ok(own9, x, j), +q: Nat, +eq: {Jb.J.q(j) == 1n+q : Nat}, +one: Gc.Le(1n, Jb.J.e(j)), +z: Fl.Val, +fz: Tk.Fine(z), +e: {Jb.J.write(j) == Some{z} : Maybe<&2, Fl.Val>}, split: SeQ0.Split(own9, x, j), +r: Nt.Res, t: RnQ.Tried(own9, x, Jb.J.h(j), Re.Tree.of(z), r)) ->
  JbQ.Want(own9, x, j, Me90.Then(own9, x, j, 1n+q, r)):
  match t:
    case Tuple{+m, Tuple{Tuple{live, after}, Inl{er}}}:
      %Equal.sym(Nt.Res, r, Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(own9, m)}, er) : JbQ.Want(own9, x, j, Me90.Then(own9, x, j, 1n+q, _))
      none(own9, x, j, ok, 1n+q, eq, split, m, live, after)
    case Tuple{+m, Tuple{Tuple{live, after}, Inr{Tuple{+a, Tuple{+k, Tuple{er, holds}}}}}}:
      %Equal.sym(Nt.Res, r, Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, SsQ.Here.state(own9, m)}, er) : JbQ.Want(own9, x, j, Me90.Then(own9, x, j, 1n+q, _))
      some(own9, x, fine, j, ok, q, eq, one, z, fz, e, m, live, after, a, k, holds)

def set.of(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +j: Jb.Job, +ok: JbQ.Ok(own9, x, j), +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, Jb.J.h(j), ds), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +sees: A.Dir.sees(ds, p, sh, es), +good: As2.Set.good(sh, k, Jb.J.i(j), s, es), +kept: Wx.Kept(Jb.J.y(j), Jb.J.u(j)), +q: Nat, +big: Gc.Le(1n+Ac.Steps(Ss.Fix.max(x)), q)) ->
  RnQ.Tried(own9, x, Jb.J.h(j), Me9.Put(j, k, sh, s, es), SsQ0.Helper.run(own9, x, q, Sl.Rt.array.set(), Me9.Get(j, p, s, k, uw), Jb.J.h(j))):
  +h = Jb.J.h(j)
  +y = Jb.J.y(j)
  +u = Jb.J.u(j)
  +i = Jb.J.i(j)
  +live = {JbQ.ok.live(own9, x, j, ok) : SsQ.Here.live(own9, x, h)}
  +hy = {JbQ.ok.y(own9, x, j, ok) : SsQ.Here.holds(own9, h, Re.Tree.of(y), u)}
  +st = SsQ.Here.state(own9, h)
  +more = {K.p2.snd(Ss.T(Fl.Val.is_data(y)), K.P2({Nt.Wd.is_data(u) == True{} : Bool}, Gc.Alt({A.Wd.is_scalar(u) == True{} : Bool}, Rw.Is.ptr(u))), kept) : K.P2({Nt.Wd.is_data(u) == True{} : Bool}, Gc.Alt({A.Wd.is_scalar(u) == True{} : Bool}, Rw.Is.ptr(u)))}
  +known = {RwQ0.known(own9, x, fine, h, live, y, u, K.p2.fst({Nt.Wd.is_data(u) == True{} : Bool}, Gc.Alt({A.Wd.is_scalar(u) == True{} : Bool}, Rw.Is.ptr(u)), more), hy, K.p2.snd({Nt.Wd.is_data(u) == True{} : Bool}, Gc.Alt({A.Wd.is_scalar(u) == True{} : Bool}, Rw.Is.ptr(u)), more)) : Ash0.Known(own9, st, u)}
  RnQ0.made.of(own9, x, fine, h, live, ds, f, y, u, hy, k, An2.Act.put{i, A.Els.tree(sh, k, s, es)}, SsQ0.Helper.run(own9, x, q, Sl.Rt.array.set(), Me9.Get(j, p, s, k, uw), h),
    As20.set.run(own9, q, p, s, k, uw, i, u, ds, sh, es, Ss.Fix.max(x), st, Nt.State.flat(st), Ss.Fix.fs(x), Sd.set.found(x), NdQ.flats.most(own9, x, h, ds, f), {==}, RnQ.max.now(own9, x, h, ds, f), RnQ.flat.now(own9, x, h, ds, f), good, sees, known, big))

def at(+own9: Ow.Own, q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +j: Jb.Job, +ok: JbQ.Ok(own9, x, j), +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, Jb.J.h(j), ds), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, +sees: A.Dir.sees(ds, p, sh, es), +good: As2.Set.good(sh, k, Jb.J.i(j), s, es), +ev: {Jb.J.v(j) == W.Tr.val(t) : Fl.Val}, +ist: Ss.T(W.Tr.is(k, t)), +tree: {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree},
  +ew: {Jb.J.w(j) == Nt.Wd.arr{p, s, k, uw} : Nt.Wd}, +en: {Jb.J.n(j) == W.Size(k) : Nat}, +lt: Tn.Lt(Jb.J.i(j), W.Size(k)), +kept: Wx.Kept(Jb.J.y(j), Jb.J.u(j)), split: SeQ0.Split(own9, x, j), +eq: {Jb.J.q(j) == q : Nat}) -> JbQ.Want(own9, x, j, TkQ0.Run(own9, x, q, Se.Set.code(), Jb.Args(j), Jb.J.h(j))):
  match q:
    case 0n:
      K.ff(JbQ.Want(own9, x, j, TkQ0.Run(own9, x, 0n, Se.Set.code(), Jb.Args(j), Jb.J.h(j))), L.lin([Jb.J.e(j), Ac.Steps(Ss.Fix.max(x))], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.C{0n}}], ((%eq : Jb.Big(x, Jb.J.e(j), _); JbQ.ok.big(own9, x, j, ok)), Unit{}), {==}))
    case 1n+(+q1):
      +i = Jb.J.i(j)
      +y = Jb.J.y(j)
      +h = Jb.J.h(j)
      +t2 = W.Tr.put(k, t, i, y)
      +z = W.Tr.val(t2)
      +has = {Me0.has.of(own9, x, j, ok, s, k, sh, es, t, ev, ist, tree, K.p2.fst(Ss.T(Fl.Val.is_data(y)), K.P2({Nt.Wd.is_data(Jb.J.u(j)) == True{} : Bool}, Gc.Alt({A.Wd.is_scalar(Jb.J.u(j)) == True{} : Bool}, Rw.Is.ptr(Jb.J.u(j)))), kept)) : Wt.Has(k, t2, Me9.Put(j, k, sh, s, es))}
      +r = SsQ0.Helper.run(own9, x, q1, Sl.Rt.array.set(), Me9.Get(j, p, s, k, uw), h)
      +big = {Me9.le.set(Jb.J.e(j), Ac.Steps(Ss.Fix.max(x)), q1, (%eq : Jb.Big(x, Jb.J.e(j), _); JbQ.ok.big(own9, x, j, ok))) : Gc.Le(1n+Ac.Steps(Ss.Fix.max(x)), q1)}
      Tk.res.same(a => JbQ.Want(own9, x, j, a), TkQ0.Run(own9, x, 1n+q1, Se.Set.code(), Jb.Args(j), h), Me90.Then(own9, x, j, 1n+q1, r),
        Sr0.run.call(own9, q1, Sl.Rt.array.set(), [Rt.L(0n), Sl.Exp.num(Rt.L(2n)), Rt.L(3n)], Me9.After(), Jb.Args(j), SsQ.Here.state(own9, h), Ss.Fix.fs(x), Me9.Get(j, p, s, k, uw), r, args(own9, x, j, ok, p, s, k, uw, ew), {==}),
        tried(own9, x, fine, j, ok, q1, eq, Me9.pos(Jb.J.e(j), Jb.J.n(j), i, JbQ.ok.fe(own9, x, j, ok), (%Equal.sym(Nat, Jb.J.n(j), W.Size(k), en) : Tn.Lt(i, _); lt)), z, Me9.fine.of(k, t2, Me9.Put(j, k, sh, s, es), has), Me9.put.is(j, k, t, ev, ist, en, lt), split, r,
          (%Equal.sym(Gc.Tree, Re.Tree.of(z), Me9.Put(j, k, sh, s, es), Me9.tree.of(k, t2, Me9.Put(j, k, sh, s, es), has)) : RnQ.Tried(own9, x, h, _, r); set.of(own9, x, fine, j, ok, ds, f, p, s, k, uw, sh, es, sees, good, kept, q1, big))))

def SeQ0.call(own9, x, fine, j, ok, ds, f, p, s, k, uw, sh, es, t, o, ew, en, lt, kept, split):
  (sees, (len, (deep, (_, (ev, (ist, tree)))))) = o
  at(own9, Jb.J.q(j), x, fine, j, ok, ds, f, p, s, k, uw, sh, es, t, sees, (deep, (K.lt.le(Jb.J.i(j), W.Size(k), lt), len)), ev, ist, tree, ew, en, lt, kept, split, {==})
