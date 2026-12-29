# selection: the call of Rt.array.set in Rt.tree.down does its work
# ================================================================

import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as U
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/impl.bend as Rt
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_els.bend as Ae
import ../../Runtime/proofs/arr_tree.bend as At
import ../../Runtime/proofs/arr_half.bend as Af
import ../../Runtime/proofs/arr_copy.bend as Ac
import ../../Runtime/proofs/arr_set.bend as As2
import ../../Runtime/proofs/arr_new.bend as An2
import ../../Runtime/proofs/arr_shape.bend as Ash
import ../../Runtime/proofs/arr_hold.bend as Ah
import ../../Runtime/proofs/arr_write.bend as Aw
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_pt.bend as Sp
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_atoms.bend as Sa
import ./sim_ctor.bend as Sc
import ./sim_node.bend as Nd
import ./sim_funs.bend as Sd
import ./rt_kit.bend as Rk
import ./walk_val.bend as W
import ./walk_flow.bend as Wf
import ./walk_tree.bend as Wt
import ./walk_test.bend as Wx
import ./walk_fast.bend as Fa
import ./walk_runs.bend as Rn
import ./walk_row.bend as Rw
import ./tree_spec.bend as Ts
import ./tree_num.bend as Tn
import ./tree_flow.bend as Tf
import ./tree_view.bend as Tv
import ./tree_look.bend as Lk
import ./tree_kit.bend as Tk
import ./tree_run.bend as Tu
import ./tree_at.bend as Ta
import ./tree_hop.bend as Th
import ./tree_up.bend as Tup
import ./tree_job.bend as Jb
import ./tree_set.bend as Se
import ./tree_down.bend as Td

def pos(e: Nat, +n: Nat, +i: Nat, f: {N.fits(e, n) == True{} : Bool}, +lt: Tn.Lt(i, n)) -> Gc.Le(1n, e):
  match e:
    case 0n:
      K.lt.zero(Gc.Le(1n, 0n), i, (%Tu.fits.zero(n, f) : {Nat.is_lt(i, _) == True{} : Bool}; lt))
    case 1n+(+p):
      L.lin([p], L.C{1n}, L.P{L.C{1n}, L.V{0n}}, Nil{}, Unit{}, {==})

def Get(+j: Jb.Job, +p: Nat, +s: Nat, +k: Nat, +uw: Bool) -> List<&2, Nt.Wd>:
  [Nt.Wd.arr{p, s, k, uw}, Nt.Wd.num{Jb.J.i(j)}, Jb.J.u(j)]

def args(+x: Ss.Fix, +j: Jb.Job, +ok: Jb.Ok(x, j), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +ew: {Jb.J.w(j) == Nt.Wd.arr{p, s, k, uw} : Nt.Wd}) ->
  {Nt.State.exps(Ss.Here.state(Jb.J.h(j)), [Rt.L(0n), Sl.Exp.num(Rt.L(2n)), Rt.L(3n)], Jb.Args(j)) == Some{Get(j, p, s, k, uw)} : Maybe<&2, List<&2, Nt.Wd>>}:
  +h = Jb.J.h(j)
  +ls = Jb.Args(j)
  +i = Jb.J.i(j)
  +fi = {Jb.ok.fi(x, j, ok) : W.Fits(i)}
  Rk.exps.con(h, Rt.L(0n), [Sl.Exp.num(Rt.L(2n)), Rt.L(3n)], ls, Nt.Wd.arr{p, s, k, uw}, [Nt.Wd.num{i}, Jb.J.u(j)], (%ew : Tk.Exp.is(h, Rt.L(0n), ls, _); Tk.loc(h, 0n, ls, Jb.J.w(j), {==})),
    Rk.exps.con(h, Sl.Exp.num(Rt.L(2n)), [Rt.L(3n)], ls, Nt.Wd.num{i}, [Jb.J.u(j)],
      Rk.exp.op(h, Nt.Op.num{}, Rt.L(2n), Sl.Exp.any(), ls, Tn.Wn(i), Nt.Wd.none{}, Some{Nt.Wd.num{i}}, Tk.loc(h, 2n, ls, Tn.Wn(i), {==}), Rk.exp.imm(h, Nt.Wd.none{}, ls), Fa.num.run(U.U(i), i, fi, Fa.to.fits(i, fi))),
      Rk.exps.con(h, Rt.L(3n), Nil{}, ls, Jb.J.u(j), Nil{}, Tk.loc(h, 3n, ls, Jb.J.u(j), {==}), Rk.exps.nil(h, ls))))

def ok.at(+x: Ss.Fix, +j: Jb.Job, +ok: Jb.Ok(x, j), +k: Ss.Here, +live: Ss.Here.live(x, k), +after: Ss.Here.after(0n, Jb.J.h(j), k)) -> Jb.Ok(x, Jb.J.at(j, k)):
  +h = Jb.J.h(j)
  (live, (Sh.keep(0n, h, k, after, Re.Tree.of(Jb.J.v(j)), Jb.J.w(j), Jb.ok.v(x, j, ok)), (Sh.keep(0n, h, k, after, Re.Tree.of(Jb.J.y(j)), Jb.J.u(j), Jb.ok.y(x, j, ok)), (Sh.keep(0n, h, k, after, Tup.Path.tree(Jb.J.ps(j)), Jb.J.p(j), Jb.ok.p(x, j, ok)),
    (Jb.ok.fv(x, j, ok), (Jb.ok.fy(x, j, ok), (Jb.ok.fp(x, j, ok), (Jb.ok.fe(x, j, ok), (Jb.ok.fn(x, j, ok), (Jb.ok.fi(x, j, ok), (Jb.ok.steps(x, j, ok), (Jb.ok.big(x, j, ok), Sh.room.after(0n, h, k, after, Jb.J.room(j), Jb.ok.room(x, j, ok))))))))))))))

def Up() -> Nt.Ins:
  Rt.Go(Rt.Rt.tree.up(), [Rt.L(5n), Rt.L(4n)])

def Next() -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.hp(), Aw.Next.exp(), Up()}

def After() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(5n), Rt.Tree.split(6n), Next())

def Ls(+j: Jb.Job, +w: Nt.Wd) -> List<&2, Nt.Wd>:
  Nt.Wds.snoc(Jb.Args(j), w)

def le.room(+e: Nat, +r: Nat, +one: Gc.Le(1n, e)) -> Gc.Le(Nat.add(8n, r), Jb.Room(e, r)):
  L.lin([e, r], L.P{L.C{8n}, L.V{1n}}, L.P{L.C{5n}, L.P{L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}, L.V{1n}}}, [L.F{L.C{1n}, L.V{0n}}, L.F{L.C{1n}, L.V{0n}}, L.F{L.C{1n}, L.V{0n}}, L.F{L.C{1n}, L.V{0n}}], (one, (one, (one, (one, Unit{})))), {==})

def le.eight(+e: Nat, +r: Nat, +one: Gc.Le(1n, e)) -> Gc.Le(8n, Jb.Room(e, r)):
  L.lin([e, r], L.C{8n}, L.P{L.C{5n}, L.P{L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}, L.V{1n}}}, [L.F{L.C{1n}, L.V{0n}}, L.F{L.C{1n}, L.V{0n}}, L.F{L.C{1n}, L.V{0n}}, L.F{L.C{1n}, L.V{0n}}], (one, (one, (one, (one, Unit{})))), {==})

def le.len(+e: Nat, +l: Nat, +q: Nat, +one: Gc.Le(1n, e), +steps: Jb.Steps(e, l, 1n+q)) -> Gc.Le(l, q):
  L.lin([e, l, q], L.V{1n}, L.V{2n}, [L.F{L.C{1n}, L.V{0n}}, L.F{L.C{1n}, L.V{0n}}, L.F{L.P{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.P{L.C{2n}, L.V{2n}}}], (one, (one, (steps, Unit{}))), {==})

def le.set(+e: Nat, +m: Nat, +q: Nat, +big: Gc.Le(Nat.add(e, 2n+m), 1n+q)) -> Gc.Le(1n+m, q):
  L.lin([e, m, q], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.P{L.C{1n}, L.V{2n}}}], (big, Unit{}), {==})

# there is a new version, in the heap m
def some(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +q: Nat, +eq: {Jb.J.q(j) == 1n+q : Nat}, +one: Gc.Le(1n, Jb.J.e(j)), +z: Fl.Val, +fz: Tk.Fine(z), +e: {Jb.J.write(j) == Some{z} : Maybe<&2, Fl.Val>}, +m: Ss.Here, +live: Ss.Here.live(x, m), +after: Ss.Here.after(0n, Jb.J.h(j), m), +a: Nat, +k: Nat, +holds: Ss.Here.holds(m, Re.Tree.of(z), Nt.Wd.arr{a, 0n, k, True{}})) ->
  Jb.Want(x, j, Tk.Run(x, 1n+q, After(), Ls(j, Nt.Wd.arr{a, 0n, k, True{}}), m)):
  +w = {Nt.Wd.arr{a, 0n, k, True{}} : Nt.Wd}
  +ls = Ls(j, w)
  +h = Jb.J.h(j)
  +r = Tup.Path.room(Jb.J.ps(j))
  +room = {Sh.room.after(0n, h, m, after, 8n, Jb.room.le(h, 8n, Jb.J.room(j), le.eight(Jb.J.e(j), r, one), Jb.ok.room(x, j, ok))) : Ss.Here.room(m, 8n)}
  Tk.one(p => Jb.Want(x, j, p), x, 1n+q, False{}, Nt.Test.none{}, Rt.L(5n), Rt.Tree.split(6n), Next(), ls, m, w, Tk.loc(m, 5n, ls, w, {==}), {==},
    Tk.res.same(p => Jb.Want(x, j, p), Tk.Run(x, 1n+q, Next(), ls, m), Tk.Run(x, 1n+q, Up(), ls, Th.Hop(m)), Th.hop.run(x, fine, m, live, room, 1n+q, Up(), ls),
      Tk.go(p => Jb.Want(x, j, p), x, q, Rt.Rt.tree.up(), [Rt.L(5n), Rt.L(4n)], ls, Th.Hop(m), [w, Jb.J.p(j)], Rk.exps.two(Th.Hop(m), Rt.L(5n), Rt.L(4n), ls, w, Jb.J.p(j), Tk.loc(Th.Hop(m), 5n, ls, w, {==}), Tk.loc(Th.Hop(m), 4n, ls, Jb.J.p(j), {==})),
        Td.back(x, fine, j, ok, Th.Hop(m), 8n, Th.hop.live(x, fine, m, live, room), Rk.after.join(0n, 8n, h, m, Th.Hop(m), after, Th.hop.after(m)), le.room(Jb.J.e(j), r, one), z, fz, w, Th.hop.holds(m, Re.Tree.of(z), w, holds), q,
          le.len(Jb.J.e(j), Tup.Path.len(Jb.J.ps(j)), q, one, (%eq : Jb.Steps(Jb.J.e(j), Tup.Path.len(Jb.J.ps(j)), _); Jb.ok.steps(x, j, ok))), e))))

def none(+x: Ss.Fix, +j: Jb.Job, +ok: Jb.Ok(x, j), +q: Nat, +eq: {Jb.J.q(j) == q : Nat}, split: Se.Split(x, j), +m: Ss.Here, +live: Ss.Here.live(x, m), +after: Ss.Here.after(0n, Jb.J.h(j), m)) ->
  Jb.Want(x, j, Tk.Run(x, q, After(), Ls(j, Nt.Wd.none{}), m)):
  +ls = Ls(j, Nt.Wd.none{})
  +o = Tup.Plug.maybe(Jb.J.ps(j), Jb.J.write(j))
  Tk.one(p => Jb.Want(x, j, p), x, q, True{}, Nt.Test.none{}, Rt.L(5n), Rt.Tree.split(6n), Next(), ls, m, Nt.Wd.none{}, Tk.loc(m, 5n, ls, Nt.Wd.none{}, {==}), {==},
    (%eq : Jb.Want(x, j, Tk.Run(x, _, Rt.Tree.split(6n), ls, m));
      Jb.finds.after(x, 0n, Jb.J.room(j), Jb.J.room(j), Jb.J.h(j), m, o, Tk.Run(x, Jb.J.q(j), Rt.Tree.split(6n), ls, m), after, K.le.refl(Jb.J.room(j)), split(m)(ok.at(x, j, ok, m, live, after)))))

def Then(+x: Ss.Fix, +j: Jb.Job, +q: Nat, +r: Nt.Res) -> Nt.Res:
  Nt.Res.then(r, w => s => Nt.Ins.run(q, After(), Ls(j, w), s, Ss.Fix.fs(x)))

def tried(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +q: Nat, +eq: {Jb.J.q(j) == 1n+q : Nat}, +one: Gc.Le(1n, Jb.J.e(j)), +z: Fl.Val, +fz: Tk.Fine(z), +e: {Jb.J.write(j) == Some{z} : Maybe<&2, Fl.Val>}, split: Se.Split(x, j), +r: Nt.Res, t: Rn.Tried(x, Jb.J.h(j), Re.Tree.of(z), r)) ->
  Jb.Want(x, j, Then(x, j, 1n+q, r)):
  match t:
    case Tuple{+m, Tuple{Tuple{live, after}, Inl{er}}}:
      %Equal.sym(Nt.Res, r, Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(m)}, er) : Jb.Want(x, j, Then(x, j, 1n+q, _))
      none(x, j, ok, 1n+q, eq, split, m, live, after)
    case Tuple{+m, Tuple{Tuple{live, after}, Inr{Tuple{+a, Tuple{+k, Tuple{er, holds}}}}}}:
      %Equal.sym(Nt.Res, r, Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, Ss.Here.state(m)}, er) : Jb.Want(x, j, Then(x, j, 1n+q, _))
      some(x, fine, j, ok, q, eq, one, z, fz, e, m, live, after, a, k, holds)

def Put(+j: Jb.Job, +k: Nat, +sh: A.Sh, +s: Nat, +es: List<&2, A.Row()>) -> Gc.Tree:
  At.Tree.put(k, Jb.J.i(j), Re.Tree.of(Jb.J.y(j)), A.Els.tree(sh, k, s, es))

def fine.of(+k: Nat, +t: Lf.Leaf<Fl.Val>, +z: Gc.Tree, g: Wt.Has(k, t, z)) -> Tk.Fine(W.Tr.val(t)):
  match g:
    case Tuple{_, Tuple{good, _}}:
      (W.val.term(t), good)

def tree.of(+k: Nat, +t: Lf.Leaf<Fl.Val>, +z: Gc.Tree, g: Wt.Has(k, t, z)) -> {Re.Tree.of(W.Tr.val(t)) == z : Gc.Tree}:
  match g:
    case Tuple{_, Tuple{_, e}}:
      e

def put.is(+j: Jb.Job, +k: Nat, +t: Lf.Leaf<Fl.Val>, +ev: {Jb.J.v(j) == W.Tr.val(t) : Fl.Val}, +ist: Ss.T(W.Tr.is(k, t)), +en: {Jb.J.n(j) == W.Size(k) : Nat}, +lt: Tn.Lt(Jb.J.i(j), W.Size(k))) -> {Jb.J.write(j) == Some{W.Tr.val(W.Tr.put(k, t, Jb.J.i(j), Jb.J.y(j)))} : Maybe<&2, Fl.Val>}:
  +o = {Some{W.Tr.val(W.Tr.put(k, t, Jb.J.i(j), Jb.J.y(j)))} : Maybe<&2, Fl.Val>}
  %Equal.sym(Fl.Val, Jb.J.v(j), W.Tr.val(t), ev) : {Fl.Val.write(_, Jb.J.n(j), Jb.J.i(j), Jb.J.y(j)) == o : Maybe<&2, Fl.Val>}
  %Equal.sym(Nat, Jb.J.n(j), W.Size(k), en) : {Fl.Val.write(W.Tr.val(t), _, Jb.J.i(j), Jb.J.y(j)) == o : Maybe<&2, Fl.Val>}
  Lk.put.hit(k, t, ist, Jb.J.i(j), Jb.J.y(j), lt)

def has.of(+x: Ss.Fix, +j: Jb.Job, +ok: Jb.Ok(x, j), +s: Nat, +k: Nat, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, +ev: {Jb.J.v(j) == W.Tr.val(t) : Fl.Val}, +ist: Ss.T(W.Tr.is(k, t)), +tree: {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree}, +data: Ss.T(Fl.Val.is_data(Jb.J.y(j)))) -> Wt.Has(k, W.Tr.put(k, t, Jb.J.i(j), Jb.J.y(j)), Put(j, k, sh, s, es)):
  +y = Jb.J.y(j)
  +v = Jb.J.v(j)
  +gv = {K.p2.snd(Ss.T(Fl.Val.is_term(v)), Ss.T(Re.Val.is_good(v, Re.Place.value{})), Jb.ok.fv(x, j, ok)) : Ss.T(Re.Val.is_good(v, Re.Place.value{}))}
  +fy = {Jb.ok.fy(x, j, ok) : Tk.Fine(y)}
  Wt.put.has(k, t, Jb.J.i(j), y, Re.Tree.of(y), sh, s, es, (ist, ((%ev : Ss.T(Re.Val.is_good(_, Re.Place.value{})); gv), tree)),
    Wt.leaf.has(y, Re.Tree.of(y), K.p2.fst(Ss.T(Fl.Val.is_term(y)), Ss.T(Re.Val.is_good(y, Re.Place.value{})), fy), data, K.p2.snd(Ss.T(Fl.Val.is_term(y)), Ss.T(Re.Val.is_good(y, Re.Place.value{})), fy), {==}))

def set.of(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, Jb.J.h(j), ds), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +sees: A.Dir.sees(ds, p, sh, es), +good: As2.Set.good(sh, k, Jb.J.i(j), s, es), +kept: Wx.Kept(Jb.J.y(j), Jb.J.u(j)), +q: Nat, +big: Gc.Le(1n+Ac.Steps(Ss.Fix.max(x)), q)) ->
  Rn.Tried(x, Jb.J.h(j), Put(j, k, sh, s, es), Ss.Helper.run(x, q, Sl.Rt.array.set(), Get(j, p, s, k, uw), Jb.J.h(j))):
  +h = Jb.J.h(j)
  +y = Jb.J.y(j)
  +u = Jb.J.u(j)
  +i = Jb.J.i(j)
  +live = {Jb.ok.live(x, j, ok) : Ss.Here.live(x, h)}
  +hy = {Jb.ok.y(x, j, ok) : Ss.Here.holds(h, Re.Tree.of(y), u)}
  +st = Ss.Here.state(h)
  +more = {K.p2.snd(Ss.T(Fl.Val.is_data(y)), K.P2({Nt.Wd.is_data(u) == True{} : Bool}, Gc.Alt({A.Wd.is_scalar(u) == True{} : Bool}, Rw.Is.ptr(u))), kept) : K.P2({Nt.Wd.is_data(u) == True{} : Bool}, Gc.Alt({A.Wd.is_scalar(u) == True{} : Bool}, Rw.Is.ptr(u)))}
  +known = {Rw.known(x, fine, h, live, y, u, K.p2.fst({Nt.Wd.is_data(u) == True{} : Bool}, Gc.Alt({A.Wd.is_scalar(u) == True{} : Bool}, Rw.Is.ptr(u)), more), hy, K.p2.snd({Nt.Wd.is_data(u) == True{} : Bool}, Gc.Alt({A.Wd.is_scalar(u) == True{} : Bool}, Rw.Is.ptr(u)), more)) : Ash.Known(st, u)}
  Rn.made.of(x, fine, h, live, ds, f, y, u, hy, k, An2.Act.put{i, A.Els.tree(sh, k, s, es)}, Ss.Helper.run(x, q, Sl.Rt.array.set(), Get(j, p, s, k, uw), h),
    As2.set.run(q, p, s, k, uw, i, u, ds, sh, es, Ss.Fix.max(x), st, Nt.State.flat(st), Ss.Fix.fs(x), Sd.set.found(x), Nd.flats.most(x, h, ds, f), {==}, Rn.max.now(x, h, ds, f), Rn.flat.now(x, h, ds, f), good, sees, known, big))

def at(q: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +j: Jb.Job, +ok: Jb.Ok(x, j), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, Jb.J.h(j), ds), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, +sees: A.Dir.sees(ds, p, sh, es), +good: As2.Set.good(sh, k, Jb.J.i(j), s, es), +ev: {Jb.J.v(j) == W.Tr.val(t) : Fl.Val}, +ist: Ss.T(W.Tr.is(k, t)), +tree: {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree},
  +ew: {Jb.J.w(j) == Nt.Wd.arr{p, s, k, uw} : Nt.Wd}, +en: {Jb.J.n(j) == W.Size(k) : Nat}, +lt: Tn.Lt(Jb.J.i(j), W.Size(k)), +kept: Wx.Kept(Jb.J.y(j), Jb.J.u(j)), split: Se.Split(x, j), +eq: {Jb.J.q(j) == q : Nat}) -> Jb.Want(x, j, Tk.Run(x, q, Se.Set.code(), Jb.Args(j), Jb.J.h(j))):
  match q:
    case 0n:
      K.ff(Jb.Want(x, j, Tk.Run(x, 0n, Se.Set.code(), Jb.Args(j), Jb.J.h(j))), L.lin([Jb.J.e(j), Ac.Steps(Ss.Fix.max(x))], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.C{0n}}], ((%eq : Jb.Big(x, Jb.J.e(j), _); Jb.ok.big(x, j, ok)), Unit{}), {==}))
    case 1n+(+q1):
      +i = Jb.J.i(j)
      +y = Jb.J.y(j)
      +h = Jb.J.h(j)
      +t2 = W.Tr.put(k, t, i, y)
      +z = W.Tr.val(t2)
      +has = {has.of(x, j, ok, s, k, sh, es, t, ev, ist, tree, K.p2.fst(Ss.T(Fl.Val.is_data(y)), K.P2({Nt.Wd.is_data(Jb.J.u(j)) == True{} : Bool}, Gc.Alt({A.Wd.is_scalar(Jb.J.u(j)) == True{} : Bool}, Rw.Is.ptr(Jb.J.u(j)))), kept)) : Wt.Has(k, t2, Put(j, k, sh, s, es))}
      +r = Ss.Helper.run(x, q1, Sl.Rt.array.set(), Get(j, p, s, k, uw), h)
      +big = {le.set(Jb.J.e(j), Ac.Steps(Ss.Fix.max(x)), q1, (%eq : Jb.Big(x, Jb.J.e(j), _); Jb.ok.big(x, j, ok))) : Gc.Le(1n+Ac.Steps(Ss.Fix.max(x)), q1)}
      Tk.res.same(a => Jb.Want(x, j, a), Tk.Run(x, 1n+q1, Se.Set.code(), Jb.Args(j), h), Then(x, j, 1n+q1, r),
        Sr.run.call(q1, Sl.Rt.array.set(), [Rt.L(0n), Sl.Exp.num(Rt.L(2n)), Rt.L(3n)], After(), Jb.Args(j), Ss.Here.state(h), Ss.Fix.fs(x), Get(j, p, s, k, uw), r, args(x, j, ok, p, s, k, uw, ew), {==}),
        tried(x, fine, j, ok, q1, eq, pos(Jb.J.e(j), Jb.J.n(j), i, Jb.ok.fe(x, j, ok), (%Equal.sym(Nat, Jb.J.n(j), W.Size(k), en) : Tn.Lt(i, _); lt)), z, fine.of(k, t2, Put(j, k, sh, s, es), has), put.is(j, k, t, ev, ist, en, lt), split, r,
          (%Equal.sym(Gc.Tree, Re.Tree.of(z), Put(j, k, sh, s, es), tree.of(k, t2, Put(j, k, sh, s, es), has)) : Rn.Tried(x, h, _, r); set.of(x, fine, j, ok, ds, f, p, s, k, uw, sh, es, sees, good, kept, q1, big))))

def Se.call(x, fine, j, ok, ds, f, p, s, k, uw, sh, es, t, o, ew, en, lt, kept, split):
  (sees, (len, (deep, (_, (ev, (ist, tree)))))) = o
  at(Jb.J.q(j), x, fine, j, ok, ds, f, p, s, k, uw, sh, es, t, sees, (deep, (K.lt.le(Jb.J.i(j), W.Size(k), lt), len)), ev, ist, tree, ew, en, lt, kept, split, {==})
