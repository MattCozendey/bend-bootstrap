# tree_put.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./own_sim_spec.bend as SsQ0
import ./own_tree_job.bend as JbQ0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/tree_job.bend as Jb
import ../../../../../Compiler/Select/proofs/own/tree_job.bend as JbQ
import ../../../../../Compiler/Select/proofs/tree_put.bend as Me9
import ../../../../../Shared/proofs/nums.bend as Nms
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/tree_num.bend as Tn
import ../../../../../Compiler/Select/proofs/own/tree_spec.bend as TsQ
import ../../../../../Compiler/Select/proofs/tree_up.bend as Tup
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./own_tree_kit.bend as TkQ0
import ../../../../../Compiler/Runtime/proofs/arr_write.bend as Aw
import ../../../../../Shared/proofs/sums.bend as U
import ../../../../../Compiler/Select/proofs/walk_val.bend as W
import ./plain_arr_write.bend as Aw0
import ../../../../../Compiler/Select/impl.bend as Sl
import ./own_tree_hop.bend as ThQ0
import ../../../../../Compiler/Select/proofs/own/tree_put.bend as Me0
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/tree_hop.bend as Th
import ../../../../../Compiler/Select/proofs/own/tree_hop.bend as ThQ
import ../../../../../Compiler/Select/proofs/tree_kit.bend as Tk
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Select/proofs/own/sim_node.bend as NdQ
import ../../../../../Compiler/Select/proofs/own/sim_flat.bend as SfQ
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./own_walk_row.bend as RwQ0
import ../../../../../Compiler/Select/proofs/own/walk_fast.bend as FaQ
import ../../../../../Shared/leaf.bend as Lf
import ../../../../../Compiler/Select/proofs/sim_make.bend as Sm
import ../../../../../Compiler/Select/proofs/walk_tree.bend as Wt
import ./plain_arr_shape.bend as Ash0
import ../../../../../Compiler/Select/proofs/walk_test.bend as Wx
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./plain_sim_run.bend as Sr0
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../../Compiler/Select/proofs/walk_fast.bend as Fa
import ../../../../../Compiler/Select/proofs/tree_look.bend as Lk
import ../../../../../Compiler/Select/proofs/own/walk_runs.bend as RnQ
import ../../../../../Compiler/Select/proofs/walk_flow.bend as Wf
import ./own_tree_run.bend as TuQ0
import ../../../../../Compiler/Runtime/proofs/arr_els.bend as Ae
import ../../../../../Compiler/Select/proofs/tree_at.bend as Ta
import ../../../../../Compiler/Select/proofs/tree_run.bend as Tu
import ../../../../../Compiler/Select/proofs/tree_view.bend as Tv
import ../../../../../Compiler/Select/proofs/own/tree_view.bend as TvQ
import ./own_tree_spec.bend as TsQ0
import ../../../../../Shared/proofs/double.bend as Dou
import ../../../../../Compiler/Select/proofs/sim_node.bend as Nd
import ../../../../../Compiler/Select/proofs/own/rt_list.bend as RlQ
import ../../../../../Compiler/Select/proofs/tree_spec.bend as Ts

def down(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +n: Nat, +i: Nat, +y: Fl.Val, +u: Nt.Wd, +q: Nat, +ok: JbQ.Ok(own9, x, Me9.Job(h, v, w, n, i, y, u, q))) ->
  TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(v, n, i, y), SsQ0.Helper.run(own9, x, q, Rt.Rt.tree.down(), [w, Tn.Wn(n), Tn.Wn(i), u, Nt.Wd.nil{}], h)):
  +o = Fl.Val.write(v, n, i, y)
  +r = SsQ0.Helper.run(own9, x, q, Rt.Rt.tree.down(), [w, Tn.Wn(n), Tn.Wn(i), u, Nt.Wd.nil{}], h)
  %Jb.plug.nil(o) : TsQ.Finds(own9, x, Me9.Room(), h, _, r)
  JbQ.finds.after(own9, x, 0n, Nms.n133(), Me9.Room(), h, h, Tup.Plug.maybe(Nil{}, o), r, ShQ.after.refl(own9, h), {==}, JbQ0.down(own9, x, fine, Me9.Job(h, v, w, n, i, y, u, q), ok))

def long.args(+own9: Ow.Own, h: Ss.Here, +w: Nt.Wd, +n: Nat, +i: Nat, +u: Nt.Wd) -> {Gv9.State.exps(own9, SsQ.Here.state(own9, h), [Rt.L(0n), Rt.L(1n), Rt.L(3n), Rt.L(2n), Rt.W(Nt.Wd.nil{})], Me9.Args(w, Tn.Wn(n), i, u)) == Some{[w, Tn.Wn(n), Tn.Wn(i), u, Nt.Wd.nil{}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

def long(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +n: Nat, +i: Nat, +y: Fl.Val, +u: Nt.Wd, +q: Nat, +ok: JbQ.Ok(own9, x, Me9.Job(h, v, w, n, i, y, u, q))) ->
  TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(v, n, i, y), TkQ0.Run(own9, x, 1n+q, Me9.Long.code(), Me9.Args(w, Tn.Wn(n), i, u), h)):
  TkQ0.free.go(own9, r => TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(v, n, i, y), r), x, q, Rt.Rt.tree.down(), [Rt.L(0n), Rt.L(1n), Rt.L(3n), Rt.L(2n), Rt.W(Nt.Wd.nil{})], Me9.Args(w, Tn.Wn(n), i, u), h, [w, Tn.Wn(n), Tn.Wn(i), u, Nt.Wd.nil{}],
    long.args(own9, h, w, n, i, u), down(own9, x, fine, h, v, w, n, i, y, u, q, ok), {==})

def down.flat(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +v: Fl.Val, +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +i: Nat, +y: Fl.Val, +u: Nt.Wd, +q: Nat, +ok: JbQ.Ok(own9, x, Me9.Job(h, v, Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q))) ->
  TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(v, W.Size(k), i, y), SsQ0.Helper.run(own9, x, q, Rt.Rt.tree.down(), [Nt.Wd.arr{p, s, k, uw}, Aw.Cnt(Nt.Wd.arr{p, s, k, uw}), Tn.Wn(i), u, Nt.Wd.nil{}], h)):
  %Equal.sym(Nt.Wd, Aw.Cnt(Nt.Wd.arr{p, s, k, uw}), Tn.Wn(W.Size(k)), Me9.cnt.is(U.U(W.Size(k)))) : TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(v, W.Size(k), i, y), SsQ0.Helper.run(own9, x, q, Rt.Rt.tree.down(), [Nt.Wd.arr{p, s, k, uw}, _, Tn.Wn(i), u, Nt.Wd.nil{}], h))
  down(own9, x, fine, h, v, Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q, ok)

def old(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +v: Fl.Val, +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +aa: Nt.Wd, +i: Nat, +y: Fl.Val, +u: Nt.Wd, +q: Nat, +ok: JbQ.Ok(own9, x, Me9.Job(h, v, Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q))) ->
  TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(v, W.Size(k), i, y), TkQ0.Run(own9, x, 1n+q, Aw.Old.code(), Me9.Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), h)):
  +w = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}
  TkQ0.free.go(own9, r => TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(v, W.Size(k), i, y), r), x, q, Rt.Rt.tree.down(), [Rt.L(0n), Sl.Exp.count(Rt.L(0n)), Rt.L(3n), Rt.L(2n), Rt.W(Nt.Wd.nil{})], Me9.Args(w, aa, i, u), h, [w, Aw.Cnt(w), Tn.Wn(i), u, Nt.Wd.nil{}],
    Aw0.old.args(own9, SsQ.Here.state(own9, h), w, aa, Tn.Wn(i), u, Nil{}, Aw.cnt.arr(p, s, k, uw)), down.flat(own9, x, fine, h, v, p, s, k, uw, i, y, u, q, ok), {==})

def made.at(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +z: Fl.Val, +fz: Tk.Fine(z), +hw: Nt.Wd, +k: Ss.Here, +live: SsQ.Here.live(own9, x, k), +after: SsQ.Here.after(own9, 0n, h, k), +room: Ss.Here.room(h, 8n), +next: Aw0.Next.is(own9, SsQ.Here.state(own9, k), Nil{}, hw), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, k, Re.Tree.of(z), w)) ->
  TsQ.Finds(own9, x, Me9.Room(), h, Some{z}, Nt.Res.ret{w, Nt.State.set(SsQ.Here.state(own9, k), Nt.Reg.hp(), hw)}):
  +room2 = ShQ.room.after(own9, 0n, h, k, after, 8n, room)
  +e = {K.some.inj(Nt.Wd, Th.Next.wd(k), hw, (%ThQ0.next.of(own9, k, Nil{}, ThQ.hp.fits(own9, x, fine, k, live, room2)) : {_ == Some{hw} : Maybe<&2, Nt.Wd>}; next)) : {Th.Next.wd(k) == hw : Nt.Wd}}
  %e : TsQ.Finds(own9, x, Me9.Room(), h, Some{z}, Nt.Res.ret{w, Nt.State.set(SsQ.Here.state(own9, k), Nt.Reg.hp(), _)})
  %Equal.sym(Nt.State, Nt.State.set(SsQ.Here.state(own9, k), Nt.Reg.hp(), Th.Next.wd(k)), SsQ.Here.state(own9, Th.Hop(k)), ThQ.set.of(own9, k)) : TsQ.Finds(own9, x, Me9.Room(), h, Some{z}, Nt.Res.ret{w, _})
  (fz, (w, (Th.Hop(k), ({==}, (ThQ.hop.live(own9, x, fine, k, live, room2), (Me0.hop.after(own9, h, k, after), ThQ.hop.holds(own9, k, Re.Tree.of(z), w, holds)))))))

def made(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +room: Ss.Here.room(h, 8n), +z: Fl.Val, +fz: Tk.Fine(z), +hw: Nt.Wd, +t: Nt.State, +xs: List<&2, A.Blk>, +a: Nat, +k: Nat, +next: Aw0.Next.is(own9, t, Nil{}, hw), +arr: A.Arr(xs, a, 0n, k, Re.Tree.of(z)), g: SfQ.After(own9, x, h, t, xs)) ->
  TsQ.Finds(own9, x, Me9.Room(), h, Some{z}, Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, Nt.State.set(t, Nt.Reg.hp(), hw)}):
  match g:
    case Tuple{+m, Tuple{+et, Tuple{live, Tuple{after, dir}}}}:
      %Equal.sym(Nt.State, t, SsQ.Here.state(own9, m), et) : TsQ.Finds(own9, x, Me9.Room(), h, Some{z}, Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, Nt.State.set(_, Nt.Reg.hp(), hw)})
      made.at(own9, x, fine, h, z, fz, hw, m, live, after, room, (%et : Aw0.Next.is(own9, _, Nil{}, hw); next), Nt.Wd.arr{a, 0n, k, True{}}, NdQ.arr.holds(own9, m, Re.Tree.of(z), xs, a, 0n, k, True{}, dir, arr))

def out(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, 8n), +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, h, ds), +z: Fl.Val, +fz: Tk.Fine(z), +q: Nat, +w: Nt.Wd, +aa: Nt.Wd, +i: Nat, +u: Nt.Wd, +k: Nat, +r: Nt.Res, +hw: Nt.Wd, +tz: Gc.Tree, +ez: {Re.Tree.of(z) == tz : Gc.Tree},
  +long: TsQ.Finds(own9, x, Me9.Room(), h, Some{z}, SsQ0.Helper.run(own9, x, q, Rt.Rt.tree.down(), [w, Aw.Cnt(w), Tn.Wn(i), u, Nt.Wd.nil{}], h)), o: Aw0.Out(own9, Aw.Case{q, w, aa, Tn.Wn(i), u, SsQ.Here.state(own9, h), Ss.Fix.fs(x), ds, Ss.Fix.max(x), k, tz, hw}, r)) -> TsQ.Finds(own9, x, Me9.Room(), h, Some{z}, r):
  match o:
    case Inl{e}:
      Tk.res.same(p => TsQ.Finds(own9, x, Me9.Room(), h, Some{z}, p), r, SsQ0.Helper.run(own9, x, q, Rt.Rt.tree.down(), [w, Aw.Cnt(w), Tn.Wn(i), u, Nt.Wd.nil{}], h), e, long)
    case Inr{Tuple{+t, Tuple{+xs, Tuple{+a, Tuple{+e, Tuple{mv, Tuple{to, Tuple{more, Tuple{next, arr}}}}}}}}}:
      Tk.res.same(p => TsQ.Finds(own9, x, Me9.Room(), h, Some{z}, p), r, Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, Nt.State.set(t, Nt.Reg.hp(), hw)}, e,
        made(own9, x, fine, h, room, z, fz, hw, t, xs, a, k, next, (%Equal.sym(Gc.Tree, Re.Tree.of(z), tz, ez) : A.Arr(xs, a, 0n, k, _); arr), SfQ.goes(own9, x, fine, h, live, t, ds, xs, NdQ.flats.is(own9, x, h, ds, f), NdQ.flats.most(own9, x, h, ds, f), mv, to, more)))

def elem.has(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +y: Fl.Val, +u: Nt.Wd, +fy: Tk.Fine(y), +hy: SsQ.Here.holds(own9, h, Re.Tree.of(y), u), +s: {A.Wd.is_scalar(u) == True{} : Bool}) -> Wt.Has(0n, Lf.Leaf.one{y}, A.Leaf.tree(A.Row.tree(A.Sh.one(), [u]))):
  +term = {K.p2.fst(Ss.T(Fl.Val.is_term(y)), Ss.T(Re.Val.is_good(y, Re.Place.value{})), fy) : Ss.T(Fl.Val.is_term(y))}
  +good = {K.p2.snd(Ss.T(Fl.Val.is_term(y)), Ss.T(Re.Val.is_good(y, Re.Place.value{})), fy) : Ss.T(Re.Val.is_good(y, Re.Place.value{}))}
  Wt.leaf.has(y, A.Row.tree(A.Sh.one(), [u]), term, Me9.data.at(y, u, fy, Me9.scalar.data(u, s), FaQ.has.word(own9, h, y, u, (good, hy))), good,
    RwQ0.tree.row(own9, x, fine, h, live, Re.Tree.of(y), Sm.tree.whole(y), u, hy, A.Sh.one(), [u], ({==}, (s, Unit{})), Inl{({==}, {==})}))

def scalar.here(+own9: Ow.Own, h: Ss.Here, +w: Nt.Wd, +nn: Nt.Wd, +ii: Nt.Wd, +u: Nt.Wd, +vs: Wx.Vs(u)) -> {Gv9.State.test(own9, SsQ.Here.state(own9, h), Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(2n), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), [w, nn, u, ii]) == Some{Bool.not(A.Wd.is_scalar(u))} : Maybe<&2, Bool>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      Ash0.scalar.test(own9, u, vs)

def write.code(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, 8n), +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, h, ds), +aa: Nt.Wd, +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +i: Nat, +u: Nt.Wd, +q: Nat, +z: Fl.Val, +fz: Tk.Fine(z),
  +ez: {Re.Tree.of(z) == Aw.Put.tree(k, i, u, sh, s, es) : Gc.Tree}, +long: TsQ.Finds(own9, x, Me9.Room(), h, Some{z}, SsQ0.Helper.run(own9, x, q, Rt.Rt.tree.down(), [Nt.Wd.arr{p, s, k, uw}, Aw.Cnt(Nt.Wd.arr{p, s, k, uw}), Tn.Wn(i), u, Nt.Wd.nil{}], h)),
  g: Hp.Ex(Nt.Res, r => Gc.And(D0.Does(own9, Aw.Write.code(), q, Me9.Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), SsQ.Here.state(own9, h), Ss.Fix.fs(x), r), Aw0.Out(own9, Aw.At(q, p, s, k, uw, aa, Tn.Wn(i), u, SsQ.Here.state(own9, h), Ss.Fix.fs(x), ds, Ss.Fix.max(x), sh, es, i, Th.Next.wd(h)), r)))) ->
  TsQ.Finds(own9, x, Me9.Room(), h, Some{z}, TkQ0.Run(own9, x, 1n+q, Aw.Write.code(), Me9.Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), h)):
  match g:
    case Tuple{+r, Tuple{does, o}}:
      +ls = Me9.Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u)
      Tk.res.same(r1 => TsQ.Finds(own9, x, Me9.Room(), h, Some{z}, r1), TkQ0.Run(own9, x, 1n+q, Aw.Write.code(), ls, h), r, D0.does.ok(own9, Aw.Write.code(), q, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x), r, does),
        out(own9, x, fine, h, live, room, ds, f, z, fz, q, Nt.Wd.arr{p, s, k, uw}, aa, i, u, k, r, Th.Next.wd(h), Aw.Put.tree(k, i, u, sh, s, es), ez, long, o))

def scalar.go(+own9: Ow.Own, b: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +v: Fl.Val, +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +aa: Nt.Wd, +i: Nat, +y: Fl.Val, +u: Nt.Wd, +q: Nat, +ok: JbQ.Ok(own9, x, Me9.Job(h, v, Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q)), +e: {A.Wd.is_scalar(u) == b : Bool},
  +t: {Gv9.State.test(own9, SsQ.Here.state(own9, h), Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(2n), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), Me9.Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u)) == Some{Bool.not(A.Wd.is_scalar(u))} : Maybe<&2, Bool>},
  go: {A.Wd.is_scalar(u) == True{} : Bool} -> TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(v, W.Size(k), i, y), TkQ0.Run(own9, x, 1n+q, Aw.Write.code(), Me9.Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), h))) -> TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(v, W.Size(k), i, y), TkQ0.Run(own9, x, 1n+q, Me9.Scalar.code(), Me9.Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), h)):
  match b:
    case True{}:
      Tk.res.same(r => TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(v, W.Size(k), i, y), r), TkQ0.Run(own9, x, 1n+q, Me9.Scalar.code(), Me9.Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), h), TkQ0.Run(own9, x, 1n+q, Aw.Write.code(), Me9.Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), h),
        Sr0.run.if(own9, 1n+q, False{}, Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(2n), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), Aw.Old.code(), Aw.Write.code(), Me9.Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), SsQ.Here.state(own9, h), Ss.Fix.fs(x), (%e : {Gv9.State.test(own9, SsQ.Here.state(own9, h), Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(2n), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), Me9.Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u)) == Some{Bool.not(_)} : Maybe<&2, Bool>}; t)), go(e))
    case False{}:
      Tk.res.same(r => TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(v, W.Size(k), i, y), r), TkQ0.Run(own9, x, 1n+q, Me9.Scalar.code(), Me9.Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), h), TkQ0.Run(own9, x, 1n+q, Aw.Old.code(), Me9.Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), h),
        Sr0.run.if(own9, 1n+q, True{}, Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(2n), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), Aw.Old.code(), Aw.Write.code(), Me9.Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), SsQ.Here.state(own9, h), Ss.Fix.fs(x), (%e : {Gv9.State.test(own9, SsQ.Here.state(own9, h), Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(2n), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), Me9.Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u)) == Some{Bool.not(_)} : Maybe<&2, Bool>}; t)), old(own9, x, fine, h, v, p, s, k, uw, aa, i, y, u, q, ok))

def scalar.if(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +v: Fl.Val, +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +aa: Nt.Wd, +i: Nat, +y: Fl.Val, +u: Nt.Wd, +q: Nat, +ok: JbQ.Ok(own9, x, Me9.Job(h, v, Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q)),
  go: {A.Wd.is_scalar(u) == True{} : Bool} -> TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(v, W.Size(k), i, y), TkQ0.Run(own9, x, 1n+q, Aw.Write.code(), Me9.Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), h))) -> TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(v, W.Size(k), i, y), TkQ0.Run(own9, x, 1n+q, Me9.Scalar.code(), Me9.Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), h)):
  scalar.go(own9, A.Wd.is_scalar(u), x, fine, h, v, p, s, k, uw, aa, i, y, u, q, ok, {==}, scalar.here(own9, h, Nt.Wd.arr{p, s, k, uw}, aa, Tn.Wn(i), u, Me0.word.vs(own9, h, y, u, JbQ.ok.fy(own9, x, Me9.Job(h, v, Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q), ok), JbQ.ok.y(own9, x, Me9.Job(h, v, Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q), ok))), go)

def flat.hit(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, h, ds), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, +aa: Nt.Wd, +i: Nat, +y: Fl.Val, +u: Nt.Wd, +q: Nat, +ok: JbQ.Ok(own9, x, Me9.Job(h, W.Tr.val(t), Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q)),
  +sees: A.Dir.sees(ds, p, sh, es), +len: Gc.Le(Nat.add(Nt.Flat.size(k), s), A.Els.len(es)), +deep: Gc.Le(k, Nt.Flat.depth()), +has: Wt.Has(k, t, A.Els.tree(sh, k, s, es)), +ist: Ss.T(W.Tr.is(k, t)), +lt: Tn.Lt(i, W.Size(k)), +su: {A.Wd.is_scalar(u) == True{} : Bool}) ->
  TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(W.Tr.val(t), W.Size(k), i, y), TkQ0.Run(own9, x, 1n+q, Aw.Write.code(), Me9.Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), h)):
  +j = Me9.Job(h, W.Tr.val(t), Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q)
  +live = {JbQ.ok.live(own9, x, j, ok) : SsQ.Here.live(own9, x, h)}
  +room = {Jb.room.le(h, 8n, Nms.n133(), {==}, JbQ.ok.room(own9, x, j, ok)) : Ss.Here.room(h, 8n)}
  +fi = {JbQ.ok.fi(own9, x, j, ok) : W.Fits(i)}
  +st = SsQ.Here.state(own9, h)
  +fl = Nt.State.flat(st)
  +now = {RnQ.flat.now(own9, x, h, ds, f) : A.Flat.is(fl, ds, Ss.Fix.max(x))}
  +t2 = W.Tr.put(k, t, i, y)
  +tz = Aw.Put.tree(k, i, u, sh, s, es)
  +has2 = {Wt.put.has(k, t, i, y, A.Row.tree(A.Sh.one(), [u]), sh, s, es, has, elem.has(own9, x, fine, h, live, y, u, JbQ.ok.fy(own9, x, j, ok), JbQ.ok.y(own9, x, j, ok), su)) : Wt.Has(k, t2, tz)}
  +e = {Lk.put.hit(k, t, ist, i, y, lt) : {Fl.Val.write(W.Tr.val(t), W.Size(k), i, y) == Some{W.Tr.val(t2)} : Maybe<&2, Fl.Val>}}
  +l1 = {K.lt.le(i, W.Size(k), lt) : Wf.Lt(i, W.Size(k))}
  +ls = Me9.Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u)
  +head = {(l1, (len, deep)) : Aw.Head(p, s, k, es, i)}
  +long = {(%e : TsQ.Finds(own9, x, Me9.Room(), h, _, SsQ0.Helper.run(own9, x, q, Rt.Rt.tree.down(), [Nt.Wd.arr{p, s, k, uw}, Aw.Cnt(Nt.Wd.arr{p, s, k, uw}), Tn.Wn(i), u, Nt.Wd.nil{}], h)); down.flat(own9, x, fine, h, W.Tr.val(t), p, s, k, uw, i, y, u, q, ok)) : TsQ.Finds(own9, x, Me9.Room(), h, Some{W.Tr.val(t2)}, SsQ0.Helper.run(own9, x, q, Rt.Rt.tree.down(), [Nt.Wd.arr{p, s, k, uw}, Aw.Cnt(Nt.Wd.arr{p, s, k, uw}), Tn.Wn(i), u, Nt.Wd.nil{}], h))}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.write(W.Tr.val(t), W.Size(k), i, y), Some{W.Tr.val(t2)}, e) : TsQ.Finds(own9, x, Me9.Room(), h, _, TkQ0.Run(own9, x, 1n+q, Aw.Write.code(), ls, h))
  write.code(own9, x, fine, h, live, room, ds, f, aa, p, s, k, uw, sh, es, i, u, q, W.Tr.val(t2), Me9.tr.fine(k, t2, tz, has2), Me9.tr.tree(k, t2, tz, has2), long,
    Aw0.write.run(own9, q, p, s, k, uw, aa, Tn.Wn(i), u, st, Ss.Fix.fs(x), ds, Ss.Fix.max(x), sh, es, i, Th.Next.wd(h),
      (ThQ0.next.of(own9, h, Nil{}, ThQ.hp.fits(own9, x, fine, h, live, room)), (Fa.num.run(U.U(i), i, fi, Fa.to.fits(i, fi)), (({==}, (su, Unit{})), (As.flat.cap(fl, ds, Ss.Fix.max(x), NdQ.flats.most(own9, x, h, ds, f), now), now)))), head, sees))

def set.run(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, h, ds), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, +aa: Nt.Wd, +i: Nat, +y: Fl.Val, +u: Nt.Wd, +q: Nat, +ok: JbQ.Ok(own9, x, Me9.Job(h, W.Tr.val(t), Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q)),
  +sees: A.Dir.sees(ds, p, sh, es), +len: Gc.Le(Nat.add(Nt.Flat.size(k), s), A.Els.len(es)), +deep: Gc.Le(k, Nt.Flat.depth()), +has: Wt.Has(k, t, A.Els.tree(sh, k, s, es)), +ist: Ss.T(W.Tr.is(k, t)), +lt: Tn.Lt(i, W.Size(k))) ->
  TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(W.Tr.val(t), W.Size(k), i, y), TkQ0.Run(own9, x, 1n+q, Rt.Tree.set(), Me9.Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), h)):
  scalar.if(own9, x, fine, h, W.Tr.val(t), p, s, k, uw, aa, i, y, u, q, ok, +su => flat.hit(own9, x, fine, h, ds, f, p, s, k, uw, sh, es, t, aa, i, y, u, q, ok, sees, len, deep, has, ist, lt, su))

def Goal(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +n: Nat, +i: Nat, +y: Fl.Val, +u: Nt.Wd, +q: Nat, +c: Nt.Ins) -> Data:
  TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(v, n, i, y), TkQ0.Run(own9, x, 1n+q, c, Me9.Args(w, Tn.Wn(n), i, u), h))

def loc0(+own9: Ow.Own, +h: Ss.Here, +w: Nt.Wd, +n: Nat, +i: Nat, +u: Nt.Wd) -> TkQ0.Exp.is(own9, h, Rt.L(0n), Me9.Args(w, Tn.Wn(n), i, u), w):
  TkQ0.loc(own9, h, 0n, Me9.Args(w, Tn.Wn(n), i, u), w, {==})

def loc1(+own9: Ow.Own, +h: Ss.Here, +w: Nt.Wd, +n: Nat, +i: Nat, +u: Nt.Wd) -> TkQ0.Exp.is(own9, h, Rt.L(1n), Me9.Args(w, Tn.Wn(n), i, u), Tn.Wn(n)):
  TkQ0.loc(own9, h, 1n, Me9.Args(w, Tn.Wn(n), i, u), Tn.Wn(n), {==})

def loc3(+own9: Ow.Own, +h: Ss.Here, +w: Nt.Wd, +n: Nat, +i: Nat, +u: Nt.Wd) -> TkQ0.Exp.is(own9, h, Rt.L(3n), Me9.Args(w, Tn.Wn(n), i, u), Tn.Wn(i)):
  TkQ0.loc(own9, h, 3n, Me9.Args(w, Tn.Wn(n), i, u), Tn.Wn(i), {==})

def flat.lt(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, h, ds), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, +i: Nat, +y: Fl.Val, +u: Nt.Wd, +q: Nat, +ok: JbQ.Ok(own9, x, Me9.Job(h, W.Tr.val(t), Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q)),
  +sees: A.Dir.sees(ds, p, sh, es), +len: Gc.Le(Nat.add(Nt.Flat.size(k), s), A.Els.len(es)), +deep: Gc.Le(k, Nt.Flat.depth()), +has: Wt.Has(k, t, A.Els.tree(sh, k, s, es)), +ist: Ss.T(W.Tr.is(k, t)), z: Ae.Known(Nat.is_lt(i, W.Size(k)))) ->
  Goal(own9, x, h, W.Tr.val(t), Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q, Me9.Flat.in()):
  match z:
    case Inl{+e}:
      +w = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}
      +n = W.Size(k)
      +j = Me9.Job(h, W.Tr.val(t), w, n, i, y, u, q)
      +fi = {JbQ.ok.fi(own9, x, j, ok) : W.Fits(i)}
      +fk = {JbQ.ok.fn(own9, x, j, ok) : W.Fits(n)}
      TkQ0.two(own9, r => TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(W.Tr.val(t), n, i, y), r), x, 1n+q, True{}, Ta.Lt.test(), Rt.L(3n), Rt.L(1n), Me9.Scalar.code(), Tu.None.code(), Me9.Args(w, Tn.Wn(n), i, u), h, Tn.Wn(i), Tn.Wn(n), loc3(own9, h, w, n, i, u), loc1(own9, h, w, n, i, u), Ta.lt.is(i, n, fi, fk, True{}, e),
        set.run(own9, x, fine, h, ds, f, p, s, k, uw, sh, es, t, Tn.Wn(n), i, y, u, q, ok, sees, len, deep, has, ist, e))
    case Inr{+e}:
      +w = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}
      +n = W.Size(k)
      +j = Me9.Job(h, W.Tr.val(t), w, n, i, y, u, q)
      +fi = {JbQ.ok.fi(own9, x, j, ok) : W.Fits(i)}
      +fk = {JbQ.ok.fn(own9, x, j, ok) : W.Fits(n)}
      TkQ0.two(own9, r => TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(W.Tr.val(t), n, i, y), r), x, 1n+q, False{}, Ta.Lt.test(), Rt.L(3n), Rt.L(1n), Me9.Scalar.code(), Tu.None.code(), Me9.Args(w, Tn.Wn(n), i, u), h, Tn.Wn(i), Tn.Wn(n), loc3(own9, h, w, n, i, u), loc1(own9, h, w, n, i, u), Ta.lt.is(i, n, fi, fk, False{}, e),
        TuQ0.none.run(own9, x, 1n+q, Me9.Room(), Me9.Args(w, Tn.Wn(n), i, u), h, JbQ.ok.live(own9, x, j, ok), Fl.Val.write(W.Tr.val(t), n, i, y), Lk.put.out(k, t, ist, i, y, e)))

def flat.eq(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, h, ds), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, +n: Nat, +i: Nat, +y: Fl.Val, +u: Nt.Wd, +q: Nat, +ok: JbQ.Ok(own9, x, Me9.Job(h, W.Tr.val(t), Nt.Wd.arr{p, s, k, uw}, n, i, y, u, q)),
  +sees: A.Dir.sees(ds, p, sh, es), +len: Gc.Le(Nat.add(Nt.Flat.size(k), s), A.Els.len(es)), +deep: Gc.Le(k, Nt.Flat.depth()), +has: Wt.Has(k, t, A.Els.tree(sh, k, s, es)), +ist: Ss.T(W.Tr.is(k, t)), z: Ae.Known(Nat.is_eq(n, W.Size(k)))) ->
  Goal(own9, x, h, W.Tr.val(t), Nt.Wd.arr{p, s, k, uw}, n, i, y, u, q, Me9.Flat.code()):
  match z:
    case Inl{+e}:
      +w = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}
      +j = Me9.Job(h, W.Tr.val(t), w, n, i, y, u, q)
      +fn = {JbQ.ok.fn(own9, x, j, ok) : W.Fits(n)}
      +fk = {Tn.fits.pow(k, Tv.deep.lt(k, deep)) : W.Fits(W.Size(k))}
      +en = {K.eq.nat(n, W.Size(k), e) : {n == W.Size(k) : Nat}}
      TkQ0.two(own9, r => TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(W.Tr.val(t), n, i, y), r), x, 1n+q, True{}, Ta.Eq.test(), Rt.L(1n), Sl.Exp.count(Rt.L(0n)), Me9.Flat.in(), Tu.None.code(), Me9.Args(w, Tn.Wn(n), i, u), h, Tn.Wn(n), Tn.Wn(W.Size(k)), loc1(own9, h, w, n, i, u), TkQ0.count(own9, h, Rt.L(0n), Me9.Args(w, Tn.Wn(n), i, u), p, s, k, uw, loc0(own9, h, w, n, i, u)), Ta.eq.is(n, W.Size(k), fn, fk, True{}, e),
        (%Equal.sym(Nat, n, W.Size(k), en) : Goal(own9, x, h, W.Tr.val(t), w, _, i, y, u, q, Me9.Flat.in());
          flat.lt(own9, x, fine, h, ds, f, p, s, k, uw, sh, es, t, i, y, u, q, (%en : JbQ.Ok(own9, x, Me9.Job(h, W.Tr.val(t), w, _, i, y, u, q)); ok), sees, len, deep, has, ist, Ae.known(Nat.is_lt(i, W.Size(k))))))
    case Inr{+e}:
      +w = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}
      +j = Me9.Job(h, W.Tr.val(t), w, n, i, y, u, q)
      +fn = {JbQ.ok.fn(own9, x, j, ok) : W.Fits(n)}
      +fk = {Tn.fits.pow(k, Tv.deep.lt(k, deep)) : W.Fits(W.Size(k))}
      TkQ0.two(own9, r => TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(W.Tr.val(t), n, i, y), r), x, 1n+q, False{}, Ta.Eq.test(), Rt.L(1n), Sl.Exp.count(Rt.L(0n)), Me9.Flat.in(), Tu.None.code(), Me9.Args(w, Tn.Wn(n), i, u), h, Tn.Wn(n), Tn.Wn(W.Size(k)), loc1(own9, h, w, n, i, u), TkQ0.count(own9, h, Rt.L(0n), Me9.Args(w, Tn.Wn(n), i, u), p, s, k, uw, loc0(own9, h, w, n, i, u)), Ta.eq.is(n, W.Size(k), fn, fk, False{}, e),
        TuQ0.none.run(own9, x, 1n+q, Me9.Room(), Me9.Args(w, Tn.Wn(n), i, u), h, JbQ.ok.live(own9, x, j, ok), Fl.Val.write(W.Tr.val(t), n, i, y), Lk.put.size(k, t, ist, n, i, y, e)))

def flat(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +n: Nat, +i: Nat, +y: Fl.Val, +u: Nt.Wd, +q: Nat, +ok: JbQ.Ok(own9, x, Me9.Job(h, v, w, n, i, y, u, q)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), g: TvQ.Flat(own9, x, h, v, w)) -> Goal(own9, x, h, v, w, n, i, y, u, q, Me9.Code()):
  match g:
    case Tuple{+ds, Tuple{+f, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+uw, Tuple{+ew, Tuple{+sh, Tuple{+es, Tuple{+t, Tuple{+sees, Tuple{+len, Tuple{+deep, Tuple{+el, Tuple{+ea, Tuple{+ist, tree0}}}}}}}}}}}}}}}}:
      +tree = {tree0 : {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree}}
      +w1 = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}
      +ok1 = {(%ew : JbQ.Ok(own9, x, Me9.Job(h, v, _, n, i, y, u, q)); ok) : JbQ.Ok(own9, x, Me9.Job(h, v, w1, n, i, y, u, q))}
      %Equal.sym(Nt.Wd, w, w1, ew) : Goal(own9, x, h, v, _, n, i, y, u, q, Me9.Code())
      %Equal.sym(Fl.Val, v, W.Tr.val(t), ea) : Goal(own9, x, h, _, w1, n, i, y, u, q, Me9.Code())
      TkQ0.one(own9, r => TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(W.Tr.val(t), n, i, y), r), x, 1n+q, True{}, Nt.Test.arr{}, Rt.L(0n), Me9.Flat.code(), Me9.Long.code(), Me9.Args(w1, Tn.Wn(n), i, u), h, w1, loc0(own9, h, w1, n, i, u), {==},
        flat.eq(own9, x, fine, h, ds, f, p, s, k, uw, sh, es, t, n, i, y, u, q, (%ea : JbQ.Ok(own9, x, Me9.Job(h, _, w1, n, i, y, u, q)); ok1), sees, len, deep, (ist, ((%ea : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good), tree)), ist, Ae.known(Nat.is_eq(n, W.Size(k)))))

def view(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +n: Nat, +i: Nat, +y: Fl.Val, +u: Nt.Wd, +q: Nat, +ok: JbQ.Ok(own9, x, Me9.Job(h, v, w, n, i, y, u, q)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), z: TvQ.View(own9, x, h, v, w)) -> Goal(own9, x, h, v, w, n, i, y, u, q, Me9.Code()):
  match z:
    case Inl{+deep}:
      TkQ0.one(own9, r => TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(v, n, i, y), r), x, 1n+q, False{}, Nt.Test.arr{}, Rt.L(0n), Me9.Flat.code(), Me9.Long.code(), Me9.Args(w, Tn.Wn(n), i, u), h, w, loc0(own9, h, w, n, i, u), deep, long(own9, x, fine, h, v, w, n, i, y, u, q, ok))
    case Inr{g}:
      flat(own9, x, fine, h, v, w, n, i, y, u, q, ok, good, g)

def TsQ0.write(own9, x, fine, h, live, room, v, term, good, a, b, y, termy, goody, w, holds, u, holdsy, n):
  +m = Tu.Most(x)
  +i = U32.to_nat(b)
  +k = U32.to_nat(a)
  TuQ0.later(own9, x, Me9.Room(), h, Fl.Val.write(v, k, i, y), n, Sl.Rt.tree.put(), [w, Ts.Wu(a), u, Ts.Wu(b)],
    (%Me9.all.args(w, a, b, u) : TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(v, k, i, y), SsQ0.Helper.run(own9, x, Nd.Enough(x), Sl.Rt.tree.put(), _, h));
      TkQ0.free.fun(own9, r => TsQ.Finds(own9, x, Me9.Room(), h, Fl.Val.write(v, k, i, y), r), x, 1n+Me9.Less(m), Sl.Rt.tree.put(), 4n, Me9.Code(), Me9.Args(w, Tn.Wn(k), i, u), h, Tk.put.found(x), {==},
        view(own9, x, fine, h, v, w, k, i, y, u, Me9.Less(m), (live, (holds, (holdsy, (RlQ.nil.holds(own9, h), ((term, good), ((termy, goody), (Unit{}, (Dou.fits.u32(a), (Dou.fits.u32(a), (Dou.fits.u32(b), (Me9.Lots(m), (Me9.big(m), Jb.room.le(h, Nms.n133(), Me9.Room(), {==}, room))))))))))))), good, TvQ.view(own9, x, h, live, v, term, good, w, holds)), {==})))
