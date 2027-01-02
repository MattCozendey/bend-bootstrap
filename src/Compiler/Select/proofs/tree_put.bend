# selection: Rt.tree.put does what Flow says of a write
# =====================================================
#
# A flat array of scalars gets its new version here. All other arrays go on with Rt.tree.down.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/sums.bend as U
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/impl.bend as Rt
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ../../Runtime/proofs/gc_does.bend as D
import ../../Runtime/proofs/gc_num.bend as Nu
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_state.bend as As
import ../../Runtime/proofs/arr_els.bend as Ae
import ../../Runtime/proofs/arr_tree.bend as At
import ../../Runtime/proofs/arr_shape.bend as Ash
import ../../Runtime/proofs/arr_write.bend as Aw
import ../../Runtime/proofs/arr_fast.bend as Aq
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_make.bend as Sm
import ./sim_flat.bend as Sf
import ./sim_node.bend as Nd
import ./rt_kit.bend as Rk
import ./rt_list.bend as Rl
import ./walk_val.bend as W
import ./walk_flow.bend as Wf
import ./walk_tree.bend as Wt
import ./walk_test.bend as Wx
import ./walk_fast.bend as Fa
import ./walk_runs.bend as Rn
import ./walk_row.bend as Rw
import ./tree_spec.bend as Ts
import ./tree_num.bend as Tn
import ./tree_view.bend as Tv
import ./tree_look.bend as Lk
import ./tree_kit.bend as Tk
import ./tree_run.bend as Tu
import ./tree_at.bend as Ta
import ./tree_hop.bend as Th
import ./tree_up.bend as Tup
import ./tree_job.bend as Jb
import ../../../Shared/proofs/double.bend as Dou
import ./tree_walk.bend as Td
import ../../../Shared/proofs/split.bend as By

# The code
# --------

def Scalar.code() -> Nt.Ins:
  Rt.If1(Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(2n), Rt.W(Nt.Wd.rfl{})), Aw.Old.code(), Aw.Write.code())

# the long way of an array that is no flat one
def Long.code() -> Nt.Ins:
  Rt.Go(Rt.Rt.tree.down(), [Rt.L(0n), Rt.L(1n), Rt.L(3n), Rt.L(2n), Rt.W(Nt.Wd.nil{})])

def Flat.in() -> Nt.Ins:
  Rt.If.rel(Nt.Rel.lt{}, Rt.L(3n), Rt.L(1n), Scalar.code(), Tu.None.code())

def Flat.code() -> Nt.Ins:
  Rt.If.rel(Nt.Rel.eq{}, Rt.L(1n), Sl.Exp.count(Rt.L(0n)), Flat.in(), Tu.None.code())

def Code() -> Nt.Ins:
  Rt.If1(Nt.Test.arr{}, Rt.L(0n), Flat.code(), Long.code())

# What is known
# -------------

# n: the word of the size, or any word when the code takes the size from a flat array
def Args(+w: Nt.Wd, +n: Nt.Wd, +i: Nat, +u: Nt.Wd) -> List<&2, Nt.Wd>:
  [w, n, u, Tn.Wn(i)]

def Room() -> Nat:
  144n

def Job(+h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +n: Nat, +i: Nat, +y: Fl.Val, +u: Nt.Wd, +q: Nat) -> Jb.Job:
  Jb.Job{v, w, n, i, y, u, Nil{}, Nt.Wd.nil{}, 32n, q, h}

# The long way
# ------------

def down(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +n: Nat, +i: Nat, +y: Fl.Val, +u: Nt.Wd, +q: Nat, +ok: Jb.Ok(x, Job(h, v, w, n, i, y, u, q))) ->
  Ts.Finds(x, Room(), h, Fl.Val.write(v, n, i, y), Ss.Helper.run(x, q, Rt.Rt.tree.down(), [w, Tn.Wn(n), Tn.Wn(i), u, Nt.Wd.nil{}], h)):
  +o = Fl.Val.write(v, n, i, y)
  +r = Ss.Helper.run(x, q, Rt.Rt.tree.down(), [w, Tn.Wn(n), Tn.Wn(i), u, Nt.Wd.nil{}], h)
  %Jb.plug.nil(o) : Ts.Finds(x, Room(), h, _, r)
  Jb.finds.after(x, 0n, 133n, Room(), h, h, Tup.Plug.maybe(Nil{}, o), r, Sh.after.refl(h), {==}, Jb.down(x, fine, Job(h, v, w, n, i, y, u, q), ok))

def long(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +n: Nat, +i: Nat, +y: Fl.Val, +u: Nt.Wd, +q: Nat, +ok: Jb.Ok(x, Job(h, v, w, n, i, y, u, q))) ->
  Ts.Finds(x, Room(), h, Fl.Val.write(v, n, i, y), Tk.Run(x, 1n+q, Long.code(), Args(w, Tn.Wn(n), i, u), h)):
  Tk.go(r => Ts.Finds(x, Room(), h, Fl.Val.write(v, n, i, y), r), x, q, Rt.Rt.tree.down(), [Rt.L(0n), Rt.L(1n), Rt.L(3n), Rt.L(2n), Rt.W(Nt.Wd.nil{})], Args(w, Tn.Wn(n), i, u), h, [w, Tn.Wn(n), Tn.Wn(i), u, Nt.Wd.nil{}],
    {\{Ss.Here: _ => _ => _ => _ => _ => {==}; \{}} : @h2: Ss.Here -> {Nt.State.exps(Ss.Here.state(h2), [Rt.L(0n), Rt.L(1n), Rt.L(3n), Rt.L(2n), Rt.W(Nt.Wd.nil{})], Args(w, Tn.Wn(n), i, u)) == Some{[w, Tn.Wn(n), Tn.Wn(i), u, Nt.Wd.nil{}]} : Maybe<&2, List<&2, Nt.Wd>>}}(h), down(x, fine, h, v, w, n, i, y, u, q, ok))

# the same for a flat array, whose size the code reads from its word
def down.flat(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +v: Fl.Val, +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +i: Nat, +y: Fl.Val, +u: Nt.Wd, +q: Nat, +ok: Jb.Ok(x, Job(h, v, Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q))) ->
  Ts.Finds(x, Room(), h, Fl.Val.write(v, W.Size(k), i, y), Ss.Helper.run(x, q, Rt.Rt.tree.down(), [Nt.Wd.arr{p, s, k, uw}, Aw.Cnt(Nt.Wd.arr{p, s, k, uw}), Tn.Wn(i), u, Nt.Wd.nil{}], h)):
  %Equal.sym(Nt.Wd, Aw.Cnt(Nt.Wd.arr{p, s, k, uw}), Tn.Wn(W.Size(k)), {\{U32: _ => {==}; \{}} : @u2: U32 -> {Nt.Number.wd(Nt.Number.u32{u2}) == Ts.Wu(u2) : Nt.Wd}}(U.U(W.Size(k)))) : Ts.Finds(x, Room(), h, Fl.Val.write(v, W.Size(k), i, y), Ss.Helper.run(x, q, Rt.Rt.tree.down(), [Nt.Wd.arr{p, s, k, uw}, _, Tn.Wn(i), u, Nt.Wd.nil{}], h))
  down(x, fine, h, v, Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q, ok)

def scalar.here(h: Ss.Here, +w: Nt.Wd, +nn: Nt.Wd, +ii: Nt.Wd, +u: Nt.Wd, +vs: Wx.Vs(u)) -> {Nt.State.test(Ss.Here.state(h), Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(2n), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), [w, nn, u, ii]) == Some{Bool.not(A.Wd.is_scalar(u))} : Maybe<&2, Bool>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      Ash.scalar.test(u, vs)

def word.vs(+h: Ss.Here, +y: Fl.Val, +u: Nt.Wd, +fy: Tk.Fine(y), +hy: Ss.Here.holds(h, Re.Tree.of(y), u)) -> Wx.Vs(u):
  Fa.vs.of(h, y, u, (K.p2.snd(Ss.T(Fl.Val.is_term(y)), Ss.T(Re.Val.is_good(y, Re.Place.value{})), fy), hy))
# LAW: a write of a flat array that has the element i. The second local is of no use
def set.run(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +p: Nat, +s: Nat, +k: Nat, +uw: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: W.Tr, +aa: Nt.Wd, +i: Nat, +y: Fl.Val, +u: Nt.Wd, +q: Nat, +ok: Jb.Ok(x, Job(h, W.Tr.val(t), Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q)),
  +sees: A.Dir.sees(ds, p, sh, es), +len: Gc.Le(Nat.add(Nt.Flat.size(k), s), A.Els.len(es)), +deep: Gc.Le(k, Nt.Flat.depth()), +has: Wt.Has(k, t, A.Els.tree(sh, k, s, es)), +ist: Ss.T(W.Tr.is(k, t)), +lt: Tn.Lt(i, W.Size(k))) ->
  Ts.Finds(x, Room(), h, Fl.Val.write(W.Tr.val(t), W.Size(k), i, y), Tk.Run(x, 1n+q, Rt.Tree.set(), Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), h)):
  By.bool.of(A.Wd.is_scalar(u), b => Ts.Finds(x, Room(), h, Fl.Val.write(W.Tr.val(t), W.Size(k), i, y), Tk.Run(x, 1n+q, Scalar.code(), Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), h)), +e => Tk.res.same(r => Ts.Finds(x, Room(), h, Fl.Val.write(W.Tr.val(t), W.Size(k), i, y), r), Tk.Run(x, 1n+q, Scalar.code(), Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), h), Tk.Run(x, 1n+q, Aw.Write.code(), Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), h), Sr.run.if(1n+q, False{}, Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(2n), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), Aw.Old.code(), Aw.Write.code(), Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), Ss.Here.state(h), Ss.Fix.fs(x), (%e : {Nt.State.test(Ss.Here.state(h), Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(2n), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u)) == Some{Bool.not(_)} : Maybe<&2, Bool>}; scalar.here(h, Nt.Wd.arr{p, s, k, uw}, aa, Tn.Wn(i), u, word.vs(h, y, u, Jb.ok.fy(x, Job(h, W.Tr.val(t), Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q), ok), Jb.ok.y(x, Job(h, W.Tr.val(t), Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q), ok))))), (+j = Job(h, W.Tr.val(t), Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q); +live = {Jb.ok.live(x, j, ok) : Ss.Here.live(x, h)}; +room = {Jb.room.le(h, 8n, 133n, {==}, Jb.ok.room(x, j, ok)) : Ss.Here.room(h, 8n)}; +fi = {Jb.ok.fi(x, j, ok) : W.Fits(i)}; +st = Ss.Here.state(h); +fl = Nt.State.flat(st); +now = {Rn.flat.now(x, h, ds, f) : A.Flat.is(fl, ds, Ss.Fix.max(x))}; +t2 = W.Tr.put(k, t, i, y); +tz = Aw.Put.tree(k, i, u, sh, s, es); +has2 = {Wt.put.has(k, t, i, y, A.Row.tree(A.Sh.one(), [u]), sh, s, es, has, (+term = {K.p2.fst(Ss.T(Fl.Val.is_term(y)), Ss.T(Re.Val.is_good(y, Re.Place.value{})), Jb.ok.fy(x, j, ok)) : Ss.T(Fl.Val.is_term(y))}; +good = {K.p2.snd(Ss.T(Fl.Val.is_term(y)), Ss.T(Re.Val.is_good(y, Re.Place.value{})), Jb.ok.fy(x, j, ok)) : Ss.T(Re.Val.is_good(y, Re.Place.value{}))}; Wt.leaf.has(y, A.Row.tree(A.Sh.one(), [u]), term, {\{Tuple: +term2 => +good2 => \{Tuple: +b3 => e2 => Equal.trans(Bool, Fl.Val.is_data(y), Nt.Wd.is_data(u), True{}, Equal.sym(Bool, Nt.Wd.is_data(u), Fl.Val.is_data(y), Wx.run.inj(Nt.Test.is_ok(Nt.Test.data{}, Nt.Wd.sort(u)), Nt.Wd.is_data(u), Fl.Val.is_data(y), (%Equal.sym(Nt.Wd, u, Sv.Val.word(y, b3), e2) : {Wx.T1(Nt.Test.data{}, _) == Some{Fl.Val.is_data(y)} : Maybe<&2, Bool>}; Sv.test.data(y, b3, term2, good2)))), K.and.l(Nt.Wd.is_data(u), Gc.Wd.is_plain(u) && Bool.not(Gc.Wd.is_arr(u)), e)); \{}}; \{}} : @fy2: Tk.Fine(y) -> @i2: Hp.Ex(Sv.Ad, b2 => {u == Sv.Val.word(y, b2) : Nt.Wd}) -> {Fl.Val.is_data(y) == True{} : Bool}}(Jb.ok.fy(x, j, ok), Fa.has.word(h, y, u, (good, Jb.ok.y(x, j, ok)))), good, Rw.tree.row(x, fine, h, live, Re.Tree.of(y), Sm.tree.whole(y), u, Jb.ok.y(x, j, ok), A.Sh.one(), [u], ({==}, (e, Unit{})), Inl{({==}, {==})})))) : Wt.Has(k, t2, tz)}; +e5 = {Lk.put.hit(k, t, ist, i, y, lt) : {Fl.Val.write(W.Tr.val(t), W.Size(k), i, y) == Some{W.Tr.val(t2)} : Maybe<&2, Fl.Val>}}; +l1 = {K.lt.le(i, W.Size(k), lt) : Wf.Lt(i, W.Size(k))}; +ls = Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u); +head = {(l1, (len, deep)) : Aw.Head(p, s, k, es, i)}; +long = {(%e5 : Ts.Finds(x, Room(), h, _, Ss.Helper.run(x, q, Rt.Rt.tree.down(), [Nt.Wd.arr{p, s, k, uw}, Aw.Cnt(Nt.Wd.arr{p, s, k, uw}), Tn.Wn(i), u, Nt.Wd.nil{}], h)); down.flat(x, fine, h, W.Tr.val(t), p, s, k, uw, i, y, u, q, ok)) : Ts.Finds(x, Room(), h, Some{W.Tr.val(t2)}, Ss.Helper.run(x, q, Rt.Rt.tree.down(), [Nt.Wd.arr{p, s, k, uw}, Aw.Cnt(Nt.Wd.arr{p, s, k, uw}), Tn.Wn(i), u, Nt.Wd.nil{}], h))}; %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.write(W.Tr.val(t), W.Size(k), i, y), Some{W.Tr.val(t2)}, e5) : Ts.Finds(x, Room(), h, _, Tk.Run(x, 1n+q, Aw.Write.code(), ls, h)); {\{Tuple: +r3 => \{Tuple: does => o => (+ls2 = Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u); Tk.res.same(r1 => Ts.Finds(x, Room(), h, Some{W.Tr.val(t2)}, r1), Tk.Run(x, 1n+q, Aw.Write.code(), ls2, h), r3, D.does.ok(Aw.Write.code(), q, ls2, Ss.Here.state(h), Ss.Fix.fs(x), r3, does), {\{Inl: e3 => Tk.res.same(p2 => Ts.Finds(x, Room(), h, Some{W.Tr.val(t2)}, p2), r3, Ss.Helper.run(x, q, Rt.Rt.tree.down(), [Nt.Wd.arr{p, s, k, uw}, Aw.Cnt(Nt.Wd.arr{p, s, k, uw}), Tn.Wn(i), u, Nt.Wd.nil{}], h), e3, long); \{Inr: \{Tuple: +t3 => \{Tuple: +xs => \{Tuple: +a => \{Tuple: +e3 => \{Tuple: mv => \{Tuple: to => \{Tuple: more => \{Tuple: next => arr => Tk.res.same(p2 => Ts.Finds(x, Room(), h, Some{W.Tr.val(t2)}, p2), r3, Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, Nt.State.set(t3, Nt.Reg.hp(), Th.Next.wd(h))}, e3, {\{Tuple: +m => \{Tuple: +et => \{Tuple: +live2 => \{Tuple: +after => dir => (%Equal.sym(Nt.State, t3, Ss.Here.state(m), et) : Ts.Finds(x, Room(), h, Some{W.Tr.val(t2)}, Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, Nt.State.set(_, Nt.Reg.hp(), Th.Next.wd(h))}); +room2 = Sh.room.after(0n, h, m, after, 8n, room); +e22 = {K.some.inj(Nt.Wd, Th.Next.wd(m), Th.Next.wd(h), (%Th.next.of(m, Nil{}, Th.hp.fits(x, fine, m, live2, room2)) : {_ == Some{Th.Next.wd(h)} : Maybe<&2, Nt.Wd>}; (%et : Aw.Next.is(_, Nil{}, Th.Next.wd(h)); next))) : {Th.Next.wd(m) == Th.Next.wd(h) : Nt.Wd}}; %e22 : Ts.Finds(x, Room(), h, Some{W.Tr.val(t2)}, Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, Nt.State.set(Ss.Here.state(m), Nt.Reg.hp(), _)}); %Equal.sym(Nt.State, Nt.State.set(Ss.Here.state(m), Nt.Reg.hp(), Th.Next.wd(m)), Ss.Here.state(Th.Hop(m)), Th.set.of(m)) : Ts.Finds(x, Room(), h, Some{W.Tr.val(t2)}, Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, _}); ({\{Tuple: _ => \{Tuple: good3 => _ => (W.val.term(t2), good3); \{}}; \{}} : @g4: Wt.Has(k, t2, tz) -> Tk.Fine(W.Tr.val(t2))}(has2), (Nt.Wd.arr{a, 0n, k, True{}}, (Th.Hop(m), ({==}, (Th.hop.live(x, fine, m, live2, room2), (Jb.after.le(8n, Room(), h, Th.Hop(m), {==}, Rk.after.join(0n, 8n, h, m, Th.Hop(m), after, Th.hop.after(m))), Th.hop.holds(m, Re.Tree.of(W.Tr.val(t2)), Nt.Wd.arr{a, 0n, k, True{}}, Nd.arr.holds(m, Re.Tree.of(W.Tr.val(t2)), xs, a, 0n, k, True{}, dir, (%Equal.sym(Gc.Tree, Re.Tree.of(W.Tr.val(t2)), Aw.Put.tree(k, i, u, sh, s, es), {\{Tuple: _ => \{Tuple: _ => e4 => e4; \{}}; \{}} : @g5: Wt.Has(k, t2, tz) -> {Re.Tree.of(W.Tr.val(t2)) == tz : Gc.Tree}}(has2)) : A.Arr(xs, a, 0n, k, _); arr)))))))))); \{}}; \{}}; \{}}; \{}} : @g2: Sf.After(x, h, t3, xs) -> Ts.Finds(x, Room(), h, Some{W.Tr.val(t2)}, Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, Nt.State.set(t3, Nt.Reg.hp(), Th.Next.wd(h))})}(Sf.goes(x, fine, h, live, t3, ds, xs, Nd.flats.is(x, h, ds, f), Nd.flats.most(x, h, ds, f), mv, to, more))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @o2: Aw.Out(Aw.Case{q, Nt.Wd.arr{p, s, k, uw}, aa, Tn.Wn(i), u, Ss.Here.state(h), Ss.Fix.fs(x), ds, Ss.Fix.max(x), k, Aw.Put.tree(k, i, u, sh, s, es), Th.Next.wd(h)}, r3) -> Ts.Finds(x, Room(), h, Some{W.Tr.val(t2)}, r3)}(o))); \{}}; \{}} : @g3: Hp.Ex(Nt.Res, r22 => Gc.And(D.Does(Aw.Write.code(), q, Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), Ss.Here.state(h), Ss.Fix.fs(x), r22), Aw.Out(Aw.At(q, p, s, k, uw, aa, Tn.Wn(i), u, Ss.Here.state(h), Ss.Fix.fs(x), ds, Ss.Fix.max(x), sh, es, i, Th.Next.wd(h)), r22))) -> Ts.Finds(x, Room(), h, Some{W.Tr.val(t2)}, Tk.Run(x, 1n+q, Aw.Write.code(), Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), h))}(Aw.write.run(q, p, s, k, uw, aa, Tn.Wn(i), u, st, Ss.Fix.fs(x), ds, Ss.Fix.max(x), sh, es, i, Th.Next.wd(h), (Th.next.of(h, Nil{}, Th.hp.fits(x, fine, h, live, room)), (Fa.num.run(U.U(i), i, fi, Fa.to.fits(i, fi)), (({==}, (e, Unit{})), (As.flat.cap(fl, ds, Ss.Fix.max(x), Nd.flats.most(x, h, ds, f), now), now)))), head, sees)))), +e => Tk.res.same(r => Ts.Finds(x, Room(), h, Fl.Val.write(W.Tr.val(t), W.Size(k), i, y), r), Tk.Run(x, 1n+q, Scalar.code(), Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), h), Tk.Run(x, 1n+q, Aw.Old.code(), Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), h), Sr.run.if(1n+q, True{}, Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(2n), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), Aw.Old.code(), Aw.Write.code(), Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u), Ss.Here.state(h), Ss.Fix.fs(x), (%e : {Nt.State.test(Ss.Here.state(h), Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(2n), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), Args(Nt.Wd.arr{p, s, k, uw}, aa, i, u)) == Some{Bool.not(_)} : Maybe<&2, Bool>}; scalar.here(h, Nt.Wd.arr{p, s, k, uw}, aa, Tn.Wn(i), u, word.vs(h, y, u, Jb.ok.fy(x, Job(h, W.Tr.val(t), Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q), ok), Jb.ok.y(x, Job(h, W.Tr.val(t), Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q), ok))))), (+w = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}; Tk.go(r2 => Ts.Finds(x, Room(), h, Fl.Val.write(W.Tr.val(t), W.Size(k), i, y), r2), x, q, Rt.Rt.tree.down(), [Rt.L(0n), Sl.Exp.count(Rt.L(0n)), Rt.L(3n), Rt.L(2n), Rt.W(Nt.Wd.nil{})], Args(w, aa, i, u), h, [w, Aw.Cnt(w), Tn.Wn(i), u, Nt.Wd.nil{}], Aw.old.args(Ss.Here.state(h), w, aa, Tn.Wn(i), u, Nil{}, Aw.cnt.arr(p, s, k, uw)), down.flat(x, fine, h, W.Tr.val(t), p, s, k, uw, i, y, u, q, ok)))))

# The tests
# ---------

def Goal(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +n: Nat, +i: Nat, +y: Fl.Val, +u: Nt.Wd, +q: Nat, +c: Nt.Ins) -> Data:
  Ts.Finds(x, Room(), h, Fl.Val.write(v, n, i, y), Tk.Run(x, 1n+q, c, Args(w, Tn.Wn(n), i, u), h))

def loc0(+h: Ss.Here, +w: Nt.Wd, +n: Nat, +i: Nat, +u: Nt.Wd) -> Tk.Exp.is(h, Rt.L(0n), Args(w, Tn.Wn(n), i, u), w):
  Tk.loc(h, 0n, Args(w, Tn.Wn(n), i, u), w, {==})

def loc1(+h: Ss.Here, +w: Nt.Wd, +n: Nat, +i: Nat, +u: Nt.Wd) -> Tk.Exp.is(h, Rt.L(1n), Args(w, Tn.Wn(n), i, u), Tn.Wn(n)):
  Tk.loc(h, 1n, Args(w, Tn.Wn(n), i, u), Tn.Wn(n), {==})

def loc3(+h: Ss.Here, +w: Nt.Wd, +n: Nat, +i: Nat, +u: Nt.Wd) -> Tk.Exp.is(h, Rt.L(3n), Args(w, Tn.Wn(n), i, u), Tn.Wn(i)):
  Tk.loc(h, 3n, Args(w, Tn.Wn(n), i, u), Tn.Wn(i), {==})

def view(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +n: Nat, +i: Nat, +y: Fl.Val, +u: Nt.Wd, +q: Nat, +ok: Jb.Ok(x, Job(h, v, w, n, i, y, u, q)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), z: Tv.View(x, h, v, w)) -> Goal(x, h, v, w, n, i, y, u, q, Code()):
  match z:
    case Inl{+deep}:
      Tk.one(r => Ts.Finds(x, Room(), h, Fl.Val.write(v, n, i, y), r), x, 1n+q, False{}, Nt.Test.arr{}, Rt.L(0n), Flat.code(), Long.code(), Args(w, Tn.Wn(n), i, u), h, w, loc0(h, w, n, i, u), deep, long(x, fine, h, v, w, n, i, y, u, q, ok))
    case Inr{g}:
      match g:
        case Tuple{+ds, Tuple{+f, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+uw, Tuple{+ew, Tuple{+sh, Tuple{+es, Tuple{+t, Tuple{+sees, Tuple{+len, Tuple{+deep2, Tuple{+_, Tuple{+ea, Tuple{+ist, tree0}}}}}}}}}}}}}}}}:
          +tree = {tree0 : {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree}}
          +w1 = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}
          +ok1 = {(%ew : Jb.Ok(x, Job(h, v, _, n, i, y, u, q)); ok) : Jb.Ok(x, Job(h, v, w1, n, i, y, u, q))}
          %Equal.sym(Nt.Wd, w, w1, ew) : Goal(x, h, v, _, n, i, y, u, q, Code())
          %Equal.sym(Fl.Val, v, W.Tr.val(t), ea) : Goal(x, h, _, w1, n, i, y, u, q, Code())
          Tk.one(r4 => Ts.Finds(x, Room(), h, Fl.Val.write(W.Tr.val(t), n, i, y), r4), x, 1n+q, True{}, Nt.Test.arr{}, Rt.L(0n), Flat.code(), Long.code(), Args(w1, Tn.Wn(n), i, u), h, w1, loc0(h, w1, n, i, u), {==},
            {\{Inl: +e => (+w3 = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}; +j = Job(h, W.Tr.val(t), w3, n, i, y, u, q); +fn = {Jb.ok.fn(x, j, (%ea : Jb.Ok(x, Job(h, _, w1, n, i, y, u, q)); ok1)) : W.Fits(n)}; +fk = {Tn.fits.pow(k, Tv.deep.lt(k, deep2)) : W.Fits(W.Size(k))}; +en = {K.eq.nat(n, W.Size(k), e) : {n == W.Size(k) : Nat}}; Tk.two(r3 => Ts.Finds(x, Room(), h, Fl.Val.write(W.Tr.val(t), n, i, y), r3), x, 1n+q, True{}, Ta.Eq.test(), Rt.L(1n), Sl.Exp.count(Rt.L(0n)), Flat.in(), Tu.None.code(), Args(w3, Tn.Wn(n), i, u), h, Tn.Wn(n), Tn.Wn(W.Size(k)), loc1(h, w3, n, i, u), Tk.count(h, Rt.L(0n), Args(w3, Tn.Wn(n), i, u), p, s, k, uw, loc0(h, w3, n, i, u)), Ta.eq.is(n, W.Size(k), fn, fk, True{}, e), (%Equal.sym(Nat, n, W.Size(k), en) : Goal(x, h, W.Tr.val(t), w3, _, i, y, u, q, Flat.in()); {\{Inl: +e2 => (+w2 = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}; +n2 = W.Size(k); +j2 = Job(h, W.Tr.val(t), w2, n2, i, y, u, q); +fi = {Jb.ok.fi(x, j2, (%en : Jb.Ok(x, Job(h, W.Tr.val(t), w3, _, i, y, u, q)); (%ea : Jb.Ok(x, Job(h, _, w1, n, i, y, u, q)); ok1))) : W.Fits(i)}; +fk2 = {Jb.ok.fn(x, j2, (%en : Jb.Ok(x, Job(h, W.Tr.val(t), w3, _, i, y, u, q)); (%ea : Jb.Ok(x, Job(h, _, w1, n, i, y, u, q)); ok1))) : W.Fits(n2)}; Tk.two(r2 => Ts.Finds(x, Room(), h, Fl.Val.write(W.Tr.val(t), n2, i, y), r2), x, 1n+q, True{}, Ta.Lt.test(), Rt.L(3n), Rt.L(1n), Scalar.code(), Tu.None.code(), Args(w2, Tn.Wn(n2), i, u), h, Tn.Wn(i), Tn.Wn(n2), loc3(h, w2, n2, i, u), loc1(h, w2, n2, i, u), Ta.lt.is(i, n2, fi, fk2, True{}, e2), set.run(x, fine, h, ds, f, p, s, k, uw, sh, es, t, Tn.Wn(n2), i, y, u, q, (%en : Jb.Ok(x, Job(h, W.Tr.val(t), w3, _, i, y, u, q)); (%ea : Jb.Ok(x, Job(h, _, w1, n, i, y, u, q)); ok1)), sees, len, deep2, (ist, ((%ea : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good), tree)), ist, e2))); \{Inr: +e2 => (+w2 = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}; +n2 = W.Size(k); +j2 = Job(h, W.Tr.val(t), w2, n2, i, y, u, q); +fi = {Jb.ok.fi(x, j2, (%en : Jb.Ok(x, Job(h, W.Tr.val(t), w3, _, i, y, u, q)); (%ea : Jb.Ok(x, Job(h, _, w1, n, i, y, u, q)); ok1))) : W.Fits(i)}; +fk2 = {Jb.ok.fn(x, j2, (%en : Jb.Ok(x, Job(h, W.Tr.val(t), w3, _, i, y, u, q)); (%ea : Jb.Ok(x, Job(h, _, w1, n, i, y, u, q)); ok1))) : W.Fits(n2)}; Tk.two(r2 => Ts.Finds(x, Room(), h, Fl.Val.write(W.Tr.val(t), n2, i, y), r2), x, 1n+q, False{}, Ta.Lt.test(), Rt.L(3n), Rt.L(1n), Scalar.code(), Tu.None.code(), Args(w2, Tn.Wn(n2), i, u), h, Tn.Wn(i), Tn.Wn(n2), loc3(h, w2, n2, i, u), loc1(h, w2, n2, i, u), Ta.lt.is(i, n2, fi, fk2, False{}, e2), Tu.none.run(x, 1n+q, Room(), Args(w2, Tn.Wn(n2), i, u), h, Jb.ok.live(x, j2, (%en : Jb.Ok(x, Job(h, W.Tr.val(t), w3, _, i, y, u, q)); (%ea : Jb.Ok(x, Job(h, _, w1, n, i, y, u, q)); ok1))), Fl.Val.write(W.Tr.val(t), n2, i, y), Lk.put.out(k, t, ist, i, y, e2)))); \{}}} : @z2: Ae.Known(Nat.is_lt(i, W.Size(k))) -> Goal(x, h, W.Tr.val(t), Nt.Wd.arr{p, s, k, uw}, W.Size(k), i, y, u, q, Flat.in())}(Ae.known(Nat.is_lt(i, W.Size(k))))))); \{Inr: +e => (+w3 = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}; +j = Job(h, W.Tr.val(t), w3, n, i, y, u, q); +fn = {Jb.ok.fn(x, j, (%ea : Jb.Ok(x, Job(h, _, w1, n, i, y, u, q)); ok1)) : W.Fits(n)}; +fk = {Tn.fits.pow(k, Tv.deep.lt(k, deep2)) : W.Fits(W.Size(k))}; Tk.two(r3 => Ts.Finds(x, Room(), h, Fl.Val.write(W.Tr.val(t), n, i, y), r3), x, 1n+q, False{}, Ta.Eq.test(), Rt.L(1n), Sl.Exp.count(Rt.L(0n)), Flat.in(), Tu.None.code(), Args(w3, Tn.Wn(n), i, u), h, Tn.Wn(n), Tn.Wn(W.Size(k)), loc1(h, w3, n, i, u), Tk.count(h, Rt.L(0n), Args(w3, Tn.Wn(n), i, u), p, s, k, uw, loc0(h, w3, n, i, u)), Ta.eq.is(n, W.Size(k), fn, fk, False{}, e), Tu.none.run(x, 1n+q, Room(), Args(w3, Tn.Wn(n), i, u), h, Jb.ok.live(x, j, (%ea : Jb.Ok(x, Job(h, _, w1, n, i, y, u, q)); ok1)), Fl.Val.write(W.Tr.val(t), n, i, y), Lk.put.size(k, t, ist, n, i, y, e)))); \{}}} : @z3: Ae.Known(Nat.is_eq(n, W.Size(k))) -> Goal(x, h, W.Tr.val(t), Nt.Wd.arr{p, s, k, uw}, n, i, y, u, q, Flat.code())}(Ae.known(Nat.is_eq(n, W.Size(k)))))

# The function
# ------------

def Less(+m: Nat) -> Nat:
  Nat.add(63n, Nat.double(Nat.double(m)))

def four(+m: Nat) -> {Nat.double(Nat.double(m)) == Nat.add(Nat.add(m, m), Nat.add(m, m)) : Nat}:
  %Equal.sym(Nat, Nat.double(m), Nat.add(m, m), Nu.double.add(m)) : {Nat.double(_) == Nat.add(Nat.add(m, m), Nat.add(m, m)) : Nat}
  Nu.double.add(Nat.add(m, m))

def big(+m: Nat) -> Gc.Le(Nat.add(32n, 2n+Nat.add(m, Nat.add(m, 8n))), Less(m)):
  %Equal.sym(Nat, Nat.double(Nat.double(m)), Nat.add(Nat.add(m, m), Nat.add(m, m)), four(m)) : Gc.Le(Nat.add(32n, 2n+Nat.add(m, Nat.add(m, 8n))), Nat.add(63n, _))
  L.le([m], Nil{}, L.P{L.C{32n}, L.P{L.C{2n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}}}, L.P{L.C{63n}, L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}}, {==})

def Lots(+m: Nat) -> Jb.Steps(32n, 0n, Less(m)):
  L.le([Nat.double(Nat.double(m))], Nil{}, L.C{64n}, L.P{L.C{1n}, L.P{L.C{63n}, L.V{0n}}}, {==})

def all.args(+w: Nt.Wd, +a: U32, +b: U32, +u: Nt.Wd) -> {Args(w, Tn.Wn(U32.to_nat(a)), U32.to_nat(b), u) == [w, Ts.Wu(a), u, Ts.Wu(b)] : List<&2, Nt.Wd>}:
  %Ta.u.word(a) : {Args(w, Tn.Wn(U32.to_nat(a)), U32.to_nat(b), u) == [w, _, u, Ts.Wu(b)] : List<&2, Nt.Wd>}
  %Ta.u.word(b) : {Args(w, Tn.Wn(U32.to_nat(a)), U32.to_nat(b), u) == [w, Tn.Wn(U32.to_nat(a)), u, _] : List<&2, Nt.Wd>}
  {==}

def Ts.write(x, fine, h, live, room, v, term, good, a, b, y, termy, goody, w, holds, u, holdsy, n):
  +m = Tu.Most(x)
  +i = U32.to_nat(b)
  +k = U32.to_nat(a)
  Tu.later(x, Room(), h, Fl.Val.write(v, k, i, y), n, Sl.Rt.tree.put(), [w, Ts.Wu(a), u, Ts.Wu(b)],
    (%all.args(w, a, b, u) : Ts.Finds(x, Room(), h, Fl.Val.write(v, k, i, y), Ss.Helper.run(x, Nd.Enough(x), Sl.Rt.tree.put(), _, h));
      Tk.fun(r => Ts.Finds(x, Room(), h, Fl.Val.write(v, k, i, y), r), x, 1n+Less(m), Sl.Rt.tree.put(), 4n, Code(), Args(w, Tn.Wn(k), i, u), h, Tk.put.found(x), {==},
        view(x, fine, h, v, w, k, i, y, u, Less(m), (live, (holds, (holdsy, (Rl.nil.holds(h), ((term, good), ((termy, goody), (Unit{}, (Dou.fits.u32(a), (Dou.fits.u32(a), (Dou.fits.u32(b), (Lots(m), (big(m), Jb.room.le(h, 133n, Room(), {==}, room))))))))))))), good, Tv.view(x, h, live, v, term, good, w, holds)))))
