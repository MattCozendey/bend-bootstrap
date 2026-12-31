# tree_down.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ./tree_job.bend as JbQ
import ./tree_up.bend as TupQ
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_spec.bend as Ss
import ../tree_job.bend as Jb
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/impl.bend as Rt
import ../sim_heap.bend as Sh
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../tree_up.bend as Tup
import ../tree_kit.bend as Tk
import ../rt_kit.bend as Rk
import ../../../../Shared/proofs/kit.bend as K
import ./sim_heap.bend as ShQ
import ../tree_down.bend as Me9
import ../walk_val.bend as W
import ./tree_spec.bend as TsQ
import ../tree_at.bend as Ta
import ../tree_look.bend as Lk
import ../tree_run.bend as Tu
import ../tree_num.bend as Tn
import ../../../../Shared/proofs/num.bend as N
import ../sim_run.bend as Sr
import ./tree_kit.bend as TkQ
import ../tree_view.bend as Tv
import ../../../../Shared/leaf.bend as Lf
import ./sim_pt.bend as SpQ
import ./sim_atoms.bend as SaQ
import ./sim_node.bend as NdQ
import ./rt_kit.bend as RkQ
import ./walk_runs.bend as RnQ
import ./walk_row.bend as RwQ
import ./tree_view.bend as TvQ
import ./tree_run.bend as TuQ
import ./tree_at.bend as TaQ
import ./tree_hop.bend as ThQ

def back(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), +k: Ss.Here, +a: Nat, +live: SsQ.Here.live(x, k), +after: Ss.Here.after(a, Jb.J.h(j), k), +le: Gc.Le(Nat.add(a, Tup.Path.room(Jb.J.ps(j))), Jb.J.room(j)), +z: Fl.Val, +fz: Tk.Fine(z), +w: Nt.Wd, +holds: Ss.Here.holds(k, Re.Tree.of(z), w), +q: Nat, +steps: Gc.Le(Tup.Path.len(Jb.J.ps(j)), q), +e: {Jb.J.write(j) == Some{z} : Maybe<&2, Fl.Val>}) ->
  JbQ.Want(x, j, Ss.Helper.run(x, q, Rt.Rt.tree.up(), [w, Jb.J.p(j)], k)):
  +r = Ss.Helper.run(x, q, Rt.Rt.tree.up(), [w, Jb.J.p(j)], k)
  +ps = Jb.J.ps(j)
  JbQ.gives.is(x, j, Some{z}, r, e, JbQ.finds.after(x, a, Tup.Path.room(ps), Jb.J.room(j), Jb.J.h(j), k, Some{Tup.Plug(ps, z)}, r, after, le,
    (Tup.plug.fine(ps, z, JbQ.ok.fp(x, j, ok), fz), TupQ.up(ps, x, fine, q, steps, JbQ.ok.fp(x, j, ok), k, live, Sh.room.after(a, Jb.J.h(j), k, after, Tup.Path.room(ps), Jb.room.le(Jb.J.h(j), Nat.add(a, Tup.Path.room(ps)), Jb.J.room(j), le, JbQ.ok.room(x, j, ok))), z, fz, w, holds, Jb.J.p(j), Sh.keep(a, Jb.J.h(j), k, after, Tup.Path.tree(ps), Jb.J.p(j), JbQ.ok.p(x, j, ok))))))

def leaf.up(+x: Ss.Fix, +j: Jb.Job, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +k: Ss.Here, +g1: {Nt.Wds.get(Nt.Wds.snoc(ls, w), l) == Some{w} : Maybe<&2, Nt.Wd>}, +g4: {Nt.Wds.get(Nt.Wds.snoc(ls, w), 4n) == Some{Jb.J.p(j)} : Maybe<&2, Nt.Wd>}, q: Nat, +pos: Gc.Le(1n+Tup.Path.len(Jb.J.ps(j)), q),
  go: @+q1: Nat -> Gc.Le(Tup.Path.len(Jb.J.ps(j)), q1) -> JbQ.Want(x, j, Ss.Helper.run(x, q1, Rt.Rt.tree.up(), [w, Jb.J.p(j)], k))) -> JbQ.Want(x, j, Tk.Run(x, q, Rt.Go(Rt.Rt.tree.up(), [Rt.L(l), Rt.L(4n)]), Nt.Wds.snoc(ls, w), k)):
  match q pos:
    case 0n s:
      K.ff(JbQ.Want(x, j, Tk.Run(x, 0n, Rt.Go(Rt.Rt.tree.up(), [Rt.L(l), Rt.L(4n)]), Nt.Wds.snoc(ls, w), k)), s)
    case 1n+(+q1) s:
      +l1 = Nt.Wds.snoc(ls, w)
      Tk.go(r => JbQ.Want(x, j, r), x, q1, Rt.Rt.tree.up(), [Rt.L(l), Rt.L(4n)], l1, k, [w, Jb.J.p(j)], Rk.exps.two(k, Rt.L(l), Rt.L(4n), l1, w, Jb.J.p(j), Tk.loc(k, l, l1, w, g1), Tk.loc(k, 4n, l1, Jb.J.p(j), g4)), go(q1)(s))

def leaf.made(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), +l: Nat, +ls: List<&2, Nt.Wd>, +g3: {Nt.Wds.get(ls, 3n) == Some{Jb.J.u(j)} : Maybe<&2, Nt.Wd>}, gl: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), l) == Some{w} : Maybe<&2, Nt.Wd>}, g4: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), 4n) == Some{Jb.J.p(j)} : Maybe<&2, Nt.Wd>}, +pos: Gc.Le(1n, Jb.J.e(j)), +e: {Jb.J.write(j) == Some{W.Leaf(Jb.J.y(j))} : Maybe<&2, Fl.Val>},
  made: ShQ.Made.here(x, Jb.J.h(j), Me9.Leaf.cell(), [Jb.J.u(j)], Re.Val.tree(Me9.Leaf.list(Jb.J.y(j)), True{}))) -> JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Rt.Tree.leaf(l), ls, Jb.J.h(j))):
  (+w, (+k, (+ec, (+live, (+after, holds0))))) = made
  +y = Jb.J.y(j)
  +h = Jb.J.h(j)
  +fy = {JbQ.ok.fy(x, j, ok) : Tk.Fine(y)}
  +holds = {(%Me9.leaf.tree(h, y, fy, Jb.J.u(j), JbQ.ok.y(x, j, ok)) : Ss.Here.holds(k, _, w); holds0) : Ss.Here.holds(k, Re.Tree.of(W.Leaf(y)), w)}
  Me9.cell(r => JbQ.Want(x, j, r), x, Jb.J.q(j), Me9.Leaf.cell(), [Rt.L(3n)], Rt.Go(Rt.Rt.tree.up(), [Rt.L(l), Rt.L(4n)]), ls, h, [Jb.J.u(j)], w, k, Rk.exps.con(h, Rt.L(3n), Nil{}, ls, Jb.J.u(j), Nil{}, Tk.loc(h, 3n, ls, Jb.J.u(j), g3), Rk.exps.nil(h, ls)), ec,
    leaf.up(x, j, l, ls, w, k, gl(w), g4(w), Jb.J.q(j), Me9.one.not(Jb.J.q(j), Jb.J.e(j), Tup.Path.len(Jb.J.ps(j)), pos, JbQ.ok.steps(x, j, ok)),
      +q1 => +s => back(x, fine, j, ok, k, 1n, live, after, Me9.room.back(1n, Jb.J.e(j), Tup.Path.room(Jb.J.ps(j)), pos, {==}), W.Leaf(y), Me9.leaf.fine(y, fy), w, holds, q1, s, e)))

def leaf(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), +l: Nat, +ls: List<&2, Nt.Wd>, +g3: {Nt.Wds.get(ls, 3n) == Some{Jb.J.u(j)} : Maybe<&2, Nt.Wd>}, gl: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), l) == Some{w} : Maybe<&2, Nt.Wd>}, g4: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), 4n) == Some{Jb.J.p(j)} : Maybe<&2, Nt.Wd>}, +pos: Gc.Le(1n, Jb.J.e(j)), +e: {Jb.J.write(j) == Some{W.Leaf(Jb.J.y(j))} : Maybe<&2, Fl.Val>}) ->
  JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Rt.Tree.leaf(l), ls, Jb.J.h(j))):
  leaf.made(x, fine, j, ok, l, ls, g3, gl, g4, pos, e, ShQ.cell(x, fine, Jb.J.h(j), JbQ.ok.live(x, j, ok), Me9.Leaf.cell(), [Jb.J.u(j)], Re.Val.tree(Me9.Leaf.list(Jb.J.y(j)), True{}), Me9.all.one(Jb.J.h(j), Jb.J.y(j), Jb.J.u(j), JbQ.ok.y(x, j, ok)), ({==}, ({==}, {==})),
    Jb.room.le(Jb.J.h(j), 1n, Jb.J.room(j), Me9.room.any(1n, Jb.J.e(j), Tup.Path.room(Jb.J.ps(j)), pos, {==}), JbQ.ok.room(x, j, ok))))

def Below(e: Nat, +x: Ss.Fix) -> Type:
  match e:
    case 0n:
      Unit
    case 1n+(+p):
      @+j: Jb.Job -> JbQ.Ok(x, j) -> {Jb.J.e(j) == p : Nat} -> JbQ.Go(x, j)

def half.gives(+x: Ss.Fix, +j: Jb.Job, +b: Bool, +a: Fl.Val, +c: Fl.Val, +d: Bool, +wa: Nt.Wd, +p: Nt.Wd, +e: Nat, +q: Nat, +k: Ss.Here, +r: Nt.Res, +ev: {Jb.J.v(j) == W.Node(a, c) : Fl.Val}, +ee: {Jb.J.e(j) == 1n+e : Nat}, +e1: {Fl.Half.is(Jb.J.n(j), Nt.Nat.half(Jb.J.n(j))) == True{} : Bool}, +eb: {Nat.is_lt(Jb.J.i(j), Nt.Nat.half(Jb.J.n(j))) == b : Bool}, +after: Ss.Here.after(2n, Jb.J.h(j), k), g: JbQ.Want(x, Me9.Half(j, b, a, c, d, wa, p, e, q, k), r)) -> JbQ.Want(x, j, r):
  +m = Nt.Nat.half(Jb.J.n(j))
  +o = Fl.Val.write(Tk.Side(b, a, c), m, Ta.Place(b, Jb.J.i(j), m), Jb.J.y(j))
  +ps = Jb.J.ps(j)
  %Equal.sym(Fl.Val, Jb.J.v(j), W.Node(a, c), ev) : TsQ.Finds(x, Jb.J.room(j), Jb.J.h(j), Tup.Plug.maybe(ps, Fl.Val.write(_, Jb.J.n(j), Jb.J.i(j), Jb.J.y(j))), r)
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.write(W.Node(a, c), Jb.J.n(j), Jb.J.i(j), Jb.J.y(j)), Fl.Pick.val(b, Lk.Fst(a, c, o), Lk.Snd(a, c, o)), Me9.write.side(b, a, c, Jb.J.n(j), Jb.J.i(j), Jb.J.y(j), e1, eb)) : TsQ.Finds(x, Jb.J.room(j), Jb.J.h(j), Tup.Plug.maybe(ps, _), r)
  %Equal.sym(Maybe<&2, Fl.Val>, Tup.Plug.maybe(ps, Fl.Pick.val(b, Lk.Fst(a, c, o), Lk.Snd(a, c, o))), Tup.Plug.maybe(Con{Tup.Step{b, d, Tk.Side(Me9.Not(b), a, c)}, ps}, o), Me9.plug.side(b, a, c, d, ps, o)) : TsQ.Finds(x, Jb.J.room(j), Jb.J.h(j), _, r)
  JbQ.finds.after(x, 2n, Jb.Room(e, 2n+Tup.Path.room(ps)), Jb.J.room(j), Jb.J.h(j), k, Tup.Plug.maybe(Con{Tup.Step{b, d, Tk.Side(Me9.Not(b), a, c)}, ps}, o), r, after, Me9.room.half(Jb.J.e(j), e, Tup.Path.room(ps), ee), g)

def half.ok(+x: Ss.Fix, +j: Jb.Job, +ok: JbQ.Ok(x, j), +b: Bool, +a: Fl.Val, +c: Fl.Val, +fa: Tk.Fine(Tk.Side(b, a, c)), +fo: Tk.Fine(Tk.Side(Me9.Not(b), a, c)), +d: Bool, +wa: Nt.Wd, +p: Nt.Wd, +e: Nat, +q: Nat, +k: Ss.Here, +ee: {Jb.J.e(j) == 1n+e : Nat}, +eq: {Jb.J.q(j) == 1n+q : Nat}, +live: SsQ.Here.live(x, k), +after: Ss.Here.after(2n, Jb.J.h(j), k), +ha: Ss.Here.holds(k, Re.Tree.of(Tk.Side(b, a, c)), wa), +hp: Ss.Here.holds(k, Tup.Path.tree(Con{Tup.Step{b, d, Tk.Side(Me9.Not(b), a, c)}, Jb.J.ps(j)}), p)) -> JbQ.Ok(x, Me9.Half(j, b, a, c, d, wa, p, e, q, k)):
  +n = Jb.J.n(j)
  +h = Jb.J.h(j)
  +r = Tup.Path.room(Jb.J.ps(j))
  (live, (ha, (Sh.keep(2n, h, k, after, Re.Tree.of(Jb.J.y(j)), Jb.J.u(j), JbQ.ok.y(x, j, ok)), (hp, (fa, (JbQ.ok.fy(x, j, ok), ((fo, JbQ.ok.fp(x, j, ok)),
    (Tu.fits.next(e, n, (%ee : {N.fits(_, n) == True{} : Bool}; JbQ.ok.fe(x, j, ok))), (Tn.fits.half(n, JbQ.ok.fn(x, j, ok)), (Ta.place.fits(b, Jb.J.i(j), Nt.Nat.half(n), JbQ.ok.fi(x, j, ok)),
      (Me9.next.steps(Jb.J.e(j), e, Tup.Path.len(Jb.J.ps(j)), q, ee, (%eq : Jb.Steps(Jb.J.e(j), Tup.Path.len(Jb.J.ps(j)), _); JbQ.ok.steps(x, j, ok))), (Me9.next.big(x, Jb.J.e(j), e, q, ee, (%eq : Jb.Big(x, Jb.J.e(j), _); JbQ.ok.big(x, j, ok))),
        Sh.room.after(2n, h, k, after, Jb.Room(e, 2n+r), Jb.room.le(h, Nat.add(2n, Jb.Room(e, 2n+r)), Jb.J.room(j), Me9.room.half(Jb.J.e(j), e, r, ee), JbQ.ok.room(x, j, ok)))))))))))))))

def side.go(+x: Ss.Fix, +j: Jb.Job, +ok: JbQ.Ok(x, j), +b: Bool, +a: Fl.Val, +c: Fl.Val, +fa: Tk.Fine(Tk.Side(b, a, c)), +fo: Tk.Fine(Tk.Side(Me9.Not(b), a, c)), +ev: {Jb.J.v(j) == W.Node(a, c) : Fl.Val}, +e1: {Fl.Half.is(Jb.J.n(j), Nt.Nat.half(Jb.J.n(j))) == True{} : Bool}, +eb: {Nat.is_lt(Jb.J.i(j), Nt.Nat.half(Jb.J.n(j))) == b : Bool},
  +t: Bool, +z: Nt.Wd, +ep: Nt.Exp, +d: Bool, +p: Nt.Wd, +k: Ss.Here, +live: SsQ.Here.live(x, k), +after: Ss.Here.after(2n, Jb.J.h(j), k), +hp: Ss.Here.holds(k, Tup.Path.tree(Con{Tup.Step{b, d, Tk.Side(Me9.Not(b), a, c)}, Jb.J.ps(j)}), p),
  part: Tk.Part(k, ep, Me9.At2(j, t, z, p), Tk.Side(b, a, c)), +e: Nat, +ee: {Jb.J.e(j) == 1n+e : Nat}, q: Nat, +eq: {Jb.J.q(j) == q : Nat}, +sq: Gc.Le(1n, q), ih: Below(1n+e, x)) -> JbQ.Want(x, j, Tk.Run(x, q, Rt.Go(Rt.Rt.tree.down(), Me9.Side.es(b, Me9.Lo(t), ep)), Me9.At2(j, t, z, p), k)):
  match part q:
    case _ 0n:
      K.ff(JbQ.Want(x, j, Tk.Run(x, 0n, Rt.Go(Rt.Rt.tree.down(), Me9.Side.es(b, Me9.Lo(t), ep)), Me9.At2(j, t, z, p), k)), sq)
    case Tuple{+wa, Tuple{+ga, +ha}} 1n+(+q1):
      +s = Me9.Half(j, b, a, c, d, wa, p, e, q1, k)
      Tk.go(r => JbQ.Want(x, j, r), x, q1, Rt.Rt.tree.down(), Me9.Side.es(b, Me9.Lo(t), ep), Me9.At2(j, t, z, p), k, Jb.Args(s), Me9.side.exps(b, t, j, z, p, k, eb, ep, wa, ga),
        half.gives(x, j, b, a, c, d, wa, p, e, q1, k, Ss.Helper.run(x, q1, Rt.Rt.tree.down(), Jb.Args(s), k), ev, ee, e1, eb, after, ih(s)(half.ok(x, j, ok, b, a, c, fa, fo, d, wa, p, e, q1, k, ee, eq, live, after, ha, hp))({==})))

def Later(+x: Ss.Fix, +j: Jb.Job, +t: Bool, +z: Nt.Wd, +ep: Nt.Exp, +v: Fl.Val) -> Type:
  @+p: Nt.Wd -> @+k: Ss.Here -> SsQ.Here.live(x, k) -> Ss.Here.after(2n, Jb.J.h(j), k) -> Tk.Part(k, ep, Me9.At2(j, t, z, p), v)

def side.made(+x: Ss.Fix, +j: Jb.Job, +ok: JbQ.Ok(x, j), +b: Bool, +a: Fl.Val, +c: Fl.Val, +fa: Tk.Fine(Tk.Side(b, a, c)), +fo: Tk.Fine(Tk.Side(Me9.Not(b), a, c)), +ev: {Jb.J.v(j) == W.Node(a, c) : Fl.Val}, +e1: {Fl.Half.is(Jb.J.n(j), Nt.Nat.half(Jb.J.n(j))) == True{} : Bool}, +eb: {Nat.is_lt(Jb.J.i(j), Nt.Nat.half(Jb.J.n(j))) == b : Bool},
  +t: Bool, +z: Nt.Wd, +ep: Nt.Exp, +eo: Nt.Exp, +wo: Nt.Wd, +go: Tk.Exp.is(Jb.J.h(j), eo, Me9.At1(j, t, z), wo), part: Later(x, j, t, z, ep, Tk.Side(b, a, c)), +e: Nat, +ee: {Jb.J.e(j) == 1n+e : Nat}, ih: Below(1n+e, x),
  made: ShQ.Made.here(x, Jb.J.h(j), Tup.Step.cell(b), [wo, Jb.J.p(j)], Re.Pair.trees(Re.Tree.of(Tk.Side(Me9.Not(b), a, c)), Tup.Path.tree(Jb.J.ps(j))))) -> JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Me9.Side.code(b, Me9.Lo(t), ep, eo), Me9.At1(j, t, z), Jb.J.h(j))):
  (+p, (+k, (+ec, (+live, (+after0, holds0))))) = made
  +h = Jb.J.h(j)
  +after = {after0 : Ss.Here.after(2n, h, k)}
  +d = Nt.Cell.is_data(Tup.Step.cell(b), [wo, Jb.J.p(j)])
  +hp = {holds0 : Ss.Here.holds(k, Tup.Path.tree(Con{Tup.Step{b, d, Tk.Side(Me9.Not(b), a, c)}, Jb.J.ps(j)}), p)}
  Me9.cell(r => JbQ.Want(x, j, r), x, Jb.J.q(j), Tup.Step.cell(b), [eo, Rt.L(4n)], Rt.Go(Rt.Rt.tree.down(), Me9.Side.es(b, Me9.Lo(t), ep)), Me9.At1(j, t, z), h, [wo, Jb.J.p(j)], p, k, Rk.exps.two(h, eo, Rt.L(4n), Me9.At1(j, t, z), wo, Jb.J.p(j), go, Tk.loc(h, 4n, Me9.At1(j, t, z), Jb.J.p(j), Me9.at1.p(t, j, z))), ec,
    side.go(x, j, ok, b, a, c, fa, fo, ev, e1, eb, t, z, ep, d, p, k, live, after, hp, part(p)(k)(live)(after), e, ee, Jb.J.q(j), {==}, Me9.pos.steps(x, Jb.J.e(j), Jb.J.q(j), JbQ.ok.big(x, j, ok)), ih))

def side(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), +b: Bool, +a: Fl.Val, +c: Fl.Val, +fa: Tk.Fine(Tk.Side(b, a, c)), +fo: Tk.Fine(Tk.Side(Me9.Not(b), a, c)), +ev: {Jb.J.v(j) == W.Node(a, c) : Fl.Val}, +e1: {Fl.Half.is(Jb.J.n(j), Nt.Nat.half(Jb.J.n(j))) == True{} : Bool}, +eb: {Nat.is_lt(Jb.J.i(j), Nt.Nat.half(Jb.J.n(j))) == b : Bool},
  +t: Bool, +z: Nt.Wd, +ep: Nt.Exp, +eo: Nt.Exp, other: Tk.Part(Jb.J.h(j), eo, Me9.At1(j, t, z), Tk.Side(Me9.Not(b), a, c)), part: Later(x, j, t, z, ep, Tk.Side(b, a, c)), +e: Nat, +ee: {Jb.J.e(j) == 1n+e : Nat}, ih: Below(1n+e, x)) -> JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Me9.Side.code(b, Me9.Lo(t), ep, eo), Me9.At1(j, t, z), Jb.J.h(j))):
  (+wo, (+go, ho)) = other
  +h = Jb.J.h(j)
  side.made(x, j, ok, b, a, c, fa, fo, ev, e1, eb, t, z, ep, eo, wo, go, part, e, ee, ih,
    ShQ.cell(x, fine, h, JbQ.ok.live(x, j, ok), Tup.Step.cell(b), [wo, Jb.J.p(j)], Re.Pair.trees(Re.Tree.of(Tk.Side(Me9.Not(b), a, c)), Tup.Path.tree(Jb.J.ps(j))), Rk.all.two(h, Re.Tree.of(Tk.Side(Me9.Not(b), a, c)), Tup.Path.tree(Jb.J.ps(j)), wo, Jb.J.p(j), ho, JbQ.ok.p(x, j, ok)), Me9.step.shape(b, wo, Jb.J.p(j)),
      Jb.room.le(h, 2n, Jb.J.room(j), Me9.room.any(2n, Jb.J.e(j), Tup.Path.room(Jb.J.ps(j)), Me9.pos.of(Jb.J.e(j), e, ee), {==}), JbQ.ok.room(x, j, ok))))

def Halves(+x: Ss.Fix, +j: Jb.Job, +ex: Nt.Exp, +ey: Nt.Exp, +a: Fl.Val, +c: Fl.Val) -> Type:
  @+b: Bool -> @+more: List<&2, Nt.Wd> -> @+k: Ss.Here -> SsQ.Here.live(x, k) -> Ss.Here.after(2n, Jb.J.h(j), k) -> Tk.Part(k, Me9.Pick.exp(b, ex, ey), Con{Jb.J.w(j), more}, Tk.Side(b, a, c))

def halves.later(t: Bool, +x: Ss.Fix, +j: Jb.Job, +z: Nt.Wd, +ex: Nt.Exp, +ey: Nt.Exp, +a: Fl.Val, +c: Fl.Val, +b: Bool, g: Halves(x, j, ex, ey, a, c)) -> Later(x, j, t, z, Me9.Pick.exp(b, ex, ey), Tk.Side(b, a, c)):
  match t:
    case True{}:
      +p => +k => +live => +after => g(b)([Tn.Wn(Jb.J.n(j)), Tn.Wn(Jb.J.i(j)), Jb.J.u(j), Jb.J.p(j), Tn.Wn(Nt.Nat.half(Jb.J.n(j))), p])(k)(live)(after)
    case False{}:
      +p => +k => +live => +after => g(b)([Tn.Wn(Jb.J.n(j)), Tn.Wn(Jb.J.i(j)), Jb.J.u(j), Jb.J.p(j), z, Tn.Wn(Nt.Nat.half(Jb.J.n(j))), p])(k)(live)(after)

def halves.now(t: Bool, +x: Ss.Fix, +j: Jb.Job, +ok: JbQ.Ok(x, j), +z: Nt.Wd, +ex: Nt.Exp, +ey: Nt.Exp, +a: Fl.Val, +c: Fl.Val, +b: Bool, g: Halves(x, j, ex, ey, a, c)) -> Tk.Part(Jb.J.h(j), Me9.Pick.exp(b, ex, ey), Me9.At1(j, t, z), Tk.Side(b, a, c)):
  match t:
    case True{}:
      g(b)([Tn.Wn(Jb.J.n(j)), Tn.Wn(Jb.J.i(j)), Jb.J.u(j), Jb.J.p(j), Tn.Wn(Nt.Nat.half(Jb.J.n(j)))])(Jb.J.h(j))(JbQ.ok.live(x, j, ok))(Rk.after.up(2n, Jb.J.h(j), Jb.J.h(j), Sh.after.refl(Jb.J.h(j))))
    case False{}:
      g(b)([Tn.Wn(Jb.J.n(j)), Tn.Wn(Jb.J.i(j)), Jb.J.u(j), Jb.J.p(j), z, Tn.Wn(Nt.Nat.half(Jb.J.n(j)))])(Jb.J.h(j))(JbQ.ok.live(x, j, ok))(Rk.after.up(2n, Jb.J.h(j), Jb.J.h(j), Sh.after.refl(Jb.J.h(j))))

def push.pick(b: Bool, +x: Ss.Fix, +j: Jb.Job, +l: Nat, +ex: Nt.Exp, +ey: Nt.Exp, +ls: List<&2, Nt.Wd>, g: JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Me9.Side.code(b, l, Me9.Pick.exp(b, ex, ey), Me9.Pick.exp(Me9.Not(b), ex, ey)), ls, Jb.J.h(j)))) ->
  JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Sr.Pick(b, Me9.Side.code(True{}, l, ex, ey), Me9.Side.code(False{}, l, ey, ex)), ls, Jb.J.h(j))):
  match b:
    case True{}:
      g
    case False{}:
      g

def push(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), +a: Fl.Val, +c: Fl.Val, +good: Ss.T(Re.Val.is_good(W.Node(a, c), Re.Place.value{})), +ev: {Jb.J.v(j) == W.Node(a, c) : Fl.Val}, +e1: {Fl.Half.is(Jb.J.n(j), Nt.Nat.half(Jb.J.n(j))) == True{} : Bool}, +t: Bool, +z: Nt.Wd, +ex: Nt.Exp, +ey: Nt.Exp, one: Halves(x, j, ex, ey, a, c), two: Halves(x, j, ex, ey, a, c), +e: Nat, +ee: {Jb.J.e(j) == 1n+e : Nat}, ih: Below(1n+e, x)) ->
  JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Rt.Tree.push(Me9.Lo(t), ex, ey), Me9.At1(j, t, z), Jb.J.h(j))):
  +h = Jb.J.h(j)
  +m = Nt.Nat.half(Jb.J.n(j))
  +b = Nat.is_lt(Jb.J.i(j), m)
  +ls = Me9.At1(j, t, z)
  +l = Me9.Lo(t)
  Tk.two(r => JbQ.Want(x, j, r), x, Jb.J.q(j), b, Ta.Lt.test(), Rt.L(2n), Rt.L(l), Me9.Side.code(True{}, l, ex, ey), Me9.Side.code(False{}, l, ey, ex), ls, h, Tn.Wn(Jb.J.i(j)), Tn.Wn(m), Tk.loc(h, 2n, ls, Tn.Wn(Jb.J.i(j)), Me9.at1.i(t, j, z)), Tk.loc(h, l, ls, Tn.Wn(m), Me9.at1.n(t, j, z)), Tn.test.lt(Jb.J.i(j), m, JbQ.ok.fi(x, j, ok), Tn.fits.half(Jb.J.n(j), JbQ.ok.fn(x, j, ok))),
    push.pick(b, x, j, l, ex, ey, ls, side(x, fine, j, ok, b, a, c, Tk.node.fine(b, a, c, good), Tk.node.fine(Me9.Not(b), a, c, good), ev, e1, {==}, t, z, Me9.Pick.exp(b, ex, ey), Me9.Pick.exp(Me9.Not(b), ex, ey), halves.now(t, x, j, ok, z, ex, ey, a, c, Me9.Not(b), one), halves.later(t, x, j, z, ex, ey, a, c, b, two), e, ee, ih)))

def node.in(b: Bool, e: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), +a: Fl.Val, +c: Fl.Val, +good: Ss.T(Re.Val.is_good(W.Node(a, c), Re.Place.value{})), +ev: {Jb.J.v(j) == W.Node(a, c) : Fl.Val}, +e1: {Fl.Half.is(Jb.J.n(j), Nt.Nat.half(Jb.J.n(j))) == b : Bool}, +t: Bool, +z: Nt.Wd, +ex: Nt.Exp, +ey: Nt.Exp, one: Halves(x, j, ex, ey, a, c), two: Halves(x, j, ex, ey, a, c), +ee: {Jb.J.e(j) == e : Nat}, ih: Below(e, x)) ->
  JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Sr.Pick(b, Rt.Tree.push(Me9.Lo(t), ex, ey), Tu.None.code()), Me9.At1(j, t, z), Jb.J.h(j))):
  match b e:
    case False{} _:
      JbQ.none(x, j, ok, Jb.J.q(j), Me9.At1(j, t, z), Me9.write.odd(j, a, c, ev, e1))
    case True{} 0n:
      K.ff(JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Rt.Tree.push(Me9.Lo(t), ex, ey), Me9.At1(j, t, z), Jb.J.h(j))), (%Tu.fits.zero(Jb.J.n(j), (%ee : {N.fits(_, Jb.J.n(j)) == True{} : Bool}; JbQ.ok.fe(x, j, ok))) : {Fl.Half.is(_, Nt.Nat.half(_)) == True{} : Bool}; e1))
    case True{} 1n+(+p):
      push(x, fine, j, ok, a, c, good, ev, e1, t, z, ex, ey, one, two, p, ee, ih)

def node(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), +a: Fl.Val, +c: Fl.Val, +good: Ss.T(Re.Val.is_good(W.Node(a, c), Re.Place.value{})), +ev: {Jb.J.v(j) == W.Node(a, c) : Fl.Val}, +t: Bool, +z: Nt.Wd, +ex: Nt.Exp, +ey: Nt.Exp, one: Halves(x, j, ex, ey, a, c), two: Halves(x, j, ex, ey, a, c), +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: Below(e, x)) ->
  JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Rt.Tree.half(Rt.L(1n), Me9.Lo(t), Rt.Tree.push(Me9.Lo(t), ex, ey)), Me9.At(j, t, z), Jb.J.h(j))):
  +n = Jb.J.n(j)
  +h = Jb.J.h(j)
  Tu.half(r => JbQ.Want(x, j, r), x, Jb.J.q(j), n, JbQ.ok.fn(x, j, ok), Me9.Lo(t), Me9.At(j, t, z), h, Rt.Tree.push(Me9.Lo(t), ex, ey), Tk.loc(h, 1n, Me9.At(j, t, z), Tn.Wn(n), Me9.at0.n(t, j, z)), Me9.at1.m(t, j, z), Me9.at1.n(t, j, z),
    node.in(Fl.Half.is(n, Nt.Nat.half(n)), e, x, fine, j, ok, a, c, good, ev, {==}, t, z, ex, ey, one, two, ee, ih))

def cell.halves(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), +a: Fl.Val, +c: Fl.Val, +ev: {Jb.J.v(j) == W.Node(a, c) : Fl.Val}, +deep: Tv.Deep(Jb.J.w(j)), b: Bool, +more: List<&2, Nt.Wd>, +k: Ss.Here, +live: SsQ.Here.live(x, k), +after: Ss.Here.after(2n, Jb.J.h(j), k)) -> Tk.Part(k, Me9.Pick.exp(b, Nt.Exp.load{Rt.L(0n), 0n}, Nt.Exp.load{Rt.L(0n), 1n}), Con{Jb.J.w(j), more}, Tk.Side(b, a, c)):
  match b:
    case True{}:
      TkQ.node.part(True{}, x, fine, k, live, a, c, Jb.J.w(j), deep, (%ev : Ss.Here.holds(k, Re.Tree.of(_), Jb.J.w(j)); Sh.keep(2n, Jb.J.h(j), k, after, Re.Tree.of(Jb.J.v(j)), Jb.J.w(j), JbQ.ok.v(x, j, ok))), Rt.L(0n), Con{Jb.J.w(j), more}, Tk.loc(k, 0n, Con{Jb.J.w(j), more}, Jb.J.w(j), {==}))
    case False{}:
      TkQ.node.part(False{}, x, fine, k, live, a, c, Jb.J.w(j), deep, (%ev : Ss.Here.holds(k, Re.Tree.of(_), Jb.J.w(j)); Sh.keep(2n, Jb.J.h(j), k, after, Re.Tree.of(Jb.J.v(j)), Jb.J.w(j), JbQ.ok.v(x, j, ok))), Rt.L(0n), Con{Jb.J.w(j), more}, Tk.loc(k, 0n, Con{Jb.J.w(j), more}, Jb.J.w(j), {==}))

def flat.halves(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), +a: Fl.Val, +c: Fl.Val, +ev: {Jb.J.v(j) == W.Node(a, c) : Fl.Val}, +p: Nat, +s: Nat, +n: Nat, +uw: Bool, +ew: {Jb.J.w(j) == Nt.Wd.arr{p, s, n, uw} : Nt.Wd}, +b: Bool, +more: List<&2, Nt.Wd>, +k: Ss.Here, +live: SsQ.Here.live(x, k), +after: Ss.Here.after(2n, Jb.J.h(j), k)) -> Tk.Part(k, Me9.Pick.exp(b, Rt.Op1(Nt.Op.left{}, Rt.L(0n)), Rt.Op1(Nt.Op.right{}, Rt.L(0n))), Con{Jb.J.w(j), more}, Tk.Side(b, a, c)):
  +w1 = {Nt.Wd.arr{p, s, n, uw} : Nt.Wd}
  %Equal.sym(Nt.Wd, Jb.J.w(j), w1, ew) : Tk.Part(k, Me9.Pick.exp(b, Rt.Op1(Nt.Op.left{}, Rt.L(0n)), Rt.Op1(Nt.Op.right{}, Rt.L(0n))), Con{_, more}, Tk.Side(b, a, c))
  Me9.flat.part(b, k, p, s, n, uw, more, Tk.Side(b, a, c), TkQ.node.half(b, x, fine, k, live, a, c, w1, (%ew : Ss.Here.holds(k, Re.Tree.of(W.Node(a, c)), _); %ev : Ss.Here.holds(k, Re.Tree.of(_), Jb.J.w(j)); Sh.keep(2n, Jb.J.h(j), k, after, Re.Tree.of(Jb.J.v(j)), Jb.J.w(j), JbQ.ok.v(x, j, ok))), 0n, Con{w1, more}, {==}))

def leaf.at(t: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), +z: Nt.Wd, +pos: Gc.Le(1n, Jb.J.e(j)), +e: {Jb.J.write(j) == Some{W.Leaf(Jb.J.y(j))} : Maybe<&2, Fl.Val>}) -> JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Rt.Tree.leaf(Me9.Lo(t)), Me9.At(j, t, z), Jb.J.h(j))):
  match t:
    case True{}:
      leaf(x, fine, j, ok, 5n, Jb.Args(j), {==}, _ => {==}, _ => {==}, pos, e)
    case False{}:
      leaf(x, fine, j, ok, 6n, Nt.Wds.snoc(Jb.Args(j), z), {==}, _ => {==}, _ => {==}, pos, e)

def split(k: Nat, t: Lf.Leaf<Fl.Val>, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +j: Jb.Job, +ok: JbQ.Ok(x, j), +ist: Ss.T(W.Tr.is(k, t)), +ea: {Jb.J.v(j) == W.Tr.val(t) : Fl.Val}, +p: Nat, +s: Nat, +n: Nat, +uw: Bool, +ew: {Jb.J.w(j) == Nt.Wd.arr{p, s, n, uw} : Nt.Wd}, +en: {Jb.J.n(j) == W.Size(k) : Nat}, +lt: Tn.Lt(Jb.J.i(j), W.Size(k)), +c: Bool, +z: Nt.Wd, +e: Nat, +ee: {Jb.J.e(j) == e : Nat}, ih: Below(e, x)) ->
  JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Rt.Tree.split(Me9.Lo(c)), Me9.At(j, c, z), Jb.J.h(j))):
  match k t:
    case 0n _:
      +l = Me9.Lo(c)
      +ls = Me9.At(j, c, z)
      +h = Jb.J.h(j)
      Tk.two(r => JbQ.Want(x, j, r), x, Jb.J.q(j), True{}, Ta.Eq.test(), Rt.L(1n), Rt.One(), Rt.Tree.leaf(l), Me9.Split.code(l), ls, h, Tn.Wn(Jb.J.n(j)), Tn.Wn(1n), Tk.loc(h, 1n, ls, Tn.Wn(Jb.J.n(j)), Me9.at0.n(c, j, z)), Tk.imm(h, Tn.Wn(1n), ls), Ta.eq.is(Jb.J.n(j), 1n, JbQ.ok.fn(x, j, ok), {==}, True{}, (%Equal.sym(Nat, Jb.J.n(j), 1n, en) : {Nat.is_eq(_, 1n) == True{} : Bool}; {==})),
        leaf.at(c, x, fine, j, ok, z, Me9.pos.one(Jb.J.e(j), Jb.J.n(j), JbQ.ok.fe(x, j, ok), en), Me9.split.write(j, t, ist, ea, en, lt)))
    case 1n+(+k1) Lf.Leaf.one{_}:
      K.ff(JbQ.Want(x, j, Tk.Run(x, Jb.J.q(j), Rt.Tree.split(Me9.Lo(c)), Me9.At(j, c, z), Jb.J.h(j))), ist)
    case 1n+(+k1) Lf.Leaf.two{+a, +b}:
      +l = Me9.Lo(c)
      +ls = Me9.At(j, c, z)
      +h = Jb.J.h(j)
      +good = {Me9.split.good(Jb.J.v(j), W.Tr.val(Lf.Leaf.two{a, b}), JbQ.ok.fv(x, j, ok), ea) : Ss.T(Re.Val.is_good(W.Node(W.Tr.val(a), W.Tr.val(b)), Re.Place.value{}))}
      Tk.two(r => JbQ.Want(x, j, r), x, Jb.J.q(j), False{}, Ta.Eq.test(), Rt.L(1n), Rt.One(), Rt.Tree.leaf(l), Me9.Split.code(l), ls, h, Tn.Wn(Jb.J.n(j)), Tn.Wn(1n), Tk.loc(h, 1n, ls, Tn.Wn(Jb.J.n(j)), Me9.at0.n(c, j, z)), Tk.imm(h, Tn.Wn(1n), ls), Ta.eq.is(Jb.J.n(j), 1n, JbQ.ok.fn(x, j, ok), {==}, False{}, (%Equal.sym(Nat, Jb.J.n(j), W.Size(1n+k1), en) : {Nat.is_eq(_, 1n) == False{} : Bool}; Me9.twice.one(W.Size(k1)))),
        node(x, fine, j, ok, W.Tr.val(a), W.Tr.val(b), good, ea, c, z, Rt.Op1(Nt.Op.left{}, Rt.L(0n)), Rt.Op1(Nt.Op.right{}, Rt.L(0n)),
          d => more => k2 => live => after => flat.halves(x, fine, j, ok, W.Tr.val(a), W.Tr.val(b), ea, p, s, n, uw, ew, d, more, k2, live, after),
          d => more => k2 => live => after => flat.halves(x, fine, j, ok, W.Tr.val(a), W.Tr.val(b), ea, p, s, n, uw, ew, d, more, k2, live, after), e, ee, ih))
