# tree_at.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Select/proofs/own/tree_at.bend as Me0
import ./own_tree_kit.bend as TkQ0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/tree_at.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/tree_num.bend as Tn
import ./own_tree_run.bend as TuQ0
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/rt_kit.bend as RkQ
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/tree_kit.bend as Tk
import ../../../../../Compiler/Select/proofs/tree_run.bend as Tu
import ../../../../../Compiler/Select/proofs/walk_val.bend as W
import ../../../../../Compiler/Select/proofs/rt_fields.bend as Rf
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_val.bend as SvQ
import ../../../../../Compiler/Runtime/proofs/arr_els.bend as Ae
import ../../../../../Compiler/Select/proofs/tree_look.bend as Lk
import ./own_sim_spec.bend as SsQ0
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Compiler/Select/proofs/own/tree_run.bend as TuQ
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./own_rt_kit.bend as RkQ0
import ../../../../../Compiler/Runtime/proofs/arr_half.bend as Af
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Select/proofs/tree_view.bend as Tv
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ./plain_arr_cell.bend as Ace0
import ./own_sim_row.bend as SwQ0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Select/proofs/walk_tree.bend as Wt
import ./plain_arr_fast.bend as Aq0
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/arr_fast.bend as Aq
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../../Compiler/Select/proofs/walk_fast.bend as Fa
import ../../../../../Shared/leaf.bend as Lf
import ../../../../../Compiler/Select/proofs/own/sim_node.bend as NdQ
import ../../../../../Compiler/Select/proofs/own/walk_runs.bend as RnQ
import ../../../../../Compiler/Select/proofs/sim_funs.bend as Sd
import ../../../../../Shared/proofs/sums.bend as U
import ../../../../../Compiler/Select/proofs/walk_flow.bend as Wf
import ../../../../../Compiler/Select/proofs/own/tree_view.bend as TvQ
import ../../../../../Compiler/Select/proofs/tree_flow.bend as Tf
import ../../../../../Compiler/Select/proofs/own/tree_kit.bend as TkQ
import ./own_tree_spec.bend as TsQ0
import ../../../../../Shared/proofs/double.bend as Dou
import ../../../../../Compiler/Select/proofs/sim_node.bend as Nd
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../../Compiler/Select/proofs/tree_spec.bend as Ts

def G(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +n: Nat, +i: Nat, +q: Nat, +c: Nt.Ins) -> Data:
  Me0.Fd(own9, x, h, Fl.Val.look(v, n, i), TkQ0.Run(own9, x, q, c, Me9.Args(w, n, i), h))

def loc0(+own9: Ow.Own, +h: Ss.Here, +w: Nt.Wd, +n: Nat, +i: Nat) -> TkQ0.Exp.is(own9, h, Rt.L(0n), Me9.Args(w, n, i), w):
  TkQ0.loc(own9, h, 0n, Me9.Args(w, n, i), w, {==})

def loc1(+own9: Ow.Own, +h: Ss.Here, +w: Nt.Wd, +n: Nat, +i: Nat) -> TkQ0.Exp.is(own9, h, Rt.L(1n), Me9.Args(w, n, i), Tn.Wn(n)):
  TkQ0.loc(own9, h, 1n, Me9.Args(w, n, i), Tn.Wn(n), {==})

def loc2(+own9: Ow.Own, +h: Ss.Here, +w: Nt.Wd, +n: Nat, +i: Nat) -> TkQ0.Exp.is(own9, h, Rt.L(2n), Me9.Args(w, n, i), Tn.Wn(i)):
  TkQ0.loc(own9, h, 2n, Me9.Args(w, n, i), Tn.Wn(i), {==})

def leaf.val(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +u: Fl.Val, +fu: Tk.Fine(u), +w: Nt.Wd, +n: Nat, +i: Nat, +q: Nat, +y: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(u), y), +e1: {Nat.is_eq(n, 1n) == True{} : Bool}, +e2: {Nat.is_eq(i, 0n) == True{} : Bool}, +t: {Nt.Test.run(Nt.Test.data{}, y, Nt.Wd.none{}) == Some{Fl.Val.is_data(u)} : Maybe<&2, Bool>}, b: Bool, +eb: {Fl.Val.is_data(u) == b : Bool}) ->
  Me0.Fd(own9, x, h, Fl.Val.look(W.Leaf(u), n, i), TkQ0.Run(own9, x, q, Me9.Leaf.val(), [w, Tn.Wn(n), Tn.Wn(i), y], h)):
  match b:
    case False{}:
      +l4 = {[w, Tn.Wn(n), Tn.Wn(i), y] : List<&2, Nt.Wd>}
      TkQ0.one(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(W.Leaf(u), n, i), r), x, q, False{}, Nt.Test.data{}, Rt.L(3n), Nt.Ins.ret{Rt.L(3n)}, Tu.None.code(), l4, h, y, TkQ0.loc(own9, h, 3n, l4, y, {==}), (%eb : {Nt.Test.run(Nt.Test.data{}, y, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; t),
        TuQ0.none.run(own9, x, q, Sl.Row.most(), l4, h, live, Fl.Val.look(W.Leaf(u), n, i), (%Equal.sym(Bool, Fl.Val.is_data(u), False{}, eb) : {Fl.Val.when((Nat.is_eq(n, 1n) && Nat.is_eq(i, 0n)) && _, Some{u}) == None{} : Maybe<&2, Fl.Val>}; Me9.off.two(Nat.is_eq(n, 1n) && Nat.is_eq(i, 0n), Some{u}))))
    case True{}:
      +l4 = {[w, Tn.Wn(n), Tn.Wn(i), y] : List<&2, Nt.Wd>}
      TkQ0.one(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(W.Leaf(u), n, i), r), x, q, True{}, Nt.Test.data{}, Rt.L(3n), Nt.Ins.ret{Rt.L(3n)}, Tu.None.code(), l4, h, y, TkQ0.loc(own9, h, 3n, l4, y, {==}), (%eb : {Nt.Test.run(Nt.Test.data{}, y, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; t),
        (%Equal.sym(Bool, Nat.is_eq(n, 1n), True{}, e1) : Me0.Fd(own9, x, h, Fl.Val.when((_ && Nat.is_eq(i, 0n)) && Fl.Val.is_data(u), Some{u}), TkQ0.Run(own9, x, q, Nt.Ins.ret{Rt.L(3n)}, l4, h));
         %Equal.sym(Bool, Nat.is_eq(i, 0n), True{}, e2) : Me0.Fd(own9, x, h, Fl.Val.when(_ && Fl.Val.is_data(u), Some{u}), TkQ0.Run(own9, x, q, Nt.Ins.ret{Rt.L(3n)}, l4, h));
         %Equal.sym(Bool, Fl.Val.is_data(u), True{}, eb) : Me0.Fd(own9, x, h, Fl.Val.when(_, Some{u}), TkQ0.Run(own9, x, q, Nt.Ins.ret{Rt.L(3n)}, l4, h));
         TkQ0.ret(own9, r => Me0.Fd(own9, x, h, Some{u}, r), x, q, Rt.L(3n), l4, h, y, TkQ0.loc(own9, h, 3n, l4, y, {==}), (fu, RkQ.gives.old(own9, x, Sl.Row.most(), h, Re.Tree.of(u), y, live, holds)))))

def leaf.load(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +u: Fl.Val, fu: Tk.Fine(u), +w: Nt.Wd, +n: Nat, +i: Nat, +q: Nat, +e1: {Nat.is_eq(n, 1n) == True{} : Bool}, +e2: {Nat.is_eq(i, 0n) == True{} : Bool}, p: TkQ0.Part(own9, h, Nt.Exp.load{Rt.L(0n), 0n}, Me9.Args(w, n, i), u)) -> G(own9, x, h, W.Leaf(u), w, n, i, q, Me9.Leaf.load()):
  match fu p:
    case Tuple{+term, +good} Tuple{+y, Tuple{g, holds0}}:
      +holds = {holds0 : SsQ.Here.holds(own9, h, Re.Tree.of(u), y)}
      TkQ0.let(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(W.Leaf(u), n, i), r), x, q, Nt.Exp.load{Rt.L(0n), 0n}, Me9.Leaf.val(), Me9.Args(w, n, i), h, y, g,
        leaf.val(own9, x, h, live, u, (term, good), w, n, i, q, y, holds, e1, e2, Rf.data.word(u, y, term, good, SvQ.tree.word(own9, Re.Tree.of(u), h, y, Sp.tree.value(u), holds)), Fl.Val.is_data(u), {==}))

def leaf.in(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +u: Fl.Val, fu: Tk.Fine(u), +w: Nt.Wd, +n: Nat, +i: Nat, +fi: W.Fits(i), +q: Nat, +e1: {Nat.is_eq(n, 1n) == True{} : Bool}, p: TkQ0.Part(own9, h, Nt.Exp.load{Rt.L(0n), 0n}, Me9.Args(w, n, i), u), k: Ae.Known(Nat.is_eq(i, 0n))) -> G(own9, x, h, W.Leaf(u), w, n, i, q, Me9.Leaf.in()):
  match k:
    case Inl{+e2}:
      TkQ0.two(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(W.Leaf(u), n, i), r), x, q, True{}, Me9.Eq.test(), Rt.L(2n), Rt.W(Tn.Wn(0n)), Me9.Leaf.load(), Tu.None.code(), Me9.Args(w, n, i), h, Tn.Wn(i), Tn.Wn(0n), loc2(own9, h, w, n, i), TkQ0.imm(own9, h, Tn.Wn(0n), Me9.Args(w, n, i)), Me9.eq.is(i, 0n, fi, {==}, True{}, e2), leaf.load(own9, x, h, live, u, fu, w, n, i, q, e1, e2, p))
    case Inr{+e2}:
      TkQ0.two(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(W.Leaf(u), n, i), r), x, q, False{}, Me9.Eq.test(), Rt.L(2n), Rt.W(Tn.Wn(0n)), Me9.Leaf.load(), Tu.None.code(), Me9.Args(w, n, i), h, Tn.Wn(i), Tn.Wn(0n), loc2(own9, h, w, n, i), TkQ0.imm(own9, h, Tn.Wn(0n), Me9.Args(w, n, i)), Me9.eq.is(i, 0n, fi, {==}, False{}, e2),
        TuQ0.none.run(own9, x, q, Sl.Row.most(), Me9.Args(w, n, i), h, live, Fl.Val.look(W.Leaf(u), n, i), (%Equal.sym(Bool, Nat.is_eq(i, 0n), False{}, e2) : {Fl.Val.when((Nat.is_eq(n, 1n) && _) && Fl.Val.is_data(u), Some{u}) == None{} : Maybe<&2, Fl.Val>}; Me9.off.three(Nat.is_eq(n, 1n), Fl.Val.is_data(u), Some{u}))))

def leaf(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +u: Fl.Val, fu: Tk.Fine(u), +w: Nt.Wd, +n: Nat, +i: Nat, +fn: W.Fits(n), +fi: W.Fits(i), +q: Nat, p: TkQ0.Part(own9, h, Nt.Exp.load{Rt.L(0n), 0n}, Me9.Args(w, n, i), u), k: Ae.Known(Nat.is_eq(n, 1n))) -> G(own9, x, h, W.Leaf(u), w, n, i, q, Me9.Leaf.code()):
  match k:
    case Inl{+e1}:
      TkQ0.two(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(W.Leaf(u), n, i), r), x, q, True{}, Me9.Eq.test(), Rt.L(1n), Rt.One(), Me9.Leaf.in(), Tu.None.code(), Me9.Args(w, n, i), h, Tn.Wn(n), Tn.Wn(1n), loc1(own9, h, w, n, i), TkQ0.imm(own9, h, Tn.Wn(1n), Me9.Args(w, n, i)), Me9.eq.is(n, 1n, fn, {==}, True{}, e1), leaf.in(own9, x, h, live, u, fu, w, n, i, fi, q, e1, p, Ae.known(Nat.is_eq(i, 0n))))
    case Inr{+e1}:
      TkQ0.two(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(W.Leaf(u), n, i), r), x, q, False{}, Me9.Eq.test(), Rt.L(1n), Rt.One(), Me9.Leaf.in(), Tu.None.code(), Me9.Args(w, n, i), h, Tn.Wn(n), Tn.Wn(1n), loc1(own9, h, w, n, i), TkQ0.imm(own9, h, Tn.Wn(1n), Me9.Args(w, n, i)), Me9.eq.is(n, 1n, fn, {==}, False{}, e1),
        TuQ0.none.run(own9, x, q, Sl.Row.most(), Me9.Args(w, n, i), h, live, Fl.Val.look(W.Leaf(u), n, i), Lk.look.leaf.size(u, n, i, e1)))

def Before(+own9: Ow.Own, e: Nat, +x: Ss.Fix, +h: Ss.Here) -> Type:
  match e:
    case 0n:
      Unit
    case 1n+(+p):
      @+v: Fl.Val -> @+w: Nt.Wd -> @+n: Nat -> @+i: Nat -> @+q: Nat -> Tk.Fine(v) -> SsQ.Here.holds(own9, h, Re.Tree.of(v), w) -> {N.fits(p, n) == True{} : Bool} -> W.Fits(n) -> W.Fits(i) -> Gc.Le(Nat.add(p, 12n+TuQ.End(own9, h)), q) ->
        Me0.Fd(own9, x, h, Fl.Val.look(v, n, i), SsQ0.Helper.run(own9, x, q, Sl.Rt.tree.at(), Me9.Args(w, n, i), h))

def side.exps(+own9: Ow.Own, b: Bool, +h: Ss.Here, +w: Nt.Wd, +n: Nat, +i: Nat, +y: Nt.Wd, g: TkQ0.Exp.is(own9, h, Nt.Exp.load{Rt.L(0n), Af.Half.i(b)}, Me9.Ls4(w, n, i), y), +e: {Nat.is_lt(i, Nt.Nat.half(n)) == b : Bool}) -> {Gv9.State.exps(own9, SsQ.Here.state(own9, h), Me9.Side.es(b), Me9.Ls4(w, n, i)) == Some{Me9.Args(y, Nt.Nat.half(n), Me9.Place(b, i, Nt.Nat.half(n)))} : Maybe<&2, List<&2, Nt.Wd>>}:
  match b:
    case True{}:
      +m = Nt.Nat.half(n)
      RkQ0.exps.con(own9, h, Nt.Exp.load{Rt.L(0n), 0n}, [Rt.L(3n), Rt.L(2n)], Me9.Ls4(w, n, i), y, [Tn.Wn(m), Tn.Wn(i)], g,
        RkQ0.exps.two(own9, h, Rt.L(3n), Rt.L(2n), Me9.Ls4(w, n, i), Tn.Wn(m), Tn.Wn(i), TkQ0.loc(own9, h, 3n, Me9.Ls4(w, n, i), Tn.Wn(m), {==}), TkQ0.loc(own9, h, 2n, Me9.Ls4(w, n, i), Tn.Wn(i), {==})))
    case False{}:
      +m = Nt.Nat.half(n)
      +s = {Rt.Op.u32(Nt.Prim.u32_sub{}, Rt.L(2n), Rt.L(3n)) : Nt.Exp}
      RkQ0.exps.con(own9, h, Nt.Exp.load{Rt.L(0n), 1n}, [Rt.L(3n), s], Me9.Ls4(w, n, i), y, [Tn.Wn(m), Tn.Wn(Nat.sub(i, m))], g,
        RkQ0.exps.two(own9, h, Rt.L(3n), s, Me9.Ls4(w, n, i), Tn.Wn(m), Tn.Wn(Nat.sub(i, m)), TkQ0.loc(own9, h, 3n, Me9.Ls4(w, n, i), Tn.Wn(m), {==}),
          TkQ0.sub(own9, h, Rt.L(2n), Rt.L(3n), Me9.Ls4(w, n, i), i, m, K.lt.not(i, m, e), TkQ0.loc(own9, h, 2n, Me9.Ls4(w, n, i), Tn.Wn(i), {==}), TkQ0.loc(own9, h, 3n, Me9.Ls4(w, n, i), Tn.Wn(m), {==}))))

def node.go(+own9: Ow.Own, +p: Nat, q: Nat, +b: Bool, +x: Ss.Fix, +h: Ss.Here, +w: Nt.Wd, +n: Nat, +i: Nat, +v: Fl.Val, +fv: Tk.Fine(v), +fp: {N.fits(1n+p, n) == True{} : Bool}, +fn: W.Fits(n), +fi: W.Fits(i), +steps: Gc.Le(Nat.add(p, 13n+TuQ.End(own9, h)), q), +e: {Nat.is_lt(i, Nt.Nat.half(n)) == b : Bool},
  part: TkQ0.Part(own9, h, Nt.Exp.load{Rt.L(0n), Af.Half.i(b)}, Me9.Ls4(w, n, i), v), ih: Before(own9, 1n+p, x, h)) -> Me0.Fd(own9, x, h, Fl.Val.look(v, Nt.Nat.half(n), Me9.Place(b, i, Nt.Nat.half(n))), TkQ0.Run(own9, x, q, Me9.Node.go(b), Me9.Ls4(w, n, i), h)):
  match q part:
    case 0n _:
      K.ff(Me0.Fd(own9, x, h, Fl.Val.look(v, Nt.Nat.half(n), Me9.Place(b, i, Nt.Nat.half(n))), TkQ0.Run(own9, x, 0n, Me9.Node.go(b), Me9.Ls4(w, n, i), h)), L.lin([p, TuQ.End(own9, h)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.C{13n}, L.V{1n}}}, L.C{0n}}], (steps, Unit{}), {==}))
    case 1n+(+q1) Tuple{+y, Tuple{g, holds}}:
      +m = Nt.Nat.half(n)
      TkQ0.free.go(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(v, m, Me9.Place(b, i, m)), r), x, q1, Sl.Rt.tree.at(), Me9.Side.es(b), Me9.Ls4(w, n, i), h, Me9.Args(y, m, Me9.Place(b, i, m)), side.exps(own9, b, h, w, n, i, y, g, e),
        ih(v)(y)(m)(Me9.Place(b, i, m))(q1)(fv)(holds)(Tu.fits.next(p, n, fp))(Tn.fits.half(n, fn))(Me9.place.fits(b, i, m, fi))(L.lin([p, TuQ.End(own9, h), q1], L.P{L.V{0n}, L.P{L.C{12n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{13n}, L.V{1n}}}, L.P{L.C{1n}, L.V{2n}}}], (steps, Unit{}), {==})), {==})

def node.side(+own9: Ow.Own, e: Nat, +b: Bool, +q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +a: Fl.Val, +c: Fl.Val, +good: Ss.T(Re.Val.is_good(W.Node(a, c), Re.Place.value{})), +w: Nt.Wd, +deep: Tv.Deep(w), +holds: SsQ.Here.holds(own9, h, Re.Tree.of(W.Node(a, c)), w), +n: Nat, +i: Nat, +fe: {N.fits(e, n) == True{} : Bool}, +fn: W.Fits(n), +fi: W.Fits(i),
  +steps: Gc.Le(Nat.add(e, 12n+TuQ.End(own9, h)), q), +e1: {Fl.Half.is(n, Nt.Nat.half(n)) == True{} : Bool}, +eb: {Nat.is_lt(i, Nt.Nat.half(n)) == b : Bool}, ih: Before(own9, e, x, h)) -> Me0.Fd(own9, x, h, Fl.Val.look(W.Node(a, c), n, i), TkQ0.Run(own9, x, q, Me9.Node.go(b), Me9.Ls4(w, n, i), h)):
  match e:
    case 0n:
      K.ff(Me0.Fd(own9, x, h, Fl.Val.look(W.Node(a, c), n, i), TkQ0.Run(own9, x, q, Me9.Node.go(b), Me9.Ls4(w, n, i), h)), (%Tu.fits.zero(n, fe) : {Fl.Half.is(_, Nt.Nat.half(_)) == True{} : Bool}; e1))
    case 1n+(+p):
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.look(W.Node(a, c), n, i), Fl.Val.look(Tk.Side(b, a, c), Nt.Nat.half(n), Me9.Place(b, i, Nt.Nat.half(n))), Me9.node.look(b, a, c, n, i, e1, eb)) : Me0.Fd(own9, x, h, _, TkQ0.Run(own9, x, q, Me9.Node.go(b), Me9.Ls4(w, n, i), h))
      node.go(own9, p, q, b, x, h, w, n, i, Tk.Side(b, a, c), Tk.node.fine(b, a, c, good), fe, fn, fi, (%Equal.sym(Nat, Nat.add(p, 13n+TuQ.End(own9, h)), 1n+Nat.add(p, 12n+TuQ.End(own9, h)), K.add.succ(p, 12n+TuQ.End(own9, h))) : Gc.Le(_, q); steps), eb, TkQ0.node.part(own9, b, x, fine, h, live, a, c, w, deep, holds, Rt.L(0n), Me9.Ls4(w, n, i), TkQ0.loc(own9, h, 0n, Me9.Ls4(w, n, i), w, {==})), ih)

def node.pick(+own9: Ow.Own, b: Bool, -p: @-r: Nt.Res -> Data, +x: Ss.Fix, +q: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, k: p(TkQ0.Run(own9, x, q, Me9.Node.go(b), ls, h))) -> p(TkQ0.Run(own9, x, q, Sr.Pick(b, Me9.Node.go(True{}), Me9.Node.go(False{})), ls, h)):
  match b:
    case True{}:
      k
    case False{}:
      k

def node.in(+own9: Ow.Own, k: Bool, +e: Nat, +q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +a: Fl.Val, +c: Fl.Val, +good: Ss.T(Re.Val.is_good(W.Node(a, c), Re.Place.value{})), +w: Nt.Wd, +deep: Tv.Deep(w), +holds: SsQ.Here.holds(own9, h, Re.Tree.of(W.Node(a, c)), w), +n: Nat, +i: Nat, +fe: {N.fits(e, n) == True{} : Bool}, +fn: W.Fits(n), +fi: W.Fits(i),
  +steps: Gc.Le(Nat.add(e, 12n+TuQ.End(own9, h)), q), +e1: {Fl.Half.is(n, Nt.Nat.half(n)) == k : Bool}, ih: Before(own9, e, x, h)) -> Me0.Fd(own9, x, h, Fl.Val.look(W.Node(a, c), n, i), TkQ0.Run(own9, x, q, Sr.Pick(k, Me9.Node.in(), Tu.None.code()), Me9.Ls4(w, n, i), h)):
  match k:
    case False{}:
      +m = Nt.Nat.half(n)
      TuQ0.none.run(own9, x, q, Sl.Row.most(), Me9.Ls4(w, n, i), h, live, Fl.Val.look(W.Node(a, c), n, i), (%Equal.sym(Bool, Fl.Half.is(n, m), False{}, e1) : {Fl.Val.when(_, Fl.Pick.val(Nat.is_lt(i, m), Fl.Val.look(a, m, i), Fl.Val.look(c, m, Nat.sub(i, m)))) == None{} : Maybe<&2, Fl.Val>}; {==}))
    case True{}:
      +m = Nt.Nat.half(n)
      +b = Nat.is_lt(i, m)
      +ls = Me9.Ls4(w, n, i)
      TkQ0.two(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(W.Node(a, c), n, i), r), x, q, b, Me9.Lt.test(), Rt.L(2n), Rt.L(3n), Me9.Node.go(True{}), Me9.Node.go(False{}), ls, h, Tn.Wn(i), Tn.Wn(m), TkQ0.loc(own9, h, 2n, ls, Tn.Wn(i), {==}), TkQ0.loc(own9, h, 3n, ls, Tn.Wn(m), {==}), Tn.test.lt(i, m, fi, Tn.fits.half(n, fn)),
        node.pick(own9, b, r => Me0.Fd(own9, x, h, Fl.Val.look(W.Node(a, c), n, i), r), x, q, ls, h, node.side(own9, e, b, q, x, fine, h, live, a, c, good, w, deep, holds, n, i, fe, fn, fi, steps, e1, {==}, ih)))

def flat.gives(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +t: A.Sh, +es: List<&2, A.Row()>, +j: Nat, +sh: Gc.And(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), es)), +r: Nt.Res, +v: Fl.Val, +at: Wt.At(v, A.Row.tree(t, A.Row.or(A.Els.get(es, j)))), g: Ace0.Got(own9, t, es, j, SsQ.Here.state(own9, h), r)) -> Me0.Fd(own9, x, h, Some{v}, r):
  match sh at g:
    case Tuple{+ft, +fe} Tuple{+term, Tuple{+good, +e}} Tuple{+u, Tuple{+ev, reads}}:
      ((term, good), (%Equal.sym(Gc.Tree, Re.Tree.of(v), A.Row.tree(t, A.Row.or(A.Els.get(es, j))), e) : SsQ.Gives(own9, x, Sl.Row.most(), h, _, r);
        %Equal.sym(Maybe<&2, A.Row()>, A.Els.get(es, j), Some{u}, ev) : SsQ.Gives(own9, x, Sl.Row.most(), h, A.Row.tree(t, A.Row.or(_)), r);
        SwQ0.reads(own9, x, fine, h, live, room, t, u, ft, Ae.fine.get(A.Sh.r(t), es, j, u, fe, ev), r, reads)))

def flat.code(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +t: A.Sh, +es: List<&2, A.Row()>, +j: Nat, +sh: Gc.And(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), es)), +v: Fl.Val, +at: Wt.At(v, A.Row.tree(t, A.Row.or(A.Els.get(es, j)))), +q: Nat, +ls: List<&2, Nt.Wd>, g: Aq0.Read.of(own9, q, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x), t, es, j)) -> Me0.Fd(own9, x, h, Some{v}, TkQ0.Run(own9, x, 1n+q, Aq.Read.code(), ls, h)):
  match g:
    case Tuple{+u, Tuple{does, got}}:
      Tk.res.same(r => Me0.Fd(own9, x, h, Some{v}, r), TkQ0.Run(own9, x, 1n+q, Aq.Read.code(), ls, h), u, D0.does.ok(own9, Aq.Read.code(), q, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x), u, does), flat.gives(own9, x, fine, h, live, room, t, es, j, sh, u, v, at, got))

def flat.read(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, h, ds), +v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +p: Nat, +s: Nat, +k: Nat, +u: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, o: Fa.Opened(v, ds, p, s, k, sh, es, t), +i: Nat, +fi: W.Fits(i), +lt: Tn.Lt(i, W.Size(k)), +aa: Nt.Wd, q: Nat, +steps: Gc.Le(11n+TuQ.End(own9, h), q)) ->
  Me0.Fd(own9, x, h, Fl.Val.look(v, W.Size(k), i), TkQ0.Run(own9, x, q, Aq.Read.code(), [Nt.Wd.arr{p, s, k, u}, aa, Tn.Wn(i)], h)):
  match o q:
    case _ 0n:
      K.ff(Me0.Fd(own9, x, h, Fl.Val.look(v, W.Size(k), i), TkQ0.Run(own9, x, 0n, Aq.Read.code(), [Nt.Wd.arr{p, s, k, u}, aa, Tn.Wn(i)], h)), steps)
    case Tuple{+sees, Tuple{+len, Tuple{_, Tuple{+el, Tuple{+ea, Tuple{+ist, tree0}}}}}} 1n+(+q1):
      +tree = {tree0 : {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree}}
      +l3 = {[Nt.Wd.arr{p, s, k, u}, aa, Tn.Wn(i)] : List<&2, Nt.Wd>}
      +l1 = {K.lt.le(i, W.Size(k), lt) : Wf.Lt(i, W.Size(k))}
      +st = SsQ.Here.state(own9, h)
      +fl = Nt.State.flat(st)
      +now = {RnQ.flat.now(own9, x, h, ds, f) : A.Flat.is(fl, ds, Ss.Fix.max(x))}
      %Equal.sym(Fl.Val, v, W.Tr.val(t), ea) : Me0.Fd(own9, x, h, Fl.Val.look(_, W.Size(k), i), TkQ0.Run(own9, x, 1n+q1, Aq.Read.code(), l3, h))
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.look(W.Tr.val(t), W.Size(k), i), Some{W.Tr.at(k, t, i)}, Lk.look.hit(k, t, ist, i, lt)) : Me0.Fd(own9, x, h, _, TkQ0.Run(own9, x, 1n+q1, Aq.Read.code(), l3, h))
      flat.code(own9, x, fine, h, live, room, sh, es, Nat.add(i, s), el, W.Tr.at(k, t, i), Wt.at.tree(k, t, i, sh, s, es, ist, (%ea : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good), l1, tree), q1, l3,
        Aq0.read.run(own9, q1, p, s, k, u, aa, Tn.Wn(i), i, ds, sh, es, Ss.Fix.max(x), st, Ss.Fix.fs(x), Sd.get.found(x), Fa.num.run(U.U(i), i, fi, Fa.to.fits(i, fi)), As.flat.cap(fl, ds, Ss.Fix.max(x), NdQ.flats.most(own9, x, h, ds, f), now), now, sees, Fa.in.len(i, W.Size(k), s, A.Els.len(es), l1, len), SwQ0.roomy(own9, x, fine, h, live, room), steps))

def flat.lt(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, h, ds), +v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +p: Nat, +s: Nat, +k: Nat, +u: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, +o: Fa.Opened(v, ds, p, s, k, sh, es, t), +ea: {v == W.Tr.val(t) : Fl.Val}, +ist: Ss.T(W.Tr.is(k, t)), +fk: W.Fits(W.Size(k)), +i: Nat, +fi: W.Fits(i), +q: Nat, +steps: Gc.Le(11n+TuQ.End(own9, h), q), z: Ae.Known(Nat.is_lt(i, W.Size(k)))) ->
  G(own9, x, h, v, Nt.Wd.arr{p, s, k, u}, W.Size(k), i, q, Me9.Flat.in()):
  match z:
    case Inl{+e}:
      +w = {Nt.Wd.arr{p, s, k, u} : Nt.Wd}
      TkQ0.two(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(v, W.Size(k), i), r), x, q, True{}, Me9.Lt.test(), Rt.L(2n), Rt.L(1n), Aq.Read.code(), Tu.None.code(), Me9.Args(w, W.Size(k), i), h, Tn.Wn(i), Tn.Wn(W.Size(k)), loc2(own9, h, w, W.Size(k), i), loc1(own9, h, w, W.Size(k), i), Me9.lt.is(i, W.Size(k), fi, fk, True{}, e),
        flat.read(own9, x, fine, h, live, room, ds, f, v, good, p, s, k, u, sh, es, t, o, i, fi, e, Tn.Wn(W.Size(k)), q, steps))
    case Inr{+e}:
      +w = {Nt.Wd.arr{p, s, k, u} : Nt.Wd}
      TkQ0.two(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(v, W.Size(k), i), r), x, q, False{}, Me9.Lt.test(), Rt.L(2n), Rt.L(1n), Aq.Read.code(), Tu.None.code(), Me9.Args(w, W.Size(k), i), h, Tn.Wn(i), Tn.Wn(W.Size(k)), loc2(own9, h, w, W.Size(k), i), loc1(own9, h, w, W.Size(k), i), Me9.lt.is(i, W.Size(k), fi, fk, False{}, e),
        TuQ0.none.run(own9, x, q, Sl.Row.most(), Me9.Args(w, W.Size(k), i), h, live, Fl.Val.look(v, W.Size(k), i), (%Equal.sym(Fl.Val, v, W.Tr.val(t), ea) : {Fl.Val.look(_, W.Size(k), i) == None{} : Maybe<&2, Fl.Val>}; Lk.look.out(k, t, ist, i, e))))

def flat.eq(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, h, ds), +v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +p: Nat, +s: Nat, +k: Nat, +u: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, +o: Fa.Opened(v, ds, p, s, k, sh, es, t), +ea: {v == W.Tr.val(t) : Fl.Val}, +ist: Ss.T(W.Tr.is(k, t)), +fk: W.Fits(W.Size(k)), +n: Nat, +fn: W.Fits(n), +i: Nat, +fi: W.Fits(i), +q: Nat, +steps: Gc.Le(11n+TuQ.End(own9, h), q), z: Ae.Known(Nat.is_eq(n, W.Size(k)))) ->
  G(own9, x, h, v, Nt.Wd.arr{p, s, k, u}, n, i, q, Me9.Flat.code()):
  match z:
    case Inl{+e}:
      +w = {Nt.Wd.arr{p, s, k, u} : Nt.Wd}
      TkQ0.two(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(v, n, i), r), x, q, True{}, Me9.Eq.test(), Rt.L(1n), Sl.Exp.count(Rt.L(0n)), Me9.Flat.in(), Tu.None.code(), Me9.Args(w, n, i), h, Tn.Wn(n), Tn.Wn(W.Size(k)), loc1(own9, h, w, n, i), TkQ0.count(own9, h, Rt.L(0n), Me9.Args(w, n, i), p, s, k, u, loc0(own9, h, w, n, i)), Me9.eq.is(n, W.Size(k), fn, fk, True{}, e),
        (%Equal.sym(Nat, n, W.Size(k), K.eq.nat(n, W.Size(k), e)) : G(own9, x, h, v, w, _, i, q, Me9.Flat.in()); flat.lt(own9, x, fine, h, live, room, ds, f, v, good, p, s, k, u, sh, es, t, o, ea, ist, fk, i, fi, q, steps, Ae.known(Nat.is_lt(i, W.Size(k))))))
    case Inr{+e}:
      +w = {Nt.Wd.arr{p, s, k, u} : Nt.Wd}
      TkQ0.two(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(v, n, i), r), x, q, False{}, Me9.Eq.test(), Rt.L(1n), Sl.Exp.count(Rt.L(0n)), Me9.Flat.in(), Tu.None.code(), Me9.Args(w, n, i), h, Tn.Wn(n), Tn.Wn(W.Size(k)), loc1(own9, h, w, n, i), TkQ0.count(own9, h, Rt.L(0n), Me9.Args(w, n, i), p, s, k, u, loc0(own9, h, w, n, i)), Me9.eq.is(n, W.Size(k), fn, fk, False{}, e),
        TuQ0.none.run(own9, x, q, Sl.Row.most(), Me9.Args(w, n, i), h, live, Fl.Val.look(v, n, i), (%Equal.sym(Fl.Val, v, W.Tr.val(t), ea) : {Fl.Val.look(_, n, i) == None{} : Maybe<&2, Fl.Val>}; Lk.look.size(k, t, ist, n, i, e))))

def flat(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +n: Nat, +fn: W.Fits(n), +i: Nat, +fi: W.Fits(i), +q: Nat, +steps: Gc.Le(11n+TuQ.End(own9, h), q), g: TvQ.Flat(own9, x, h, v, w)) -> G(own9, x, h, v, w, n, i, q, Me9.Code()):
  match g:
    case Tuple{+ds, Tuple{+f, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{+ew, Tuple{+sh, Tuple{+es, Tuple{+t, Tuple{+sees, Tuple{+len, Tuple{+deep, Tuple{+el, Tuple{+ea, Tuple{+ist, tree0}}}}}}}}}}}}}}}}:
      +tree = {tree0 : {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree}}
      +w1 = {Nt.Wd.arr{p, s, k, u} : Nt.Wd}
      %Equal.sym(Nt.Wd, w, w1, ew) : G(own9, x, h, v, _, n, i, q, Me9.Code())
      TkQ0.one(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(v, n, i), r), x, q, True{}, Nt.Test.arr{}, Rt.L(0n), Me9.Flat.code(), Me9.Cell.code(), Me9.Args(w1, n, i), h, w1, loc0(own9, h, w1, n, i), {==},
        flat.eq(own9, x, fine, h, live, room, ds, f, v, good, p, s, k, u, sh, es, t, (sees, (len, (deep, (el, (ea, (ist, tree)))))), ea, ist, Tn.fits.pow(k, Tv.deep.lt(k, deep)), n, fn, i, fi, q, steps, Ae.known(Nat.is_eq(n, W.Size(k)))))

def cell.of(+own9: Ow.Own, +e: Nat, +q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +deep: Tv.Deep(w), +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +n: Nat, +i: Nat, +fe: {N.fits(e, n) == True{} : Bool}, +fn: W.Fits(n), +fi: W.Fits(i), +steps: Gc.Le(Nat.add(e, 12n+TuQ.End(own9, h)), q), s: Tk.Sort(v, w), ih: Before(own9, e, x, h)) ->
  G(own9, x, h, v, w, n, i, q, Me9.Cell.code()):
  match s:
    case Inl{Tuple{Tuple{+u, ev0}, t}}:
      +ev = {ev0 : {v == W.Leaf(u) : Fl.Val}}
      +sn = Tk.exact.of(v, w, Sl.Name.node(), 2n, term, TkQ.celled(own9, h, v, w, term, deep, holds))
      TkQ0.one(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(v, n, i), r), x, q, False{}, Tk.Node.test(), Rt.L(0n), Me9.Half.code(), Me9.Leaf.only(), Me9.Args(w, n, i), h, w, loc0(own9, h, w, n, i), (%ev : Tk.Says(Tk.Node.test(), w, Tf.Is(_, Sl.Name.node(), 2n)); sn),
      TkQ0.one(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(v, n, i), r), x, q, True{}, Tk.Leaf.test(), Rt.L(0n), Me9.Leaf.code(), Tu.None.code(), Me9.Args(w, n, i), h, w, loc0(own9, h, w, n, i), t,
        (%Equal.sym(Fl.Val, v, W.Leaf(u), ev) : G(own9, x, h, _, w, n, i, q, Me9.Leaf.code());
          leaf(own9, x, h, live, u, Tk.leaf.fine(u, (%ev : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good)), w, n, i, fn, fi, q, TkQ0.leaf.part(own9, x, fine, h, live, u, w, deep, (%ev : SsQ.Here.holds(own9, h, Re.Tree.of(_), w); holds), Rt.L(0n), Me9.Args(w, n, i), loc0(own9, h, w, n, i)), Ae.known(Nat.is_eq(n, 1n))))))
    case Inr{Tuple{no, Inl{Tuple{Tuple{+a, Tuple{+c, ev0}}, t}}}}:
      +ev = {ev0 : {v == W.Node(a, c) : Fl.Val}}
        TkQ0.one(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(v, n, i), r), x, q, True{}, Tk.Node.test(), Rt.L(0n), Me9.Half.code(), Me9.Leaf.only(), Me9.Args(w, n, i), h, w, loc0(own9, h, w, n, i), t,
          (%Equal.sym(Fl.Val, v, W.Node(a, c), ev) : G(own9, x, h, _, w, n, i, q, Rt.Tree.half(Rt.L(1n), 3n, Me9.Node.in()));
            TuQ0.half(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(W.Node(a, c), n, i), r), x, q, n, fn, 3n, Me9.Args(w, n, i), h, Me9.Node.in(), loc1(own9, h, w, n, i), {==}, {==},
              node.in(own9, Fl.Half.is(n, Nt.Nat.half(n)), e, q, x, fine, h, live, a, c, (%ev : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good), w, deep, (%ev : SsQ.Here.holds(own9, h, Re.Tree.of(_), w); holds), n, i, fe, fn, fi, steps, {==}, ih))))
    case Inr{Tuple{no, Inr{Tuple{no2, Tuple{f1, f2}}}}}:
      TkQ0.one(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(v, n, i), r), x, q, False{}, Tk.Node.test(), Rt.L(0n), Me9.Half.code(), Me9.Leaf.only(), Me9.Args(w, n, i), h, w, loc0(own9, h, w, n, i), no2,
        TkQ0.one(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(v, n, i), r), x, q, False{}, Tk.Leaf.test(), Rt.L(0n), Me9.Leaf.code(), Tu.None.code(), Me9.Args(w, n, i), h, w, loc0(own9, h, w, n, i), no,
          TuQ0.none.run(own9, x, q, Sl.Row.most(), Me9.Args(w, n, i), h, live, Fl.Val.look(v, n, i), Tf.none.look(v, n, i, f1, f2))))

def view(+own9: Ow.Own, +e: Nat, +q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +n: Nat, +i: Nat, +fe: {N.fits(e, n) == True{} : Bool}, +fn: W.Fits(n), +fi: W.Fits(i), +steps: Gc.Le(Nat.add(e, 12n+TuQ.End(own9, h)), q), z: TvQ.View(own9, x, h, v, w), ih: Before(own9, e, x, h)) ->
  G(own9, x, h, v, w, n, i, q, Me9.Code()):
  match z:
    case Inl{+deep}:
      TkQ0.one(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(v, n, i), r), x, q, False{}, Nt.Test.arr{}, Rt.L(0n), Me9.Flat.code(), Me9.Cell.code(), Me9.Args(w, n, i), h, w, loc0(own9, h, w, n, i), deep,
        cell.of(own9, e, q, x, fine, h, live, v, term, good, w, deep, holds, n, i, fe, fn, fi, steps, TkQ.kind(own9, h, v, w, term, good, deep, holds), ih))
    case Inr{g}:
      flat(own9, x, fine, h, live, room, v, good, w, n, fn, i, fi, q, L.lin([e, TuQ.End(own9, h), q], L.P{L.C{11n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{12n}, L.V{1n}}}, L.V{2n}}], (steps, Unit{}), {==}), g)

def step(+own9: Ow.Own, +e: Nat, +q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, f: Tk.Fine(v), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +n: Nat, +i: Nat, +fe: {N.fits(e, n) == True{} : Bool}, +fn: W.Fits(n), +fi: W.Fits(i), +steps: Gc.Le(Nat.add(e, 12n+TuQ.End(own9, h)), q), ih: Before(own9, e, x, h)) ->
  Me0.Fd(own9, x, h, Fl.Val.look(v, n, i), SsQ0.Helper.run(own9, x, q, Sl.Rt.tree.at(), Me9.Args(w, n, i), h)):
  match f:
    case Tuple{+term, +good}:
      TkQ0.free.fun(own9, r => Me0.Fd(own9, x, h, Fl.Val.look(v, n, i), r), x, q, Sl.Rt.tree.at(), 3n, Me9.Code(), Me9.Args(w, n, i), h, Tk.at.found(x), {==}, view(own9, e, q, x, fine, h, live, room, v, term, good, w, holds, n, i, fe, fn, fi, steps, TvQ.view(own9, x, h, live, v, term, good, w, holds), ih), {==})

def walk(+own9: Ow.Own, e: Nat, +q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, f: Tk.Fine(v), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +n: Nat, +i: Nat, +fe: {N.fits(e, n) == True{} : Bool}, +fn: W.Fits(n), +fi: W.Fits(i), +steps: Gc.Le(Nat.add(e, 12n+TuQ.End(own9, h)), q)) ->
  Me0.Fd(own9, x, h, Fl.Val.look(v, n, i), SsQ0.Helper.run(own9, x, q, Sl.Rt.tree.at(), Me9.Args(w, n, i), h)):
  match e:
    case 0n:
      step(own9, 0n, q, x, fine, h, live, room, v, f, w, holds, n, i, fe, fn, fi, steps, Unit{})
    case 1n+(+p):
      step(own9, 1n+p, q, x, fine, h, live, room, v, f, w, holds, n, i, fe, fn, fi, steps, v2 => w2 => n2 => i2 => q2 => f2 => h2 => fe2 => fn2 => fi2 => s2 => walk(own9, p, q2, x, fine, h, live, room, v2, f2, w2, h2, n2, i2, fe2, fn2, fi2, s2))

def TsQ0.look(own9, x, fine, h, live, room, v, term, good, a, b, w, holds, n):
  TuQ0.later(own9, x, Sl.Row.most(), h, Fl.Val.look(v, U32.to_nat(a), U32.to_nat(b)), n, Sl.Rt.tree.at(), [w, Ts.Wu(a), Ts.Wu(b)],
    (%Me9.all.args(w, a, b) : Me0.Fd(own9, x, h, Fl.Val.look(v, U32.to_nat(a), U32.to_nat(b)), SsQ0.Helper.run(own9, x, Nd.Enough(x), Sl.Rt.tree.at(), _, h));
      walk(own9, Nu.n32(), Nd.Enough(x), x, fine, h, live, room, v, (term, good), w, holds, U32.to_nat(a), U32.to_nat(b), Dou.fits.u32(a), Dou.fits.u32(a), Dou.fits.u32(b), Me0.all.steps(own9, x, h, live))))
