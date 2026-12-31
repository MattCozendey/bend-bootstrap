# rt_list.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ../rt_list.bend as Me9
import ./sim_heap.bend as ShQ
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_spec.bend as Ss
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/impl.bend as Rt
import ../sim_pt.bend as Sp
import ../sim_heap.bend as Sh
import ../rt_kit.bend as Rk
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../rel.bend as Re
import ../sim_val.bend as Sv
import ../../impl.bend as Sl
import ./rt_kit.bend as RkQ
import ../sim_run.bend as Sr
import ../../../../Shared/proofs/kit.bend as K
import ./sim_pt.bend as SpQ

def more.got(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +zs: Gc.Tree, +w: Nt.Wd, +i: Nat, +c: Nt.Exp, +holds: Ss.Here.holds(h, Gc.Tree.cell{Nt.Cell.con{}, False{}, zs}, w), +u: Fl.Val, at: {Hp.Tree.at(zs, i) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}) ->
  Me9.Got(h, i, c, w, Re.Tree.of(u)):
  Me9.more.load(h, w, i, c, Re.Tree.of(u), Sh.pointer(h, Nt.Cell.con{}, {==}, False{}, zs, w, holds),
    ShQ.load(x, fine, h, live, Nt.Cell.con{}, {==}, False{}, zs, w, holds, i, Re.Tree.of(u), at, Sp.tree.value(u), Rt.L(0n), [w], Rk.exp.loc(h, 0n, [w], w, {==})))

def head.got(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +a: Fl.Val, +b: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), w),
  o: Gc.Alt({b == Fl.Val.nil{} : Fl.Val}, {Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)) == Rk.List.cell(Re.Tree.of(a), Re.Tree.of(b)) : Gc.Tree})) -> Me9.Got(h, 0n, Rt.L(0n), w, Re.Tree.of(a)):
  match o:
    case Inl{+e}:
      +ha = {(%e : Ss.Here.holds(h, Re.List.tree(_, Re.Tree.of(a), Re.Tree.of(_)), w); holds) : Ss.Here.holds(h, Re.Tree.of(a), w)}
      (w, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Me9.Part(0n, Rt.L(0n)), [w]), Nt.State.exp(Ss.Here.state(h), Rt.L(0n), [w]), Some{w}, Me9.one.part(h, a, w, term, 0n, Rt.L(0n), Sv.tree.word(Re.Tree.of(a), h, w, Sp.tree.value(a), ha)), Rk.exp.loc(h, 0n, [w], w, {==})), ha))
    case Inr{+e}:
      more.got(x, fine, h, live, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), w, 0n, Rt.L(0n), (%e : Ss.Here.holds(h, _, w); holds : Ss.Here.holds(h, Rk.List.cell(Re.Tree.of(a), Re.Tree.of(b)), w)), a, {==})

def tail.got(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +a: Fl.Val, +b: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), w),
  o: Gc.Alt({b == Fl.Val.nil{} : Fl.Val}, {Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)) == Rk.List.cell(Re.Tree.of(a), Re.Tree.of(b)) : Gc.Tree})) -> Me9.Got(h, 1n, Rt.W(Nt.Wd.nil{}), w, Re.Tree.of(b)):
  match o:
    case Inl{+e}:
      +ha = {(%e : Ss.Here.holds(h, Re.List.tree(_, Re.Tree.of(a), Re.Tree.of(_)), w); holds) : Ss.Here.holds(h, Re.Tree.of(a), w)}
      (Nt.Wd.nil{}, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Me9.Part(1n, Rt.W(Nt.Wd.nil{})), [w]), Nt.State.exp(Ss.Here.state(h), Rt.W(Nt.Wd.nil{}), [w]), Some{Nt.Wd.nil{}},
        Me9.one.part(h, a, w, term, 1n, Rt.W(Nt.Wd.nil{}), Sv.tree.word(Re.Tree.of(a), h, w, Sp.tree.value(a), ha)), Rk.exp.imm(h, Nt.Wd.nil{}, [w])),
        (%Equal.sym(Fl.Val, b, Fl.Val.nil{}, e) : Ss.Here.holds(h, Re.Tree.of(_), Nt.Wd.nil{}); Me9.nil.holds(h) : Ss.Here.holds(h, Re.Tree.of(b), Nt.Wd.nil{}))))
    case Inr{+e}:
      more.got(x, fine, h, live, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), w, 1n, Rt.W(Nt.Wd.nil{}), (%e : Ss.Here.holds(h, _, w); holds : Ss.Here.holds(h, Rk.List.cell(Re.Tree.of(a), Re.Tree.of(b)), w)), b, {==})

def SsQ.head(x, fine, h, live, a, b, term, w, holds, n):
  Me9.part.runs(x, n, Sl.Rt.head(), 0n, Rt.L(0n), w, h, Re.Tree.of(a), Me9.head.found(x), head.got(x, fine, h, live, a, b, term, w, holds, Rk.list.case(b, Re.Tree.of(a), Re.Tree.of(b))))

def SsQ.tail(x, fine, h, live, a, b, term, w, holds, n):
  Me9.part.runs(x, n, Sl.Rt.tail(), 1n, Rt.W(Nt.Wd.nil{}), w, h, Re.Tree.of(b), Me9.tail.found(x), tail.got(x, fine, h, live, a, b, term, w, holds, Rk.list.case(b, Re.Tree.of(a), Re.Tree.of(b))))

def cons.of(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, 2n), +a: Fl.Val, +b: Fl.Val, +v: Nt.Wd, +w: Nt.Wd, +one: Ss.Here.holds(h, Re.Tree.of(a), v), +two: Ss.Here.holds(h, Re.Tree.of(b), w), +n: Nat, +j: Sv.Ad,
  +ew: {w == Sv.Tree.word(Re.Tree.of(b), j) : Nt.Wd}, o: Me9.End.is(b, j, Re.Tree.of(a), Re.Tree.of(b))) -> SsQ.Gives(x, 2n, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), Nt.Ins.run(n, Me9.Cons.code(), [v, w], Ss.Here.state(h), Ss.Fix.fs(x))):
  match o:
    case Inl{+e}:
      +ha = {(%Equal.sym(Fl.Val, b, Fl.Val.nil{}, e) : Ss.Here.holds(h, Re.List.tree(_, Re.Tree.of(a), Re.Tree.of(_)), v); one) : Ss.Here.holds(h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), v)}
      +en = Me9.nil.word(h, w, (%e : Ss.Here.holds(h, Re.Tree.of(_), w); two))
      RkQ.gives.eq(x, 2n, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), Nt.Ins.run(n, Me9.Cons.code(), [v, w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Res.ret{v, Ss.Here.state(h)},
        Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Cons.code(), [v, w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.ret{Rt.L(0n)}, [v, w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Res.ret{v, Ss.Here.state(h)},
          Me9.cons.test(n, True{}, h, v, w, Ss.Fix.fs(x), (%Equal.sym(Nt.Wd, w, Nt.Wd.nil{}, en) : {Nt.Test.run(Nt.Test.nil{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==} : {Nt.Test.run(Nt.Test.nil{}, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>})),
          Sr.run.ret(n, Rt.L(0n), [v, w], Ss.Here.state(h), Ss.Fix.fs(x), v, Rk.exp.loc(h, 0n, [v, w], v, {==}))), RkQ.gives.old(x, 2n, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), v, live, ha))
    case Inr{(t, tree)}:
      RkQ.gives.eq(x, 2n, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), Nt.Ins.run(n, Me9.Cons.code(), [v, w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Cons.cell(), [v, w], Ss.Here.state(h), Ss.Fix.fs(x)),
        Me9.cons.test(n, False{}, h, v, w, Ss.Fix.fs(x), (%Equal.sym(Nt.Wd, w, Sv.Tree.word(Re.Tree.of(b), j), ew) : {Nt.Test.run(Nt.Test.nil{}, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; t : {Nt.Test.run(Nt.Test.nil{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>})),
        RkQ.cell.last(x, fine, n, Nt.Cell.con{}, [Rt.L(0n), Rt.L(1n)], 2n, [v, w], h, live, [v, w], Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)),
          Rk.exps.two(h, Rt.L(0n), Rt.L(1n), [v, w], v, w, Rk.exp.loc(h, 0n, [v, w], v, {==}), Rk.exp.loc(h, 1n, [v, w], w, {==})), Rk.all.two(h, Re.Tree.of(a), Re.Tree.of(b), v, w, one, two), {==}, room,
          Equal.sym(Gc.Tree, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), Rk.List.cell(Re.Tree.of(a), Re.Tree.of(b)), tree), +w2 => {==}))

def cons.run(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, 2n), +a: Fl.Val, +b: Fl.Val, +v: Nt.Wd, +w: Nt.Wd, +one: Ss.Here.holds(h, Re.Tree.of(a), v), +two: Ss.Here.holds(h, Re.Tree.of(b), w), +n: Nat,
  +good: Ss.T(Re.Val.is_good(b, Re.Place.value{})), e: Hp.Ex(Sv.Ad, j => {w == Sv.Tree.word(Re.Tree.of(b), j) : Nt.Wd})) -> SsQ.Gives(x, 2n, h, Re.Tree.of(Fl.Val.con{a, b}), Ss.Helper.run(x, n, Sl.Rt.cons(), [v, w], h)):
  (+j, ew) = e
  RkQ.gives.eq(x, 2n, h, Re.Tree.of(Fl.Val.con{a, b}), Ss.Helper.run(x, n, Sl.Rt.cons(), [v, w], h), Nt.Ins.run(n, Me9.Cons.code(), [v, w], Ss.Here.state(h), Ss.Fix.fs(x)),
    Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.cons()}, 2n, Me9.Cons.code(), [v, w], Ss.Here.state(h), Ss.Fix.fs(x), Me9.cons.found(x), {==}), cons.of(x, fine, h, live, room, a, b, v, w, one, two, n, j, ew, Me9.end.case(b, j, Re.Tree.of(a), Re.Tree.of(b), good)))

def SsQ.cons(x, fine, h, live, room, a, b, good, v, w, one, two, n):
  cons.run(x, fine, h, live, room, a, b, v, w, one, two, n, K.and.r(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), good), Sv.tree.word(Re.Tree.of(b), h, w, Sp.tree.value(b), two))
