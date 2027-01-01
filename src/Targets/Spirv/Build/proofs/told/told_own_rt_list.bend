# rt_list.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Select/proofs/own/rt_list.bend as MeTz
import ./told_own_sim_heap.bend as ShQTz
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/rt_kit.bend as RkQ
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/rt_list.bend as Me9
import ../../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../../Compiler/Select/proofs/own/sim_val.bend as SvQ
import ../../../../../Compiler/Select/impl.bend as Sl
import ./told_own_rt_kit.bend as RkQTz
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Shared/proofs/kit.bend as K

def more.got(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +zs: Gc.Tree, +w: Nt.Wd, +i: Nat, +c: Nt.Exp, +holds: SsQ.Here.holds(own9, h, Gc.Tree.cell{Nt.Cell.con{}, False{}, zs}, w), +u: Fl.Val, at: {Hp.Tree.at(zs, i) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}) ->
  MeTz.Got(own9, h, i, c, w, Re.Tree.of(u)):
  MeTz.more.load(own9, h, w, i, c, Re.Tree.of(u), ShQ.pointer(own9, h, Nt.Cell.con{}, {==}, False{}, zs, w, holds),
    ShQTz.load(own9, x, fine, h, live, Nt.Cell.con{}, {==}, False{}, zs, w, holds, i, Re.Tree.of(u), at, Sp.tree.value(u), Rt.L(0n), [w], RkQ.exp.loc(own9, h, 0n, [w], w, {==})))

def head.got(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +a: Fl.Val, +b: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), w),
  o: Gc.Alt({b == Fl.Val.nil{} : Fl.Val}, {Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)) == Rk.List.cell(Re.Tree.of(a), Re.Tree.of(b)) : Gc.Tree})) -> MeTz.Got(own9, h, 0n, Rt.L(0n), w, Re.Tree.of(a)):
  match o:
    case Inl{+e}:
      +ha = {(%e : SsQ.Here.holds(own9, h, Re.List.tree(_, Re.Tree.of(a), Re.Tree.of(_)), w); holds) : SsQ.Here.holds(own9, h, Re.Tree.of(a), w)}
      (w, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(SsQ.Here.state(own9, h), Me9.Part(0n, Rt.L(0n)), [w]), Nt.State.exp(SsQ.Here.state(own9, h), Rt.L(0n), [w]), Some{w}, MeTz.one.part(own9, h, a, w, term, 0n, Rt.L(0n), SvQ.tree.word(own9, Re.Tree.of(a), h, w, Sp.tree.value(a), ha)), RkQ.exp.loc(own9, h, 0n, [w], w, {==})), ha))
    case Inr{+e}:
      more.got(own9, x, fine, h, live, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), w, 0n, Rt.L(0n), (%e : SsQ.Here.holds(own9, h, _, w); holds : SsQ.Here.holds(own9, h, Rk.List.cell(Re.Tree.of(a), Re.Tree.of(b)), w)), a, {==})

def tail.got(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +a: Fl.Val, +b: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), w),
  o: Gc.Alt({b == Fl.Val.nil{} : Fl.Val}, {Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)) == Rk.List.cell(Re.Tree.of(a), Re.Tree.of(b)) : Gc.Tree})) -> MeTz.Got(own9, h, 1n, Rt.W(Nt.Wd.nil{}), w, Re.Tree.of(b)):
  match o:
    case Inl{+e}:
      +ha = {(%e : SsQ.Here.holds(own9, h, Re.List.tree(_, Re.Tree.of(a), Re.Tree.of(_)), w); holds) : SsQ.Here.holds(own9, h, Re.Tree.of(a), w)}
      (Nt.Wd.nil{}, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(SsQ.Here.state(own9, h), Me9.Part(1n, Rt.W(Nt.Wd.nil{})), [w]), Nt.State.exp(SsQ.Here.state(own9, h), Rt.W(Nt.Wd.nil{}), [w]), Some{Nt.Wd.nil{}},
        MeTz.one.part(own9, h, a, w, term, 1n, Rt.W(Nt.Wd.nil{}), SvQ.tree.word(own9, Re.Tree.of(a), h, w, Sp.tree.value(a), ha)), RkQ.exp.imm(own9, h, Nt.Wd.nil{}, [w])),
        (%Equal.sym(Fl.Val, b, Fl.Val.nil{}, e) : SsQ.Here.holds(own9, h, Re.Tree.of(_), Nt.Wd.nil{}); MeTz.nil.holds(own9, h) : SsQ.Here.holds(own9, h, Re.Tree.of(b), Nt.Wd.nil{}))))
    case Inr{+e}:
      more.got(own9, x, fine, h, live, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), w, 1n, Rt.W(Nt.Wd.nil{}), (%e : SsQ.Here.holds(own9, h, _, w); holds : SsQ.Here.holds(own9, h, Rk.List.cell(Re.Tree.of(a), Re.Tree.of(b)), w)), b, {==})

def SsQTz.head(own9, x, fine, h, live, a, b, term, w, holds, n):
  MeTz.part.runs(own9, x, n, Sl.Rt.head(), 0n, Rt.L(0n), w, h, Re.Tree.of(a), Me9.head.found(x), head.got(own9, x, fine, h, live, a, b, term, w, holds, Rk.list.case(b, Re.Tree.of(a), Re.Tree.of(b))))

def SsQTz.tail(own9, x, fine, h, live, a, b, term, w, holds, n):
  MeTz.part.runs(own9, x, n, Sl.Rt.tail(), 1n, Rt.W(Nt.Wd.nil{}), w, h, Re.Tree.of(b), Me9.tail.found(x), tail.got(own9, x, fine, h, live, a, b, term, w, holds, Rk.list.case(b, Re.Tree.of(a), Re.Tree.of(b))))

def cons.of(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, 2n), +a: Fl.Val, +b: Fl.Val, +v: Nt.Wd, +w: Nt.Wd, +one: SsQ.Here.holds(own9, h, Re.Tree.of(a), v), +two: SsQ.Here.holds(own9, h, Re.Tree.of(b), w), +n: Nat, +j: Sv.Ad,
  +ew: {w == Sv.Tree.word(Re.Tree.of(b), j) : Nt.Wd}, o: Me9.End.is(b, j, Re.Tree.of(a), Re.Tree.of(b))) -> SsQTz.Gives(own9, x, 2n, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), Nt.Ins.run(n, Me9.Cons.code(), [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x))):
  match o:
    case Inl{+e}:
      +ha = {(%Equal.sym(Fl.Val, b, Fl.Val.nil{}, e) : SsQ.Here.holds(own9, h, Re.List.tree(_, Re.Tree.of(a), Re.Tree.of(_)), v); one) : SsQ.Here.holds(own9, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), v)}
      +en = MeTz.nil.word(own9, h, w, (%e : SsQ.Here.holds(own9, h, Re.Tree.of(_), w); two))
      RkQTz.gives.eq(own9, x, 2n, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), Nt.Ins.run(n, Me9.Cons.code(), [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Res.ret{v, SsQ.Here.state(own9, h)},
        Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Cons.code(), [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.ret{Rt.L(0n)}, [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Res.ret{v, SsQ.Here.state(own9, h)},
          MeTz.cons.test(own9, n, True{}, h, v, w, Ss.Fix.fs(x), (%Equal.sym(Nt.Wd, w, Nt.Wd.nil{}, en) : {Nt.Test.run(Nt.Test.nil{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==} : {Nt.Test.run(Nt.Test.nil{}, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>})),
          Sr.run.ret(n, Rt.L(0n), [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x), v, RkQ.exp.loc(own9, h, 0n, [v, w], v, {==}))), RkQTz.gives.old(own9, x, 2n, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), v, live, ha))
    case Inr{(t, tree)}:
      RkQTz.gives.eq(own9, x, 2n, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), Nt.Ins.run(n, Me9.Cons.code(), [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Cons.cell(), [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)),
        MeTz.cons.test(own9, n, False{}, h, v, w, Ss.Fix.fs(x), (%Equal.sym(Nt.Wd, w, Sv.Tree.word(Re.Tree.of(b), j), ew) : {Nt.Test.run(Nt.Test.nil{}, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; t : {Nt.Test.run(Nt.Test.nil{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>})),
        RkQTz.cell.last(own9, x, fine, n, Nt.Cell.con{}, [Rt.L(0n), Rt.L(1n)], 2n, [v, w], h, live, [v, w], Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)),
          RkQ.exps.two(own9, h, Rt.L(0n), Rt.L(1n), [v, w], v, w, RkQ.exp.loc(own9, h, 0n, [v, w], v, {==}), RkQ.exp.loc(own9, h, 1n, [v, w], w, {==})), RkQ.all.two(own9, h, Re.Tree.of(a), Re.Tree.of(b), v, w, one, two), Unit{}, {==}, room,
          Equal.sym(Gc.Tree, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), Rk.List.cell(Re.Tree.of(a), Re.Tree.of(b)), tree), +w2 => {==}))

def cons.run(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, 2n), +a: Fl.Val, +b: Fl.Val, +v: Nt.Wd, +w: Nt.Wd, +one: SsQ.Here.holds(own9, h, Re.Tree.of(a), v), +two: SsQ.Here.holds(own9, h, Re.Tree.of(b), w), +n: Nat,
  +good: Ss.T(Re.Val.is_good(b, Re.Place.value{})), e: Hp.Ex(Sv.Ad, j => {w == Sv.Tree.word(Re.Tree.of(b), j) : Nt.Wd})) -> SsQTz.Gives(own9, x, 2n, h, Re.Tree.of(Fl.Val.con{a, b}), SsQ.Helper.run(own9, x, n, Sl.Rt.cons(), [v, w], h)):
  (+j, ew) = e
  RkQTz.gives.eq(own9, x, 2n, h, Re.Tree.of(Fl.Val.con{a, b}), SsQ.Helper.run(own9, x, n, Sl.Rt.cons(), [v, w], h), Nt.Ins.run(n, Me9.Cons.code(), [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)),
    Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.cons()}, 2n, Me9.Cons.code(), [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x), Me9.cons.found(x), {==}), cons.of(own9, x, fine, h, live, room, a, b, v, w, one, two, n, j, ew, Me9.end.case(b, j, Re.Tree.of(a), Re.Tree.of(b), good)))

def SsQTz.cons(own9, x, fine, h, live, room, a, b, good, v, w, one, two, n):
  cons.run(own9, x, fine, h, live, room, a, b, v, w, one, two, n, K.and.r(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), good), SvQ.tree.word(own9, Re.Tree.of(b), h, w, Sp.tree.value(b), two))
