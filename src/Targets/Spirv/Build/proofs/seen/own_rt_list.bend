# rt_list.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./own_sim_spec.bend as SsQ0
import ./plain_gc_spec.bend as Gc0
import ./plain_rt_kit.bend as Rk0
import ./plain_sim_run.bend as Sr0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./own_rt_kit.bend as RkQ0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/rt_list.bend as Me9
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./own_sim_heap.bend as ShQ0
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../../Compiler/Select/proofs/own/sim_val.bend as SvQ
import ../../../../../Compiler/Select/proofs/own/rt_list.bend as Me0
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/own/rt_kit.bend as RkQ
import ../../../../../Shared/proofs/kit.bend as K

def gives(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +u: Nat, +e: Nt.Exp, +w: Nt.Wd, +v: Nt.Wd, +h: Ss.Here, found: {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, 1n, Nt.Ins.ret{e}}} : Maybe<&2, Nt.Fun>},
  g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, [w]) == Some{v} : Maybe<&2, Nt.Wd>}) -> {SsQ0.Helper.run(own9, x, n, u, [w], h) == Nt.Res.ret{v, SsQ.Here.state(own9, h)} : Nt.Res}:
  +fs = Ss.Fix.fs(x)
  Equal.trans(Nt.Res, Gc0.Fn.run(own9, n, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs), Gv9.Ins.run(own9, n, Nt.Ins.ret{e}, [w], SsQ.Here.state(own9, h), fs), Nt.Res.ret{v, SsQ.Here.state(own9, h)},
    Rk0.fn.run(own9, n, Nt.Fn.rt{u}, 1n, Nt.Ins.ret{e}, [w], SsQ.Here.state(own9, h), fs, found, {==}), Sr0.run.ret(own9, n, e, [w], SsQ.Here.state(own9, h), fs, v, g))

# the same for a function without a mark
def free.gives(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +u: Nat, +e: Nt.Exp, +w: Nt.Wd, +v: Nt.Wd, +h: Ss.Here, found: {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, 1n, Nt.Ins.ret{e}}} : Maybe<&2, Nt.Fun>},
  g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, [w]) == Some{v} : Maybe<&2, Nt.Wd>}, no: {Ck.Is.bulk(Nt.Fn.rt{u}) == False{} : Bool}) -> {SsQ0.Helper.run(own9, x, n, u, [w], h) == Nt.Res.ret{v, SsQ.Here.state(own9, h)} : Nt.Res}:
  +fs = Ss.Fix.fs(x)
  Equal.trans(Nt.Res, Gc0.Fn.run(own9, n, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs), Gv9.Ins.run(own9, n, Nt.Ins.ret{e}, [w], SsQ.Here.state(own9, h), fs), Nt.Res.ret{v, SsQ.Here.state(own9, h)},
    Rk0.free.run(own9, n, Nt.Fn.rt{u}, 1n, Nt.Ins.ret{e}, [w], SsQ.Here.state(own9, h), fs, found, {==}, no), Sr0.run.ret(own9, n, e, [w], SsQ.Here.state(own9, h), fs, v, g))

def one.part(+own9: Ow.Own, +h: Ss.Here, +a: Fl.Val, +w: Nt.Wd, term: Ss.T(Fl.Val.is_term(a)), +i: Nat, +c: Nt.Exp, e: Hp.Ex(Sv.Ad, j => {w == Sv.Tree.word(Re.Tree.of(a), j) : Nt.Wd})) ->
  {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Me9.Part(i, c), [w]) == Gv9.State.exp(own9, SsQ.Here.state(own9, h), c, [w]) : Maybe<&2, Nt.Wd>}:
  (+j, ew) = e
  RkQ0.exp.pick(own9, h, False{}, Nt.Test.con{}, Rt.L(0n), Nt.Exp.load{Rt.L(0n), i}, c, [w], RkQ0.test.one(own9, h, Nt.Test.con{}, Rt.L(0n), [w], w, False{}, RkQ0.exp.loc(own9, h, 0n, [w], w, {==}),
    (%Equal.sym(Nt.Wd, w, Sv.Tree.word(Re.Tree.of(a), j), ew) : {Nt.Test.run(Nt.Test.con{}, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; Sv.test.con(a, j, Nt.Wd.none{}, term) : {Nt.Test.run(Nt.Test.con{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>})))

def more.part(+own9: Ow.Own, +h: Ss.Here, +w: Nt.Wd, +i: Nat, +c: Nt.Exp, e: Hp.Ex(Nat, j => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, u} : Nt.Wd}))) ->
  {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Me9.Part(i, c), [w]) == Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.load{Rt.L(0n), i}, [w]) : Maybe<&2, Nt.Wd>}:
  (+j, (+u, ew)) = e
  RkQ0.exp.pick(own9, h, True{}, Nt.Test.con{}, Rt.L(0n), Nt.Exp.load{Rt.L(0n), i}, c, [w], RkQ0.test.one(own9, h, Nt.Test.con{}, Rt.L(0n), [w], w, True{}, RkQ0.exp.loc(own9, h, 0n, [w], w, {==}),
    (%Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, u}, ew) : {Nt.Test.run(Nt.Test.con{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==} : {Nt.Test.run(Nt.Test.con{}, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>})))

def Got(+own9: Ow.Own, +h: Ss.Here, +i: Nat, +c: Nt.Exp, +w: Nt.Wd, +z: Gc.Tree) -> Data:
  Hp.Ex(Nt.Wd, v => Gc.And({Gv9.State.exp(own9, SsQ.Here.state(own9, h), Me9.Part(i, c), [w]) == Some{v} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, z, v)))

def more.load(+own9: Ow.Own, +h: Ss.Here, +w: Nt.Wd, +i: Nat, +c: Nt.Exp, -z: Gc.Tree, e: Hp.Ex(Nat, j => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{Nt.Cell.con{}, False{}, j, u} : Nt.Wd})),
  r: Hp.Ex(Nt.Wd, v => Gc.And({Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.load{Rt.L(0n), i}, [w]) == Some{v} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, z, v)))) -> Got(own9, h, i, c, w, z):
  (+v, (g, hv)) = r
  (v, (Equal.trans(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, SsQ.Here.state(own9, h), Me9.Part(i, c), [w]), Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.load{Rt.L(0n), i}, [w]), Some{v}, more.part(own9, h, w, i, c, e), g), hv))

def more.got(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +zs: Gc.Tree, +w: Nt.Wd, +i: Nat, +c: Nt.Exp, +holds: SsQ.Here.holds(own9, h, Gc.Tree.cell{Nt.Cell.con{}, False{}, zs}, w), +u: Fl.Val, at: {Hp.Tree.at(zs, i) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}) ->
  Got(own9, h, i, c, w, Re.Tree.of(u)):
  more.load(own9, h, w, i, c, Re.Tree.of(u), ShQ.pointer(own9, h, Nt.Cell.con{}, {==}, False{}, zs, w, holds),
    ShQ0.load(own9, x, fine, h, live, Nt.Cell.con{}, {==}, False{}, zs, w, holds, i, Re.Tree.of(u), at, Sp.tree.value(u), Rt.L(0n), [w], RkQ0.exp.loc(own9, h, 0n, [w], w, {==})))

def head.got(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +a: Fl.Val, +b: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), w),
  o: Gc.Alt({b == Fl.Val.nil{} : Fl.Val}, {Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)) == Rk.List.cell(Re.Tree.of(a), Re.Tree.of(b)) : Gc.Tree})) -> Got(own9, h, 0n, Rt.L(0n), w, Re.Tree.of(a)):
  match o:
    case Inl{+e}:
      +ha = {(%e : SsQ.Here.holds(own9, h, Re.List.tree(_, Re.Tree.of(a), Re.Tree.of(_)), w); holds) : SsQ.Here.holds(own9, h, Re.Tree.of(a), w)}
      (w, (Equal.trans(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, SsQ.Here.state(own9, h), Me9.Part(0n, Rt.L(0n)), [w]), Gv9.State.exp(own9, SsQ.Here.state(own9, h), Rt.L(0n), [w]), Some{w}, one.part(own9, h, a, w, term, 0n, Rt.L(0n), SvQ.tree.word(own9, Re.Tree.of(a), h, w, Sp.tree.value(a), ha)), RkQ0.exp.loc(own9, h, 0n, [w], w, {==})), ha))
    case Inr{+e}:
      more.got(own9, x, fine, h, live, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), w, 0n, Rt.L(0n), (%e : SsQ.Here.holds(own9, h, _, w); holds : SsQ.Here.holds(own9, h, Rk.List.cell(Re.Tree.of(a), Re.Tree.of(b)), w)), a, {==})

def tail.got(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +a: Fl.Val, +b: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), w),
  o: Gc.Alt({b == Fl.Val.nil{} : Fl.Val}, {Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)) == Rk.List.cell(Re.Tree.of(a), Re.Tree.of(b)) : Gc.Tree})) -> Got(own9, h, 1n, Rt.W(Nt.Wd.nil{}), w, Re.Tree.of(b)):
  match o:
    case Inl{+e}:
      +ha = {(%e : SsQ.Here.holds(own9, h, Re.List.tree(_, Re.Tree.of(a), Re.Tree.of(_)), w); holds) : SsQ.Here.holds(own9, h, Re.Tree.of(a), w)}
      (Nt.Wd.nil{}, (Equal.trans(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, SsQ.Here.state(own9, h), Me9.Part(1n, Rt.W(Nt.Wd.nil{})), [w]), Gv9.State.exp(own9, SsQ.Here.state(own9, h), Rt.W(Nt.Wd.nil{}), [w]), Some{Nt.Wd.nil{}},
        one.part(own9, h, a, w, term, 1n, Rt.W(Nt.Wd.nil{}), SvQ.tree.word(own9, Re.Tree.of(a), h, w, Sp.tree.value(a), ha)), RkQ0.exp.imm(own9, h, Nt.Wd.nil{}, [w])),
        (%Equal.sym(Fl.Val, b, Fl.Val.nil{}, e) : SsQ.Here.holds(own9, h, Re.Tree.of(_), Nt.Wd.nil{}); Me0.nil.holds(own9, h) : SsQ.Here.holds(own9, h, Re.Tree.of(b), Nt.Wd.nil{}))))
    case Inr{+e}:
      more.got(own9, x, fine, h, live, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), w, 1n, Rt.W(Nt.Wd.nil{}), (%e : SsQ.Here.holds(own9, h, _, w); holds : SsQ.Here.holds(own9, h, Rk.List.cell(Re.Tree.of(a), Re.Tree.of(b)), w)), b, {==})

def part.runs(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +u: Nat, +i: Nat, +c: Nt.Exp, +w: Nt.Wd, +h: Ss.Here, -z: Gc.Tree, found: {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, 1n, Nt.Ins.ret{Me9.Part(i, c)}}} : Maybe<&2, Nt.Fun>}, g: Got(own9, h, i, c, w, z)) ->
  Sigma<Nt.Wd, v => Gc.And({SsQ0.Helper.run(own9, x, n, u, [w], h) == Nt.Res.ret{v, SsQ.Here.state(own9, h)} : Nt.Res}, SsQ.Here.holds(own9, h, z, v))>:
  (+v, (e, hv)) = g
  (v, (gives(own9, x, n, u, Me9.Part(i, c), w, v, h, found, e), hv))

# the same for a function without a mark
def free.part.runs(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +u: Nat, +i: Nat, +c: Nt.Exp, +w: Nt.Wd, +h: Ss.Here, -z: Gc.Tree, found: {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, 1n, Nt.Ins.ret{Me9.Part(i, c)}}} : Maybe<&2, Nt.Fun>}, g: Got(own9, h, i, c, w, z), no: {Ck.Is.bulk(Nt.Fn.rt{u}) == False{} : Bool}) ->
  Sigma<Nt.Wd, v => Gc.And({SsQ0.Helper.run(own9, x, n, u, [w], h) == Nt.Res.ret{v, SsQ.Here.state(own9, h)} : Nt.Res}, SsQ.Here.holds(own9, h, z, v))>:
  (+v, (e, hv)) = g
  (v, (free.gives(own9, x, n, u, Me9.Part(i, c), w, v, h, found, e, no), hv))

def SsQ0.head(own9, x, fine, h, live, a, b, term, w, holds, n):
  free.part.runs(own9, x, n, Sl.Rt.head(), 0n, Rt.L(0n), w, h, Re.Tree.of(a), Me9.head.found(x), head.got(own9, x, fine, h, live, a, b, term, w, holds, Rk.list.case(b, Re.Tree.of(a), Re.Tree.of(b))), {==})

def SsQ0.tail(own9, x, fine, h, live, a, b, term, w, holds, n):
  free.part.runs(own9, x, n, Sl.Rt.tail(), 1n, Rt.W(Nt.Wd.nil{}), w, h, Re.Tree.of(b), Me9.tail.found(x), tail.got(own9, x, fine, h, live, a, b, term, w, holds, Rk.list.case(b, Re.Tree.of(a), Re.Tree.of(b))), {==})

def cons.test(+own9: Ow.Own, +n: Nat, +b: Bool, +h: Ss.Here, +v: Nt.Wd, +w: Nt.Wd, +fs: List<&2, Nt.Fun>, t: {Nt.Test.run(Nt.Test.nil{}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Gv9.Ins.run(own9, n, Me9.Cons.code(), [v, w], SsQ.Here.state(own9, h), fs) == Gv9.Ins.run(own9, n, Sr.Pick(b, Nt.Ins.ret{Rt.L(0n)}, Me9.Cons.cell()), [v, w], SsQ.Here.state(own9, h), fs) : Nt.Res}:
  Sr0.run.if(own9, n, b, Nt.Test.nil{}, Rt.L(1n), Sl.Exp.any(), Nt.Ins.ret{Rt.L(0n)}, Me9.Cons.cell(), [v, w], SsQ.Here.state(own9, h), fs, RkQ0.test.one(own9, h, Nt.Test.nil{}, Rt.L(1n), [v, w], w, b, RkQ0.exp.loc(own9, h, 1n, [v, w], w, {==}), t))

def cons.of(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, 2n), +a: Fl.Val, +b: Fl.Val, +v: Nt.Wd, +w: Nt.Wd, +one: SsQ.Here.holds(own9, h, Re.Tree.of(a), v), +two: SsQ.Here.holds(own9, h, Re.Tree.of(b), w), +n: Nat, +j: Sv.Ad,
  +ew: {w == Sv.Tree.word(Re.Tree.of(b), j) : Nt.Wd}, o: Me9.End.is(b, j, Re.Tree.of(a), Re.Tree.of(b))) -> SsQ.Gives(own9, x, 2n, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), Gv9.Ins.run(own9, n, Me9.Cons.code(), [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x))):
  match o:
    case Inl{+e}:
      +ha = {(%Equal.sym(Fl.Val, b, Fl.Val.nil{}, e) : SsQ.Here.holds(own9, h, Re.List.tree(_, Re.Tree.of(a), Re.Tree.of(_)), v); one) : SsQ.Here.holds(own9, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), v)}
      +en = Me0.nil.word(own9, h, w, (%e : SsQ.Here.holds(own9, h, Re.Tree.of(_), w); two))
      RkQ.gives.eq(own9, x, 2n, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), Gv9.Ins.run(own9, n, Me9.Cons.code(), [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Res.ret{v, SsQ.Here.state(own9, h)},
        Equal.trans(Nt.Res, Gv9.Ins.run(own9, n, Me9.Cons.code(), [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Gv9.Ins.run(own9, n, Nt.Ins.ret{Rt.L(0n)}, [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Res.ret{v, SsQ.Here.state(own9, h)},
          cons.test(own9, n, True{}, h, v, w, Ss.Fix.fs(x), (%Equal.sym(Nt.Wd, w, Nt.Wd.nil{}, en) : {Nt.Test.run(Nt.Test.nil{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==} : {Nt.Test.run(Nt.Test.nil{}, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>})),
          Sr0.run.ret(own9, n, Rt.L(0n), [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x), v, RkQ0.exp.loc(own9, h, 0n, [v, w], v, {==}))), RkQ.gives.old(own9, x, 2n, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), v, live, ha))
    case Inr{(t, tree)}:
      RkQ.gives.eq(own9, x, 2n, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), Gv9.Ins.run(own9, n, Me9.Cons.code(), [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Gv9.Ins.run(own9, n, Me9.Cons.cell(), [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)),
        cons.test(own9, n, False{}, h, v, w, Ss.Fix.fs(x), (%Equal.sym(Nt.Wd, w, Sv.Tree.word(Re.Tree.of(b), j), ew) : {Nt.Test.run(Nt.Test.nil{}, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; t : {Nt.Test.run(Nt.Test.nil{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>})),
        RkQ0.cell.last(own9, x, fine, n, Nt.Cell.con{}, [Rt.L(0n), Rt.L(1n)], 2n, [v, w], h, live, [v, w], Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)),
          RkQ0.exps.two(own9, h, Rt.L(0n), Rt.L(1n), [v, w], v, w, RkQ0.exp.loc(own9, h, 0n, [v, w], v, {==}), RkQ0.exp.loc(own9, h, 1n, [v, w], w, {==})), RkQ.all.two(own9, h, Re.Tree.of(a), Re.Tree.of(b), v, w, one, two), Unit{}, {==}, room,
          Equal.sym(Gc.Tree, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), Rk.List.cell(Re.Tree.of(a), Re.Tree.of(b)), tree), +w2 => {==}))

def cons.run(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, 2n), +a: Fl.Val, +b: Fl.Val, +v: Nt.Wd, +w: Nt.Wd, +one: SsQ.Here.holds(own9, h, Re.Tree.of(a), v), +two: SsQ.Here.holds(own9, h, Re.Tree.of(b), w), +n: Nat,
  +good: Ss.T(Re.Val.is_good(b, Re.Place.value{})), e: Hp.Ex(Sv.Ad, j => {w == Sv.Tree.word(Re.Tree.of(b), j) : Nt.Wd})) -> SsQ.Gives(own9, x, 2n, h, Re.Tree.of(Fl.Val.con{a, b}), SsQ0.Helper.run(own9, x, n, Sl.Rt.cons(), [v, w], h)):
  (+j, ew) = e
  RkQ.gives.eq(own9, x, 2n, h, Re.Tree.of(Fl.Val.con{a, b}), SsQ0.Helper.run(own9, x, n, Sl.Rt.cons(), [v, w], h), Gv9.Ins.run(own9, n, Me9.Cons.code(), [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)),
    Rk0.free.run(own9, n, Nt.Fn.rt{Sl.Rt.cons()}, 2n, Me9.Cons.code(), [v, w], SsQ.Here.state(own9, h), Ss.Fix.fs(x), Me9.cons.found(x), {==}, {==}), cons.of(own9, x, fine, h, live, room, a, b, v, w, one, two, n, j, ew, Me9.end.case(b, j, Re.Tree.of(a), Re.Tree.of(b), good)))

def SsQ0.cons(own9, x, fine, h, live, room, a, b, good, v, w, one, two, n):
  cons.run(own9, x, fine, h, live, room, a, b, v, w, one, two, n, K.and.r(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), good), SvQ.tree.word(own9, Re.Tree.of(b), h, w, Sp.tree.value(b), two))
