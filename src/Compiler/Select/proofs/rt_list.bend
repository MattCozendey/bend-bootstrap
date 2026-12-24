# selection: Rt.head, Rt.tail and Rt.cons
# =======================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./find.bend as F
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_pt.bend as Sp
import ./rt_kit.bend as Rk

# Functions that give an expression
# ---------------------------------

# the function u of one word returns e, whose word is v
def gives(x: Ss.Fix, +n: Nat, +u: Nat, +e: Nt.Exp, +w: Nt.Wd, +v: Nt.Wd, +h: Ss.Here, found: {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, 1n, Nt.Ins.ret{e}}} : Maybe<&2, Nt.Fun>},
  g: {Nt.State.exp(Ss.Here.state(h), e, [w]) == Some{v} : Maybe<&2, Nt.Wd>}) -> {Ss.Helper.run(x, n, u, [w], h) == Nt.Res.ret{v, Ss.Here.state(h)} : Nt.Res}:
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      +fs = F.Prog.funs(y, st, ps)
      Equal.trans(Nt.Res, Gc.Fn.run(n, Nt.Fn.rt{u}, [w], Ss.Here.state(h), fs), Nt.Ins.run(n, Nt.Ins.ret{e}, [w], Ss.Here.state(h), fs), Nt.Res.ret{v, Ss.Here.state(h)},
        Rk.fn.run(n, Nt.Fn.rt{u}, 1n, Nt.Ins.ret{e}, [w], Ss.Here.state(h), fs, found, {==}), Sr.run.ret(n, e, [w], Ss.Here.state(h), fs, v, g))

def head.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.head()}) == Some{Rt.Fun.head()} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{_, _, _, _, _}:
      {==}

def tail.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.tail()}) == Some{Rt.Fun.tail()} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{_, _, _, _, _}:
      {==}

def cons.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.cons()}) == Some{Rt.Fun.cons()} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{_, _, _, _, _}:
      {==}

# The head and the tail
# ---------------------

# the expression for the part i of the list w, or c when w is a list of one value
def Part(+i: Nat, +c: Nt.Exp) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.con{}, Rt.L(0n), Sl.Exp.any(), Nt.Exp.load{Rt.L(0n), i}, c}

# a list of one value is this value, and no cell of a list
def one.part(+h: Ss.Here, +a: Fl.Val, +w: Nt.Wd, term: Ss.T(Fl.Val.is_term(a)), +i: Nat, +c: Nt.Exp, e: Hp.Ex(Sv.Ad, j => {w == Sv.Tree.word(Re.Tree.of(a), j) : Nt.Wd})) ->
  {Nt.State.exp(Ss.Here.state(h), Part(i, c), [w]) == Nt.State.exp(Ss.Here.state(h), c, [w]) : Maybe<&2, Nt.Wd>}:
  (+j, ew) = e
  Rk.exp.pick(h, False{}, Nt.Test.con{}, Rt.L(0n), Nt.Exp.load{Rt.L(0n), i}, c, [w], Rk.test.one(h, Nt.Test.con{}, Rt.L(0n), [w], w, False{}, Rk.exp.loc(h, 0n, [w], w, {==}),
    (%Equal.sym(Nt.Wd, w, Sv.Tree.word(Re.Tree.of(a), j), ew) : {Nt.Test.run(Nt.Test.con{}, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; Sv.test.con(a, j, Nt.Wd.none{}, term) : {Nt.Test.run(Nt.Test.con{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>})))

# a longer one is a cell
def more.part(+h: Ss.Here, +w: Nt.Wd, +i: Nat, +c: Nt.Exp, e: Hp.Ex(Nat, j => {w == Nt.Wd.ptr{Nt.Cell.con{}, False{}, j} : Nt.Wd})) ->
  {Nt.State.exp(Ss.Here.state(h), Part(i, c), [w]) == Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Rt.L(0n), i}, [w]) : Maybe<&2, Nt.Wd>}:
  (+j, ew) = e
  Rk.exp.pick(h, True{}, Nt.Test.con{}, Rt.L(0n), Nt.Exp.load{Rt.L(0n), i}, c, [w], Rk.test.one(h, Nt.Test.con{}, Rt.L(0n), [w], w, True{}, Rk.exp.loc(h, 0n, [w], w, {==}),
    (%Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nt.Cell.con{}, False{}, j}, ew) : {Nt.Test.run(Nt.Test.con{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==} : {Nt.Test.run(Nt.Test.con{}, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>})))

# the word that Part gives
def Got(+h: Ss.Here, +i: Nat, +c: Nt.Exp, +w: Nt.Wd, +z: Gc.Tree) -> Data:
  Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(Ss.Here.state(h), Part(i, c), [w]) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, z, v)))

def more.load(+h: Ss.Here, +w: Nt.Wd, +i: Nat, +c: Nt.Exp, -z: Gc.Tree, e: Hp.Ex(Nat, j => {w == Nt.Wd.ptr{Nt.Cell.con{}, False{}, j} : Nt.Wd}),
  r: Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Rt.L(0n), i}, [w]) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, z, v)))) -> Got(h, i, c, w, z):
  (+v, (g, hv)) = r
  (v, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Part(i, c), [w]), Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Rt.L(0n), i}, [w]), Some{v}, more.part(h, w, i, c, e), g), hv))

def more.got(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +zs: Gc.Tree, +w: Nt.Wd, +i: Nat, +c: Nt.Exp, +holds: Ss.Here.holds(h, Gc.Tree.cell{Nt.Cell.con{}, False{}, zs}, w), +u: Fl.Val, at: {Hp.Tree.at(zs, i) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}) ->
  Got(h, i, c, w, Re.Tree.of(u)):
  more.load(h, w, i, c, Re.Tree.of(u), Sh.pointer(h, Nt.Cell.con{}, {==}, False{}, zs, w, holds),
    Sh.load(x, fine, h, live, Nt.Cell.con{}, {==}, False{}, zs, w, holds, i, Re.Tree.of(u), at, Sp.tree.value(u), Rt.L(0n), [w], Rk.exp.loc(h, 0n, [w], w, {==})))

# both cases of the list of a and b
def head.got(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +a: Fl.Val, +b: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), w),
  o: Gc.Alt({b == Fl.Val.nil{} : Fl.Val}, {Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)) == Rk.List.cell(Re.Tree.of(a), Re.Tree.of(b)) : Gc.Tree})) -> Got(h, 0n, Rt.L(0n), w, Re.Tree.of(a)):
  match o:
    case Inl{+e}:
      +ha = {(%e : Ss.Here.holds(h, Re.List.tree(_, Re.Tree.of(a), Re.Tree.of(_)), w); holds) : Ss.Here.holds(h, Re.Tree.of(a), w)}
      (w, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Part(0n, Rt.L(0n)), [w]), Nt.State.exp(Ss.Here.state(h), Rt.L(0n), [w]), Some{w}, one.part(h, a, w, term, 0n, Rt.L(0n), Sv.tree.word(Re.Tree.of(a), h, w, Sp.tree.value(a), ha)), Rk.exp.loc(h, 0n, [w], w, {==})), ha))
    case Inr{+e}:
      more.got(x, fine, h, live, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), w, 0n, Rt.L(0n), (%e : Ss.Here.holds(h, _, w); holds : Ss.Here.holds(h, Rk.List.cell(Re.Tree.of(a), Re.Tree.of(b)), w)), a, {==})

def nil.holds(h: Ss.Here) -> Ss.Here.holds(h, Re.Tree.of(Fl.Val.nil{}), Nt.Wd.nil{}):
  match h:
    case Ss.Here{_, _, _, _, _}:
      Inl{({==}, {==})}

def tail.got(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +a: Fl.Val, +b: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), w),
  o: Gc.Alt({b == Fl.Val.nil{} : Fl.Val}, {Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)) == Rk.List.cell(Re.Tree.of(a), Re.Tree.of(b)) : Gc.Tree})) -> Got(h, 1n, Rt.W(Nt.Wd.nil{}), w, Re.Tree.of(b)):
  match o:
    case Inl{+e}:
      +ha = {(%e : Ss.Here.holds(h, Re.List.tree(_, Re.Tree.of(a), Re.Tree.of(_)), w); holds) : Ss.Here.holds(h, Re.Tree.of(a), w)}
      (Nt.Wd.nil{}, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Part(1n, Rt.W(Nt.Wd.nil{})), [w]), Nt.State.exp(Ss.Here.state(h), Rt.W(Nt.Wd.nil{}), [w]), Some{Nt.Wd.nil{}},
        one.part(h, a, w, term, 1n, Rt.W(Nt.Wd.nil{}), Sv.tree.word(Re.Tree.of(a), h, w, Sp.tree.value(a), ha)), Rk.exp.imm(h, Nt.Wd.nil{}, [w])),
        (%Equal.sym(Fl.Val, b, Fl.Val.nil{}, e) : Ss.Here.holds(h, Re.Tree.of(_), Nt.Wd.nil{}); nil.holds(h) : Ss.Here.holds(h, Re.Tree.of(b), Nt.Wd.nil{}))))
    case Inr{+e}:
      more.got(x, fine, h, live, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), w, 1n, Rt.W(Nt.Wd.nil{}), (%e : Ss.Here.holds(h, _, w); holds : Ss.Here.holds(h, Rk.List.cell(Re.Tree.of(a), Re.Tree.of(b)), w)), b, {==})

def part.runs(+x: Ss.Fix, +n: Nat, +u: Nat, +i: Nat, +c: Nt.Exp, +w: Nt.Wd, +h: Ss.Here, -z: Gc.Tree, found: {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, 1n, Nt.Ins.ret{Part(i, c)}}} : Maybe<&2, Nt.Fun>}, g: Got(h, i, c, w, z)) ->
  Sigma<Nt.Wd, v => Gc.And({Ss.Helper.run(x, n, u, [w], h) == Nt.Res.ret{v, Ss.Here.state(h)} : Nt.Res}, Ss.Here.holds(h, z, v))>:
  (+v, (e, hv)) = g
  (v, (gives(x, n, u, Part(i, c), w, v, h, found, e), hv))

def Ss.head(x, fine, h, live, a, b, term, w, holds, n):
  part.runs(x, n, Sl.Rt.head(), 0n, Rt.L(0n), w, h, Re.Tree.of(a), head.found(x), head.got(x, fine, h, live, a, b, term, w, holds, Rk.list.case(b, Re.Tree.of(a), Re.Tree.of(b))))

def Ss.tail(x, fine, h, live, a, b, term, w, holds, n):
  part.runs(x, n, Sl.Rt.tail(), 1n, Rt.W(Nt.Wd.nil{}), w, h, Re.Tree.of(b), tail.found(x), tail.got(x, fine, h, live, a, b, term, w, holds, Rk.list.case(b, Re.Tree.of(a), Re.Tree.of(b))))

# The list of a value and a list
# ------------------------------

# the test whether the list b is the end; if not, a list with b has a cell
def End.is(+b: Fl.Val, +j: Sv.Ad, +x: Gc.Tree, +y: Gc.Tree) -> Data:
  Gc.Alt({b == Fl.Val.nil{} : Fl.Val}, Gc.And({Nt.Test.run(Nt.Test.nil{}, Sv.Val.word(b, j), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, {Re.List.tree(b, x, y) == Rk.List.cell(x, y) : Gc.Tree}))

def end.con(+c: Fl.Val, +d: Fl.Val, +j: Sv.Ad, term: Ss.T(Fl.Val.is_term(c)), o: Gc.Alt({d == Fl.Val.nil{} : Fl.Val}, {Re.List.tree(d, Re.Tree.of(c), Re.Tree.of(d)) == Rk.List.cell(Re.Tree.of(c), Re.Tree.of(d)) : Gc.Tree})) ->
  {Nt.Test.run(Nt.Test.nil{}, Sv.Tree.word(Re.List.tree(d, Re.Tree.of(c), Re.Tree.of(d)), j), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match o:
    case Inl{e}:
      %Equal.sym(Fl.Val, d, Fl.Val.nil{}, e) : {Nt.Test.run(Nt.Test.nil{}, Sv.Tree.word(Re.List.tree(_, Re.Tree.of(c), Re.Tree.of(_)), j), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}
      Sv.test.nil(c, j, Nt.Wd.none{}, term)
    case Inr{e}:
      %Equal.sym(Gc.Tree, Re.List.tree(d, Re.Tree.of(c), Re.Tree.of(d)), Rk.List.cell(Re.Tree.of(c), Re.Tree.of(d)), e) : {Nt.Test.run(Nt.Test.nil{}, Sv.Tree.word(_, j), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}
      {==}

def end.case(b: Fl.Val, +j: Sv.Ad, +x: Gc.Tree, +y: Gc.Tree, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> End.is(b, j, x, y):
  match b:
    case Fl.Val.nil{}:
      Inl{{==}}
    case Fl.Val.lab{+k}:
      Inr{(Sv.test.nil(Fl.Val.lab{k}, j, Nt.Wd.none{}, {==}), {==})}
    case Fl.Val.rfl{}:
      Inr{(Sv.test.nil(Fl.Val.rfl{}, j, Nt.Wd.none{}, {==}), {==})}
    case Fl.Val.opq{}:
      Inr{(Sv.test.nil(Fl.Val.opq{}, j, Nt.Wd.none{}, {==}), {==})}
    case Fl.Val.tup{+q, +c, +d}:
      Inr{(Sv.test.nil(Fl.Val.tup{q, c, d}, j, Nt.Wd.none{}, {==}), {==})}
    case Fl.Val.ctor{+k, +vs}:
      Inr{(Sv.test.nil(Fl.Val.ctor{k, vs}, j, Nt.Wd.none{}, {==}), {==})}
    case Fl.Val.nat{+n}:
      Inr{(Sv.test.nil(Fl.Val.nat{n}, j, Nt.Wd.none{}, {==}), {==})}
    case Fl.Val.u32{+u}:
      Inr{(Sv.test.nil(Fl.Val.u32{u}, j, Nt.Wd.none{}, {==}), {==})}
    case Fl.Val.word{+n, +w}:
      Inr{(Sv.test.nil(Fl.Val.word{n, w}, j, Nt.Wd.none{}, {==}), {==})}
    case Fl.Val.odd{_}:
      Inr{({==}, {==})}
    case Fl.Val.fun{+f, +vs}:
      Inr{(Sv.test.nil(Fl.Val.fun{f, vs}, j, Nt.Wd.none{}, {==}), {==})}
    case Fl.Val.exp{+f, +vs}:
      Inr{(Sv.test.nil(Fl.Val.exp{f, vs}, j, Nt.Wd.none{}, {==}), {==})}
    case Fl.Val.con{+c, +d}:
      Inr{(end.con(c, d, j, K.and.l(Fl.Val.is_term(c), Re.Val.is_good(c, Re.Place.value{}), K.and.l(Fl.Val.is_term(c) && Re.Val.is_good(c, Re.Place.value{}), Re.Val.is_good(d, Re.Place.value{}), good)), Rk.list.case(d, Re.Tree.of(c), Re.Tree.of(d))), {==})}

def Cons.cell() -> Nt.Ins:
  Nt.Ins.cell{Nt.Cell.con{}, [Rt.L(0n), Rt.L(1n)], Nt.Ins.ret{Rt.L(2n)}}

def Cons.code() -> Nt.Ins:
  Rt.If1(Nt.Test.nil{}, Rt.L(1n), Nt.Ins.ret{Rt.L(0n)}, Cons.cell())

# the end of a list has its own word
def nil.word(h: Ss.Here, +w: Nt.Wd, holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.nil{}), w)) -> {w == Nt.Wd.nil{} : Nt.Wd}:
  Sv.leaf.word(h, Nt.Wd.nil{}, w, holds)

def cons.test(+n: Nat, +b: Bool, +h: Ss.Here, +v: Nt.Wd, +w: Nt.Wd, +fs: List<&2, Nt.Fun>, t: {Nt.Test.run(Nt.Test.nil{}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.Ins.run(n, Cons.code(), [v, w], Ss.Here.state(h), fs) == Nt.Ins.run(n, Sr.Pick(b, Nt.Ins.ret{Rt.L(0n)}, Cons.cell()), [v, w], Ss.Here.state(h), fs) : Nt.Res}:
  Sr.run.if(n, b, Nt.Test.nil{}, Rt.L(1n), Sl.Exp.any(), Nt.Ins.ret{Rt.L(0n)}, Cons.cell(), [v, w], Ss.Here.state(h), fs, Rk.test.one(h, Nt.Test.nil{}, Rt.L(1n), [v, w], w, b, Rk.exp.loc(h, 1n, [v, w], w, {==}), t))

def cons.of(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +a: Fl.Val, +b: Fl.Val, +v: Nt.Wd, +w: Nt.Wd, +one: Ss.Here.holds(h, Re.Tree.of(a), v), +two: Ss.Here.holds(h, Re.Tree.of(b), w), +n: Nat, +j: Sv.Ad,
  +ew: {w == Sv.Tree.word(Re.Tree.of(b), j) : Nt.Wd}, o: End.is(b, j, Re.Tree.of(a), Re.Tree.of(b))) -> Ss.Gives(x, 2n, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), Nt.Ins.run(n, Cons.code(), [v, w], Ss.Here.state(h), Ss.Fix.fs(x))):
  match o:
    case Inl{+e}:
      +ha = {(%Equal.sym(Fl.Val, b, Fl.Val.nil{}, e) : Ss.Here.holds(h, Re.List.tree(_, Re.Tree.of(a), Re.Tree.of(_)), v); one) : Ss.Here.holds(h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), v)}
      +en = nil.word(h, w, (%e : Ss.Here.holds(h, Re.Tree.of(_), w); two))
      Rk.gives.eq(x, 2n, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), Nt.Ins.run(n, Cons.code(), [v, w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Res.ret{v, Ss.Here.state(h)},
        Equal.trans(Nt.Res, Nt.Ins.run(n, Cons.code(), [v, w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.ret{Rt.L(0n)}, [v, w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Res.ret{v, Ss.Here.state(h)},
          cons.test(n, True{}, h, v, w, Ss.Fix.fs(x), (%Equal.sym(Nt.Wd, w, Nt.Wd.nil{}, en) : {Nt.Test.run(Nt.Test.nil{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==} : {Nt.Test.run(Nt.Test.nil{}, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>})),
          Sr.run.ret(n, Rt.L(0n), [v, w], Ss.Here.state(h), Ss.Fix.fs(x), v, Rk.exp.loc(h, 0n, [v, w], v, {==}))), Rk.gives.old(x, 2n, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), v, live, ha))
    case Inr{(t, tree)}:
      Rk.gives.eq(x, 2n, h, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), Nt.Ins.run(n, Cons.code(), [v, w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Cons.cell(), [v, w], Ss.Here.state(h), Ss.Fix.fs(x)),
        cons.test(n, False{}, h, v, w, Ss.Fix.fs(x), (%Equal.sym(Nt.Wd, w, Sv.Tree.word(Re.Tree.of(b), j), ew) : {Nt.Test.run(Nt.Test.nil{}, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; t : {Nt.Test.run(Nt.Test.nil{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>})),
        Rk.cell.last(x, fine, n, Nt.Cell.con{}, [Rt.L(0n), Rt.L(1n)], 2n, [v, w], h, live, [v, w], Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)),
          Rk.exps.two(h, Rt.L(0n), Rt.L(1n), [v, w], v, w, Rk.exp.loc(h, 0n, [v, w], v, {==}), Rk.exp.loc(h, 1n, [v, w], w, {==})), Rk.all.two(h, Re.Tree.of(a), Re.Tree.of(b), v, w, one, two), {==}, room,
          Equal.sym(Gc.Tree, Re.List.tree(b, Re.Tree.of(a), Re.Tree.of(b)), Rk.List.cell(Re.Tree.of(a), Re.Tree.of(b)), tree), +w2 => {==}))

def cons.run(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +a: Fl.Val, +b: Fl.Val, +v: Nt.Wd, +w: Nt.Wd, +one: Ss.Here.holds(h, Re.Tree.of(a), v), +two: Ss.Here.holds(h, Re.Tree.of(b), w), +n: Nat,
  +good: Ss.T(Re.Val.is_good(b, Re.Place.value{})), e: Hp.Ex(Sv.Ad, j => {w == Sv.Tree.word(Re.Tree.of(b), j) : Nt.Wd})) -> Ss.Gives(x, 2n, h, Re.Tree.of(Fl.Val.con{a, b}), Ss.Helper.run(x, n, Sl.Rt.cons(), [v, w], h)):
  (+j, ew) = e
  Rk.gives.eq(x, 2n, h, Re.Tree.of(Fl.Val.con{a, b}), Ss.Helper.run(x, n, Sl.Rt.cons(), [v, w], h), Nt.Ins.run(n, Cons.code(), [v, w], Ss.Here.state(h), Ss.Fix.fs(x)),
    Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.cons()}, 2n, Cons.code(), [v, w], Ss.Here.state(h), Ss.Fix.fs(x), cons.found(x), {==}), cons.of(x, fine, h, live, room, a, b, v, w, one, two, n, j, ew, end.case(b, j, Re.Tree.of(a), Re.Tree.of(b), good)))

def Ss.cons(x, fine, h, live, room, a, b, good, v, w, one, two, n):
  cons.run(x, fine, h, live, room, a, b, v, w, one, two, n, K.and.r(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), good), Sv.tree.word(Re.Tree.of(b), h, w, Sp.tree.value(b), two))
