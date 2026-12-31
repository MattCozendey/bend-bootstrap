# selection: what the functions of trees need
# ===========================================
#
# How they are found, their tests, and the parts of an array that is a cell.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/impl.bend as Rt
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_half.bend as Af
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./find.bend as F
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_pt.bend as Sp
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_seen.bend as Sk
import ./sim_open.bend as So
import ./sim_array.bend as Ar
import ./sim_funs.bend as Sf
import ./sim_test.bend as St
import ./rt_kit.bend as Rk
import ./walk_val.bend as W
import ./tree_spec.bend as Ts
import ./tree_num.bend as Tn
import ./tree_flow.bend as Tf
import ./tree_view.bend as Tv
import ../../../Shared/proofs/nums.bend as Nu

# Runs
# ----

def size.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.tree.size()}) == Some{Rt.Fun.tree.size()} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      Sf.nth.found(Nu.n104(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.tree.size()}, Rt.Fun.tree.size(), {==}, {==}, {==})

def at.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.tree.at()}) == Some{Rt.Fun.tree.at()} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      Sf.nth.found(Nu.n105(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.tree.at()}, Rt.Fun.tree.at(), {==}, {==}, {==})

def put.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.tree.put()}) == Some{Rt.Fun.tree.put()} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      Sf.nth.found(Nu.n106(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.tree.put()}, Rt.Fun.tree.put(), {==}, {==}, {==})

def down.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Rt.Rt.tree.down()}) == Some{Rt.Fun.tree.down()} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      Sf.nth.found(Nu.n107(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.tree.down()}, Rt.Fun.tree.down(), {==}, {==}, {==})

def up.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Rt.Rt.tree.up()}) == Some{Rt.Fun.tree.up()} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      Sf.nth.found(Nu.n108(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.tree.up()}, Rt.Fun.tree.up(), {==}, {==}, {==})

def near.at.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.near.at()}) == Some{Rt.Fun.near.at()} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      Sf.nth.found(Nu.n109(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.near.at()}, Rt.Fun.near.at(), {==}, {==}, {==})

def near.put.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.near.put()}) == Some{Rt.Fun.near.put()} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      Sf.nth.found(Nu.n110(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.near.put()}, Rt.Fun.near.put(), {==}, {==}, {==})

def Run(+x: Ss.Fix, +n: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Nt.Res:
  Nt.Ins.run(n, c, ls, Ss.Here.state(h), Ss.Fix.fs(x))

def res.same(-p: @-r: Nt.Res -> Data, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, h: p(q)) -> p(r):
  %Equal.sym(Nt.Res, r, q, e) : p(_)
  h

def Exp.is(+h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd) -> Data:
  {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}

# a test of one word
def one(-p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +b: Bool, +o: Nt.Test, +e: Nt.Exp, +c: Nt.Ins, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, g: Exp.is(h, e, ls, w), t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>},
  k: p(Run(x, n, Sr.Pick(b, c, d), ls, h))) -> p(Run(x, n, Nt.Ins.if{o, e, Sl.Exp.any(), c, d}, ls, h)):
  res.same(p, Run(x, n, Nt.Ins.if{o, e, Sl.Exp.any(), c, d}, ls, h), Run(x, n, Sr.Pick(b, c, d), ls, h), St.run.one(n, b, o, e, c, d, ls, h, Ss.Fix.fs(x), w, g, t), k)

# a test of two words
def two(-p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +b: Bool, +o: Nt.Test, +e: Nt.Exp, +f: Nt.Exp, +c: Nt.Ins, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, +y: Nt.Wd, g1: Exp.is(h, e, ls, w), g2: Exp.is(h, f, ls, y), t: {Nt.Test.run(o, w, y) == Some{b} : Maybe<&2, Bool>},
  k: p(Run(x, n, Sr.Pick(b, c, d), ls, h))) -> p(Run(x, n, Nt.Ins.if{o, e, f, c, d}, ls, h)):
  res.same(p, Run(x, n, Nt.Ins.if{o, e, f, c, d}, ls, h), Run(x, n, Sr.Pick(b, c, d), ls, h), Sr.run.if(n, b, o, e, f, c, d, ls, Ss.Here.state(h), Ss.Fix.fs(x), Rk.test.two(h, o, e, f, ls, w, y, Some{b}, g1, g2, t)), k)

def let(-p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, g: Exp.is(h, e, ls, w), k: p(Run(x, n, d, Nt.Wds.snoc(ls, w), h))) -> p(Run(x, n, Nt.Ins.let{e, d}, ls, h)):
  res.same(p, Run(x, n, Nt.Ins.let{e, d}, ls, h), Run(x, n, d, Nt.Wds.snoc(ls, w), h), Sr.run.let(n, e, d, ls, Ss.Here.state(h), Ss.Fix.fs(x), w, g), k)

def ret(-p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, g: Exp.is(h, e, ls, w), k: p(Nt.Res.ret{w, Ss.Here.state(h)})) -> p(Run(x, n, Nt.Ins.ret{e}, ls, h)):
  res.same(p, Run(x, n, Nt.Ins.ret{e}, ls, h), Nt.Res.ret{w, Ss.Here.state(h)}, Sr.run.ret(n, e, ls, Ss.Here.state(h), Ss.Fix.fs(x), w, g), k)

def go(-p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, g: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, k: p(Ss.Helper.run(x, n, u, ws, h))) -> p(Run(x, 1n+n, Rt.Go(u, es), ls, h)):
  res.same(p, Run(x, 1n+n, Rt.Go(u, es), ls, h), Ss.Helper.run(x, n, u, ws, h), Sr.run.jump(n, Nt.Fn.rt{u}, es, ls, Ss.Here.state(h), Ss.Fix.fs(x), ws, g), k)

def fun(-p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +u: Nat, +m: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +h: Ss.Here, found: {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u}) == Some{Rt.Def(u, m, c)} : Maybe<&2, Nt.Fun>}, len: Ss.T(Nat.is_eq(m, List.length(&2, Nt.Wd, ws))), k: p(Run(x, n, c, ws, h))) -> p(Ss.Helper.run(x, n, u, ws, h)):
  res.same(p, Ss.Helper.run(x, n, u, ws, h), Run(x, n, c, ws, h), Rk.fn.run(n, Nt.Fn.rt{u}, m, c, ws, Ss.Here.state(h), Ss.Fix.fs(x), found, len), k)

# more steps are asked for: fewer than b were there
def Short(+b: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Ss.Ends.more(b, n, r)

# Expressions
# -----------

def loc(+h: Ss.Here, +i: Nat, +ls: List<&2, Nt.Wd>, -w: Nt.Wd, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Exp.is(h, Rt.L(i), ls, w):
  Rk.exp.loc(h, i, ls, w, g)

def imm(+h: Ss.Here, +w: Nt.Wd, +ls: List<&2, Nt.Wd>) -> Exp.is(h, Rt.W(w), ls, w):
  Rk.exp.imm(h, w, ls)

def shl(+h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +n: Nat, +g: Exp.is(h, e, ls, Tn.Wn(n))) -> Exp.is(h, Rt.Op.u32(Nt.Prim.u32_shl{}, e, e), ls, Tn.Wn(Nat.double(n))):
  Rk.exp.op(h, Nt.Op.prim{Nt.Prim.u32_shl{}}, e, e, ls, Tn.Wn(n), Tn.Wn(n), Some{Tn.Wn(Nat.double(n))}, g, g, Tn.op.shl(n))

def shr(+h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +n: Nat, +f: W.Fits(n), +g: Exp.is(h, e, ls, Tn.Wn(n))) -> Exp.is(h, Rt.Op.u32(Nt.Prim.u32_shr{}, e, e), ls, Tn.Wn(Nt.Nat.half(n))):
  Rk.exp.op(h, Nt.Op.prim{Nt.Prim.u32_shr{}}, e, e, ls, Tn.Wn(n), Tn.Wn(n), Some{Tn.Wn(Nt.Nat.half(n))}, g, g, Tn.op.shr(n, f))

def sub(+h: Ss.Here, +e: Nt.Exp, +f: Nt.Exp, +ls: List<&2, Nt.Wd>, +i: Nat, +j: Nat, le: W.T(Nat.is_le(j, i)), g1: Exp.is(h, e, ls, Tn.Wn(i)), g2: Exp.is(h, f, ls, Tn.Wn(j))) -> Exp.is(h, Rt.Op.u32(Nt.Prim.u32_sub{}, e, f), ls, Tn.Wn(Nat.sub(i, j))):
  Rk.exp.op(h, Nt.Op.prim{Nt.Prim.u32_sub{}}, e, f, ls, Tn.Wn(i), Tn.Wn(j), Some{Tn.Wn(Nat.sub(i, j))}, g1, g2, Tn.op.sub(i, j, le))

def count(+h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +p: Nat, +s: Nat, +k: Nat, +u: Bool, g: Exp.is(h, e, ls, Nt.Wd.arr{p, s, k, u})) -> Exp.is(h, Sl.Exp.count(e), ls, Tn.Wn(W.Size(k))):
  Rk.exp.op(h, Nt.Op.count{}, e, Sl.Exp.any(), ls, Nt.Wd.arr{p, s, k, u}, Nt.Wd.none{}, Some{Tn.Wn(W.Size(k))}, g, imm(h, Nt.Wd.none{}, ls), Tv.count(p, s, k, u, Nt.Wd.none{}))

# Cells
# -----

def Says(+o: Nt.Test, +w: Nt.Wd, +b: Bool) -> Data:
  {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}

def Leaf.test() -> Nt.Test:
  Nt.Test.exact{Sl.Name.leaf(), 1n}

def Node.test() -> Nt.Test:
  Nt.Test.exact{Sl.Name.node(), 2n}

# the word of a value that is no flat array is that of a cell
def Celled(+v: Fl.Val, +w: Nt.Wd) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Sv.Val.cell(v, a, u) : Nt.Wd}))

def arr.not(-g: Data, +w: Nt.Wd, +b: Nat, +s: Nat, +n: Nat, +u: Bool, deep: Tv.Deep(w), e: {w == Nt.Wd.arr{b, s, n, u} : Nt.Wd}) -> g:
  K.ft(g, K.some.inj(Bool, True{}, False{}, (%e : {Nt.Test.run(Nt.Test.arr{}, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; deep)))

def celled.of(+v: Fl.Val, +w: Nt.Wd, +a: Sv.Ad, deep: Tv.Deep(Sv.Val.word(v, a)), +e: {w == Sv.Val.word(v, a) : Nt.Wd}, s: Sk.Stands(Sv.Val.word(v, a), Sv.Val.cell(v, Sv.Ad.a(a), Sv.Ad.u(a)), Sv.Val.cell(v, 0n, False{}), Sv.View.label(Fl.Val.view(v)))) -> Celled(v, w):
  match s:
    case Inl{f}:
      (Sv.Ad.a(a), (Sv.Ad.u(a), Equal.trans(Nt.Wd, w, Sv.Val.word(v, a), Sv.Val.cell(v, Sv.Ad.a(a), Sv.Ad.u(a)), e, f)))
    case Inr{Tuple{+b, Tuple{+s, Tuple{+n, Tuple{+u, Tuple{f, _}}}}}}:
      arr.not(Celled(v, w), Sv.Val.word(v, a), b, s, n, u, deep, f)

def celled.at(+v: Fl.Val, +w: Nt.Wd, +term: Ss.T(Fl.Val.is_term(v)), deep: Tv.Deep(w), i: Hp.Ex(Sv.Ad, a => {w == Sv.Val.word(v, a) : Nt.Wd})) -> Celled(v, w):
  match i:
    case Tuple{+a, e0}:
      +e = {e0 : {w == Sv.Val.word(v, a) : Nt.Wd}}
      celled.of(v, w, a, (%e : Tv.Deep(_); deep), e, Sk.stands(v, a, term))

def celled(+h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +term: Ss.T(Fl.Val.is_term(v)), deep: Tv.Deep(w), holds: Ss.Here.holds(h, Re.Tree.of(v), w)) -> Celled(v, w):
  celled.at(v, w, term, deep, Sv.tree.word(Re.Tree.of(v), h, w, Sp.tree.value(v), holds))

def exact.of(+v: Fl.Val, +w: Nt.Wd, +j: List<&2, Word(8n)>, +m: Nat, +term: Ss.T(Fl.Val.is_term(v)), c: Celled(v, w)) -> Says(Nt.Test.exact{j, m}, w, Tf.Is(v, j, m)):
  match c:
    case Tuple{+a, Tuple{+u, e}}:
      %Equal.sym(Nt.Wd, w, Sv.Val.cell(v, a, u), e) : Says(Nt.Test.exact{j, m}, _, Tf.Is(v, j, m))
      Sv.test.exact(v, j, m, a, u, term)

# what v is, as the tests say of its word
def Sort(+v: Fl.Val, +w: Nt.Wd) -> Data:
  Gc.Alt(K.P2(Tf.One(v), Says(Leaf.test(), w, True{})),
    K.P2(Says(Leaf.test(), w, False{}), Gc.Alt(K.P2(Tf.Two(v), Says(Node.test(), w, True{})),
      K.P2(Says(Node.test(), w, False{}), K.P2({Tf.Is(v, Sl.Name.leaf(), 1n) == False{} : Bool}, {Tf.Is(v, Sl.Name.node(), 2n) == False{} : Bool})))))

def kind.of(b: Bool, c: Bool, +v: Fl.Val, +w: Nt.Wd, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +eb: {Tf.Is(v, Sl.Name.leaf(), 1n) == b : Bool}, +ec: {Tf.Is(v, Sl.Name.node(), 2n) == c : Bool}, sb: Says(Leaf.test(), w, b), sc: Says(Node.test(), w, c)) -> Sort(v, w):
  match b c:
    case True{} _:
      Inl{(Tf.one.of(v, good, eb), sb)}
    case False{} True{}:
      Inr{(sb, Inl{(Tf.two.of(v, good, ec), sc)})}
    case False{} False{}:
      Inr{(sb, Inr{(sc, (eb, ec))})}

def kind(+h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), deep: Tv.Deep(w), holds: Ss.Here.holds(h, Re.Tree.of(v), w)) -> Sort(v, w):
  +c = {celled(h, v, w, term, deep, holds) : Celled(v, w)}
  kind.of(Tf.Is(v, Sl.Name.leaf(), 1n), Tf.Is(v, Sl.Name.node(), 2n), v, w, good, {==}, {==}, exact.of(v, w, Sl.Name.leaf(), 1n, term, c), exact.of(v, w, Sl.Name.node(), 2n, term, c))

def flat.arr(+t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +m: List<&2, Nt.Wd>, +w: Nt.Wd, -g: Data, deep: Tv.Deep(w), f: Ah.Flat(Gc.Tree.cell{t, d, zs}, m, w)) -> g:
  match f:
    case Tuple{_, Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{e, _}}}}}}:
      arr.not(g, w, a, s, k, u, deep, e)

def solid.open(+t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, deep: Tv.Deep(w), o: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, zs}, m, w), Ah.Cell(t, d, zs, m, new, old, w))) -> Ah.Cell(t, d, zs, m, new, old, w):
  match o:
    case Inl{f}:
      flat.arr(t, d, zs, m, w, Ah.Cell(t, d, zs, m, new, old, w), deep, f)
    case Inr{c}:
      c

# a value that is a cell, when its word is no flat array
def solid.of(h: Ss.Here, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, deep: Tv.Deep(w), holds: Ss.Here.holds(h, Gc.Tree.cell{t, d, zs}, w)) -> Sh.Here.cell(h, t, d, zs, w):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      solid.open(t, d, zs, m, new, old, w, deep, Ah.open(t, d, zs, m, new, old, w, holds))

# a word that e gives and that holds the value u
def Part(+h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +u: Fl.Val) -> Data:
  Hp.Ex(Nt.Wd, y => Gc.And(Exp.is(h, e, ls, y), Ss.Here.holds(h, Re.Tree.of(u), y)))

def leaf.part(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +u: Fl.Val, +w: Nt.Wd, deep: Tv.Deep(w), holds: Ss.Here.holds(h, Re.Tree.of(W.Leaf(u)), w), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, g: Exp.is(h, e, ls, w)) -> Part(h, Nt.Exp.load{e, 0n}, ls, u):
  +d = Fl.Val.is_data(W.Leaf(u))
  +zs = {Gc.Tree.con{Re.Tree.of(u), Gc.Tree.nil{}} : Gc.Tree}
  Sh.load.cell(x, fine, h, live, Nt.Cell.ctor{Sl.Name.leaf(), 1n}, d, zs, w, solid.of(h, Nt.Cell.ctor{Sl.Name.leaf(), 1n}, d, zs, w, deep, holds), 0n, Re.Tree.of(u), {==}, Sp.tree.value(u), e, ls, g)

def Side(b: Bool, a: Fl.Val, c: Fl.Val) -> Fl.Val:
  match b:
    case True{}:
      a
    case False{}:
      c

def Node.trees(+a: Fl.Val, +c: Fl.Val) -> Gc.Tree:
  Gc.Tree.con{Re.Tree.of(a), Gc.Tree.con{Re.Tree.of(c), Gc.Tree.nil{}}}

# a half of a node that is a cell
def node.part(b: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +a: Fl.Val, +c: Fl.Val, +w: Nt.Wd, deep: Tv.Deep(w), holds: Ss.Here.holds(h, Re.Tree.of(W.Node(a, c)), w), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, g: Exp.is(h, e, ls, w)) -> Part(h, Nt.Exp.load{e, Af.Half.i(b)}, ls, Side(b, a, c)):
  match b:
    case True{}:
      Sh.load.cell(x, fine, h, live, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Node.trees(a, c), w, solid.of(h, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Node.trees(a, c), w, deep, holds), 0n, Re.Tree.of(a), {==}, Sp.tree.value(a), e, ls, g)
    case False{}:
      Sh.load.cell(x, fine, h, live, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Node.trees(a, c), w, solid.of(h, Ar.Node(), Fl.Val.is_data(W.Node(a, c)), Node.trees(a, c), w, deep, holds), 1n, Re.Tree.of(c), {==}, Sp.tree.value(c), e, ls, g)

# a half of a node, flat or not
def node.half(b: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +a: Fl.Val, +c: Fl.Val, +w: Nt.Wd, holds: Ss.Here.holds(h, Re.Tree.of(W.Node(a, c)), w), +l: Nat, +ls: List<&2, Nt.Wd>, +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}) -> Part(h, Sl.Exp.half(l, b), ls, Side(b, a, c)):
  match b:
    case True{}:
      Ar.half(x, fine, h, live, True{}, l, ls, w, Fl.Val.is_data(W.Node(a, c)), Node.trees(a, c), Re.Tree.of(a), Sp.tree.value(a), g, holds, {==})
    case False{}:
      Ar.half(x, fine, h, live, False{}, l, ls, w, Fl.Val.is_data(W.Node(a, c)), Node.trees(a, c), Re.Tree.of(c), Sp.tree.value(c), g, holds, {==})

# The parts are good
# ------------------

def leaf.fine(+u: Fl.Val, +good: Ss.T(Re.Val.is_good(W.Leaf(u), Re.Place.value{}))) -> K.P2(Ss.T(Fl.Val.is_term(u)), Ss.T(Re.Val.is_good(u, Re.Place.value{}))):
  +f = {Tf.fields.good(Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}, good) : Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{}))}
  (So.first.term(u, Fl.Val.nil{}, f), So.first.good(u, Fl.Val.nil{}, f))

def Fine(+u: Fl.Val) -> Data:
  K.P2(Ss.T(Fl.Val.is_term(u)), Ss.T(Re.Val.is_good(u, Re.Place.value{})))

def node.fine.of(b: Bool, +a: Fl.Val, +c: Fl.Val, +f: Ss.T(Re.Val.is_good(Fl.Val.con{a, Fl.Val.con{c, Fl.Val.nil{}}}, Re.Place.fields{})), +r: Ss.T(Re.Val.is_good(Fl.Val.con{c, Fl.Val.nil{}}, Re.Place.fields{}))) -> Fine(Side(b, a, c)):
  match b:
    case True{}:
      (So.first.term(a, Fl.Val.con{c, Fl.Val.nil{}}, f), So.first.good(a, Fl.Val.con{c, Fl.Val.nil{}}, f))
    case False{}:
      (So.first.term(c, Fl.Val.nil{}, r), So.first.good(c, Fl.Val.nil{}, r))

def node.fine(+b: Bool, +a: Fl.Val, +c: Fl.Val, good: Ss.T(Re.Val.is_good(W.Node(a, c), Re.Place.value{}))) -> Fine(Side(b, a, c)):
  +f = {Tf.fields.good(Sl.Name.node(), Fl.Val.con{a, Fl.Val.con{c, Fl.Val.nil{}}}, good) : Ss.T(Re.Val.is_good(Fl.Val.con{a, Fl.Val.con{c, Fl.Val.nil{}}}, Re.Place.fields{}))}
  node.fine.of(b, a, c, f, So.rest.good(a, Fl.Val.con{c, Fl.Val.nil{}}, f))
