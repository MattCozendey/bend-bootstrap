# selection: a call of a function of the runtime
# ==============================================
#
# What the proofs of the runtime's helpers (rt_*.bend) share.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_keep.bend as Hk
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr

# Calls
# -----

def code.if(-ok: Bool, -c: Nt.Ins, h: Ss.T(ok)) -> {Nt.Fun.code.if(ok, c) == Some{c} : Maybe<&2, Nt.Ins>}:
  %Equal.sym(Bool, ok, True{}, h) : {Nt.Fun.code.if(_, c) == Some{c} : Maybe<&2, Nt.Ins>}
  {==}

# a function f of as many words as it gets runs its code
def fn.run(+n: Nat, +f: Nt.Fn, +k: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k, c}} : Maybe<&2, Nt.Fun>}, len: Ss.T(Nat.is_eq(k, List.length(&2, Nt.Wd, ws)))) ->
  {Gc.Fn.run(n, f, ws, s, fs) == Nt.Ins.run(n, c, ws, s, fs) : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, k, c}}, found) : {Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), d => Nt.Ins.run(n, d, ws, s, fs)) == Nt.Ins.run(n, c, ws, s, fs) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code.if(Nat.is_eq(k, List.length(&2, Nt.Wd, ws)), c), Some{c}, code.if(Nat.is_eq(k, List.length(&2, Nt.Wd, ws)), c, len)) : {Nt.Res.code(_, d => Nt.Ins.run(n, d, ws, s, fs)) == Nt.Ins.run(n, c, ws, s, fs) : Nt.Res}
  {==}

def run.set(n: Nat, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, h: {Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(n, Nt.Ins.set{i, e, d}, ls, s, fs) == Nt.Ins.run(n, d, ls, Nt.State.set(s, i, w), fs) : Nt.Res}:
  match n:
    case 0n:
      Sr.res.word(Nt.State.exp(s, e, ls), w, w => Nt.Ins.run(0n, d, ls, Nt.State.set(s, i, w), fs), h)
    case 1n+(+p):
      Sr.res.word(Nt.State.exp(s, e, ls), w, w => Nt.Ins.run(1n+p, d, ls, Nt.State.set(s, i, w), fs), h)

def res.store(-m: Maybe<&2, Nat>, -b: Nat, -v: Maybe<&2, Nt.Wd>, -w: Nt.Wd, -s: Nt.State, -t: Nt.State, -f: Nt.State -> Nt.Res, ha: {m == Some{b} : Maybe<&2, Nat>}, he: {v == Some{w} : Maybe<&2, Nt.Wd>}, hs: {Nt.State.store(s, b, w) == Some{t} : Maybe<&2, Nt.State>}) ->
  {Nt.Res.adr(m, b => Nt.Res.word(v, w => Nt.Res.state(Nt.State.store(s, b, w), f))) == f(t) : Nt.Res}:
  %Equal.sym(Maybe<&2, Nat>, m, Some{b}, ha) : {Nt.Res.adr(_, b => Nt.Res.word(v, w => Nt.Res.state(Nt.State.store(s, b, w), f))) == f(t) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.Wd>, v, Some{w}, he) : {Nt.Res.word(_, w => Nt.Res.state(Nt.State.store(s, b, w), f)) == f(t) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.State>, Nt.State.store(s, b, w), Some{t}, hs) : {Nt.Res.state(_, f) == f(t) : Nt.Res}
  {==}

def run.store(n: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +b: Nat, +w: Nt.Wd, +t: Nt.State, ha: {Nt.Wd.plus(Nt.State.exp(s, a, ls), i) == Some{b} : Maybe<&2, Nat>}, he: {Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  hs: {Nt.State.store(s, b, w) == Some{t} : Maybe<&2, Nt.State>}) -> {Nt.Ins.run(n, Nt.Ins.store{a, i, e, d}, ls, s, fs) == Nt.Ins.run(n, d, ls, t, fs) : Nt.Res}:
  match n:
    case 0n:
      res.store(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b, Nt.State.exp(s, e, ls), w, s, t, s2 => Nt.Ins.run(0n, d, ls, s2, fs), ha, he, hs)
    case 1n+(+p):
      res.store(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b, Nt.State.exp(s, e, ls), w, s, t, s2 => Nt.Ins.run(1n+p, d, ls, s2, fs), ha, he, hs)

# Expressions
# -----------

def exp.loc(h: Ss.Here, +i: Nat, +ls: List<&2, Nt.Wd>, -w: Nt.Wd, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{i}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      g

def exp.imm(h: Ss.Here, +w: Nt.Wd, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(Ss.Here.state(h), Nt.Exp.imm{w}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

# a test of the word w that e gives
def test.one(h: Ss.Here, +o: Nt.Test, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, -b: Bool, g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.State.test(Ss.Here.state(h), o, e, Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}:
  match h:
    case Ss.Here{+m, +r, +g0, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g0), e, ls), Some{w}, g) : {Nt.Exp.test.run(o, _, Some{Nt.Wd.none{}}) == Some{b} : Maybe<&2, Bool>}
      t

# a test of two words
def test.two(h: Ss.Here, +o: Nt.Test, +e: Nt.Exp, +f: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +y: Nt.Wd, -b: Maybe<&2, Bool>, g1: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, g2: {Nt.State.exp(Ss.Here.state(h), f, ls) == Some{y} : Maybe<&2, Nt.Wd>},
  t: {Nt.Test.run(o, w, y) == b : Maybe<&2, Bool>}) -> {Nt.State.test(Ss.Here.state(h), o, e, f, ls) == b : Maybe<&2, Bool>}:
  match h:
    case Ss.Here{+m, +r, +g0, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g0), e, ls), Some{w}, g1) : {Nt.Exp.test.run(o, _, Nt.State.exp(Hp.State.of(m, r, g0), f, ls)) == b : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g0), f, ls), Some{y}, g2) : {Nt.Exp.test.run(o, Some{w}, _) == b : Maybe<&2, Bool>}
      t

# an operation on two words
def exp.op(h: Ss.Here, +o: Nt.Op, +e: Nt.Exp, +f: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +y: Nt.Wd, -v: Maybe<&2, Nt.Wd>, g1: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, g2: {Nt.State.exp(Ss.Here.state(h), f, ls) == Some{y} : Maybe<&2, Nt.Wd>},
  t: {Nt.Op.run(o, w, y) == v : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{o, e, f}, ls) == v : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +g0, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g0), e, ls), Some{w}, g1) : {Nt.Exp.op.run(o, _, Nt.State.exp(Hp.State.of(m, r, g0), f, ls)) == v : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g0), f, ls), Some{y}, g2) : {Nt.Exp.op.run(o, Some{w}, _) == v : Maybe<&2, Nt.Wd>}
      t

# a choice between a and c, by a test that gives b
def exp.pick(h: Ss.Here, b: Bool, +o: Nt.Test, +e: Nt.Exp, +a: Nt.Exp, +c: Nt.Exp, +ls: List<&2, Nt.Wd>, t: {Nt.State.test(Ss.Here.state(h), o, e, Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.State.exp(Ss.Here.state(h), Nt.Exp.if{o, e, Sl.Exp.any(), a, c}, ls) == Nt.State.exp(Ss.Here.state(h), Bool.pick(Nt.Exp, b, a, c), ls) : Maybe<&2, Nt.Wd>}:
  match h b:
    case Ss.Here{+m, +r, +g0, _, _} True{}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Hp.State.of(m, r, g0), o, e, Sl.Exp.any(), ls), Some{True{}}, t) :
        {Nt.Exp.if.run(_, Nt.State.exp(Hp.State.of(m, r, g0), a, ls), Nt.State.exp(Hp.State.of(m, r, g0), c, ls)) == Nt.State.exp(Hp.State.of(m, r, g0), a, ls) : Maybe<&2, Nt.Wd>}
      {==}
    case Ss.Here{+m, +r, +g0, _, _} False{}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Hp.State.of(m, r, g0), o, e, Sl.Exp.any(), ls), Some{False{}}, t) :
        {Nt.Exp.if.run(_, Nt.State.exp(Hp.State.of(m, r, g0), a, ls), Nt.State.exp(Hp.State.of(m, r, g0), c, ls)) == Nt.State.exp(Hp.State.of(m, r, g0), c, ls) : Maybe<&2, Nt.Wd>}
      {==}

# Lists
# -----

# the cell of a list of at least two values
def List.cell(x: Gc.Tree, y: Gc.Tree) -> Gc.Tree:
  Re.Cell.tree(Nt.Cell.con{}, False{}, Re.Pair.trees(x, y))

# a list b that is not the end follows the value with the tree x
def list.case(b: Fl.Val, -x: Gc.Tree, -y: Gc.Tree) -> Gc.Alt({b == Fl.Val.nil{} : Fl.Val}, {Re.List.tree(b, x, y) == List.cell(x, y) : Gc.Tree}):
  match b:
    case Fl.Val.nil{}:
      Inl{{==}}
    case Fl.Val.lab{_}:
      Inr{{==}}
    case Fl.Val.rfl{}:
      Inr{{==}}
    case Fl.Val.opq{}:
      Inr{{==}}
    case Fl.Val.tup{_, _, _}:
      Inr{{==}}
    case Fl.Val.ctor{_, _}:
      Inr{{==}}
    case Fl.Val.nat{_}:
      Inr{{==}}
    case Fl.Val.u32{_}:
      Inr{{==}}
    case Fl.Val.word{_, _}:
      Inr{{==}}
    case Fl.Val.odd{_}:
      Inr{{==}}
    case Fl.Val.fun{_, _}:
      Inr{{==}}
    case Fl.Val.exp{_, _}:
      Inr{{==}}
    case Fl.Val.con{_, _}:
      Inr{{==}}

# Two steps in a row
# ------------------

def at.twice(r: Gc.Regs, -b: Nat, -c: Nat) -> {Hp.Regs.at(Hp.Regs.at(r, b), c) == Hp.Regs.at(r, c) : Gc.Regs}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def at.hp(r: Gc.Regs, -b: Nat) -> {Gc.Regs.hp(Hp.Regs.at(r, b)) == b : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def sum.le(+a: Nat, +b: Nat, +hp: Nat, +c: Nat, +d: Nat, +h1: Gc.Le(c, Nat.add(a, hp)), +h2: Gc.Le(d, Nat.add(b, c))) -> Gc.Le(d, Nat.add(Nat.add(a, b), hp)):
  L.lin([a, b, hp, c, d], L.V{4n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, [L.F{L.V{3n}, L.P{L.V{0n}, L.V{2n}}}, L.F{L.V{4n}, L.P{L.V{1n}, L.V{3n}}}], (h1, (h2, Unit{})), {==})

# at most a new words, then at most b
def after.join(+a: Nat, +b: Nat, h: Ss.Here, k: Ss.Here, j: Ss.Here, one: Ss.Here.after(a, h, k), two: Ss.Here.after(b, k, j)) -> Ss.Here.after(Nat.add(a, b), h, j):
  match h k j one two:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+n, +s, +i, +new2, +old2} Ss.Here{+o, +t, +u, +new3, +old3} Tuple{ka, Tuple{ga, Tuple{+c, Tuple{+ra, la}}}} Tuple{kb, Tuple{gb, Tuple{+d, Tuple{rb, lb}}}}:
      (Ah.keeps.trans(m, new, old, n, new2, old2, o, new3, old3, ka, kb), (Ah.asked.trans(g, i, u, ga, gb), (d,
        (Equal.trans(Gc.Regs, t, Hp.Regs.at(s, d), Hp.Regs.at(r, d), rb, (%Equal.sym(Gc.Regs, s, Hp.Regs.at(r, c), ra) : {Hp.Regs.at(_, d) == Hp.Regs.at(r, d) : Gc.Regs}; at.twice(r, c, d) : {Hp.Regs.at(s, d) == Hp.Regs.at(r, d) : Gc.Regs})),
          sum.le(a, b, Gc.Regs.hp(r), c, d, la, (%at.hp(r, c) : Gc.Le(d, Nat.add(b, _)); %ra : Gc.Le(d, Nat.add(b, Gc.Regs.hp(_))); lb : Gc.Le(d, Nat.add(b, c))))))))

def after.up(+a: Nat, h: Ss.Here, k: Ss.Here, one: Ss.Here.after(0n, h, k)) -> Ss.Here.after(a, h, k):
  match h k one:
    case Ss.Here{_, +r, _, _, _} Ss.Here{_, _, _, _, _} Tuple{keeps, Tuple{e, Tuple{+b, Tuple{s, l}}}}:
      (keeps, (e, (b, (s, K.le.trans(b, Gc.Regs.hp(r), Nat.add(a, Gc.Regs.hp(r)), l, Sh.le.up(a, Gc.Regs.hp(r)))))))

# Results
# -------

def gives.eq(-x: Ss.Fix, -a: Nat, -h: Ss.Here, -z: Gc.Tree, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, g: Ss.Gives(x, a, h, z, q)) -> Ss.Gives(x, a, h, z, r):
  %Equal.sym(Nt.Res, r, q, e) : Ss.Gives(x, a, h, z, _)
  g

# a word of the heap itself
def gives.old(+x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +w: Nt.Wd, live: Ss.Here.live(x, h), holds: Ss.Here.holds(h, z, w)) -> Ss.Gives(x, a, h, z, Nt.Res.ret{w, Ss.Here.state(h)}):
  (w, (h, ({==}, (live, (after.up(a, h, h, Sh.after.refl(h)), holds)))))

# after a step of a words from h to k
def gives.after(-x: Ss.Fix, +a: Nat, +b: Nat, +h: Ss.Here, +k: Ss.Here, -z: Gc.Tree, -r: Nt.Res, one: Ss.Here.after(a, h, k), g: Ss.Gives(x, b, k, z, r)) -> Ss.Gives(x, Nat.add(a, b), h, z, r):
  (+w, (+j, (e, (live, (two, holds))))) = g
  (w, (j, (e, (live, (after.join(a, b, h, k, j, one, two), holds)))))

# New cells
# ---------

# what the code c does with the new cell of the words ws
def Cell.go(+x: Ss.Fix, +b: Nat, +n: Nat, +t: Nt.Cell, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +z: Gc.Tree) -> Type:
  @+w: Nt.Wd -> @+k: Ss.Here -> Ss.Here.live(x, k) -> Ss.Here.after(List.length(&2, Nt.Wd, ws), h, k) -> Ss.Here.holds(k, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w) ->
    Ss.Gives(x, b, k, z, Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(k), Ss.Fix.fs(x)))

def cell.goes(+x: Ss.Fix, +b: Nat, +n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +z: Gc.Tree,
  exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, made: Sh.Made.here(x, h, t, ws, zs), go: Cell.go(x, b, n, t, c, ls, h, ws, zs, z)) ->
  Ss.Gives(x, Nat.add(List.length(&2, Nt.Wd, ws), b), h, z, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  (+w, (+k, (e, (live, (+after, holds))))) = made
  gives.eq(x, Nat.add(List.length(&2, Nt.Wd, ws), b), h, z, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(k), Ss.Fix.fs(x)),
    Sr.run.cell(n, t, es, c, ls, Ss.Here.state(h), Ss.Fix.fs(x), ws, w, Ss.Here.state(k), exps, e), gives.after(x, List.length(&2, Nt.Wd, ws), b, h, k, z, Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(k), Ss.Fix.fs(x)), after, go(w, k, live, after, holds)))

# a function ends with the new cell, which has the tree z
def cell.last(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.live(x, h), +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +z: Gc.Tree,
  exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, all: Ss.Here.all(h, zs, ws), shape: Hp.Cell.shape(t, ws), room: Ss.Here.room(h, List.length(&2, Nt.Wd, ws)),
  +tree: {Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs} == z : Gc.Tree}, get: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), i) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Ss.Gives(x, List.length(&2, Nt.Wd, ws), h, z, Nt.Ins.run(n, Nt.Ins.cell{t, es, Nt.Ins.ret{Nt.Exp.loc{i}}}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  %K.add.zero(List.length(&2, Nt.Wd, ws)) : Ss.Gives(x, _, h, z, Nt.Ins.run(n, Nt.Ins.cell{t, es, Nt.Ins.ret{Nt.Exp.loc{i}}}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  cell.goes(x, 0n, n, t, es, Nt.Ins.ret{Nt.Exp.loc{i}}, ls, h, ws, zs, z, exps, Sh.cell(x, fine, h, live, t, ws, zs, all, shape, room),
    +w => +k => +live2 => +after => +holds => gives.eq(x, 0n, k, z, Nt.Ins.run(n, Nt.Ins.ret{Nt.Exp.loc{i}}, Nt.Wds.snoc(ls, w), Ss.Here.state(k), Ss.Fix.fs(x)), Nt.Res.ret{w, Ss.Here.state(k)},
      Sr.run.ret(n, Nt.Exp.loc{i}, Nt.Wds.snoc(ls, w), Ss.Here.state(k), Ss.Fix.fs(x), w, exp.loc(k, i, Nt.Wds.snoc(ls, w), w, get(w))), gives.old(x, 0n, k, z, w, live2, (%tree : Ss.Here.holds(k, _, w); holds : Ss.Here.holds(k, z, w)))))

# the words of a row of expressions, one by one
def exps.nil(h: Ss.Here, +ls: List<&2, Nt.Wd>) -> {Nt.State.exps(Ss.Here.state(h), Nil{}, ls) == Some{Nil{}} : Maybe<&2, List<&2, Nt.Wd>>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

def exps.con(h: Ss.Here, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, a: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, b: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}) ->
  {Nt.State.exps(Ss.Here.state(h), Con{e, es}, ls) == Some{Con{w, ws}} : Maybe<&2, List<&2, Nt.Wd>>}:
  match h:
    case Ss.Here{+m, +r, +g, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g), e, ls), Some{w}, a) : {Nt.Wds.cons(_, Nt.State.exps(Hp.State.of(m, r, g), es, ls)) == Some{Con{w, ws}} : Maybe<&2, List<&2, Nt.Wd>>}
      %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, Nt.State.exps(Hp.State.of(m, r, g), es, ls), Some{ws}, b) : {Nt.Wds.cons(Some{w}, _) == Some{Con{w, ws}} : Maybe<&2, List<&2, Nt.Wd>>}
      {==}

# the words of two expressions
def exps.two(h: Ss.Here, +a: Nt.Exp, +b: Nt.Exp, +ls: List<&2, Nt.Wd>, +v: Nt.Wd, +w: Nt.Wd, ea: {Nt.State.exp(Ss.Here.state(h), a, ls) == Some{v} : Maybe<&2, Nt.Wd>}, eb: {Nt.State.exp(Ss.Here.state(h), b, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exps(Ss.Here.state(h), [a, b], ls) == Some{[v, w]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match h:
    case Ss.Here{+m, +r, +g, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g), a, ls), Some{v}, ea) : {Nt.Wds.cons(_, Nt.Wds.cons(Nt.State.exp(Hp.State.of(m, r, g), b, ls), Some{Nil{}})) == Some{[v, w]} : Maybe<&2, List<&2, Nt.Wd>>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g), b, ls), Some{w}, eb) : {Nt.Wds.cons(Some{v}, Nt.Wds.cons(_, Some{Nil{}})) == Some{[v, w]} : Maybe<&2, List<&2, Nt.Wd>>}
      {==}

def all.two(h: Ss.Here, -y: Gc.Tree, -z: Gc.Tree, -v: Nt.Wd, -w: Nt.Wd, a: Ss.Here.holds(h, y, v), b: Ss.Here.holds(h, z, w)) -> Ss.Here.all(h, Re.Pair.trees(y, z), [v, w]):
  match h:
    case Ss.Here{_, _, _, _, _}:
      (a, (b, Unit{}))

# Fields
# ------

# the parts of the fields a and b: a is the value of a term
def field.term(+a: Fl.Val, +b: Fl.Val, good: Ss.T(Re.Val.is_good(Fl.Val.con{a, b}, Re.Place.fields{}))) -> Ss.T(Fl.Val.is_term(a)):
  K.and.l(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), K.and.l(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.fields{}), good))

def field.good(+a: Fl.Val, +b: Fl.Val, good: Ss.T(Re.Val.is_good(Fl.Val.con{a, b}, Re.Place.fields{}))) -> Ss.T(Re.Val.is_good(a, Re.Place.value{})):
  K.and.r(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), K.and.l(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.fields{}), good))

def field.rest(+a: Fl.Val, +b: Fl.Val, good: Ss.T(Re.Val.is_good(Fl.Val.con{a, b}, Re.Place.fields{}))) -> Ss.T(Re.Val.is_good(b, Re.Place.fields{})):
  K.and.r(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.fields{}), good)

# the fields of a constructor are values that a code can hold
def held.of(vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Ss.T(Re.Val.is_good(vs, Re.Place.held{})):
  match vs:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      K.and.i(Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.held{}), field.good(a, b, good), held.of(b, field.rest(a, b, good)))
    case Fl.Val.lab{+k0}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.lab{k0}, Re.Place.held{})), good)
    case Fl.Val.rfl{}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.rfl{}, Re.Place.held{})), good)
    case Fl.Val.opq{}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.opq{}, Re.Place.held{})), good)
    case Fl.Val.tup{+q0, +a0, +b0}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.tup{q0, a0, b0}, Re.Place.held{})), good)
    case Fl.Val.ctor{+k0, +vs0}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.ctor{k0, vs0}, Re.Place.held{})), good)
    case Fl.Val.nat{+n0}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.nat{n0}, Re.Place.held{})), good)
    case Fl.Val.u32{+u0}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.u32{u0}, Re.Place.held{})), good)
    case Fl.Val.word{+n0, +w0}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.word{n0, w0}, Re.Place.held{})), good)
    case Fl.Val.odd{+k0}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.odd{k0}, Re.Place.held{})), good)
    case Fl.Val.fun{+f0, +vs0}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.fun{f0, vs0}, Re.Place.held{})), good)
    case Fl.Val.exp{+f0, +vs0}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.exp{f0, vs0}, Re.Place.held{})), good)

# A cell by its pointer
# ---------------------

def Is.ptr(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      True{}
    case _:
      False{}

def ptr.alt(+t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +j: Nat, o: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, zs}, m, Nt.Wd.ptr{t, d, j, False{}}), Ah.Cell(t, d, zs, m, new, old, Nt.Wd.ptr{t, d, j, False{}}))) -> Ah.Cell(t, d, zs, m, new, old, Nt.Wd.ptr{t, d, j, False{}}):
  match o:
    case Inl{Tuple{_, Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{e, _}}}}}}}:
      K.ft(Ah.Cell(t, d, zs, m, new, old, Nt.Wd.ptr{t, d, j, False{}}), Equal.cong(Nt.Wd, Bool, w => Is.ptr(w), Nt.Wd.ptr{t, d, j, False{}}, Nt.Wd.arr{a, s, k, u}, e))
    case Inr{c}:
      c

# a pointer holds its tree as a cell
def ptr.cell(+t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +j: Nat, h: Ah.Holds(Gc.Tree.cell{t, d, zs}, m, new, old, Nt.Wd.ptr{t, d, j, False{}})) -> Ah.Cell(t, d, zs, m, new, old, Nt.Wd.ptr{t, d, j, False{}}):
  ptr.alt(t, d, zs, m, new, old, j, Ah.open(t, d, zs, m, new, old, Nt.Wd.ptr{t, d, j, False{}}, h))

# the word of the directory is below the heap
def not.flat(a: Nat, low: Gc.Le(4n, a)) -> {Nat.is_eq(a, Nt.Flat.at()) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n:
      K.ff({Nat.is_eq(1n, Nt.Flat.at()) == False{} : Bool}, low)
    case 2n+_:
      {==}
