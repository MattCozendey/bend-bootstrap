# selection: a point in the code of a block
# =========================================
#
# At such a point, each expression of Select's environment gives a word that holds the
# value of Flow's environment at this level, and one gives the frames.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_half.bend as Af
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_array.bend as Sy

# Expressions
# -----------

# the word i of the cell in a local holds the tree z. Such a cell is no array
def Load.holds(e: Nt.Exp, +i: Nat, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  match e:
    case Nt.Exp.loc{+l}:
      Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.Cell, t => Hp.Ex(Bool, d => Hp.Ex(Gc.Tree, zs => Gc.And({Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>},
        Gc.And({Ah.Cell.is_solid(t) == True{} : Bool}, Gc.And(Ss.Here.holds(h, Gc.Tree.cell{t, d, zs}, w), {Hp.Tree.at(zs, i) == Some{z} : Maybe<&2, Gc.Tree>})))))))
    case _:
      Empty

# e is half of the array in a local, which has the tree z for that half
def Half.of(+e: Nt.Exp, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +l: Nat, +first: Bool, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree) -> Data:
  Gc.And({e == Sl.Exp.half(l, first) : Nt.Exp}, Gc.And({Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>},
    Gc.And(Ss.Here.holds(h, Gc.Tree.cell{Sy.Node(), d, zs}, w), {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>})))

def Half.holds(+e: Nt.Exp, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  Hp.Ex(Nat, l => Hp.Ex(Bool, first => Hp.Ex(Nt.Wd, w => Hp.Ex(Bool, d => Hp.Ex(Gc.Tree, zs => Half.of(e, z, ls, h, l, first, w, d, zs))))))

# e gives a word that holds the tree z. An environment has only constants, locals, words
# of cells in locals, and halves of arrays in locals
def Exp.holds(e: Nt.Exp, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  match e:
    case Nt.Exp.loc{+i}:
      Hp.Ex(Nt.Wd, w => Gc.And({Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, z, w)))
    case Nt.Exp.imm{w}:
      Ss.Here.holds(h, z, w)
    case Nt.Exp.load{x, +i}:
      Load.holds(x, i, z, ls, h)
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      Half.holds(Nt.Exp.if{o, x, y, a, b}, z, ls, h)
    case _:
      Empty

def Env.size(env: Sl.Env) -> Nat:
  match env:
    case Sl.Env{n, _}:
      n

# the environment env has the values e from the level i on
def Env.rel(e: Fl.Val, +env: Sl.Env, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  match e:
    case Fl.Val.con{v, rest}:
      Gc.And(Exp.holds(Sl.Env.at(env, i), Re.Tree.of(v), ls, h), Env.rel(rest, env, 1n+i, ls, h))
    case Fl.Val.nil{}:
      {i == Env.size(env) : Nat}
    case _:
      Empty

# New locals and cells
# --------------------

def get.snoc(ls: List<&2, Nt.Wd>, +i: Nat, +x: Nt.Wd, +w: Nt.Wd, h: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Wds.get(Nt.Wds.snoc(ls, x), i) == Some{w} : Maybe<&2, Nt.Wd>}:
  match ls i:
    case Nil{} +i0:
      K.none.some(Nt.Wd, {Nt.Wds.get([x], i0) == Some{w} : Maybe<&2, Nt.Wd>}, w, h)
    case Con{_, _} 0n:
      h
    case Con{_, rest} 1n+p:
      get.snoc(rest, p, x, w, h)

def get.last(ls: List<&2, Nt.Wd>, +x: Nt.Wd) -> {Nt.Wds.get(Nt.Wds.snoc(ls, x), List.length(&2, Nt.Wd, ls)) == Some{x} : Maybe<&2, Nt.Wd>}:
  match ls:
    case Nil{}:
      {==}
    case Con{_, rest}:
      get.last(rest, x)

def length.snoc(ls: List<&2, Nt.Wd>, +x: Nt.Wd) -> {List.length(&2, Nt.Wd, Nt.Wds.snoc(ls, x)) == 1n+List.length(&2, Nt.Wd, ls) : Nat}:
  match ls:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nt.Wd, Nt.Wds.snoc(rest, x)), 1n+List.length(&2, Nt.Wd, rest), length.snoc(rest, x))

# what an expression holds, it holds with one more local, and after new cells
def load.next(e: Nt.Exp, +i: Nat, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +k: Ss.Here, -a: Nat, +after: Ss.Here.after(a, h, k), +x: Nt.Wd, holds: Load.holds(e, i, z, ls, h)) -> Load.holds(e, i, z, Nt.Wds.snoc(ls, x), k):
  match e holds:
    case Nt.Exp.loc{+l} Tuple{+w, Tuple{+t, Tuple{+d, Tuple{+zs, Tuple{g, Tuple{no, Tuple{c, at}}}}}}}:
      (w, (t, (d, (zs, (get.snoc(ls, l, x, w, g), (no, (Sh.keep(a, h, k, after, Gc.Tree.cell{t, d, zs}, w, c), at)))))))
    case Nt.Exp.imm{_} _:
      Empty.absurd(Empty, holds)
    case Nt.Exp.reg{_} _:
      Empty.absurd(Empty, holds)
    case Nt.Exp.load{_, _} _:
      Empty.absurd(Empty, holds)
    case Nt.Exp.field{_, _, _} _:
      Empty.absurd(Empty, holds)
    case Nt.Exp.byte{_, _} _:
      Empty.absurd(Empty, holds)
    case Nt.Exp.op{_, _, _} _:
      Empty.absurd(Empty, holds)
    case Nt.Exp.if{_, _, _, _, _} _:
      Empty.absurd(Empty, holds)

def half.next(+e: Nt.Exp, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +k: Ss.Here, -a: Nat, +after: Ss.Here.after(a, h, k), +x: Nt.Wd, holds: Half.holds(e, z, ls, h)) -> Half.holds(e, z, Nt.Wds.snoc(ls, x), k):
  (+l, (+first, (+w, (+d, (+zs, (e1, (g, (c, at)))))))) = holds
  (l, (first, (w, (d, (zs, (e1, (get.snoc(ls, l, x, w, g), (Sh.keep(a, h, k, after, Gc.Tree.cell{Sy.Node(), d, zs}, w, c), at))))))))

def exp.next(e: Nt.Exp, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +k: Ss.Here, -a: Nat, +after: Ss.Here.after(a, h, k), +x: Nt.Wd, holds: Exp.holds(e, z, ls, h)) -> Exp.holds(e, z, Nt.Wds.snoc(ls, x), k):
  match e holds:
    case Nt.Exp.loc{+i} Tuple{+w, Tuple{g, c}}:
      (w, (get.snoc(ls, i, x, w, g), Sh.keep(a, h, k, after, z, w, c)))
    case Nt.Exp.imm{+w} c:
      Sh.keep(a, h, k, after, z, w, c)
    case Nt.Exp.load{e2, +i} c:
      load.next(e2, i, z, ls, h, k, a, after, x, c)
    case Nt.Exp.reg{_} _:
      Empty.absurd(Empty, holds)
    case Nt.Exp.field{_, _, _} _:
      Empty.absurd(Empty, holds)
    case Nt.Exp.byte{_, _} _:
      Empty.absurd(Empty, holds)
    case Nt.Exp.op{_, _, _} _:
      Empty.absurd(Empty, holds)
    case Nt.Exp.if{+o, +e1, +e2, +e3, +e4} c:
      half.next(Nt.Exp.if{o, e1, e2, e3, e4}, z, ls, h, k, a, after, x, c)

# The word of an expression
# -------------------------

def exp.loc(h: Ss.Here, +i: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{i}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      g

def exp.imm(h: Ss.Here, +w: Nt.Wd, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(Ss.Here.state(h), Nt.Exp.imm{w}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

# e gives a word that holds z
def Evals(e: Nt.Exp, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  Hp.Ex(Nt.Wd, w => Gc.And({Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, z, w)))

def load.eval(e: Nt.Exp, +i: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)), +ls: List<&2, Nt.Wd>, holds: Load.holds(e, i, z, ls, h)) ->
  Evals(Nt.Exp.load{e, i}, z, ls, h):
  match e holds:
    case Nt.Exp.loc{+l} Tuple{+w, Tuple{+t, Tuple{+d, Tuple{+zs, Tuple{g, Tuple{no, Tuple{c, at}}}}}}}:
      Sh.load(x, fine, h, live, t, no, d, zs, w, c, i, z, at, value, Nt.Exp.loc{l}, ls, exp.loc(h, l, ls, w, g))
    case Nt.Exp.imm{+u} _:
      Empty.absurd(Evals(Nt.Exp.load{Nt.Exp.imm{u}, i}, z, ls, h), holds)
    case Nt.Exp.reg{+u} _:
      Empty.absurd(Evals(Nt.Exp.load{Nt.Exp.reg{u}, i}, z, ls, h), holds)
    case Nt.Exp.load{+u, +v} _:
      Empty.absurd(Evals(Nt.Exp.load{Nt.Exp.load{u, v}, i}, z, ls, h), holds)
    case Nt.Exp.field{+j, +u, +v} _:
      Empty.absurd(Evals(Nt.Exp.load{Nt.Exp.field{j, u, v}, i}, z, ls, h), holds)
    case Nt.Exp.byte{+u, +v} _:
      Empty.absurd(Evals(Nt.Exp.load{Nt.Exp.byte{u, v}, i}, z, ls, h), holds)
    case Nt.Exp.op{+o, +u, +v} _:
      Empty.absurd(Evals(Nt.Exp.load{Nt.Exp.op{o, u, v}, i}, z, ls, h), holds)
    case Nt.Exp.if{+o, +u, +v, +a, +b} _:
      Empty.absurd(Evals(Nt.Exp.load{Nt.Exp.if{o, u, v, a, b}, i}, z, ls, h), holds)

def half.eval(+e: Nt.Exp, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)), +ls: List<&2, Nt.Wd>, holds: Half.holds(e, z, ls, h)) -> Evals(e, z, ls, h):
  (+l, (+first, (+w, (+d, (+zs, (e1, (g, (c, at)))))))) = holds
  %Equal.sym(Nt.Exp, e, Sl.Exp.half(l, first), e1) : Evals(_, z, ls, h)
  Sy.half(x, fine, h, live, first, l, ls, w, d, zs, z, value, g, c, at)

def exp.eval(e: Nt.Exp, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)), +ls: List<&2, Nt.Wd>, holds: Exp.holds(e, z, ls, h)) -> Evals(e, z, ls, h):
  match e holds:
    case Nt.Exp.loc{+i} Tuple{+w, Tuple{g, c}}:
      (w, (exp.loc(h, i, ls, w, g), c))
    case Nt.Exp.imm{+w} c:
      (w, (exp.imm(h, w, ls), c))
    case Nt.Exp.load{e2, +i} c:
      load.eval(e2, i, x, fine, h, live, z, value, ls, c)
    case Nt.Exp.reg{+u} _:
      Empty.absurd(Evals(Nt.Exp.reg{u}, z, ls, h), holds)
    case Nt.Exp.field{+j, +u, +v} _:
      Empty.absurd(Evals(Nt.Exp.field{j, u, v}, z, ls, h), holds)
    case Nt.Exp.byte{+u, +v} _:
      Empty.absurd(Evals(Nt.Exp.byte{u, v}, z, ls, h), holds)
    case Nt.Exp.op{+o, +u, +v} _:
      Empty.absurd(Evals(Nt.Exp.op{o, u, v}, z, ls, h), holds)
    case Nt.Exp.if{+o, +u, +v, +a, +b} c:
      half.eval(Nt.Exp.if{o, u, v, a, b}, x, fine, h, live, z, value, ls, c)

# Environments
# ------------

def sub.step(n: Nat, i: Nat, lt: Gc.Lt(i, n)) -> {Nat.sub(n, i) == 1n+Nat.sub(n, 1n+i) : Nat}:
  match n i:
    case 0n +i0:
      K.lt.zero({Nat.sub(0n, i0) == 1n+Nat.sub(0n, 1n+i0) : Nat}, i0, lt)
    case 1n+(+m) 0n:
      Equal.cong(Nat, Nat, x => 1n+x, m, Nat.sub(m, 0n), Equal.sym(Nat, Nat.sub(m, 0n), m, K.sub.zero(m)))
    case 1n+m 1n+j:
      sub.step(m, j, lt)

def sub.self(n: Nat) -> {Nat.sub(n, n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      sub.self(m)

def at.old(env: Sl.Env, +e: Nt.Exp, +i: Nat, lt: Gc.Lt(i, Env.size(env))) -> {Sl.Env.at(Sl.Env.snoc(env, e), i) == Sl.Env.at(env, i) : Nt.Exp}:
  match env:
    case Sl.Env{+n, +es}:
      %Equal.sym(Nat, Nat.sub(n, i), 1n+Nat.sub(n, 1n+i), sub.step(n, i, lt)) : {Sl.Exp.or(List.get(&2, Nt.Exp, Con{e, es}, _)) == Sl.Exp.or(List.get(&2, Nt.Exp, es, Nat.sub(n, 1n+i))) : Nt.Exp}
      {==}

def at.new(env: Sl.Env, +e: Nt.Exp) -> {Sl.Env.at(Sl.Env.snoc(env, e), Env.size(env)) == e : Nt.Exp}:
  match env:
    case Sl.Env{+n, +es}:
      %Equal.sym(Nat, Nat.sub(n, n), 0n, sub.self(n)) : {Sl.Exp.or(List.get(&2, Nt.Exp, Con{e, es}, _)) == e : Nt.Exp}
      {==}

def size.snoc(env: Sl.Env, +e: Nt.Exp) -> {Env.size(Sl.Env.snoc(env, e)) == 1n+Env.size(env) : Nat}:
  match env:
    case Sl.Env{_, _}:
      {==}

def lt.sum(+a: Nat, +i: Nat) -> Gc.Lt(i, 1n+Nat.add(a, i)):
  K.le.lt(i, 1n+Nat.add(a, i), Sh.le.up(a, i))

# one more local, and new cells
def rel.next(e: Fl.Val, +env: Sl.Env, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +k: Ss.Here, -a: Nat, +after: Ss.Here.after(a, h, k), +x: Nt.Wd, rel: Env.rel(e, env, i, ls, h)) -> Env.rel(e, env, i, Nt.Wds.snoc(ls, x), k):
  match e rel:
    case Fl.Val.con{+v, rest} Tuple{c, r}:
      (exp.next(Sl.Env.at(env, i), Re.Tree.of(v), ls, h, k, a, after, x, c), rel.next(rest, env, 1n+i, ls, h, k, a, after, x, r))
    case Fl.Val.nil{} r:
      r
    case Fl.Val.lab{+k1} _:
      Empty.absurd(Env.rel(Fl.Val.lab{k1}, env, i, Nt.Wds.snoc(ls, x), k), rel)
    case Fl.Val.rfl{} _:
      Empty.absurd(Env.rel(Fl.Val.rfl{}, env, i, Nt.Wds.snoc(ls, x), k), rel)
    case Fl.Val.opq{} _:
      Empty.absurd(Env.rel(Fl.Val.opq{}, env, i, Nt.Wds.snoc(ls, x), k), rel)
    case Fl.Val.tup{+q1, +a1, +b1} _:
      Empty.absurd(Env.rel(Fl.Val.tup{q1, a1, b1}, env, i, Nt.Wds.snoc(ls, x), k), rel)
    case Fl.Val.ctor{+k1, +vs1} _:
      Empty.absurd(Env.rel(Fl.Val.ctor{k1, vs1}, env, i, Nt.Wds.snoc(ls, x), k), rel)
    case Fl.Val.nat{+n1} _:
      Empty.absurd(Env.rel(Fl.Val.nat{n1}, env, i, Nt.Wds.snoc(ls, x), k), rel)
    case Fl.Val.u32{+u1} _:
      Empty.absurd(Env.rel(Fl.Val.u32{u1}, env, i, Nt.Wds.snoc(ls, x), k), rel)
    case Fl.Val.word{+n1, +w1} _:
      Empty.absurd(Env.rel(Fl.Val.word{n1, w1}, env, i, Nt.Wds.snoc(ls, x), k), rel)
    case Fl.Val.odd{+k1} _:
      Empty.absurd(Env.rel(Fl.Val.odd{k1}, env, i, Nt.Wds.snoc(ls, x), k), rel)
    case Fl.Val.fun{+f1, +vs1} _:
      Empty.absurd(Env.rel(Fl.Val.fun{f1, vs1}, env, i, Nt.Wds.snoc(ls, x), k), rel)
    case Fl.Val.exp{+f1, +vs1} _:
      Empty.absurd(Env.rel(Fl.Val.exp{f1, vs1}, env, i, Nt.Wds.snoc(ls, x), k), rel)

# an environment has as many levels as values
def rel.size(e: Fl.Val, +env: Sl.Env, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, rel: Env.rel(e, env, i, ls, h)) -> {Nat.add(Fl.Val.length(e), i) == Env.size(env) : Nat}:
  match e rel:
    case Fl.Val.con{_, +rest} Tuple{_, r}:
      %K.add.succ(Fl.Val.length(rest), i) : {_ == Env.size(env) : Nat}
      rel.size(rest, env, 1n+i, ls, h, r)
    case Fl.Val.nil{} r:
      r
    case Fl.Val.lab{+k1} _:
      Empty.absurd({Nat.add(Fl.Val.length(Fl.Val.lab{k1}), i) == Env.size(env) : Nat}, rel)
    case Fl.Val.rfl{} _:
      Empty.absurd({Nat.add(Fl.Val.length(Fl.Val.rfl{}), i) == Env.size(env) : Nat}, rel)
    case Fl.Val.opq{} _:
      Empty.absurd({Nat.add(Fl.Val.length(Fl.Val.opq{}), i) == Env.size(env) : Nat}, rel)
    case Fl.Val.tup{+q1, +a1, +b1} _:
      Empty.absurd({Nat.add(Fl.Val.length(Fl.Val.tup{q1, a1, b1}), i) == Env.size(env) : Nat}, rel)
    case Fl.Val.ctor{+k1, +vs1} _:
      Empty.absurd({Nat.add(Fl.Val.length(Fl.Val.ctor{k1, vs1}), i) == Env.size(env) : Nat}, rel)
    case Fl.Val.nat{+n1} _:
      Empty.absurd({Nat.add(Fl.Val.length(Fl.Val.nat{n1}), i) == Env.size(env) : Nat}, rel)
    case Fl.Val.u32{+u1} _:
      Empty.absurd({Nat.add(Fl.Val.length(Fl.Val.u32{u1}), i) == Env.size(env) : Nat}, rel)
    case Fl.Val.word{+n1, +w1} _:
      Empty.absurd({Nat.add(Fl.Val.length(Fl.Val.word{n1, w1}), i) == Env.size(env) : Nat}, rel)
    case Fl.Val.odd{+k1} _:
      Empty.absurd({Nat.add(Fl.Val.length(Fl.Val.odd{k1}), i) == Env.size(env) : Nat}, rel)
    case Fl.Val.fun{+f1, +vs1} _:
      Empty.absurd({Nat.add(Fl.Val.length(Fl.Val.fun{f1, vs1}), i) == Env.size(env) : Nat}, rel)
    case Fl.Val.exp{+f1, +vs1} _:
      Empty.absurd({Nat.add(Fl.Val.length(Fl.Val.exp{f1, vs1}), i) == Env.size(env) : Nat}, rel)

def rel.lt(+rest: Fl.Val, +env: Sl.Env, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, r: Env.rel(rest, env, 1n+i, ls, h)) -> Gc.Lt(i, Env.size(env)):
  %rel.size(rest, env, 1n+i, ls, h, r) : Gc.Lt(i, _)
  %Equal.sym(Nat, Nat.add(Fl.Val.length(rest), 1n+i), 1n+Nat.add(Fl.Val.length(rest), i), K.add.succ(Fl.Val.length(rest), i)) : Gc.Lt(i, _)
  lt.sum(Fl.Val.length(rest), i)

def rel.old(+u: Fl.Val, +env: Sl.Env, +x: Nt.Exp, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, lt: Gc.Lt(i, Env.size(env)), c: Exp.holds(Sl.Env.at(env, i), Re.Tree.of(u), ls, h)) ->
  Exp.holds(Sl.Env.at(Sl.Env.snoc(env, x), i), Re.Tree.of(u), ls, h):
  %Equal.sym(Nt.Exp, Sl.Env.at(Sl.Env.snoc(env, x), i), Sl.Env.at(env, i), at.old(env, x, i, lt)) : Exp.holds(_, Re.Tree.of(u), ls, h)
  c

def rel.new(+v: Fl.Val, +env: Sl.Env, +x: Nt.Exp, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +r: {i == Env.size(env) : Nat}, c: Exp.holds(x, Re.Tree.of(v), ls, h)) ->
  Exp.holds(Sl.Env.at(Sl.Env.snoc(env, x), i), Re.Tree.of(v), ls, h):
  %Equal.sym(Nat, i, Env.size(env), r) : Exp.holds(Sl.Env.at(Sl.Env.snoc(env, x), _), Re.Tree.of(v), ls, h)
  %Equal.sym(Nt.Exp, Sl.Env.at(Sl.Env.snoc(env, x), Env.size(env)), x, at.new(env, x)) : Exp.holds(_, Re.Tree.of(v), ls, h)
  c

def rel.end(+env: Sl.Env, +x: Nt.Exp, +i: Nat, r: {i == Env.size(env) : Nat}) -> {1n+i == Env.size(Sl.Env.snoc(env, x)) : Nat}:
  %Equal.sym(Nat, Env.size(Sl.Env.snoc(env, x)), 1n+Env.size(env), size.snoc(env, x)) : {1n+i == _ : Nat}
  Equal.cong(Nat, Nat, n => 1n+n, i, Env.size(env), r)

# one more value v, which the expression x gives
def rel.more(e: Fl.Val, +env: Sl.Env, +x: Nt.Exp, +v: Fl.Val, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, rel: Env.rel(e, env, i, ls, h), +holds: Exp.holds(x, Re.Tree.of(v), ls, h)) ->
  Env.rel(Fl.Val.snoc(e, v), Sl.Env.snoc(env, x), i, ls, h):
  match e rel:
    case Fl.Val.con{+u, +rest} Tuple{c, +r}:
      (rel.old(u, env, x, i, ls, h, rel.lt(rest, env, i, ls, h, r), c), rel.more(rest, env, x, v, 1n+i, ls, h, r, holds))
    case Fl.Val.nil{} +r:
      (rel.new(v, env, x, i, ls, h, r, holds), rel.end(env, x, i, r))
    case Fl.Val.lab{+k1} _:
      Empty.absurd(Env.rel(Fl.Val.snoc(Fl.Val.lab{k1}, v), Sl.Env.snoc(env, x), i, ls, h), rel)
    case Fl.Val.rfl{} _:
      Empty.absurd(Env.rel(Fl.Val.snoc(Fl.Val.rfl{}, v), Sl.Env.snoc(env, x), i, ls, h), rel)
    case Fl.Val.opq{} _:
      Empty.absurd(Env.rel(Fl.Val.snoc(Fl.Val.opq{}, v), Sl.Env.snoc(env, x), i, ls, h), rel)
    case Fl.Val.tup{+q1, +a1, +b1} _:
      Empty.absurd(Env.rel(Fl.Val.snoc(Fl.Val.tup{q1, a1, b1}, v), Sl.Env.snoc(env, x), i, ls, h), rel)
    case Fl.Val.ctor{+k1, +vs1} _:
      Empty.absurd(Env.rel(Fl.Val.snoc(Fl.Val.ctor{k1, vs1}, v), Sl.Env.snoc(env, x), i, ls, h), rel)
    case Fl.Val.nat{+n1} _:
      Empty.absurd(Env.rel(Fl.Val.snoc(Fl.Val.nat{n1}, v), Sl.Env.snoc(env, x), i, ls, h), rel)
    case Fl.Val.u32{+u1} _:
      Empty.absurd(Env.rel(Fl.Val.snoc(Fl.Val.u32{u1}, v), Sl.Env.snoc(env, x), i, ls, h), rel)
    case Fl.Val.word{+n1, +w1} _:
      Empty.absurd(Env.rel(Fl.Val.snoc(Fl.Val.word{n1, w1}, v), Sl.Env.snoc(env, x), i, ls, h), rel)
    case Fl.Val.odd{+k1} _:
      Empty.absurd(Env.rel(Fl.Val.snoc(Fl.Val.odd{k1}, v), Sl.Env.snoc(env, x), i, ls, h), rel)
    case Fl.Val.fun{+f1, +vs1} _:
      Empty.absurd(Env.rel(Fl.Val.snoc(Fl.Val.fun{f1, vs1}, v), Sl.Env.snoc(env, x), i, ls, h), rel)
    case Fl.Val.exp{+f1, +vs1} _:
      Empty.absurd(Env.rel(Fl.Val.snoc(Fl.Val.exp{f1, vs1}, v), Sl.Env.snoc(env, x), i, ls, h), rel)

# the value at the level j
def rel.at(e: Fl.Val, j: Nat, +env: Sl.Env, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +v: Fl.Val, rel: Env.rel(e, env, i, ls, h), at: {Fl.Val.at(e, j) == Some{v} : Maybe<&2, Fl.Val>}) ->
  Exp.holds(Sl.Env.at(env, Nat.add(j, i)), Re.Tree.of(v), ls, h):
  match e j rel:
    case Fl.Val.con{+u, _} 0n Tuple{c, _}:
      %K.some.inj(Fl.Val, u, v, at) : Exp.holds(Sl.Env.at(env, i), Re.Tree.of(_), ls, h)
      c
    case Fl.Val.con{_, rest} 1n+(+p) Tuple{_, r}:
      %K.add.succ(p, i) : Exp.holds(Sl.Env.at(env, _), Re.Tree.of(v), ls, h)
      rel.at(rest, p, env, 1n+i, ls, h, v, r, at)
    case Fl.Val.nil{} +j0 _:
      K.none.some(Fl.Val, Exp.holds(Sl.Env.at(env, Nat.add(j0, i)), Re.Tree.of(v), ls, h), v, at)
    case Fl.Val.lab{+k1} +j0 _:
      K.none.some(Fl.Val, Exp.holds(Sl.Env.at(env, Nat.add(j0, i)), Re.Tree.of(v), ls, h), v, at)
    case Fl.Val.rfl{} +j0 _:
      K.none.some(Fl.Val, Exp.holds(Sl.Env.at(env, Nat.add(j0, i)), Re.Tree.of(v), ls, h), v, at)
    case Fl.Val.opq{} +j0 _:
      K.none.some(Fl.Val, Exp.holds(Sl.Env.at(env, Nat.add(j0, i)), Re.Tree.of(v), ls, h), v, at)
    case Fl.Val.tup{+q1, +a1, +b1} +j0 _:
      K.none.some(Fl.Val, Exp.holds(Sl.Env.at(env, Nat.add(j0, i)), Re.Tree.of(v), ls, h), v, at)
    case Fl.Val.ctor{+k1, +vs1} +j0 _:
      K.none.some(Fl.Val, Exp.holds(Sl.Env.at(env, Nat.add(j0, i)), Re.Tree.of(v), ls, h), v, at)
    case Fl.Val.nat{+n1} +j0 _:
      K.none.some(Fl.Val, Exp.holds(Sl.Env.at(env, Nat.add(j0, i)), Re.Tree.of(v), ls, h), v, at)
    case Fl.Val.u32{+u1} +j0 _:
      K.none.some(Fl.Val, Exp.holds(Sl.Env.at(env, Nat.add(j0, i)), Re.Tree.of(v), ls, h), v, at)
    case Fl.Val.word{+n1, +w1} +j0 _:
      K.none.some(Fl.Val, Exp.holds(Sl.Env.at(env, Nat.add(j0, i)), Re.Tree.of(v), ls, h), v, at)
    case Fl.Val.odd{+k1} +j0 _:
      K.none.some(Fl.Val, Exp.holds(Sl.Env.at(env, Nat.add(j0, i)), Re.Tree.of(v), ls, h), v, at)
    case Fl.Val.fun{+f1, +vs1} +j0 _:
      K.none.some(Fl.Val, Exp.holds(Sl.Env.at(env, Nat.add(j0, i)), Re.Tree.of(v), ls, h), v, at)
    case Fl.Val.exp{+f1, +vs1} +j0 _:
      K.none.some(Fl.Val, Exp.holds(Sl.Env.at(env, Nat.add(j0, i)), Re.Tree.of(v), ls, h), v, at)
