# selection: the words of a call are the environment of the block
# ===============================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_arm.bend as Sm
import ./sim_open.bend as Op
import ./sim_atoms.bend as Sa
import ../../../Shared/proofs/split.bend as By

# Words that hold a list of trees
# -------------------------------

def Head(+h: Ss.Here, +z: Gc.Tree, +zs: Gc.Tree, +ws: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(List<&2, Nt.Wd>, more => Gc.And({ws == Con{w, more} : List<&2, Nt.Wd>}, Gc.And(Ss.Here.holds(h, z, w), Ss.Here.all(h, zs, more)))))

def head(h: Ss.Here, +z: Gc.Tree, +zs: Gc.Tree, ws: List<&2, Nt.Wd>, all: Ss.Here.all(h, Gc.Tree.con{z, zs}, ws)) -> Head(h, z, zs, ws):
  match h ws all:
    case Ss.Here{_, _, _, _, _} Con{+w, +more} Tuple{a, b}:
      (w, (more, ({==}, (a, b))))
    case Ss.Here{_, _, _, _, _} Nil{} b:
      Empty.absurd(Head(h, z, zs, ws), b)

def end(h: Ss.Here, ws: List<&2, Nt.Wd>, all: Ss.Here.all(h, Gc.Tree.nil{}, ws)) -> {ws == Nil{} : List<&2, Nt.Wd>}:
  match h ws all:
    case Ss.Here{_, _, _, _, _} Nil{} _:
      {==}
    case Ss.Here{_, _, _, _, _} Con{_, _} b:
      Empty.absurd({ws == Nil{} : List<&2, Nt.Wd>}, b)

# the list ls without its first i words
def Wds.rest(ls: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  match ls:
    case Con{_, more}:
      more
    case Nil{}:
      ls

def Wds.drop(ls: List<&2, Nt.Wd>, i: Nat) -> List<&2, Nt.Wd>:
  match i:
    case 0n:
      ls
    case 1n+j:
      Wds.rest(Wds.drop(ls, j))

def drop.con(i: Nat, +w: Nt.Wd, +more: List<&2, Nt.Wd>) -> {Wds.drop(Con{w, more}, 1n+i) == Wds.drop(more, i) : List<&2, Nt.Wd>}:
  match i:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, y => Wds.rest(y), Wds.drop(Con{w, more}, 1n+j), Wds.drop(more, j), drop.con(j, w, more))

def drop.nil(i: Nat) -> {Wds.drop(Nil{}, i) == Nil{} : List<&2, Nt.Wd>}:
  match i:
    case 0n:
      {==}
    case 1n+(+j):
      %Equal.sym(List<&2, Nt.Wd>, Wds.drop(Nil{}, j), Nil{}, drop.nil(j)) : {Wds.rest(_) == Nil{} : List<&2, Nt.Wd>}
      {==}

def Wds.head(ls: List<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  match ls:
    case Con{w, _}:
      Some{w}
    case Nil{}:
      None{}

def get.drop(ls: List<&2, Nt.Wd>, i: Nat) -> {Nt.Wds.get(ls, i) == Wds.head(Wds.drop(ls, i)) : Maybe<&2, Nt.Wd>}:
  match ls i:
    case Con{_, _} 0n:
      {==}
    case Con{+w, +more} 1n+(+j):
      %Equal.sym(List<&2, Nt.Wd>, Wds.drop(ls, 1n+j), Wds.drop(more, j), drop.con(j, w, more)) : {Nt.Wds.get(more, j) == Wds.head(_) : Maybe<&2, Nt.Wd>}
      get.drop(more, j)
    case Nil{} 0n:
      {==}
    case Nil{} 1n+(+j):
      %Equal.sym(List<&2, Nt.Wd>, Wds.drop(ls, 1n+j), ls, drop.nil(1n+j)) : {None{} == Wds.head(_) : Maybe<&2, Nt.Wd>}
      {==}

def drop.get(+ls: List<&2, Nt.Wd>, +i: Nat, +w: Nt.Wd, +more: List<&2, Nt.Wd>, e: {Wds.drop(ls, i) == Con{w, more} : List<&2, Nt.Wd>}) -> {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, i), Wds.head(Wds.drop(ls, i)), get.drop(ls, i)) : {_ == Some{w} : Maybe<&2, Nt.Wd>}
  %Equal.sym(List<&2, Nt.Wd>, Wds.drop(ls, i), Con{w, more}, e) : {Wds.head(_) == Some{w} : Maybe<&2, Nt.Wd>}
  {==}

# Environments
# ------------

# each value of vs is what its expression in es holds
def Each(vs: Fl.Val, es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  match vs es:
    case Fl.Val.con{+u, rest} Con{x, more}:
      Gc.And(Se.Exp.holds(x, Re.Tree.of(u), ls, h), Each(rest, more, ls, h))
    case Fl.Val.nil{} Nil{}:
      Unit
    case _ _:
      Empty

def rel.with(vs: Fl.Val, es: List<&2, Nt.Exp>, +e0: Fl.Val, +env0: Sl.Env, +ls: List<&2, Nt.Wd>, +h: Ss.Here, rel: Se.Env.rel(e0, env0, 0n, ls, h), +ge: Ss.T(Re.Val.is_good(e0, Re.Place.held{})), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), each: Each(vs, es, ls, h)) -> Se.Env.rel(Fl.Val.append(e0, vs), Sl.Env.with(es, env0), 0n, ls, h):
  match vs es each:
    case Fl.Val.con{+u, +rest} Con{+x, +more} Tuple{+one, r}:
      %Op.append.snoc(e0, u, rest) : Se.Env.rel(_, Sl.Env.with(more, Sl.Env.snoc(env0, x)), 0n, ls, h)
      rel.with(rest, more, Fl.Val.snoc(e0, u), Sl.Env.snoc(env0, x), ls, h, Se.rel.more(e0, env0, x, u, 0n, ls, h, rel, one), Sp.good.snoc(e0, u, ge, K.and.l(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(rest, Re.Place.held{}), good)),
        K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(rest, Re.Place.held{}), good), r)
    case Fl.Val.nil{} Nil{} _:
      %Equal.sym(Fl.Val, Fl.Val.append(e0, vs), e0, Op.append.nil(e0, ge)) : Se.Env.rel(_, env0, 0n, ls, h)
      rel
    case Fl.Val.con{_, _} Nil{} r:
      Empty.absurd(Se.Env.rel(Fl.Val.append(e0, vs), Sl.Env.with(es, env0), 0n, ls, h), r)
    case Fl.Val.nil{} Con{_, _} r:
      Empty.absurd(Se.Env.rel(Fl.Val.append(e0, vs), Sl.Env.with(es, env0), 0n, ls, h), r)
    case Fl.Val.lab{_} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, vs), Sl.Env.with(es0, env0), 0n, ls, h), good)
    case Fl.Val.rfl{} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, vs), Sl.Env.with(es0, env0), 0n, ls, h), good)
    case Fl.Val.opq{} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, vs), Sl.Env.with(es0, env0), 0n, ls, h), good)
    case Fl.Val.tup{_, _, _} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, vs), Sl.Env.with(es0, env0), 0n, ls, h), good)
    case Fl.Val.ctor{_, _} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, vs), Sl.Env.with(es0, env0), 0n, ls, h), good)
    case Fl.Val.nat{_} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, vs), Sl.Env.with(es0, env0), 0n, ls, h), good)
    case Fl.Val.u32{_} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, vs), Sl.Env.with(es0, env0), 0n, ls, h), good)
    case Fl.Val.word{_, _} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, vs), Sl.Env.with(es0, env0), 0n, ls, h), good)
    case Fl.Val.odd{_} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, vs), Sl.Env.with(es0, env0), 0n, ls, h), good)
    case Fl.Val.fun{_, _} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, vs), Sl.Env.with(es0, env0), 0n, ls, h), good)
    case Fl.Val.exp{_, _} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, vs), Sl.Env.with(es0, env0), 0n, ls, h), good)

def rel.of(+vs: Fl.Val, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), each: Each(vs, es, ls, h)) -> Se.Env.rel(vs, Sl.Env.of(es), 0n, ls, h):
  rel.with(vs, es, Fl.Val.nil{}, Sl.Env{0n, Nil{}}, ls, h, {==}, {==}, good, each)

# the values vs are in the locals from i on, and the frame is in the next one
def Locs(+vs: Fl.Val, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>) -> Data:
  Gc.And(Each(vs, Sl.Exp.locs(Fl.Val.length(vs), i, Nil{}), ls, h), Gc.And(Se.Exp.holds(Nt.Exp.loc{Nat.add(Fl.Val.length(vs), i)}, zk, ls, h), {List.length(&2, Nt.Wd, ws) == 1n+Fl.Val.length(vs) : Nat}))

def locs.each(vs: Fl.Val, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, +e: {Wds.drop(ls, i) == ws : List<&2, Nt.Wd>}, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), all: Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ws)) -> Locs(vs, i, ls, h, zk, ws):
  match vs:
    case Fl.Val.con{+u, +rest}:
      {\{Tuple: +w2 => \{Tuple: +more3 => \{Tuple: +q2 => \{Tuple: hw2 => hs3 => {\{Tuple: each => \{Tuple: hk => len => (((w2, (drop.get(ls, i, w2, more3, Equal.trans(List<&2, Nt.Wd>, Wds.drop(ls, i), ws, Con{w2, more3}, e, q2)), hw2)), each), ((%K.add.succ(Fl.Val.length(rest), i) : Se.Exp.holds(Nt.Exp.loc{_}, zk, ls, h); hk), (%Equal.sym(List<&2, Nt.Wd>, ws, Con{w2, more3}, q2) : {List.length(&2, Nt.Wd, _) == 2n+Fl.Val.length(rest) : Nat}; Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Nt.Wd, more3), 1n+Fl.Val.length(rest), len)))); \{}}; \{}} : @next2: Locs(rest, 1n+i, ls, h, zk, more3) -> Locs(Fl.Val.con{u, rest}, i, ls, h, zk, ws)}(locs.each(rest, 1n+i, ls, h, zk, more3, Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, y => Wds.rest(y), Wds.drop(ls, i), Con{w2, more3}, Equal.trans(List<&2, Nt.Wd>, Wds.drop(ls, i), ws, Con{w2, more3}, e, q2)), K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(rest, Re.Place.held{}), good), hs3)); \{}}; \{}}; \{}}; \{}} : @all3: Head(h, Re.Tree.of(u), Re.Trees.append(Re.Val.tree(rest, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ws) -> Locs(Fl.Val.con{u, rest}, i, ls, h, zk, ws)}(head(h, Re.Tree.of(u), Re.Trees.append(Re.Val.tree(rest, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ws, all))
    case Fl.Val.nil{}:
      {\{Tuple: +w => \{Tuple: +more2 => \{Tuple: +q => \{Tuple: hw => hs2 => (Unit{}, ((w, (drop.get(ls, i, w, more2, Equal.trans(List<&2, Nt.Wd>, Wds.drop(ls, i), ws, Con{w, more2}, e, q)), hw)), (%Equal.sym(List<&2, Nt.Wd>, ws, Con{w, more2}, q) : {List.length(&2, Nt.Wd, _) == 1n : Nat}; %Equal.sym(List<&2, Nt.Wd>, more2, Nil{}, end(h, more2, hs2)) : {1n+List.length(&2, Nt.Wd, _) == 1n : Nat}; {==}))); \{}}; \{}}; \{}}; \{}} : @all2: Head(h, zk, Gc.Tree.nil{}, ws) -> Locs(Fl.Val.nil{}, i, ls, h, zk, ws)}(head(h, zk, Gc.Tree.nil{}, ws, all))
    case Fl.Val.lab{_}:
      K.ff(Locs(vs, i, ls, h, zk, ws), good)
    case Fl.Val.rfl{}:
      K.ff(Locs(vs, i, ls, h, zk, ws), good)
    case Fl.Val.opq{}:
      K.ff(Locs(vs, i, ls, h, zk, ws), good)
    case Fl.Val.tup{_, _, _}:
      K.ff(Locs(vs, i, ls, h, zk, ws), good)
    case Fl.Val.ctor{_, _}:
      K.ff(Locs(vs, i, ls, h, zk, ws), good)
    case Fl.Val.nat{_}:
      K.ff(Locs(vs, i, ls, h, zk, ws), good)
    case Fl.Val.u32{_}:
      K.ff(Locs(vs, i, ls, h, zk, ws), good)
    case Fl.Val.word{_, _}:
      K.ff(Locs(vs, i, ls, h, zk, ws), good)
    case Fl.Val.odd{_}:
      K.ff(Locs(vs, i, ls, h, zk, ws), good)
    case Fl.Val.fun{_, _}:
      K.ff(Locs(vs, i, ls, h, zk, ws), good)
    case Fl.Val.exp{_, _}:
      K.ff(Locs(vs, i, ls, h, zk, ws), good)

# Values in a cell
# ----------------

def Trees.rest(zs: Gc.Tree) -> Gc.Tree:
  match zs:
    case Gc.Tree.con{_, more}:
      more
    case _:
      Gc.Tree.nil{}

def Trees.drop(zs: Gc.Tree, i: Nat) -> Gc.Tree:
  match i:
    case 0n:
      zs
    case 1n+j:
      Trees.rest(Trees.drop(zs, j))

def Trees.head(zs: Gc.Tree) -> Maybe<&2, Gc.Tree>:
  match zs:
    case Gc.Tree.con{z, _}:
      Some{z}
    case _:
      None{}

def tree.con(i: Nat, +z: Gc.Tree, +more: Gc.Tree) -> {Trees.drop(Gc.Tree.con{z, more}, 1n+i) == Trees.drop(more, i) : Gc.Tree}:
  match i:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(Gc.Tree, Gc.Tree, y => Trees.rest(y), Trees.drop(Gc.Tree.con{z, more}, 1n+j), Trees.drop(more, j), tree.con(j, z, more))

def tree.nil(i: Nat, +zs: Gc.Tree, e: {Trees.rest(zs) == Gc.Tree.nil{} : Gc.Tree}) -> {Trees.drop(zs, 1n+i) == Gc.Tree.nil{} : Gc.Tree}:
  match i:
    case 0n:
      e
    case 1n+(+j):
      %Equal.sym(Gc.Tree, Trees.drop(zs, 1n+j), Gc.Tree.nil{}, tree.nil(j, zs, e)) : {Trees.rest(_) == Gc.Tree.nil{} : Gc.Tree}
      {==}

def tree.at(zs: Gc.Tree, i: Nat) -> {Hp.Tree.at(zs, i) == Trees.head(Trees.drop(zs, i)) : Maybe<&2, Gc.Tree>}:
  match zs i:
    case Gc.Tree.con{_, _} 0n:
      {==}
    case Gc.Tree.con{+z, +more} 1n+(+j):
      %Equal.sym(Gc.Tree, Trees.drop(zs, 1n+j), Trees.drop(more, j), tree.con(j, z, more)) : {Hp.Tree.at(more, j) == Trees.head(_) : Maybe<&2, Gc.Tree>}
      tree.at(more, j)
    case Gc.Tree.leaf{_} 0n:
      {==}
    case Gc.Tree.leaf{+w} 1n+(+j):
      %Equal.sym(Gc.Tree, Trees.drop(zs, 1n+j), Gc.Tree.nil{}, tree.nil(j, zs, {==})) : {None{} == Trees.head(_) : Maybe<&2, Gc.Tree>}
      {==}
    case Gc.Tree.cell{_, _, _} 0n:
      {==}
    case Gc.Tree.cell{+t, +d, +xs} 1n+(+j):
      %Equal.sym(Gc.Tree, Trees.drop(zs, 1n+j), Gc.Tree.nil{}, tree.nil(j, zs, {==})) : {None{} == Trees.head(_) : Maybe<&2, Gc.Tree>}
      {==}
    case Gc.Tree.nil{} 0n:
      {==}
    case Gc.Tree.nil{} 1n+(+j):
      %Equal.sym(Gc.Tree, Trees.drop(zs, 1n+j), zs, tree.nil(j, zs, {==})) : {None{} == Trees.head(_) : Maybe<&2, Gc.Tree>}
      {==}

# the values vs are in the cell of the local l, from its word i on
def loads.each(vs: Fl.Val, +l: Nat, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}, +solid: {Ah.Cell.is_solid(t) == True{} : Bool}, +holds: Ss.Here.holds(h, Gc.Tree.cell{t, d, zs}, w),
  +e: {Trees.drop(zs, i) == Re.Val.tree(vs, True{}) : Gc.Tree}, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{}))) -> Each(vs, Sl.Exp.loads(Fl.Val.length(vs), l, i), ls, h):
  match vs:
    case Fl.Val.con{+u, +rest}:
      ((w, (t, (d, (zs, (g, (solid, (holds, (%Equal.sym(Maybe<&2, Gc.Tree>, Hp.Tree.at(zs, i), Trees.head(Trees.drop(zs, i)), tree.at(zs, i)) : {_ == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}; %Equal.sym(Gc.Tree, Trees.drop(zs, i), Gc.Tree.con{Re.Tree.of(u), Re.Val.tree(rest, True{})}, e) : {Trees.head(_) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}; {==})))))))),
        loads.each(rest, l, 1n+i, ls, h, w, t, d, zs, g, solid, holds, Equal.cong(Gc.Tree, Gc.Tree, y => Trees.rest(y), Trees.drop(zs, i), Gc.Tree.con{Re.Tree.of(u), Re.Val.tree(rest, True{})}, e), K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(rest, Re.Place.held{}), good)))
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.lab{_}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), l, i), ls, h), good)
    case Fl.Val.rfl{}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), l, i), ls, h), good)
    case Fl.Val.opq{}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), l, i), ls, h), good)
    case Fl.Val.tup{_, _, _}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), l, i), ls, h), good)
    case Fl.Val.ctor{_, _}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), l, i), ls, h), good)
    case Fl.Val.nat{_}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), l, i), ls, h), good)
    case Fl.Val.u32{_}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), l, i), ls, h), good)
    case Fl.Val.word{_, _}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), l, i), ls, h), good)
    case Fl.Val.odd{_}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), l, i), ls, h), good)
    case Fl.Val.fun{_, _}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), l, i), ls, h), good)
    case Fl.Val.exp{_, _}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), l, i), ls, h), good)

# what a function captured, in its cell
def fun.each(vs: Fl.Val, +f: Nt.Fn, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, +g: {Nt.Wds.get(ls, 0n) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f, vs}), w), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{}))) ->
  Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h):
  match vs:
    case Fl.Val.con{+u, +rest}:
      loads.each(vs, 0n, 1n, ls, h, w, Nt.Cell.fun{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(rest), f}}, Re.Val.tree(vs, True{})}, g, {==}, holds, {==}, good)
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.lab{_}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)
    case Fl.Val.rfl{}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)
    case Fl.Val.opq{}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)
    case Fl.Val.tup{_, _, _}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)
    case Fl.Val.ctor{_, _}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)
    case Fl.Val.nat{_}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)
    case Fl.Val.u32{_}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)
    case Fl.Val.word{_, _}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)
    case Fl.Val.odd{_}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)
    case Fl.Val.fun{_, _}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)
    case Fl.Val.exp{_, _}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)

# what a thunk captured, in its cell
def exp.each(vs: Fl.Val, +f: Nt.Fn, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, +g: {Nt.Wds.get(ls, 0n) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.exp{f, vs}), w), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{}))) ->
  Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h):
  match vs:
    case Fl.Val.con{+u, +rest}:
      loads.each(vs, 0n, 1n, ls, h, w, Nt.Cell.exp{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(rest), f}}, Re.Val.tree(vs, True{})}, g, {==}, holds, {==}, good)
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.lab{_}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)
    case Fl.Val.rfl{}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)
    case Fl.Val.opq{}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)
    case Fl.Val.tup{_, _, _}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)
    case Fl.Val.ctor{_, _}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)
    case Fl.Val.nat{_}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)
    case Fl.Val.u32{_}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)
    case Fl.Val.word{_, _}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)
    case Fl.Val.odd{_}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)
    case Fl.Val.fun{_, _}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)
    case Fl.Val.exp{_, _}:
      K.ff(Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h), good)

def Two(+h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +ws: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.Wd, y => Gc.And({ws == [w, y] : List<&2, Nt.Wd>}, Gc.And(Ss.Here.holds(h, z1, w), Ss.Here.holds(h, z2, y)))))

def two(+h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +ws: List<&2, Nt.Wd>, i: Head(h, z1, Gc.Tree.con{z2, Gc.Tree.nil{}}, ws)) -> Two(h, z1, z2, ws):
  match i:
    case Tuple{+w, Tuple{+more, Tuple{q, Tuple{a, b}}}}:
      {\{Tuple: +y => \{Tuple: +rest => \{Tuple: q2 => \{Tuple: hy => no => (w, (y, ((%end(h, rest, no) : {ws == Con{w, Con{y, _}} : List<&2, Nt.Wd>}; %q2 : {ws == Con{w, _} : List<&2, Nt.Wd>}; q), (a, hy)))); \{}}; \{}}; \{}}; \{}} : @b2: Head(h, z2, Gc.Tree.nil{}, more) -> Two(h, z1, z2, ws)}(head(h, z2, Gc.Tree.nil{}, more, b))

# the words after the argument of a function
def Flag(+d: Bool, +h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nt.Wd, k0 => Hp.Ex(List<&2, Nt.Wd>, more => Gc.And({ws == Con{k0, more} : List<&2, Nt.Wd>}, Gc.And({2n+List.length(&2, Nt.Wd, ws) == Sl.Fun.words(d) : Nat}, Ss.Here.holds(h, zk, k0)))))

# the words of a function: its cell, its argument and the frame, and one more for a dead argument
def Three(+d: Bool, +h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.Wd, y => Hp.Ex(Nt.Wd, k0 => Hp.Ex(List<&2, Nt.Wd>, more => Gc.And({ws == Con{w, Con{y, Con{k0, more}}} : List<&2, Nt.Wd>}, Gc.And({List.length(&2, Nt.Wd, Con{w, Con{y, Con{k0, more}}}) == Sl.Fun.words(d) : Nat},
    Gc.And(Ss.Here.holds(h, z1, w), Gc.And(Ss.Here.holds(h, z2, y), Ss.Here.holds(h, zk, k0)))))))))

def three(+d: Bool, +h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, i: Head(h, z1, Gc.Tree.con{z2, Re.Flag.trees(d, zk)}, ws)) -> Three(d, h, z1, z2, zk, ws):
  match i:
    case Tuple{+w, Tuple{+more1, Tuple{q1, Tuple{a, r}}}}:
      {\{Tuple: +y => \{Tuple: +more2 => \{Tuple: q2 => \{Tuple: b => r2 => {\{Tuple: +k03 => \{Tuple: +more3 => \{Tuple: +q32 => \{Tuple: len => c => (w, (y, (k03, (more3, ((%q32 : {ws == Con{w, Con{y, _}} : List<&2, Nt.Wd>}; %q2 : {ws == Con{w, _} : List<&2, Nt.Wd>}; q1), ((%q32 : {2n+List.length(&2, Nt.Wd, _) == Sl.Fun.words(d) : Nat}; len), (a, (b, c)))))))); \{}}; \{}}; \{}}; \{}} : @i4: Flag(d, h, zk, more2) -> Three(d, h, z1, z2, zk, ws)}(By.bool(d, d2 => @all: Ss.Here.all(h, Re.Flag.trees(d2, zk), more2) -> Flag(d2, h, zk, more2), all => {\{Tuple: +k02 => \{Tuple: +y2 => \{Tuple: +q3 => \{Tuple: a3 => _ => (k02, ([y2], (q3, ((%Equal.sym(List<&2, Nt.Wd>, more2, [k02, y2], q3) : {2n+List.length(&2, Nt.Wd, _) == 4n : Nat}; {==}), a3)))); \{}}; \{}}; \{}}; \{}} : @i3: Two(h, zk, Gc.Tree.leaf{Nt.Wd.nil{}}, more2) -> Flag(True{}, h, zk, more2)}(two(h, zk, Gc.Tree.leaf{Nt.Wd.nil{}}, more2, head(h, zk, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.nil{}}, Gc.Tree.nil{}}, more2, all))), all => {\{Tuple: +k0 => \{Tuple: +more => \{Tuple: +q => \{Tuple: a2 => b2 => (k0, (more, (q, ((%Equal.sym(List<&2, Nt.Wd>, more2, Con{k0, more}, q) : {2n+List.length(&2, Nt.Wd, _) == 3n : Nat}; %Equal.sym(List<&2, Nt.Wd>, more, Nil{}, end(h, more, b2)) : {3n+List.length(&2, Nt.Wd, _) == 3n : Nat}; {==}), a2)))); \{}}; \{}}; \{}}; \{}} : @i2: Head(h, zk, Gc.Tree.nil{}, more2) -> Flag(False{}, h, zk, more2)}(head(h, zk, Gc.Tree.nil{}, more2, all)))(r2)); \{}}; \{}}; \{}}; \{}} : @i5: Head(h, z2, Re.Flag.trees(d, zk), more1) -> Three(d, h, z1, z2, zk, ws)}(head(h, z2, Re.Flag.trees(d, zk), more1, r))

# All ways
# --------

# the environment of a block that gets n values in the way w, its frame, and how many words it gets
def Way.env(w: Fl.Way, n: Nat) -> Sl.Env:
  match w:
    case Fl.Way.run{}:
      Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{}))
    case Fl.Way.fun{_}:
      Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n))
    case Fl.Way.exp{}:
      Sl.Env.of(Sl.Exp.loads(n, 0n, 1n))
    case Fl.Way.frame{}:
      Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n))

def Way.frame(w: Fl.Way, n: Nat) -> Nt.Exp:
  match w:
    case Fl.Way.run{}:
      Nt.Exp.loc{n}
    case Fl.Way.fun{_}:
      Nt.Exp.loc{2n}
    case Fl.Way.exp{}:
      Nt.Exp.loc{1n}
    case Fl.Way.frame{}:
      Nt.Exp.load{Nt.Exp.loc{1n}, 1n}

def Way.words(w: Fl.Way, n: Nat) -> Nat:
  match w:
    case Fl.Way.run{}:
      1n+n
    case Fl.Way.fun{d}:
      Sl.Fun.words(d)
    case Fl.Way.exp{}:
      2n
    case Fl.Way.frame{}:
      2n

def Way.gen(+w: Fl.Way, +n: Nat, c: Fl.Code) -> Sl.Gen:
  Sl.Code.gen(c, Way.env(w, n), Way.frame(w, n), Way.words(w, n))

def block.fun(+f: Nt.Fn, w: Fl.Way, +n: Nat, +c: Fl.Code) -> {Sl.Block.fun(Fl.Block{f, w, n, c}) == Sl.Gen.fun(Way.gen(w, n, c), f, Way.words(w, n)) : Nt.Fun}:
  match w:
    case Fl.Way.run{}:
      {==}
    case Fl.Way.fun{_}:
      {==}
    case Fl.Way.exp{}:
      {==}
    case Fl.Way.frame{}:
      {==}

# LAW: the words of a call are the environment of its block
def start(w: Fl.Way, vs: Fl.Val, +x: Ss.Fix, +room: Nat, +h: Ss.Here, live: Ss.Here.live(x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), suits: Ss.T(Ss.Way.suits(w, vs)), all: Ss.Here.all(h, Re.Block.trees(w, f, vs, fs), ws)) -> Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room):
  match w vs:
    case Fl.Way.run{} +vs0:
      {\{Tuple: each2 => \{Tuple: hk => len => (live, (space, (len, (rel.of(vs0, Sl.Exp.locs(Fl.Val.length(vs0), 0n, Nil{}), ws, h, good, each2), ((%K.add.zero(Fl.Val.length(vs0)) : Se.Exp.holds(Nt.Exp.loc{_}, Re.Frames.tree(fs), ws, h); hk), (good, gf)))))); \{}}; \{}} : @each3: Locs(vs0, 0n, ws, h, Re.Frames.tree(fs), ws) -> Sp.At(x, Sp.Pt{Sl.Env.of(Sl.Exp.locs(Fl.Val.length(vs0), 0n, Nil{})), Nt.Exp.loc{Fl.Val.length(vs0)}, 1n+Fl.Val.length(vs0), ws, h, vs0, fs}, room)}(locs.each(vs0, 0n, ws, h, Re.Frames.tree(fs), ws, {==}, good, all))
    case Fl.Way.exp{} +vs0:
      {\{Tuple: +w2 => \{Tuple: +y => \{Tuple: q => \{Tuple: a => b => (%Equal.sym(List<&2, Nt.Wd>, ws, [w2, y], q) : Sp.At(x, Sp.Pt{Sl.Env.of(Sl.Exp.loads(Fl.Val.length(vs0), 0n, 1n)), Nt.Exp.loc{1n}, 2n, _, h, vs0, fs}, room); (live, (space, ({==}, (rel.of(vs0, Sl.Exp.loads(Fl.Val.length(vs0), 0n, 1n), [w2, y], h, good, exp.each(vs0, f, [w2, y], h, w2, {==}, a, good)), ((y, ({==}, b)), (good, gf))))))); \{}}; \{}}; \{}}; \{}} : @i2: Two(h, Re.Tree.of(Fl.Val.exp{f, vs0}), Re.Frames.tree(fs), ws) -> Sp.At(x, Sp.Pt{Sl.Env.of(Sl.Exp.loads(Fl.Val.length(vs0), 0n, 1n)), Nt.Exp.loc{1n}, 2n, ws, h, vs0, fs}, room)}(two(h, Re.Tree.of(Fl.Val.exp{f, vs0}), Re.Frames.tree(fs), ws, head(h, Re.Tree.of(Fl.Val.exp{f, vs0}), Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.nil{}}, ws, all)))
    case Fl.Way.fun{+d} Fl.Val.con{+u, +cs}:
      {\{Tuple: +w4 => \{Tuple: +y3 => \{Tuple: +k0 => \{Tuple: +more => \{Tuple: q3 => \{Tuple: len2 => \{Tuple: a3 => \{Tuple: b3 => c => (%Equal.sym(List<&2, Nt.Wd>, ws, Con{w4, Con{y3, Con{k0, more}}}, q3) : Sp.At(x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(cs), Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d), _, h, Fl.Val.con{u, cs}, fs}, room); (live, (space, (len2, (rel.of(Fl.Val.con{u, cs}, Sl.Held.env(1n+Fl.Val.length(cs), Nt.Exp.loc{1n}, 0n, 1n), Con{w4, Con{y3, Con{k0, more}}}, h, good, ((y3, ({==}, b3)), fun.each(cs, f, Con{w4, Con{y3, Con{k0, more}}}, h, w4, {==}, a3, K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(cs, Re.Place.held{}), good)))), ((k0, ({==}, c)), (good, gf))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @i4: Three(d, h, Re.Tree.of(Fl.Val.fun{f, cs}), Re.Tree.of(u), Re.Frames.tree(fs), ws) -> Sp.At(x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(cs), Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d), ws, h, Fl.Val.con{u, cs}, fs}, room)}(three(d, h, Re.Tree.of(Fl.Val.fun{f, cs}), Re.Tree.of(u), Re.Frames.tree(fs), ws, head(h, Re.Tree.of(Fl.Val.fun{f, cs}), Gc.Tree.con{Re.Tree.of(u), Re.Flag.trees(d, Re.Frames.tree(fs))}, ws, all)))
    case Fl.Way.frame{} Fl.Val.con{+v, +hs}:
      {\{Tuple: +w3 => \{Tuple: +y2 => \{Tuple: q2 => \{Tuple: a2 => +b2 => (%Equal.sym(List<&2, Nt.Wd>, ws, [w3, y2], q2) : Sp.At(x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(hs), Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, _, h, Fl.Val.con{v, hs}, fs}, room); (live, (space, ({==}, (rel.of(Fl.Val.con{v, hs}, Sl.Held.env(1n+Fl.Val.length(hs), Nt.Exp.loc{0n}, 1n, 2n), [w3, y2], h, good, ((w3, ({==}, a2)), loads.each(hs, 1n, 2n, [w3, y2], h, y2, Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(hs), f}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(hs, True{})}}, {==}, {==}, b2, {==}, K.and.r(Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(hs, Re.Place.held{}), good)))), ((y2, (Nt.Cell.frame{}, (False{}, (Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(hs), f}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(hs, True{})}}, ({==}, ({==}, (b2, {==}))))))), (good, gf))))))); \{}}; \{}}; \{}}; \{}} : @i3: Two(h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), ws) -> Sp.At(x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(hs), Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, ws, h, Fl.Val.con{v, hs}, fs}, room)}(two(h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), ws, head(h, Re.Tree.of(v), Gc.Tree.con{Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), Gc.Tree.nil{}}, ws, all)))
    case Fl.Way.fun{_} Fl.Val.lab{_}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.fun{_} Fl.Val.rfl{}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.fun{_} Fl.Val.opq{}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.fun{_} Fl.Val.tup{_, _, _}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.fun{_} Fl.Val.ctor{_, _}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.fun{_} Fl.Val.nat{_}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.fun{_} Fl.Val.u32{_}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.fun{_} Fl.Val.word{_, _}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.fun{_} Fl.Val.odd{_}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.fun{_} Fl.Val.fun{_, _}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.fun{_} Fl.Val.exp{_, _}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.fun{_} Fl.Val.nil{}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.lab{_}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.rfl{}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.opq{}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.tup{_, _, _}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.ctor{_, _}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.nat{_}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.u32{_}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.word{_, _}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.odd{_}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.fun{_, _}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.exp{_, _}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.nil{}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(w, Fl.Val.length(vs)), Way.frame(w, Fl.Val.length(vs)), Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room), suits)

def count.two(+h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +ws: List<&2, Nt.Wd>, i: Two(h, z1, z2, ws)) -> {List.length(&2, Nt.Wd, ws) == 2n : Nat}:
  match i:
    case Tuple{+w, Tuple{+y, Tuple{q, _}}}:
      %Equal.sym(List<&2, Nt.Wd>, ws, [w, y], q) : {List.length(&2, Nt.Wd, _) == 2n : Nat}
      {==}

# the words of a call are as many as the function of its way takes
def count(w: Fl.Way, vs: Fl.Val, +h: Ss.Here, +fs: List<&2, Fl.Frame>, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), suits: Ss.T(Ss.Way.suits(w, vs)), all: Ss.Here.all(h, Re.Block.trees(w, f, vs, fs), ws)) -> {List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}:
  match w vs:
    case Fl.Way.run{} +vs0:
      {\{Tuple: _ => \{Tuple: _ => len => len; \{}}; \{}} : @i2: Locs(vs0, 0n, ws, h, Re.Frames.tree(fs), ws) -> {List.length(&2, Nt.Wd, ws) == 1n+Fl.Val.length(vs0) : Nat}}(locs.each(vs0, 0n, ws, h, Re.Frames.tree(fs), ws, {==}, good, all))
    case Fl.Way.exp{} +vs0:
      count.two(h, Re.Tree.of(Fl.Val.exp{f, vs0}), Re.Frames.tree(fs), ws, two(h, Re.Tree.of(Fl.Val.exp{f, vs0}), Re.Frames.tree(fs), ws, head(h, Re.Tree.of(Fl.Val.exp{f, vs0}), Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.nil{}}, ws, all)))
    case Fl.Way.fun{+d} Fl.Val.con{+u, +cs}:
      {\{Tuple: +w2 => \{Tuple: +y => \{Tuple: +k0 => \{Tuple: +more => \{Tuple: q => \{Tuple: len2 => _ => (%Equal.sym(List<&2, Nt.Wd>, ws, Con{w2, Con{y, Con{k0, more}}}, q) : {List.length(&2, Nt.Wd, _) == Sl.Fun.words(d) : Nat}; len2); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @i3: Three(d, h, Re.Tree.of(Fl.Val.fun{f, cs}), Re.Tree.of(u), Re.Frames.tree(fs), ws) -> {List.length(&2, Nt.Wd, ws) == Sl.Fun.words(d) : Nat}}(three(d, h, Re.Tree.of(Fl.Val.fun{f, cs}), Re.Tree.of(u), Re.Frames.tree(fs), ws, head(h, Re.Tree.of(Fl.Val.fun{f, cs}), Gc.Tree.con{Re.Tree.of(u), Re.Flag.trees(d, Re.Frames.tree(fs))}, ws, all)))
    case Fl.Way.frame{} Fl.Val.con{+v, +hs}:
      count.two(h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), ws, two(h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), ws,
        head(h, Re.Tree.of(v), Gc.Tree.con{Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), Gc.Tree.nil{}}, ws, all)))
    case Fl.Way.fun{_} Fl.Val.lab{_}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.fun{_} Fl.Val.rfl{}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.fun{_} Fl.Val.opq{}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.fun{_} Fl.Val.tup{_, _, _}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.fun{_} Fl.Val.ctor{_, _}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.fun{_} Fl.Val.nat{_}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.fun{_} Fl.Val.u32{_}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.fun{_} Fl.Val.word{_, _}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.fun{_} Fl.Val.odd{_}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.fun{_} Fl.Val.fun{_, _}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.fun{_} Fl.Val.exp{_, _}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.fun{_} Fl.Val.nil{}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.lab{_}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.rfl{}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.opq{}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.tup{_, _, _}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.ctor{_, _}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.nat{_}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.u32{_}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.word{_, _}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.odd{_}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.fun{_, _}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.exp{_, _}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.nil{}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}, suits)

# the function of a block, from the way w and the number n of its values
def few(w: Fl.Way, +n: Nat, h: Ss.T(Fl.Way.fits(w, n))) -> Gc.Le(Way.words(w, n), Gc.Roots.most()):
  match w:
    case Fl.Way.run{}:
      h
    case Fl.Way.fun{True{}}:
      {==}
    case Fl.Way.fun{False{}}:
      {==}
    case Fl.Way.exp{}:
      {==}
    case Fl.Way.frame{}:
      {==}
