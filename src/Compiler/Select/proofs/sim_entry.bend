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

# Words that hold a list of trees
# -------------------------------

def Head(+h: Ss.Here, +z: Gc.Tree, +zs: Gc.Tree, +ws: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(List<&2, Nt.Wd>, more => Gc.And({ws == Con{w, more} : List<&2, Nt.Wd>}, Gc.And(Ss.Here.holds(h, z, w), Ss.Here.all(h, zs, more)))))

def head(h: Ss.Here, +z: Gc.Tree, +zs: Gc.Tree, ws: List<&2, Nt.Wd>, all: Ss.Here.all(h, Gc.Tree.con{z, zs}, ws)) -> Head(h, z, zs, ws):
  match h ws all:
    case Ss.Here{_, _, _, _, _} Con{+w, +more} Tuple{a, b}:
      (w, (more, ({==}, (a, b))))
    case Ss.Here{+m, +r, +g, +new, +old} Nil{} b:
      Empty.absurd(Head(Ss.Here{m, r, g, new, old}, z, zs, Nil{}), b)

def end(h: Ss.Here, ws: List<&2, Nt.Wd>, all: Ss.Here.all(h, Gc.Tree.nil{}, ws)) -> {ws == Nil{} : List<&2, Nt.Wd>}:
  match h ws all:
    case Ss.Here{_, _, _, _, _} Nil{} _:
      {==}
    case Ss.Here{_, _, _, _, _} Con{+w, +more} b:
      Empty.absurd({Con{w, more} == Nil{} : List<&2, Nt.Wd>}, b)

# the list ls without its first i words
def Wds.rest(ls: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  match ls:
    case Con{_, more}:
      more
    case Nil{}:
      Nil{}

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
      %Equal.sym(List<&2, Nt.Wd>, Wds.drop(Con{w, more}, 1n+j), Wds.drop(more, j), drop.con(j, w, more)) : {Nt.Wds.get(more, j) == Wds.head(_) : Maybe<&2, Nt.Wd>}
      get.drop(more, j)
    case Nil{} 0n:
      {==}
    case Nil{} 1n+(+j):
      %Equal.sym(List<&2, Nt.Wd>, Wds.drop(Nil{}, 1n+j), Nil{}, drop.nil(1n+j)) : {None{} == Wds.head(_) : Maybe<&2, Nt.Wd>}
      {==}

def drop.get(+ls: List<&2, Nt.Wd>, +i: Nat, +w: Nt.Wd, +more: List<&2, Nt.Wd>, e: {Wds.drop(ls, i) == Con{w, more} : List<&2, Nt.Wd>}) -> {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, i), Wds.head(Wds.drop(ls, i)), get.drop(ls, i)) : {_ == Some{w} : Maybe<&2, Nt.Wd>}
  %Equal.sym(List<&2, Nt.Wd>, Wds.drop(ls, i), Con{w, more}, e) : {Wds.head(_) == Some{w} : Maybe<&2, Nt.Wd>}
  {==}

def drop.next(+ls: List<&2, Nt.Wd>, +i: Nat, +w: Nt.Wd, +more: List<&2, Nt.Wd>, e: {Wds.drop(ls, i) == Con{w, more} : List<&2, Nt.Wd>}) -> {Wds.drop(ls, 1n+i) == more : List<&2, Nt.Wd>}:
  Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, y => Wds.rest(y), Wds.drop(ls, i), Con{w, more}, e)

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
      %Equal.sym(Fl.Val, Fl.Val.append(e0, Fl.Val.nil{}), e0, Op.append.nil(e0, ge)) : Se.Env.rel(_, env0, 0n, ls, h)
      rel
    case Fl.Val.con{+u, +rest} Nil{} r:
      Empty.absurd(Se.Env.rel(Fl.Val.append(e0, Fl.Val.con{u, rest}), Sl.Env.with(Nil{}, env0), 0n, ls, h), r)
    case Fl.Val.nil{} Con{+x, +more} r:
      Empty.absurd(Se.Env.rel(Fl.Val.append(e0, Fl.Val.nil{}), Sl.Env.with(Con{x, more}, env0), 0n, ls, h), r)
    case Fl.Val.lab{+k1} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, Fl.Val.lab{k1}), Sl.Env.with(es0, env0), 0n, ls, h), good)
    case Fl.Val.rfl{} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, Fl.Val.rfl{}), Sl.Env.with(es0, env0), 0n, ls, h), good)
    case Fl.Val.opq{} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, Fl.Val.opq{}), Sl.Env.with(es0, env0), 0n, ls, h), good)
    case Fl.Val.tup{+q1, +a1, +b1} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, Fl.Val.tup{q1, a1, b1}), Sl.Env.with(es0, env0), 0n, ls, h), good)
    case Fl.Val.ctor{+k1, +vs1} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, Fl.Val.ctor{k1, vs1}), Sl.Env.with(es0, env0), 0n, ls, h), good)
    case Fl.Val.nat{+n1} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, Fl.Val.nat{n1}), Sl.Env.with(es0, env0), 0n, ls, h), good)
    case Fl.Val.u32{+u1} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, Fl.Val.u32{u1}), Sl.Env.with(es0, env0), 0n, ls, h), good)
    case Fl.Val.word{+n1, +w1} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, Fl.Val.word{n1, w1}), Sl.Env.with(es0, env0), 0n, ls, h), good)
    case Fl.Val.odd{+k1} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, Fl.Val.odd{k1}), Sl.Env.with(es0, env0), 0n, ls, h), good)
    case Fl.Val.fun{+f1, +vs1} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, Fl.Val.fun{f1, vs1}), Sl.Env.with(es0, env0), 0n, ls, h), good)
    case Fl.Val.exp{+f1, +vs1} +es0 _:
      K.ff(Se.Env.rel(Fl.Val.append(e0, Fl.Val.exp{f1, vs1}), Sl.Env.with(es0, env0), 0n, ls, h), good)

def rel.of(+vs: Fl.Val, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), each: Each(vs, es, ls, h)) -> Se.Env.rel(vs, Sl.Env.of(es), 0n, ls, h):
  rel.with(vs, es, Fl.Val.nil{}, Sl.Env{0n, Nil{}}, ls, h, {==}, {==}, good, each)

# the values vs are in the locals from i on, and the frame is in the next one
def Locs(+vs: Fl.Val, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>) -> Data:
  Gc.And(Each(vs, Sl.Exp.locs(Fl.Val.length(vs), i, Nil{}), ls, h), Gc.And(Se.Exp.holds(Nt.Exp.loc{Nat.add(Fl.Val.length(vs), i)}, zk, ls, h), {List.length(&2, Nt.Wd, ws) == 1n+Fl.Val.length(vs) : Nat}))

def locs.last(+i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, +e: {Wds.drop(ls, i) == ws : List<&2, Nt.Wd>}, all: Head(h, zk, Gc.Tree.nil{}, ws)) -> Locs(Fl.Val.nil{}, i, ls, h, zk, ws):
  match all:
    case Tuple{+w, Tuple{+more, Tuple{+q, Tuple{hw, hs}}}}:
      (Unit{}, ((w, (drop.get(ls, i, w, more, Equal.trans(List<&2, Nt.Wd>, Wds.drop(ls, i), ws, Con{w, more}, e, q)), hw)),
        (%Equal.sym(List<&2, Nt.Wd>, ws, Con{w, more}, q) : {List.length(&2, Nt.Wd, _) == 1n : Nat}; %Equal.sym(List<&2, Nt.Wd>, more, Nil{}, end(h, more, hs)) : {1n+List.length(&2, Nt.Wd, _) == 1n : Nat}; {==})))

def locs.step(+u: Fl.Val, +rest: Fl.Val, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +more: List<&2, Nt.Wd>, +e: {Wds.drop(ls, i) == Con{w, more} : List<&2, Nt.Wd>}, q: {ws == Con{w, more} : List<&2, Nt.Wd>}, hw: Ss.Here.holds(h, Re.Tree.of(u), w), next: Locs(rest, 1n+i, ls, h, zk, more)) ->
  Locs(Fl.Val.con{u, rest}, i, ls, h, zk, ws):
  match next:
    case Tuple{each, Tuple{hk, len}}:
      (((w, (drop.get(ls, i, w, more, e), hw)), each), ((%K.add.succ(Fl.Val.length(rest), i) : Se.Exp.holds(Nt.Exp.loc{_}, zk, ls, h); hk),
        (%Equal.sym(List<&2, Nt.Wd>, ws, Con{w, more}, q) : {List.length(&2, Nt.Wd, _) == 2n+Fl.Val.length(rest) : Nat}; Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Nt.Wd, more), 1n+Fl.Val.length(rest), len))))

def locs.con(+u: Fl.Val, +rest: Fl.Val, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, +e: {Wds.drop(ls, i) == ws : List<&2, Nt.Wd>}, all: Head(h, Re.Tree.of(u), Re.Trees.append(Re.Val.tree(rest, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ws),
  next: @+more: List<&2, Nt.Wd> -> {Wds.drop(ls, 1n+i) == more : List<&2, Nt.Wd>} -> Ss.Here.all(h, Re.Trees.append(Re.Val.tree(rest, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), more) -> Locs(rest, 1n+i, ls, h, zk, more)) -> Locs(Fl.Val.con{u, rest}, i, ls, h, zk, ws):
  match all:
    case Tuple{+w, Tuple{+more, Tuple{+q, Tuple{hw, hs}}}}:
      locs.step(u, rest, i, ls, h, zk, ws, w, more, Equal.trans(List<&2, Nt.Wd>, Wds.drop(ls, i), ws, Con{w, more}, e, q), q, hw,
        next(more, drop.next(ls, i, w, more, Equal.trans(List<&2, Nt.Wd>, Wds.drop(ls, i), ws, Con{w, more}, e, q)), hs))

def locs.each(vs: Fl.Val, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, +e: {Wds.drop(ls, i) == ws : List<&2, Nt.Wd>}, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), all: Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ws)) -> Locs(vs, i, ls, h, zk, ws):
  match vs:
    case Fl.Val.con{+u, +rest}:
      locs.con(u, rest, i, ls, h, zk, ws, e, head(h, Re.Tree.of(u), Re.Trees.append(Re.Val.tree(rest, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ws, all),
        +more => e2 => hs => locs.each(rest, 1n+i, ls, h, zk, more, e2, K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(rest, Re.Place.held{}), good), hs))
    case Fl.Val.nil{}:
      locs.last(i, ls, h, zk, ws, e, head(h, zk, Gc.Tree.nil{}, ws, all))
    case Fl.Val.lab{+k1}:
      K.ff(Locs(Fl.Val.lab{k1}, i, ls, h, zk, ws), good)
    case Fl.Val.rfl{}:
      K.ff(Locs(Fl.Val.rfl{}, i, ls, h, zk, ws), good)
    case Fl.Val.opq{}:
      K.ff(Locs(Fl.Val.opq{}, i, ls, h, zk, ws), good)
    case Fl.Val.tup{+q1, +a1, +b1}:
      K.ff(Locs(Fl.Val.tup{q1, a1, b1}, i, ls, h, zk, ws), good)
    case Fl.Val.ctor{+k1, +vs1}:
      K.ff(Locs(Fl.Val.ctor{k1, vs1}, i, ls, h, zk, ws), good)
    case Fl.Val.nat{+n1}:
      K.ff(Locs(Fl.Val.nat{n1}, i, ls, h, zk, ws), good)
    case Fl.Val.u32{+u1}:
      K.ff(Locs(Fl.Val.u32{u1}, i, ls, h, zk, ws), good)
    case Fl.Val.word{+n1, +w1}:
      K.ff(Locs(Fl.Val.word{n1, w1}, i, ls, h, zk, ws), good)
    case Fl.Val.odd{+k1}:
      K.ff(Locs(Fl.Val.odd{k1}, i, ls, h, zk, ws), good)
    case Fl.Val.fun{+f1, +vs1}:
      K.ff(Locs(Fl.Val.fun{f1, vs1}, i, ls, h, zk, ws), good)
    case Fl.Val.exp{+f1, +vs1}:
      K.ff(Locs(Fl.Val.exp{f1, vs1}, i, ls, h, zk, ws), good)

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
      %Equal.sym(Gc.Tree, Trees.drop(Gc.Tree.con{z, more}, 1n+j), Trees.drop(more, j), tree.con(j, z, more)) : {Hp.Tree.at(more, j) == Trees.head(_) : Maybe<&2, Gc.Tree>}
      tree.at(more, j)
    case Gc.Tree.leaf{+w} 0n:
      {==}
    case Gc.Tree.leaf{+w} 1n+(+j):
      %Equal.sym(Gc.Tree, Trees.drop(Gc.Tree.leaf{w}, 1n+j), Gc.Tree.nil{}, tree.nil(j, Gc.Tree.leaf{w}, {==})) : {None{} == Trees.head(_) : Maybe<&2, Gc.Tree>}
      {==}
    case Gc.Tree.cell{+t, +d, +xs} 0n:
      {==}
    case Gc.Tree.cell{+t, +d, +xs} 1n+(+j):
      %Equal.sym(Gc.Tree, Trees.drop(Gc.Tree.cell{t, d, xs}, 1n+j), Gc.Tree.nil{}, tree.nil(j, Gc.Tree.cell{t, d, xs}, {==})) : {None{} == Trees.head(_) : Maybe<&2, Gc.Tree>}
      {==}
    case Gc.Tree.nil{} 0n:
      {==}
    case Gc.Tree.nil{} 1n+(+j):
      %Equal.sym(Gc.Tree, Trees.drop(Gc.Tree.nil{}, 1n+j), Gc.Tree.nil{}, tree.nil(j, Gc.Tree.nil{}, {==})) : {None{} == Trees.head(_) : Maybe<&2, Gc.Tree>}
      {==}

def tree.get(+zs: Gc.Tree, +i: Nat, +z: Gc.Tree, +more: Gc.Tree, e: {Trees.drop(zs, i) == Gc.Tree.con{z, more} : Gc.Tree}) -> {Hp.Tree.at(zs, i) == Some{z} : Maybe<&2, Gc.Tree>}:
  %Equal.sym(Maybe<&2, Gc.Tree>, Hp.Tree.at(zs, i), Trees.head(Trees.drop(zs, i)), tree.at(zs, i)) : {_ == Some{z} : Maybe<&2, Gc.Tree>}
  %Equal.sym(Gc.Tree, Trees.drop(zs, i), Gc.Tree.con{z, more}, e) : {Trees.head(_) == Some{z} : Maybe<&2, Gc.Tree>}
  {==}

# the values vs are in the cell of the local l, from its word i on
def loads.each(vs: Fl.Val, +l: Nat, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}, +solid: {Ah.Cell.is_solid(t) == True{} : Bool}, +holds: Ss.Here.holds(h, Gc.Tree.cell{t, d, zs}, w),
  +e: {Trees.drop(zs, i) == Re.Val.tree(vs, True{}) : Gc.Tree}, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{}))) -> Each(vs, Sl.Exp.loads(Fl.Val.length(vs), l, i), ls, h):
  match vs:
    case Fl.Val.con{+u, +rest}:
      ((w, (t, (d, (zs, (g, (solid, (holds, tree.get(zs, i, Re.Tree.of(u), Re.Val.tree(rest, True{}), e)))))))),
        loads.each(rest, l, 1n+i, ls, h, w, t, d, zs, g, solid, holds, Equal.cong(Gc.Tree, Gc.Tree, y => Trees.rest(y), Trees.drop(zs, i), Gc.Tree.con{Re.Tree.of(u), Re.Val.tree(rest, True{})}, e), K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(rest, Re.Place.held{}), good)))
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.lab{+k1}:
      K.ff(Each(Fl.Val.lab{k1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.lab{k1}), l, i), ls, h), good)
    case Fl.Val.rfl{}:
      K.ff(Each(Fl.Val.rfl{}, Sl.Exp.loads(Fl.Val.length(Fl.Val.rfl{}), l, i), ls, h), good)
    case Fl.Val.opq{}:
      K.ff(Each(Fl.Val.opq{}, Sl.Exp.loads(Fl.Val.length(Fl.Val.opq{}), l, i), ls, h), good)
    case Fl.Val.tup{+q1, +a1, +b1}:
      K.ff(Each(Fl.Val.tup{q1, a1, b1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.tup{q1, a1, b1}), l, i), ls, h), good)
    case Fl.Val.ctor{+k1, +vs1}:
      K.ff(Each(Fl.Val.ctor{k1, vs1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.ctor{k1, vs1}), l, i), ls, h), good)
    case Fl.Val.nat{+n1}:
      K.ff(Each(Fl.Val.nat{n1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.nat{n1}), l, i), ls, h), good)
    case Fl.Val.u32{+u1}:
      K.ff(Each(Fl.Val.u32{u1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.u32{u1}), l, i), ls, h), good)
    case Fl.Val.word{+n1, +w1}:
      K.ff(Each(Fl.Val.word{n1, w1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.word{n1, w1}), l, i), ls, h), good)
    case Fl.Val.odd{+k1}:
      K.ff(Each(Fl.Val.odd{k1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.odd{k1}), l, i), ls, h), good)
    case Fl.Val.fun{+f1, +vs1}:
      K.ff(Each(Fl.Val.fun{f1, vs1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.fun{f1, vs1}), l, i), ls, h), good)
    case Fl.Val.exp{+f1, +vs1}:
      K.ff(Each(Fl.Val.exp{f1, vs1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.exp{f1, vs1}), l, i), ls, h), good)

# what a function captured, in its cell
def fun.each(vs: Fl.Val, +f: Nt.Fn, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, +g: {Nt.Wds.get(ls, 0n) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f, vs}), w), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{}))) ->
  Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h):
  match vs:
    case Fl.Val.con{+u, +rest}:
      loads.each(Fl.Val.con{u, rest}, 0n, 1n, ls, h, w, Nt.Cell.fun{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(rest), f}}, Re.Val.tree(Fl.Val.con{u, rest}, True{})}, g, {==}, holds, {==}, good)
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.lab{+k1}:
      K.ff(Each(Fl.Val.lab{k1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.lab{k1}), 0n, 1n), ls, h), good)
    case Fl.Val.rfl{}:
      K.ff(Each(Fl.Val.rfl{}, Sl.Exp.loads(Fl.Val.length(Fl.Val.rfl{}), 0n, 1n), ls, h), good)
    case Fl.Val.opq{}:
      K.ff(Each(Fl.Val.opq{}, Sl.Exp.loads(Fl.Val.length(Fl.Val.opq{}), 0n, 1n), ls, h), good)
    case Fl.Val.tup{+q1, +a1, +b1}:
      K.ff(Each(Fl.Val.tup{q1, a1, b1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.tup{q1, a1, b1}), 0n, 1n), ls, h), good)
    case Fl.Val.ctor{+k1, +vs1}:
      K.ff(Each(Fl.Val.ctor{k1, vs1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.ctor{k1, vs1}), 0n, 1n), ls, h), good)
    case Fl.Val.nat{+n1}:
      K.ff(Each(Fl.Val.nat{n1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.nat{n1}), 0n, 1n), ls, h), good)
    case Fl.Val.u32{+u1}:
      K.ff(Each(Fl.Val.u32{u1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.u32{u1}), 0n, 1n), ls, h), good)
    case Fl.Val.word{+n1, +w1}:
      K.ff(Each(Fl.Val.word{n1, w1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.word{n1, w1}), 0n, 1n), ls, h), good)
    case Fl.Val.odd{+k1}:
      K.ff(Each(Fl.Val.odd{k1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.odd{k1}), 0n, 1n), ls, h), good)
    case Fl.Val.fun{+f1, +vs1}:
      K.ff(Each(Fl.Val.fun{f1, vs1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.fun{f1, vs1}), 0n, 1n), ls, h), good)
    case Fl.Val.exp{+f1, +vs1}:
      K.ff(Each(Fl.Val.exp{f1, vs1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.exp{f1, vs1}), 0n, 1n), ls, h), good)

# what a thunk captured, in its cell
def exp.each(vs: Fl.Val, +f: Nt.Fn, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, +g: {Nt.Wds.get(ls, 0n) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.exp{f, vs}), w), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{}))) ->
  Each(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h):
  match vs:
    case Fl.Val.con{+u, +rest}:
      loads.each(Fl.Val.con{u, rest}, 0n, 1n, ls, h, w, Nt.Cell.exp{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(rest), f}}, Re.Val.tree(Fl.Val.con{u, rest}, True{})}, g, {==}, holds, {==}, good)
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.lab{+k1}:
      K.ff(Each(Fl.Val.lab{k1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.lab{k1}), 0n, 1n), ls, h), good)
    case Fl.Val.rfl{}:
      K.ff(Each(Fl.Val.rfl{}, Sl.Exp.loads(Fl.Val.length(Fl.Val.rfl{}), 0n, 1n), ls, h), good)
    case Fl.Val.opq{}:
      K.ff(Each(Fl.Val.opq{}, Sl.Exp.loads(Fl.Val.length(Fl.Val.opq{}), 0n, 1n), ls, h), good)
    case Fl.Val.tup{+q1, +a1, +b1}:
      K.ff(Each(Fl.Val.tup{q1, a1, b1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.tup{q1, a1, b1}), 0n, 1n), ls, h), good)
    case Fl.Val.ctor{+k1, +vs1}:
      K.ff(Each(Fl.Val.ctor{k1, vs1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.ctor{k1, vs1}), 0n, 1n), ls, h), good)
    case Fl.Val.nat{+n1}:
      K.ff(Each(Fl.Val.nat{n1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.nat{n1}), 0n, 1n), ls, h), good)
    case Fl.Val.u32{+u1}:
      K.ff(Each(Fl.Val.u32{u1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.u32{u1}), 0n, 1n), ls, h), good)
    case Fl.Val.word{+n1, +w1}:
      K.ff(Each(Fl.Val.word{n1, w1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.word{n1, w1}), 0n, 1n), ls, h), good)
    case Fl.Val.odd{+k1}:
      K.ff(Each(Fl.Val.odd{k1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.odd{k1}), 0n, 1n), ls, h), good)
    case Fl.Val.fun{+f1, +vs1}:
      K.ff(Each(Fl.Val.fun{f1, vs1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.fun{f1, vs1}), 0n, 1n), ls, h), good)
    case Fl.Val.exp{+f1, +vs1}:
      K.ff(Each(Fl.Val.exp{f1, vs1}, Sl.Exp.loads(Fl.Val.length(Fl.Val.exp{f1, vs1}), 0n, 1n), ls, h), good)

# The four ways
# -------------

def run.point(+x: Ss.Fix, +room: Nat, +h: Ss.Here, live: Ss.Here.live(x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), each: Locs(vs, 0n, ws, h, Re.Frames.tree(fs), ws)) -> Sp.At(x, Sp.Pt{Sl.Env.of(Sl.Exp.locs(Fl.Val.length(vs), 0n, Nil{})), Nt.Exp.loc{Fl.Val.length(vs)}, 1n+Fl.Val.length(vs), ws, h, vs, fs}, room):
  match each:
    case Tuple{each, Tuple{hk, len}}:
      (live, (space, (len, (rel.of(vs, Sl.Exp.locs(Fl.Val.length(vs), 0n, Nil{}), ws, h, good, each), ((%K.add.zero(Fl.Val.length(vs)) : Se.Exp.holds(Nt.Exp.loc{_}, Re.Frames.tree(fs), ws, h); hk), (good, gf))))))

def Two(+h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +ws: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.Wd, y => Gc.And({ws == [w, y] : List<&2, Nt.Wd>}, Gc.And(Ss.Here.holds(h, z1, w), Ss.Here.holds(h, z2, y)))))

def two.eq(+ws: List<&2, Nt.Wd>, +w: Nt.Wd, +y: Nt.Wd, +more: List<&2, Nt.Wd>, +rest: List<&2, Nt.Wd>, q: {ws == Con{w, more} : List<&2, Nt.Wd>}, q2: {more == Con{y, rest} : List<&2, Nt.Wd>}, q3: {rest == Nil{} : List<&2, Nt.Wd>}) -> {ws == [w, y] : List<&2, Nt.Wd>}:
  %q3 : {ws == Con{w, Con{y, _}} : List<&2, Nt.Wd>}
  %q2 : {ws == Con{w, _} : List<&2, Nt.Wd>}
  q

def two.of(+h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +more: List<&2, Nt.Wd>, q: {ws == Con{w, more} : List<&2, Nt.Wd>}, a: Ss.Here.holds(h, z1, w), b: Head(h, z2, Gc.Tree.nil{}, more)) -> Two(h, z1, z2, ws):
  match b:
    case Tuple{+y, Tuple{+rest, Tuple{q2, Tuple{hy, no}}}}:
      (w, (y, (two.eq(ws, w, y, more, rest, q, q2, end(h, rest, no)), (a, hy))))

def two(+h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +ws: List<&2, Nt.Wd>, i: Head(h, z1, Gc.Tree.con{z2, Gc.Tree.nil{}}, ws)) -> Two(h, z1, z2, ws):
  match i:
    case Tuple{+w, Tuple{+more, Tuple{q, Tuple{a, b}}}}:
      two.of(h, z1, z2, ws, w, more, q, a, head(h, z2, Gc.Tree.nil{}, more, b))

def exp.point(+x: Ss.Fix, +room: Nat, +h: Ss.Here, live: Ss.Here.live(x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +f: Nt.Fn, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), i: Two(h, Re.Tree.of(Fl.Val.exp{f, vs}), Re.Frames.tree(fs), ws)) -> Sp.At(x, Sp.Pt{Sl.Env.of(Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n)), Nt.Exp.loc{1n}, 2n, ws, h, vs, fs}, room):
  match i:
    case Tuple{+w, Tuple{+y, Tuple{q, Tuple{a, b}}}}:
      %Equal.sym(List<&2, Nt.Wd>, ws, [w, y], q) : Sp.At(x, Sp.Pt{Sl.Env.of(Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n)), Nt.Exp.loc{1n}, 2n, _, h, vs, fs}, room)
      (live, (space, ({==}, (rel.of(vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), [w, y], h, good, exp.each(vs, f, [w, y], h, w, {==}, a, good)), ((y, ({==}, b)), (good, gf))))))

def frame.point.of(+x: Ss.Fix, +room: Nat, +h: Ss.Here, live: Ss.Here.live(x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +f: Nt.Fn, +v: Fl.Val, +hs: Fl.Val, +w: Nt.Wd, +y: Nt.Wd, +good: Ss.T(Re.Val.is_good(Fl.Val.con{v, hs}, Re.Place.held{})), a: Ss.Here.holds(h, Re.Tree.of(v), w), +b: Ss.Here.holds(h, Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), y)) ->
  Sp.At(x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(hs), Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, [w, y], h, Fl.Val.con{v, hs}, fs}, room):
  (live, (space, ({==}, (rel.of(Fl.Val.con{v, hs}, Sl.Held.env(1n+Fl.Val.length(hs), Nt.Exp.loc{0n}, 1n, 2n), [w, y], h, good,
      ((w, ({==}, a)), loads.each(hs, 1n, 2n, [w, y], h, y, Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(hs), f}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(hs, True{})}}, {==}, {==}, b, {==}, K.and.r(Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(hs, Re.Place.held{}), good)))),
    ((y, (Nt.Cell.frame{}, (False{}, (Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(hs), f}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(hs, True{})}}, ({==}, ({==}, (b, {==}))))))), (good, gf))))))

def frame.point(+x: Ss.Fix, +room: Nat, +h: Ss.Here, live: Ss.Here.live(x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +f: Nt.Fn, +v: Fl.Val, +hs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(Fl.Val.con{v, hs}, Re.Place.held{})), i: Two(h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), ws)) -> Sp.At(x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(hs), Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, ws, h, Fl.Val.con{v, hs}, fs}, room):
  match i:
    case Tuple{+w, Tuple{+y, Tuple{q, Tuple{a, b}}}}:
      %Equal.sym(List<&2, Nt.Wd>, ws, [w, y], q) : Sp.At(x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(hs), Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, _, h, Fl.Val.con{v, hs}, fs}, room)
      frame.point.of(x, room, h, live, space, fs, gf, f, v, hs, w, y, good, a, b)

# the words after the argument of a function
def Flag(+d: Bool, +h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nt.Wd, k0 => Hp.Ex(List<&2, Nt.Wd>, more => Gc.And({ws == Con{k0, more} : List<&2, Nt.Wd>}, Gc.And({2n+List.length(&2, Nt.Wd, ws) == Sl.Fun.words(d) : Nat}, Ss.Here.holds(h, zk, k0)))))

def flag.live(+h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, i: Head(h, zk, Gc.Tree.nil{}, ws)) -> Flag(False{}, h, zk, ws):
  match i:
    case Tuple{+k0, Tuple{+more, Tuple{+q, Tuple{a, b}}}}:
      (k0, (more, (q, ((%Equal.sym(List<&2, Nt.Wd>, ws, Con{k0, more}, q) : {2n+List.length(&2, Nt.Wd, _) == 3n : Nat}; %Equal.sym(List<&2, Nt.Wd>, more, Nil{}, end(h, more, b)) : {3n+List.length(&2, Nt.Wd, _) == 3n : Nat}; {==}), a))))

def flag.dead(+h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, i: Two(h, zk, Gc.Tree.leaf{Nt.Wd.nil{}}, ws)) -> Flag(True{}, h, zk, ws):
  match i:
    case Tuple{+k0, Tuple{+y, Tuple{+q, Tuple{a, _}}}}:
      (k0, ([y], (q, ((%Equal.sym(List<&2, Nt.Wd>, ws, [k0, y], q) : {2n+List.length(&2, Nt.Wd, _) == 4n : Nat}; {==}), a))))

def flag(d: Bool, +h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, all: Ss.Here.all(h, Re.Flag.trees(d, zk), ws)) -> Flag(d, h, zk, ws):
  match d:
    case False{}:
      flag.live(h, zk, ws, head(h, zk, Gc.Tree.nil{}, ws, all))
    case True{}:
      flag.dead(h, zk, ws, two(h, zk, Gc.Tree.leaf{Nt.Wd.nil{}}, ws, head(h, zk, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.nil{}}, Gc.Tree.nil{}}, ws, all)))

# the words of a function: its cell, its argument and the frame, and one more for a dead argument
def Three(+d: Bool, +h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.Wd, y => Hp.Ex(Nt.Wd, k0 => Hp.Ex(List<&2, Nt.Wd>, more => Gc.And({ws == Con{w, Con{y, Con{k0, more}}} : List<&2, Nt.Wd>}, Gc.And({List.length(&2, Nt.Wd, Con{w, Con{y, Con{k0, more}}}) == Sl.Fun.words(d) : Nat},
    Gc.And(Ss.Here.holds(h, z1, w), Gc.And(Ss.Here.holds(h, z2, y), Ss.Here.holds(h, zk, k0)))))))))

def three.last(+d: Bool, +h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +more1: List<&2, Nt.Wd>, q1: {ws == Con{w, more1} : List<&2, Nt.Wd>}, a: Ss.Here.holds(h, z1, w), +y: Nt.Wd, +more2: List<&2, Nt.Wd>, q2: {more1 == Con{y, more2} : List<&2, Nt.Wd>}, b: Ss.Here.holds(h, z2, y),
  i: Flag(d, h, zk, more2)) -> Three(d, h, z1, z2, zk, ws):
  match i:
    case Tuple{+k0, Tuple{+more, Tuple{+q3, Tuple{len, c}}}}:
      (w, (y, (k0, (more, ((%q3 : {ws == Con{w, Con{y, _}} : List<&2, Nt.Wd>}; %q2 : {ws == Con{w, _} : List<&2, Nt.Wd>}; q1), ((%q3 : {2n+List.length(&2, Nt.Wd, _) == Sl.Fun.words(d) : Nat}; len), (a, (b, c))))))))

def three.more(+d: Bool, +h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +more1: List<&2, Nt.Wd>, q1: {ws == Con{w, more1} : List<&2, Nt.Wd>}, a: Ss.Here.holds(h, z1, w), i: Head(h, z2, Re.Flag.trees(d, zk), more1)) -> Three(d, h, z1, z2, zk, ws):
  match i:
    case Tuple{+y, Tuple{+more2, Tuple{q2, Tuple{b, r}}}}:
      three.last(d, h, z1, z2, zk, ws, w, more1, q1, a, y, more2, q2, b, flag(d, h, zk, more2, r))

def three(+d: Bool, +h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, i: Head(h, z1, Gc.Tree.con{z2, Re.Flag.trees(d, zk)}, ws)) -> Three(d, h, z1, z2, zk, ws):
  match i:
    case Tuple{+w, Tuple{+more1, Tuple{q1, Tuple{a, r}}}}:
      three.more(d, h, z1, z2, zk, ws, w, more1, q1, a, head(h, z2, Re.Flag.trees(d, zk), more1, r))

def fun.point.of(+x: Ss.Fix, +room: Nat, +h: Ss.Here, live: Ss.Here.live(x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +d: Bool, +f: Nt.Fn, +u: Fl.Val, +cs: Fl.Val, +w: Nt.Wd, +y: Nt.Wd, +k0: Nt.Wd, +more: List<&2, Nt.Wd>, len: {List.length(&2, Nt.Wd, Con{w, Con{y, Con{k0, more}}}) == Sl.Fun.words(d) : Nat}, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, cs}, Re.Place.held{})), +a: Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f, cs}), w),
  b: Ss.Here.holds(h, Re.Tree.of(u), y), c: Ss.Here.holds(h, Re.Frames.tree(fs), k0)) -> Sp.At(x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(cs), Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d), Con{w, Con{y, Con{k0, more}}}, h, Fl.Val.con{u, cs}, fs}, room):
  (live, (space, (len, (rel.of(Fl.Val.con{u, cs}, Sl.Held.env(1n+Fl.Val.length(cs), Nt.Exp.loc{1n}, 0n, 1n), Con{w, Con{y, Con{k0, more}}}, h, good,
      ((y, ({==}, b)), fun.each(cs, f, Con{w, Con{y, Con{k0, more}}}, h, w, {==}, a, K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(cs, Re.Place.held{}), good)))), ((k0, ({==}, c)), (good, gf))))))

def fun.point(+x: Ss.Fix, +room: Nat, +h: Ss.Here, live: Ss.Here.live(x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +d: Bool, +f: Nt.Fn, +u: Fl.Val, +cs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, cs}, Re.Place.held{})), i: Three(d, h, Re.Tree.of(Fl.Val.fun{f, cs}), Re.Tree.of(u), Re.Frames.tree(fs), ws)) -> Sp.At(x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(cs), Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d), ws, h, Fl.Val.con{u, cs}, fs}, room):
  match i:
    case Tuple{+w, Tuple{+y, Tuple{+k0, Tuple{+more, Tuple{q, Tuple{len, Tuple{a, Tuple{b, c}}}}}}}}:
      %Equal.sym(List<&2, Nt.Wd>, ws, Con{w, Con{y, Con{k0, more}}}, q) : Sp.At(x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(cs), Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d), _, h, Fl.Val.con{u, cs}, fs}, room)
      fun.point.of(x, room, h, live, space, fs, gf, d, f, u, cs, w, y, k0, more, len, good, a, b, c)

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
      run.point(x, room, h, live, space, fs, gf, vs0, ws, good, locs.each(vs0, 0n, ws, h, Re.Frames.tree(fs), ws, {==}, good, all))
    case Fl.Way.exp{} +vs0:
      exp.point(x, room, h, live, space, fs, gf, f, vs0, ws, good, two(h, Re.Tree.of(Fl.Val.exp{f, vs0}), Re.Frames.tree(fs), ws, head(h, Re.Tree.of(Fl.Val.exp{f, vs0}), Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.nil{}}, ws, all)))
    case Fl.Way.fun{+d} Fl.Val.con{+u, +cs}:
      fun.point(x, room, h, live, space, fs, gf, d, f, u, cs, ws, good, three(d, h, Re.Tree.of(Fl.Val.fun{f, cs}), Re.Tree.of(u), Re.Frames.tree(fs), ws,
        head(h, Re.Tree.of(Fl.Val.fun{f, cs}), Gc.Tree.con{Re.Tree.of(u), Re.Flag.trees(d, Re.Frames.tree(fs))}, ws, all)))
    case Fl.Way.frame{} Fl.Val.con{+v, +hs}:
      frame.point(x, room, h, live, space, fs, gf, f, v, hs, ws, good, two(h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), ws, head(h, Re.Tree.of(v), Gc.Tree.con{Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), Gc.Tree.nil{}}, ws, all)))
    case Fl.Way.fun{+d} Fl.Val.lab{+k1}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.lab{k1})), Way.frame(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.lab{k1})), Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.lab{k1})), ws, h, Fl.Val.lab{k1}, fs}, room), suits)
    case Fl.Way.fun{+d} Fl.Val.rfl{}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.rfl{})), Way.frame(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.rfl{})), Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.rfl{})), ws, h, Fl.Val.rfl{}, fs}, room), suits)
    case Fl.Way.fun{+d} Fl.Val.opq{}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.opq{})), Way.frame(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.opq{})), Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.opq{})), ws, h, Fl.Val.opq{}, fs}, room), suits)
    case Fl.Way.fun{+d} Fl.Val.tup{+q1, +a1, +b1}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.tup{q1, a1, b1})), Way.frame(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.tup{q1, a1, b1})), Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.tup{q1, a1, b1})), ws, h, Fl.Val.tup{q1, a1, b1}, fs}, room), suits)
    case Fl.Way.fun{+d} Fl.Val.ctor{+k1, +vs1}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.ctor{k1, vs1})), Way.frame(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.ctor{k1, vs1})), Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.ctor{k1, vs1})), ws, h, Fl.Val.ctor{k1, vs1}, fs}, room), suits)
    case Fl.Way.fun{+d} Fl.Val.nat{+n1}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.nat{n1})), Way.frame(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.nat{n1})), Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.nat{n1})), ws, h, Fl.Val.nat{n1}, fs}, room), suits)
    case Fl.Way.fun{+d} Fl.Val.u32{+u1}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.u32{u1})), Way.frame(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.u32{u1})), Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.u32{u1})), ws, h, Fl.Val.u32{u1}, fs}, room), suits)
    case Fl.Way.fun{+d} Fl.Val.word{+n1, +w1}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.word{n1, w1})), Way.frame(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.word{n1, w1})), Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.word{n1, w1})), ws, h, Fl.Val.word{n1, w1}, fs}, room), suits)
    case Fl.Way.fun{+d} Fl.Val.odd{+k1}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.odd{k1})), Way.frame(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.odd{k1})), Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.odd{k1})), ws, h, Fl.Val.odd{k1}, fs}, room), suits)
    case Fl.Way.fun{+d} Fl.Val.fun{+f1, +vs1}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.fun{f1, vs1})), Way.frame(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.fun{f1, vs1})), Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.fun{f1, vs1})), ws, h, Fl.Val.fun{f1, vs1}, fs}, room), suits)
    case Fl.Way.fun{+d} Fl.Val.exp{+f1, +vs1}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.exp{f1, vs1})), Way.frame(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.exp{f1, vs1})), Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.exp{f1, vs1})), ws, h, Fl.Val.exp{f1, vs1}, fs}, room), suits)
    case Fl.Way.fun{+d} Fl.Val.nil{}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.nil{})), Way.frame(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.nil{})), Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.nil{})), ws, h, Fl.Val.nil{}, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.lab{+k1}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.frame{}, Fl.Val.length(Fl.Val.lab{k1})), Way.frame(Fl.Way.frame{}, Fl.Val.length(Fl.Val.lab{k1})), Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.lab{k1})), ws, h, Fl.Val.lab{k1}, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.rfl{}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.frame{}, Fl.Val.length(Fl.Val.rfl{})), Way.frame(Fl.Way.frame{}, Fl.Val.length(Fl.Val.rfl{})), Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.rfl{})), ws, h, Fl.Val.rfl{}, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.opq{}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.frame{}, Fl.Val.length(Fl.Val.opq{})), Way.frame(Fl.Way.frame{}, Fl.Val.length(Fl.Val.opq{})), Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.opq{})), ws, h, Fl.Val.opq{}, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.tup{+q1, +a1, +b1}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.frame{}, Fl.Val.length(Fl.Val.tup{q1, a1, b1})), Way.frame(Fl.Way.frame{}, Fl.Val.length(Fl.Val.tup{q1, a1, b1})), Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.tup{q1, a1, b1})), ws, h, Fl.Val.tup{q1, a1, b1}, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.ctor{+k1, +vs1}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.frame{}, Fl.Val.length(Fl.Val.ctor{k1, vs1})), Way.frame(Fl.Way.frame{}, Fl.Val.length(Fl.Val.ctor{k1, vs1})), Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.ctor{k1, vs1})), ws, h, Fl.Val.ctor{k1, vs1}, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.nat{+n1}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.frame{}, Fl.Val.length(Fl.Val.nat{n1})), Way.frame(Fl.Way.frame{}, Fl.Val.length(Fl.Val.nat{n1})), Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.nat{n1})), ws, h, Fl.Val.nat{n1}, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.u32{+u1}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.frame{}, Fl.Val.length(Fl.Val.u32{u1})), Way.frame(Fl.Way.frame{}, Fl.Val.length(Fl.Val.u32{u1})), Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.u32{u1})), ws, h, Fl.Val.u32{u1}, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.word{+n1, +w1}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.frame{}, Fl.Val.length(Fl.Val.word{n1, w1})), Way.frame(Fl.Way.frame{}, Fl.Val.length(Fl.Val.word{n1, w1})), Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.word{n1, w1})), ws, h, Fl.Val.word{n1, w1}, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.odd{+k1}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.frame{}, Fl.Val.length(Fl.Val.odd{k1})), Way.frame(Fl.Way.frame{}, Fl.Val.length(Fl.Val.odd{k1})), Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.odd{k1})), ws, h, Fl.Val.odd{k1}, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.fun{+f1, +vs1}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.frame{}, Fl.Val.length(Fl.Val.fun{f1, vs1})), Way.frame(Fl.Way.frame{}, Fl.Val.length(Fl.Val.fun{f1, vs1})), Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.fun{f1, vs1})), ws, h, Fl.Val.fun{f1, vs1}, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.exp{+f1, +vs1}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.frame{}, Fl.Val.length(Fl.Val.exp{f1, vs1})), Way.frame(Fl.Way.frame{}, Fl.Val.length(Fl.Val.exp{f1, vs1})), Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.exp{f1, vs1})), ws, h, Fl.Val.exp{f1, vs1}, fs}, room), suits)
    case Fl.Way.frame{} Fl.Val.nil{}:
      K.ff(Sp.At(x, Sp.Pt{Way.env(Fl.Way.frame{}, Fl.Val.length(Fl.Val.nil{})), Way.frame(Fl.Way.frame{}, Fl.Val.length(Fl.Val.nil{})), Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.nil{})), ws, h, Fl.Val.nil{}, fs}, room), suits)

# How many words
# --------------

def count.run(+vs: Fl.Val, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, i: Locs(vs, 0n, ls, h, zk, ws)) -> {List.length(&2, Nt.Wd, ws) == 1n+Fl.Val.length(vs) : Nat}:
  match i:
    case Tuple{_, Tuple{_, len}}:
      len

def count.two(+h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +ws: List<&2, Nt.Wd>, i: Two(h, z1, z2, ws)) -> {List.length(&2, Nt.Wd, ws) == 2n : Nat}:
  match i:
    case Tuple{+w, Tuple{+y, Tuple{q, _}}}:
      %Equal.sym(List<&2, Nt.Wd>, ws, [w, y], q) : {List.length(&2, Nt.Wd, _) == 2n : Nat}
      {==}

def count.three(+d: Bool, +h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, i: Three(d, h, z1, z2, zk, ws)) -> {List.length(&2, Nt.Wd, ws) == Sl.Fun.words(d) : Nat}:
  match i:
    case Tuple{+w, Tuple{+y, Tuple{+k0, Tuple{+more, Tuple{q, Tuple{len, _}}}}}}:
      %Equal.sym(List<&2, Nt.Wd>, ws, Con{w, Con{y, Con{k0, more}}}, q) : {List.length(&2, Nt.Wd, _) == Sl.Fun.words(d) : Nat}
      len

# the words of a call are as many as the function of its way takes
def count(w: Fl.Way, vs: Fl.Val, +h: Ss.Here, +fs: List<&2, Fl.Frame>, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), suits: Ss.T(Ss.Way.suits(w, vs)), all: Ss.Here.all(h, Re.Block.trees(w, f, vs, fs), ws)) -> {List.length(&2, Nt.Wd, ws) == Way.words(w, Fl.Val.length(vs)) : Nat}:
  match w vs:
    case Fl.Way.run{} +vs0:
      count.run(vs0, ws, h, Re.Frames.tree(fs), ws, locs.each(vs0, 0n, ws, h, Re.Frames.tree(fs), ws, {==}, good, all))
    case Fl.Way.exp{} +vs0:
      count.two(h, Re.Tree.of(Fl.Val.exp{f, vs0}), Re.Frames.tree(fs), ws, two(h, Re.Tree.of(Fl.Val.exp{f, vs0}), Re.Frames.tree(fs), ws, head(h, Re.Tree.of(Fl.Val.exp{f, vs0}), Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.nil{}}, ws, all)))
    case Fl.Way.fun{+d} Fl.Val.con{+u, +cs}:
      count.three(d, h, Re.Tree.of(Fl.Val.fun{f, cs}), Re.Tree.of(u), Re.Frames.tree(fs), ws, three(d, h, Re.Tree.of(Fl.Val.fun{f, cs}), Re.Tree.of(u), Re.Frames.tree(fs), ws,
        head(h, Re.Tree.of(Fl.Val.fun{f, cs}), Gc.Tree.con{Re.Tree.of(u), Re.Flag.trees(d, Re.Frames.tree(fs))}, ws, all)))
    case Fl.Way.frame{} Fl.Val.con{+v, +hs}:
      count.two(h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), ws, two(h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), ws,
        head(h, Re.Tree.of(v), Gc.Tree.con{Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), Gc.Tree.nil{}}, ws, all)))
    case Fl.Way.fun{+d} Fl.Val.lab{+k1}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.lab{k1})) : Nat}, suits)
    case Fl.Way.fun{+d} Fl.Val.rfl{}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.rfl{})) : Nat}, suits)
    case Fl.Way.fun{+d} Fl.Val.opq{}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.opq{})) : Nat}, suits)
    case Fl.Way.fun{+d} Fl.Val.tup{+q1, +a1, +b1}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.tup{q1, a1, b1})) : Nat}, suits)
    case Fl.Way.fun{+d} Fl.Val.ctor{+k1, +vs1}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.ctor{k1, vs1})) : Nat}, suits)
    case Fl.Way.fun{+d} Fl.Val.nat{+n1}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.nat{n1})) : Nat}, suits)
    case Fl.Way.fun{+d} Fl.Val.u32{+u1}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.u32{u1})) : Nat}, suits)
    case Fl.Way.fun{+d} Fl.Val.word{+n1, +w1}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.word{n1, w1})) : Nat}, suits)
    case Fl.Way.fun{+d} Fl.Val.odd{+k1}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.odd{k1})) : Nat}, suits)
    case Fl.Way.fun{+d} Fl.Val.fun{+f1, +vs1}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.fun{f1, vs1})) : Nat}, suits)
    case Fl.Way.fun{+d} Fl.Val.exp{+f1, +vs1}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.exp{f1, vs1})) : Nat}, suits)
    case Fl.Way.fun{+d} Fl.Val.nil{}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.fun{d}, Fl.Val.length(Fl.Val.nil{})) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.lab{+k1}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.lab{k1})) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.rfl{}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.rfl{})) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.opq{}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.opq{})) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.tup{+q1, +a1, +b1}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.tup{q1, a1, b1})) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.ctor{+k1, +vs1}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.ctor{k1, vs1})) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.nat{+n1}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.nat{n1})) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.u32{+u1}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.u32{u1})) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.word{+n1, +w1}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.word{n1, w1})) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.odd{+k1}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.odd{k1})) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.fun{+f1, +vs1}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.fun{f1, vs1})) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.exp{+f1, +vs1}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.exp{f1, vs1})) : Nat}, suits)
    case Fl.Way.frame{} Fl.Val.nil{}:
      K.ff({List.length(&2, Nt.Wd, ws) == Way.words(Fl.Way.frame{}, Fl.Val.length(Fl.Val.nil{})) : Nat}, suits)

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
