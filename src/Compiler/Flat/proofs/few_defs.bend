# flat: the blocks of a def, their number and their labels
# =========================================================
#
# A def that is a function has three objects: one block for its calls, one for each of its
# arguments, and the blocks of its code with four of their own. The first two name Q0 and
# Q1 only.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../Runtime/proofs/gc_lin.bend as L
import ../impl.bend as Fa
import ./few_names.bend as N
import ./few_select.bend as S
import ./few_flat.bend as F
import ./few_code.bend as C

# Lists of blocks
# ---------------

def app.only(bs: C.Bks(), -ds: C.Bks(), -xs: N.Keys(), h: S.Blocks.only(bs, xs), g: S.Blocks.only(ds, xs)) -> S.Blocks.only(List.append(&2, Fl.Block, bs, ds), xs):
  match bs:
    case Nil{}:
      g
    case Con{Fl.Block{_, _, _, _}, +rest}:
      (i, j) = h
      (i, app.only(rest, ds, xs, j, g))

def app.len(bs: C.Bks(), +ds: C.Bks()) -> {C.Len(List.append(&2, Fl.Block, bs, ds)) == Nat.add(C.Len(bs), C.Len(ds)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{head, tail}:
      %app.len(tail, ds) :
        {C.Len(List.append(&2, Fl.Block, head <> tail, ds)) == 1n+_ : Nat}
      {==}

def rev.only(bs: C.Bks(), +r: C.Bks(), -xs: N.Keys(), h: S.Blocks.only(bs, xs), g: S.Blocks.only(r, xs)) -> S.Blocks.only(Fa.Blocks.rev(bs, r), xs):
  match bs:
    case Nil{}:
      g
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      (i, j) = h
      rev.only(rest, Con{Fl.Block{f, w, n, c}, r}, xs, j, (i, g))

def rev.len(bs: C.Bks(), +r: C.Bks()) -> {C.Len(Fa.Blocks.rev(bs, r)) == Nat.add(C.Len(bs), C.Len(r)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.trans(Nat, C.Len(Fa.Blocks.rev(rest, Con{b, r})), Nat.add(C.Len(rest), 1n+C.Len(r)), 1n+Nat.add(C.Len(rest), C.Len(r)), rev.len(rest, Con{b, r}), K.add.succ(C.Len(rest), C.Len(r)))

def blocks.len(+then: C.Bks(), +bs: C.Bks(), +j: Nat, +m: Nat, g: {Nat.is_le(C.Len(then), j) == True{} : Bool}, h: {Nat.is_le(C.Len(bs), m) == True{} : Bool}) -> {Nat.is_le(C.Len(List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs, Nil{}))), Nat.add(j, m)) == True{} : Bool}:
  %Equal.sym(Nat, C.Len(List.append(&2, Fl.Block, then, Fa.Blocks.rev(bs, Nil{}))), Nat.add(C.Len(then), C.Len(Fa.Blocks.rev(bs, Nil{}))), app.len(then, Fa.Blocks.rev(bs, Nil{}))) : {Nat.is_le(_, Nat.add(j, m)) == True{} : Bool}
  %Equal.sym(Nat, C.Len(Fa.Blocks.rev(bs, Nil{})), Nat.add(C.Len(bs), 0n), rev.len(bs, Nil{})) : {Nat.is_le(Nat.add(C.Len(then), _), Nat.add(j, m)) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(C.Len(bs), 0n), C.Len(bs), K.add.zero(C.Len(bs))) : {Nat.is_le(Nat.add(C.Len(then), _), Nat.add(j, m)) == True{} : Bool}
  L.le.both(C.Len(then), j, C.Len(bs), m, g, h)

# the first block of a code, those of then, and those of the code
def blocks(r: Fa.Flat, +f: Nt.Fn, +n: Nat, +then: C.Bks(), -xs: N.Keys(), +m: Nat, +j: Nat, h: C.Flat.only(r, xs, m), g: C.Few(then, xs, j)) -> C.Few(Fa.Flat.blocks(r, f, n, then), xs, 1n+Nat.add(j, m)):
  match r:
    case Fa.Flat{+c, +bs, _}:
      (hc, i) = h
      (ib, il) = i
      (gt, gl) = g
      ((hc, app.only(then, Fa.Blocks.rev(bs, Nil{}), xs, gt, rev.only(bs, Nil{}, xs, ib, Unit{}))), blocks.len(then, bs, j, m, gl, il))

# Arguments
# ---------

# the names of the quantities of the arguments ds
def Quans(ds: List<&2, Bool>, +xs: N.Keys()) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{d, rest}:
      K.P2(N.In(xs, Cd.Name.quan(d)), Quans(rest, xs))

def quan(d: Bool, -xs: N.Keys(), h: S.Quans(xs)) -> N.In(xs, Cd.Name.quan(d)):
  match d:
    case False{}:
      match h:
        case Tuple{fst, snd}:
          snd
    case True{}:
      match h:
        case Tuple{fst, snd}:
          fst

def quans(ds: List<&2, Bool>, -xs: N.Keys(), +h: S.Quans(xs)) -> Quans(ds, xs):
  match ds:
    case Nil{}:
      Unit{}
    case Con{head, tail}:
      match head:
        case False{}:
          {\{Tuple: h1 => h2 => Tuple{h2, quans(tail, xs, h)}} : S.Quans(xs) -> Quans(False{} <> tail, xs)}(h)
        case True{}:
          {\{Tuple: h1 => h2 => Tuple{h1, quans(tail, xs, h)}} : S.Quans(xs) -> Quans(True{} <> tail, xs)}(h)

def levels(n: Nat, +i: Nat, -xs: N.Keys()) -> S.Atoms.only(Fa.Atoms.levels(n, i), xs):
  match n:
    case 0n:
      Unit{}
    case 1n+np:
      Tuple{Unit{}, levels(np, 1n+i, xs)}

def atoms.app(as: List<&2, Fl.Atom>, -bs: List<&2, Fl.Atom>, -xs: N.Keys(), h: S.Atoms.only(as, xs), g: S.Atoms.only(bs, xs)) -> S.Atoms.only(List.append(&2, Fl.Atom, as, bs), xs):
  match as:
    case Nil{}:
      g
    case Con{head, tail}:
      match h:
        case Tuple{fst, snd}:
          Tuple{fst, atoms.app(tail, bs, xs, snd, g)}

def vals(+i: Nat, -xs: N.Keys()) -> S.Atoms.only(Fa.Vals.atoms(i), xs):
  atoms.app(Fa.Atoms.levels(i, 1n), [Fl.Atom.loc{0n}], xs, levels(i, 1n, xs), (Unit{}, Unit{}))

def zip(ds: List<&2, Bool>, as: List<&2, Fl.Atom>, -xs: N.Keys(), h: Quans(ds, xs), g: S.Atoms.only(as, xs)) -> S.Atoms.only(Fa.Args.zip(ds, as), xs):
  match ds:
    case Nil{}:
      Unit{}
    case Con{head, tail}:
      match as:
        case Nil{}:
          Unit{}
        case Con{head1, tail1}:
          {\{Tuple: g1 => g2 => {\{Tuple: h1 => h2 => Tuple{h1, Tuple{g1, zip(tail, tail1, xs, h2, g2)}}} : Quans(head <> tail, xs) -> S.Atoms.only(Fa.Args.zip(head <> tail, head1 <> tail1), xs)}(h)} : S.Atoms.only(head1 <> tail1, xs) -> S.Atoms.only(Fa.Args.zip(head <> tail, head1 <> tail1), xs)}(g)

def args.code(+k: N.Key(), +ds: List<&2, Bool>, +as: List<&2, Fl.Atom>, +n: Nat, -xs: N.Keys(), h: Quans(ds, xs), g: S.Atoms.only(as, xs)) -> S.Code.only(Fa.Args.code(k, ds, as, n), xs):
  F.list(Fa.Args.zip(ds, as), n, p => m => Fl.Code.jump{Nt.Fn.tree(k), [p]}, xs, zip(ds, as, xs, h, g), +p => +m => y => (Unit{}, (y, Unit{})))

# The value of a function
# -----------------------

def val.code(last: Bool, +k: N.Key(), +i: Nat, +all: List<&2, Bool>, -xs: N.Keys(), h: Quans(all, xs)) -> S.Code.only(Fa.Val.code(last, k, i, all), xs):
  match last:
    case True{}:
      (Unit{}, vals(i, xs))
    case False{}:
      args.code(k, all, Fa.Vals.atoms(i), 1n+i, xs, h, vals(i, xs))

def value.only(ds: List<&2, Bool>, +k: N.Key(), +i: Nat, +all: List<&2, Bool>, -xs: N.Keys(), +h: Quans(all, xs)) -> S.Blocks.only(Fa.Vals.blocks(ds, k, i, all), xs):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      (val.code(Fa.Bools.is_nil(rest), k, i, all, xs, h), value.only(rest, k, 1n+i, all, xs, h))

def value.len(ds: List<&2, Bool>, +k: N.Key(), +i: Nat, +all: List<&2, Bool>) -> {C.Len(Fa.Vals.blocks(ds, k, i, all)) == List.length(&2, Bool, ds) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, C.Len(Fa.Vals.blocks(rest, k, 1n+i, all)), List.length(&2, Bool, rest), value.len(rest, k, 1n+i, all))

# The code of a function
# ----------------------

def pap(+k: N.Key(), +d: Bool, -xs: N.Keys(), h: N.In(xs, Cd.Name.quan(d))) -> S.Blocks.only([Fa.Block.pap(k, d)], xs):
  Tuple{Tuple{Unit{}, Tuple{Tuple{Unit{}, Unit{}}, Tuple{Tuple{h, Unit{}}, Tuple{Unit{}, Tuple{Unit{}, Tuple{Unit{}, Tuple{Unit{}, Unit{}}}}}}}}, Unit{}}

def tree(+ns: Nm.Trie<Fc.Info>, +k: N.Key(), +d: Bool, +c: Cd.Code, -xs: N.Keys(), +q: S.Quans(xs), +h: F.Code.only(c, xs)) -> C.Few(Fa.Def.tree(ns, Cd.Def.fun{k, d, c}), xs, Nat.add(4n, F.Code.funs(c))):
  +m = F.Code.funs(c)
  +e = {[Fl.Atom.loc{0n}] : List<&2, Fl.Atom>}
  +last = {[Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}] : C.Bks()}
  blocks(Fa.Code.flat(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Fa.Env.of(e), 1n, Nil{}, 4n), Nt.Fn.tree(k), 1n, Con{Fa.Block.pap(k, False{}), Con{Fa.Block.pap(k, True{}), last}}, xs, m, 3n,
    C.flat(c, Nt.Home.def{Nt.Side.tree{}, k}, ns, Fa.Env.of(e), 1n, Nil{}, 4n, xs, 0n, m, h, F.env.of(e, xs, (Unit{}, Unit{})), (Unit{}, {==}), L.le.eq(Nat.add(m, 0n), m, K.add.zero(m))),
    (app.only([Fa.Block.pap(k, False{})], Con{Fa.Block.pap(k, True{}), last}, xs, pap(k, False{}, xs, quan(False{}, xs, q)), app.only([Fa.Block.pap(k, True{})], last, xs, pap(k, True{}, xs, quan(True{}, xs, q)), ((Unit{}, (Unit{}, Unit{})), Unit{}))), {==}))

# the code of a def that is no function
def run(+ns: Nm.Trie<Fc.Info>, +k: N.Key(), +c: Cd.Code, -xs: N.Keys(), +h: F.Code.only(c, xs)) -> C.Few(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, c}), xs, 1n+F.Code.funs(c)):
  +m = F.Code.funs(c)
  +e = {[Fl.Atom.imm{Fl.Val.nil{}}] : List<&2, Fl.Atom>}
  blocks(Fa.Code.flat(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, Fa.Env.of(e), 0n, Nil{}, 1n), Nt.Fn.call(k), 0n, Nil{}, xs, m, 0n,
    C.flat(c, Nt.Home.def{Nt.Side.call{}, k}, ns, Fa.Env.of(e), 0n, Nil{}, 1n, xs, 0n, m, h, F.env.of(e, xs, (Unit{}, Unit{})), (Unit{}, {==}), L.le.eq(Nat.add(m, 0n), m, K.add.zero(m))), (Unit{}, {==}))

# the calls of a function
def call(+ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bool>, +k: N.Key(), +d: Bool, +c: Cd.Code, -xs: N.Keys(), h: Quans(ds, xs)) -> C.Few(Fa.Def.call(ns, ds, Cd.Def.fun{k, d, c}), xs, 1n):
  +n = List.length(&2, Bool, ds)
  ((args.code(k, ds, Fa.Atoms.levels(n, 0n), n, xs, h, levels(n, 0n, xs)), Unit{}), {==})
