# Drive: the blocks whose templates each def has
# ==============================================
#
# The first block of the calls, a function for each argument of a def, and the two functions
# of a def that takes a list: here are their blocks, for the optimizer and for Flat.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/ghost.bend as Gh
import ../../Face/impl.bend as Fc
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flat/impl.bend as Fa
import ../../Flat/proofs/plain.bend as Pl
import ../../Flat/proofs/specs.bend as Ps
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_nat.bend as T
import ./val_num.bend as Nu
import ./name_eq.bend as E
import ./call_defs.bend as Cf
import ./run.bend as N
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_lists.bend as Li
import ./run_sides.bend as Sx
import ./run_homes.bend as H
import ./run_look.bend as Lo
import ./run_blocks.bend as Bs
import ./run_known.bend as Kn
import ./run_owns.bend as Ow
import ./run_has.bend as Ha
import ./prog_find.bend as P
import ./prog_homes.bend as Ph
import ./prog_land.bend as A
import ./prog_list.bend as L
import ./prog_opt.bend as O
import ./prog_whole.bend as W

# A block that is there has the template t
# ----------------------------------------

def There(-bs: List<&2, Fl.Block>, -f: Nt.Fn, -t: Dr.Tpl) -> Data:
  Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(bs, f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}>

def name.if(hit: Bool, -c: Fl.Block, -b: Fl.Block, -f: Nt.Fn, -r: Maybe<&2, Fl.Block>, q: {Fl.Block.is_at(c, f) == hit : Bool}, e: {Fl.Block.find.if(hit, c, u => r) == Some{b} : Maybe<&2, Fl.Block>}, ih: @e: {r == Some{b} : Maybe<&2, Fl.Block>} -> R.True(Fl.Block.is_at(b, f))) -> R.True(Fl.Block.is_at(b, f)):
  match hit:
    case True{}:
      %K.some.inj(Fl.Block, c, b, e) : R.True(Fl.Block.is_at(_, f))
      q
    case False{}:
      ih(e)

# a block that was found has the name
def found.name(bs: List<&2, Fl.Block>, +f: Nt.Fn, +b: Fl.Block, e: Bs.Hit(bs, f, b)) -> R.True(Fl.Block.is_at(b, f)):
  match bs:
    case Nil{}:
      K.none.some(Fl.Block, R.True(Fl.Block.is_at(b, f)), b, e)
    case Con{+c, +rest}:
      name.if(Fl.Block.is_at(c, f), c, b, f, Fl.Block.find(rest, f), {==}, e, e2 => found.name(rest, f, b, e2))

# The first block of the calls
# ----------------------------

def takes.there(m: Maybe<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +f: Nt.Fn, +xs: List<&2, Bool>, -c0: Cd.Code, +e: {Fl.Block.find(bs, f) == m : Maybe<&2, Fl.Block>}, h: R.True(Fs.Block.takes(m, List.length(&2, Bool, xs)))) -> There(bs, f, Dr.Def.entry(xs, c0)):
  match m:
    case Some{Fl.Block{+g, Fl.Way.run{}, +n, +c}}:
      +eg = {E.fn.eq(g, f, found.name(bs, f, Fl.Block{g, Fl.Way.run{}, n, c}, e)) : {g == f : Nt.Fn}}
      +en = {Equal.trans(Nat, n, List.length(&2, Bool, xs), Dr.Tab.vals(Dr.Tab.args(List.length(&2, Bool, xs))), Nu.eq.nat(n, List.length(&2, Bool, xs), h),
        Equal.sym(Nat, Dr.Tab.vals(Dr.Tab.args(List.length(&2, Bool, xs))), List.length(&2, Bool, xs), O.entry.vals(xs))) : {n == Dr.Tab.vals(Dr.Tab.args(List.length(&2, Bool, xs))) : Nat}}
      (c, Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), Some{Fl.Block{g, Fl.Way.run{}, n, c}}, Some{Fl.Block{f, Fl.Way.run{}, Dr.Tab.vals(Dr.Tab.args(List.length(&2, Bool, xs))), c}}, e,
        (%eg : {Some{Fl.Block{g, Fl.Way.run{}, n, c}} == Some{Fl.Block{_, Fl.Way.run{}, Dr.Tab.vals(Dr.Tab.args(List.length(&2, Bool, xs))), c}} : Maybe<&2, Fl.Block>};
          (%en : {Some{Fl.Block{g, Fl.Way.run{}, n, c}} == Some{Fl.Block{g, Fl.Way.run{}, _, c}} : Maybe<&2, Fl.Block>}; {==}))))
    case Some{Fl.Block{_, Fl.Way.fun{_}, _, _}}:
      K.ff(There(bs, f, Dr.Def.entry(xs, c0)), h)
    case Some{Fl.Block{_, Fl.Way.exp{}, _, _}}:
      K.ff(There(bs, f, Dr.Def.entry(xs, c0)), h)
    case Some{Fl.Block{_, Fl.Way.frame{}, _, _}}:
      K.ff(There(bs, f, Dr.Def.entry(xs, c0)), h)
    case None{}:
      K.ff(There(bs, f, Dr.Def.entry(xs, c0)), h)

def info.calls(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, i: Fc.Info, e: {D.Info.of(ds, k) == Some{i} : Maybe<&2, Fc.Info>}) -> A.Calls(ds, k, List.length(&2, Bool, Dr.Info.ds(i))):
  match i:
    case Fc.Info{+xs, +a, +b, +c}:
      %Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), Some{Fc.Info{xs, a, b, c}}, e) : R.True(Pl.Info.takes(_, List.length(&2, Bool, xs)))
      Nu.nat.same(List.length(&2, Bool, xs))

# A function that waits for an argument
# -------------------------------------

# all: the arguments of the def; xs: those from the number i on
def vals.at(xs: List<&2, Bool>, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>, j: Nat, +d: Bool, e: {List.get(&2, Bool, xs, j) == Some{d} : Maybe<&2, Bool>}) ->
  Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(Fa.Vals.blocks(xs, k, i, all), Nt.Fn.value(k, Nat.add(j, i))) == Some{Fl.Block{Nt.Fn.value(k, Nat.add(j, i)), Fl.Way.fun{d}, 1n+Nat.add(j, i), c}} : Maybe<&2, Fl.Block>}>:
  match xs j:
    case Nil{} _:
      K.none.some(Bool, Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(Nil{}, Nt.Fn.value(k, Nat.add(j, i))) == Some{Fl.Block{Nt.Fn.value(k, Nat.add(j, i)), Fl.Way.fun{d}, 1n+Nat.add(j, i), c}} : Maybe<&2, Fl.Block>}>, d, e)
    case Con{+x, +rest} 0n:
      (Fa.Val.code(Fa.Bools.is_nil(rest), k, i, all),
        (%Equal.sym(Bool, Nt.Fn.is_eq(Nt.Fn.value(k, i), Nt.Fn.value(k, i)), True{}, O.fn.refl(Nt.Fn.value(k, i))) :
          {Fl.Block.find.if(_, Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{x}, 1n+i, Fa.Val.code(Fa.Bools.is_nil(rest), k, i, all)}, u => Fl.Block.find(Fa.Vals.blocks(rest, k, 1n+i, all), Nt.Fn.value(k, i))) == Some{Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Val.code(Fa.Bools.is_nil(rest), k, i, all)}} : Maybe<&2, Fl.Block>};
          (%K.some.inj(Bool, x, d, e) : {Some{Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{x}, 1n+i, Fa.Val.code(Fa.Bools.is_nil(rest), k, i, all)}} == Some{Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{_}, 1n+i, Fa.Val.code(Fa.Bools.is_nil(rest), k, i, all)}} : Maybe<&2, Fl.Block>}; {==})))
    case Con{+x, +rest} 1n+(+j2):
      %Equal.sym(Bool, Nt.Fn.is_eq(Nt.Fn.value(k, i), Nt.Fn.value(k, 1n+Nat.add(j2, i))), False{}, L.home.other(Nt.Home.def{Nt.Side.value{}, k}, i, 1n+Nat.add(j2, i), L.eq.less(i, 1n+Nat.add(j2, i), T.le.more(j2, i)))) :
        Sigma<&2, &2, Fl.Code, c => {Fl.Block.find.if(_, Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{x}, 1n+i, Fa.Val.code(Fa.Bools.is_nil(rest), k, i, all)}, u => Fl.Block.find(Fa.Vals.blocks(rest, k, 1n+i, all), Nt.Fn.value(k, 1n+Nat.add(j2, i)))) == Some{Fl.Block{Nt.Fn.value(k, 1n+Nat.add(j2, i)), Fl.Way.fun{d}, 2n+Nat.add(j2, i), c}} : Maybe<&2, Fl.Block>}>
      %T.add.succ(j2, i) : Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(Fa.Vals.blocks(rest, k, 1n+i, all), Nt.Fn.value(k, _)) == Some{Fl.Block{Nt.Fn.value(k, _), Fl.Way.fun{d}, 1n+_, c}} : Maybe<&2, Fl.Block>}>
      vals.at(rest, k, 1n+i, all, j2, d, e)

def args.vals(+n: Nat) -> {Dr.Tab.vals(Dr.Tab.args(n)) == n : Nat}:
  Equal.trans(Nat, Dr.Tab.vals(Dr.Tab.args(n)), Nat.add(n, 0n), n, O.news.vals(n, Dr.Tab{Nil{}, 0n, 0n}, Dr.Sort.any{}, None{}), T.add.zero(n))

# its template: the def k waits for the argument u
def part.at(m: Maybe<&2, Bool>, +xs: List<&2, Bool>, +k: List<&2, Word(8n)>, +u: Nat, +t: Dr.Tpl, +g: {List.get(&2, Bool, xs, u) == m : Maybe<&2, Bool>}, e: {D.Value.tpl.of(m, k, u, xs) == Some{t} : Maybe<&2, Dr.Tpl>}) -> There(Fa.Vals.blocks(xs, k, 0n, xs), Nt.Fn.value(k, u), t):
  match m:
    case None{}:
      K.none.some(Dr.Tpl, There(Fa.Vals.blocks(xs, k, 0n, xs), Nt.Fn.value(k, u), t), t, e)
    case Some{+d}:
      %K.some.inj(Dr.Tpl, Dr.Def.part(k, d, u, xs), t, e) : There(Fa.Vals.blocks(xs, k, 0n, xs), Nt.Fn.value(k, u), _)
      %Equal.sym(Nat, Dr.Tab.vals(Dr.Tab.args(1n+u)), 1n+u, args.vals(1n+u)) : Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(Fa.Vals.blocks(xs, k, 0n, xs), Nt.Fn.value(k, u)) == Some{Fl.Block{Nt.Fn.value(k, u), Fl.Way.fun{d}, _, c}} : Maybe<&2, Fl.Block>}>
      %T.add.zero(u) : Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(Fa.Vals.blocks(xs, k, 0n, xs), Nt.Fn.value(k, _)) == Some{Fl.Block{Nt.Fn.value(k, _), Fl.Way.fun{d}, 1n+_, c}} : Maybe<&2, Fl.Block>}>
      vals.at(xs, k, 0n, xs, u, d, g)

def past.if(m: Maybe<&2, Bool>, -xs: List<&2, Bool>, -k: List<&2, Word(8n)>, -u: Nat, -t: Dr.Tpl, e: {D.Value.tpl.of(m, k, u, xs) == Some{t} : Maybe<&2, Dr.Tpl>}) -> R.True(K.is_some(Bool, m)):
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.none.some(Dr.Tpl, {False{} == True{} : Bool}, t, e)

# only an argument that the def takes has one
def get.less(xs: List<&2, Bool>, u: Nat, h: R.True(K.is_some(Bool, List.get(&2, Bool, xs, u)))) -> T.Le(1n+u, List.length(&2, Bool, xs)):
  match xs u:
    case Nil{} _:
      K.ff(T.Le(1n+u, 0n), h)
    case Con{_, +rest} 0n:
      T.le.zero(List.length(&2, Bool, rest))
    case Con{_, +rest} 1n+(+v):
      get.less(rest, v, h)

# The optimizer makes it first
# ----------------------------

def there.same(-E: D.Env, -f: Nt.Fn, -b: Fl.Block, -bs: List<&2, Fl.Block>, -t: Dr.Tpl, -t2: Dr.Tpl, +c: Fl.Code, h: Bs.Hit(bs, f, b), e: {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, o: R.P2(S.Own(E, f, t2), {b == Dr.Tpl.block(t2, f, c) : Fl.Block})) -> There(bs, f, t):
  ((a, _), g) = o
  (c, (%K.some.inj(Dr.Tpl, t2, t, Equal.trans(Maybe<&2, Dr.Tpl>, Some{t2}, D.Spec.at(E, f), Some{t}, Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(E, f), Some{t2}, a), e)) : {Fl.Block.find(bs, f) == Some{Dr.Tpl.block(_, f, c)} : Maybe<&2, Fl.Block>};
    (%g : {Fl.Block.find(bs, f) == Some{_} : Maybe<&2, Fl.Block>}; h)))

def done.there(-p: Fs.Prog, +E: D.Env, +f: Nt.Fn, -b: Fl.Block, -bs: List<&2, Fl.Block>, +t: Dr.Tpl, h: Bs.Hit(bs, f, b), e: {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, d: S.Block.done(p, E, f, b)) -> There(bs, f, t):
  (t2, (c, (o, _))) = d
  there.same(E, f, b, bs, t, t2, c, h, e, o)
