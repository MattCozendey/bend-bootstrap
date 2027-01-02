# Drive: the blocks whose templates each def has
# ==============================================
#
# The first block of the calls, a function for each argument of a def, and the two functions
# of a def that takes a list: here are their blocks, for the optimizer and for Flat.

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Face/impl.bend as Fc
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flat/impl.bend as Fa
import ../../Flat/proofs/plain.bend as Pl
import ../../Flat/proofs/specs.bend as Ps
import ../../Build/program.bend as Bp
import ../impl.bend as Dr
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_nat.bend as T
import ./val_num.bend as Nu
import ./name_eq.bend as E
import ./call_defs.bend as Cf
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_lists.bend as Li
import ./run_sides.bend as Sx
import ./run_ctx.bend as Cx
import ./run_homes.bend as H
import ./run_look.bend as Lo
import ./run_blocks.bend as Bs
import ./run_owns.bend as Ow
import ./prog_land.bend as A
import ./prog_list.bend as L
import ./prog_opt.bend as O
import ../../../Shared/proofs/split.bend as By

# A block that is there has the template t
# ----------------------------------------

def There(-bs: List<&2, Fl.Block>, -f: Nt.Fn, -t: Dr.Tpl) -> Data:
  Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(bs, f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}>

# a block that was found has the name
def found.name(bs: List<&2, Fl.Block>, +f: Nt.Fn, +b: Fl.Block, e: Bs.Hit(bs, f, b)) -> R.True(Fl.Block.is_at(b, f)):
  match bs:
    case Nil{}:
      K.none.some(Fl.Block, R.True(Fl.Block.is_at(b, f)), b, e)
    case Con{+c, +rest}:
      {\{True: q2 => e3 => ih2 => (%K.some.inj(Fl.Block, c, b, e3) : R.True(Fl.Block.is_at(_, f)); q2); \{False: q2 => e3 => ih2 => ih2(e3); \{}}} : @hit2: Bool -> @q2: {Fl.Block.is_at(c, f) == hit2 : Bool} -> @e3: {Fl.Block.find.if(hit2, c, u => Fl.Block.find(rest, f)) == Some{b} : Maybe<&2, Fl.Block>} -> @ih2: (@e3: {Fl.Block.find(rest, f) == Some{b} : Maybe<&2, Fl.Block>} -> R.True(Fl.Block.is_at(b, f))) -> R.True(Fl.Block.is_at(b, f))}(Fl.Block.is_at(c, f), {==}, e, e2 => found.name(rest, f, b, e2))

# The first block of the calls
# ----------------------------

def takes.there(m: Maybe<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +f: Nt.Fn, +xs: List<&2, Bool>, -c0: Cd.Code, +e: {Fl.Block.find(bs, f) == m : Maybe<&2, Fl.Block>}, h: R.True(Fs.Block.takes(m, List.length(&2, Bool, xs)))) -> There(bs, f, Dr.Def.entry(xs, c0)):
  match m:
    case Some{Fl.Block{+g, Fl.Way.run{}, +n, +c}}:
      +eg = {E.fn.eq(g, f, found.name(bs, f, Fl.Block{g, Fl.Way.run{}, n, c}, e)) : {g == f : Nt.Fn}}
      +en = {Equal.trans(Nat, n, List.length(&2, Bool, xs), Dr.Tab.vals(Dr.Tab.args(List.length(&2, Bool, xs))), Nu.eq.nat(n, List.length(&2, Bool, xs), h),
        Equal.sym(Nat, Dr.Tab.vals(Dr.Tab.args(List.length(&2, Bool, xs))), List.length(&2, Bool, xs), O.entry.vals(xs))) : {n == Dr.Tab.vals(Dr.Tab.args(List.length(&2, Bool, xs))) : Nat}}
      (c, Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), m, Some{Fl.Block{f, Fl.Way.run{}, Dr.Tab.vals(Dr.Tab.args(List.length(&2, Bool, xs))), c}}, e,
        (%eg : {m == Some{Fl.Block{_, Fl.Way.run{}, Dr.Tab.vals(Dr.Tab.args(List.length(&2, Bool, xs))), c}} : Maybe<&2, Fl.Block>};
          (%en : {m == Some{Fl.Block{g, Fl.Way.run{}, _, c}} : Maybe<&2, Fl.Block>}; {==}))))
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
    case Fc.Info{+xs, +a, +b, +c, +il}:
      %Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), Some{i}, e) : R.True(Pl.Info.takes(_, List.length(&2, Bool, xs)))
      Nu.nat.same(List.length(&2, Bool, xs))

# A function that waits for an argument
# -------------------------------------

# all: the arguments of the def; xs: those from the number i on
def vals.at(xs: List<&2, Bool>, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>, j: Nat, +d: Bool, e: {List.get(&2, Bool, xs, j) == Some{d} : Maybe<&2, Bool>}) ->
  Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(Fa.Vals.blocks(xs, k, i, all), Nt.Fn.value(k, Nat.add(j, i))) == Some{Fl.Block{Nt.Fn.value(k, Nat.add(j, i)), Fl.Way.fun{d}, 1n+Nat.add(j, i), c}} : Maybe<&2, Fl.Block>}>:
  match xs j:
    case Nil{} _:
      K.none.some(Bool, Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(xs, Nt.Fn.value(k, Nat.add(j, i))) == Some{Fl.Block{Nt.Fn.value(k, Nat.add(j, i)), Fl.Way.fun{d}, 1n+Nat.add(j, i), c}} : Maybe<&2, Fl.Block>}>, d, e)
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

# its template: the def k waits for the argument u
def part.at(m: Maybe<&2, Bool>, +xs: List<&2, Bool>, +k: List<&2, Word(8n)>, +u: Nat, +t: Dr.Tpl, +g: {List.get(&2, Bool, xs, u) == m : Maybe<&2, Bool>}, e: {D.Value.tpl.of(m, k, u, xs) == Some{t} : Maybe<&2, Dr.Tpl>}) -> There(Fa.Vals.blocks(xs, k, 0n, xs), Nt.Fn.value(k, u), t):
  match m:
    case None{}:
      K.none.some(Dr.Tpl, There(Fa.Vals.blocks(xs, k, 0n, xs), Nt.Fn.value(k, u), t), t, e)
    case Some{+d}:
      %K.some.inj(Dr.Tpl, Dr.Def.part(k, d, u, xs), t, e) : There(Fa.Vals.blocks(xs, k, 0n, xs), Nt.Fn.value(k, u), _)
      %Equal.sym(Nat, Dr.Tab.vals(Dr.Tab.args(1n+u)), 1n+u, Equal.trans(Nat, Dr.Tab.vals(Dr.Tab.args(1n+u)), Nat.add(1n+u, 0n), 1n+u, O.news.vals(1n+u, Dr.Tab{Dr.Ix.tip{}, 0n, 0n}, Dr.Sort.any{}, None{}), T.add.zero(1n+u))) : Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(Fa.Vals.blocks(xs, k, 0n, xs), Nt.Fn.value(k, u)) == Some{Fl.Block{Nt.Fn.value(k, u), Fl.Way.fun{d}, _, c}} : Maybe<&2, Fl.Block>}>
      %T.add.zero(u) : Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(Fa.Vals.blocks(xs, k, 0n, xs), Nt.Fn.value(k, _)) == Some{Fl.Block{Nt.Fn.value(k, _), Fl.Way.fun{d}, 1n+_, c}} : Maybe<&2, Fl.Block>}>
      vals.at(xs, k, 0n, xs, u, d, g)

# only an argument that the def takes has one
def get.less(xs: List<&2, Bool>, u: Nat, h: R.True(K.is_some(Bool, List.get(&2, Bool, xs, u)))) -> T.Le(1n+u, List.length(&2, Bool, xs)):
  match xs u:
    case Nil{} _:
      K.ff(T.Le(1n+u, 0n), h)
    case Con{_, +rest} 0n:
      T.le.zero(List.length(&2, Bool, rest))
    case Con{_, +rest} 1n+(+v):
      get.less(rest, v, h)

def done.there(-p: Fs.Prog, +E: D.Env, +f: Nt.Fn, -b: Fl.Block, -bs: List<&2, Fl.Block>, +t: Dr.Tpl, h: Bs.Hit(bs, f, b), e: {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, d: S.Block.done(p, E, f, b)) -> There(bs, f, t):
  (t2, (+c, (o, _))) = d
  ((a, _), g) = o
  (c, (%K.some.inj(Dr.Tpl, t2, t, Equal.trans(Maybe<&2, Dr.Tpl>, Some{t2}, D.Spec.at(E, f), Some{t}, Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(E, f), Some{t2}, a), e)) : {Fl.Block.find(bs, f) == Some{Dr.Tpl.block(_, f, c)} : Maybe<&2, Fl.Block>}; (%g : {Fl.Block.find(bs, f) == Some{_} : Maybe<&2, Fl.Block>}; h)))

# each argument of a def has its function
def value.part(m: Nat, +n: Nat, +en: {m == n : Nat}, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), +u: Nat, +t: Dr.Tpl, a: Li.All(B.Def.specs(Nt.Side.value{}, m, ds, d), H.Tpls(n, ds, hs)),
  +e: {D.Value.tpl(Dr.Info.ds(S.Def.info(ds, d)), Ow.Name(ds, d), u) == Some{t} : Maybe<&2, Dr.Tpl>}, s: {D.Spec.at(B.Book.env(n, ds, hs), Nt.Fn.value(Ow.Name(ds, d), u)) == Some{t} : Maybe<&2, Dr.Tpl>}) ->
  There(Bp.Opt.blocks(Dr.Value.opt(m, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d))), Nt.Fn.value(Ow.Name(ds, d), u), t):
  match m:
    case 0n:
      +xs = Dr.Info.ds(S.Def.info(ds, d))
      part.at(List.get(&2, Bool, xs, u), xs, Ow.Name(ds, d), u, t, {==}, e)
    case 1n+(+p):
      +c = S.Def.code(ds, d)
      +z = Fc.Def.size(c)
      +i = S.Def.info(ds, d)
      +ns = B.Def.own(ds, d)
      +ow = B.Def.infos(ds, d)
      +xs = Dr.Info.ds(i)
      %Equal.sym(Dr.Opt, Dr.Value.opt(1n+p, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d)), Dr.Blocks.opt(Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.value{}, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), x => Fa.Def.value(Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))), Cx.value.opt(p, ds, d)) : There(Bp.Opt.blocks(_), Nt.Fn.value(Ow.Name(ds, d), u), t)
      {\{Dr.Blocks: \{Some: +bs => +w => \{Dr.Chooser: +or2 => +lg => +q2 => \{Tuple: +g => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => +dn => a3 => By.bool(Dr.Blocks.fit(bs), fit => @a2: Li.All(B.Blocks.specs.if(fit, w, S.Def.ctx(ds, Nt.Side.value{}, d), x => Ps.Side.specs(Nt.Side.value{}, ns, xs, c)), H.Tpls(n, ds, hs)) -> There(Bp.Opt.blocks(Dr.Opt.if(fit, bs, lg, x2 => Fa.Def.value(Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d)))), Nt.Fn.value(Ow.Name(ds, d), u), t), a2 => (+lo = List.length(&2, Bool, Dr.Info.ds(S.Def.info(ds, d))); {\{Tuple: +b => f0 => (+o = {Nt.Home.def{Nt.Side.value{}, Ow.Name(ds, d)} : Nt.Home}; +rs = Fa.Blocks.rev(bs, Nil{}); +f = {f0 : Bs.Hit(rs, Nt.Fn.value(Ow.Name(ds, d), u), b)}; +p2 = Bp.Book.prog(n, ds, hs); done.there(p2, B.Book.env(n, ds, hs), Nt.Fn.value(Ow.Name(ds, d), u), b, rs, t, f, s, Ow.values.done(n, ds, hs, d, at, Dr.Oracle.of(1n+p, z), Dr.Acts.of(z), bs, w, Dr.Chooser{or2, lg}, q2, g, a2, p2, u, b, Bs.find.get(rs, o, u, b, L.rev.names(bs, Nil{}, o, Dr.World.count(w), dn, {==}), f)))); \{}} : @s2: Bs.Some.block(Fa.Blocks.rev(bs, Nil{}), Nt.Fn.value(Ow.Name(ds, d), u)) -> There(Fa.Blocks.rev(bs, Nil{}), Nt.Fn.value(Ow.Name(ds, d), u), t)}(Bs.rev.has(bs, Nt.Home.def{Nt.Side.value{}, Ow.Name(ds, d)}, Dr.World.count(w), u, T.le.trans(1n+u, lo, Dr.World.count(w), get.less(xs, u, By.maybe(Bool, List.get(&2, Bool, xs, u), m2 => @e2: {D.Value.tpl.of(m2, Ow.Name(ds, d), u, xs) == Some{t} : Maybe<&2, Dr.Tpl>} -> R.True(K.is_some(Bool, m2)), e2 => K.none.some(Dr.Tpl, {False{} == True{} : Bool}, t, e2), _ => e2 => {==})(e)), Sx.down.le(S.World.todos(w), Dr.World.count(w), lo, g)), dn))), a2 => part.at(List.get(&2, Bool, xs, u), xs, Ow.Name(ds, d), u, t, {==}, e))(a3); \{}}; \{}}; \{}}; \{}}; \{}}; \{None: _ => _ => +q2 => kn2 => a3 => part.at(List.get(&2, Bool, xs, u), xs, Ow.Name(ds, d), u, t, {==}, e); \{}}}; \{}} : @r2: Dr.Blocks -> @+q2: {Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.value{}, d), Dr.Oracle.of(1n+p, z), Dr.Acts.of(z)) == r2 : Dr.Blocks} -> @kn2: Sx.Kept(r2, Nt.Home.def{Nt.Side.value{}, Ow.Name(ds, d)}, S.Def.code(ds, d), B.Def.own(ds, d), List.length(&2, Bool, Dr.Info.ds(S.Def.info(ds, d)))) -> @a3: Li.All(B.Blocks.specs(r2, S.Def.ctx(ds, Nt.Side.value{}, d), x => Ps.Side.specs(Nt.Side.value{}, ns, xs, c)), H.Tpls(n, ds, hs)) -> There(Bp.Opt.blocks(Dr.Blocks.opt(r2, x4 => Fa.Def.value(Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d)))), Nt.Fn.value(Ow.Name(ds, d), u), t)}(Dr.Def.values(c, i, S.Def.ctx(ds, Nt.Side.value{}, d), Dr.Oracle.of(1n+p, z), Dr.Acts.of(z)), {==}, Cx.kept.to(Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), S.Def.ctx(ds, Nt.Side.value{}, d), Dr.Oracle.of(1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, Nt.Home.def{Nt.Side.value{}, Ow.Name(ds, d)}, S.Def.code(ds, d), B.Def.own(ds, d), B.Def.own(ds, d), List.length(&2, Bool, Dr.Info.ds(S.Def.info(ds, d))), {==}, {==}, Cx.value.kept(p, ds, d, H.own.info(ds, d))), (%Cx.specs.value(p, ds, d) : Li.All(_, H.Tpls(n, ds, hs)); a))

# The two functions of a def that takes a list
# --------------------------------------------

def tree.two(xs: List<&2, Bool>, u: Nat, -k: List<&2, Word(8n)>, -x: Bool, -c: Cd.Code, -ns: Nm.Trie<Fc.Info>, -as: List<&2, Bool>, -ts: List<&2, D.Spec>, -t: Dr.Tpl, e: {D.Tree.tpl(xs, k, u) == Some{t} : Maybe<&2, Dr.Tpl>},
  a: Li.All(Ps.Side.specs(Nt.Side.tree{}, ns, as, Cd.Def.fun{k, x, c}), ts)) -> Lo.Found(ts, Nt.Fn.def{Nt.Side.tree{}, k, u}, t):
  match xs u:
    case Con{_, _} 1n:
      (_, ((f, _), _)) = a
      %K.some.inj(Dr.Tpl, D.Tree.fun(k, False{}), t, e) : Lo.Found(ts, Nt.Fn.def{Nt.Side.tree{}, k, 1n}, _)
      f
    case Con{_, _} 2n:
      (_, (_, ((f, _), _))) = a
      %K.some.inj(Dr.Tpl, D.Tree.fun(k, True{}), t, e) : Lo.Found(ts, Nt.Fn.def{Nt.Side.tree{}, k, 2n}, _)
      f
    case Con{_, _} 0n:
      K.none.some(Dr.Tpl, Lo.Found(ts, Nt.Fn.def{Nt.Side.tree{}, k, 0n}, t), t, e)
    case Con{_, _} 3n+v:
      K.none.some(Dr.Tpl, Lo.Found(ts, Nt.Fn.def{Nt.Side.tree{}, k, 3n+v}, t), t, e)
    case Nil{} _:
      K.none.some(Dr.Tpl, Lo.Found(ts, Nt.Fn.def{Nt.Side.tree{}, k, u}, t), t, e)

# cd: the code of the def k. A def without arguments has no such functions
def tree.of(cd: Cd.Def, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +u: Nat, -ns: Nm.Trie<Fc.Info>, -as: List<&2, Bool>, -ts: List<&2, D.Spec>, +t: Dr.Tpl, +q: {Cd.Def.find(Bw.Book.made(ds), k) == Some{cd} : Maybe<&2, Cd.Def>}, +nm: {k == Cd.Def.name(cd) : List<&2, Word(8n)>},
  e: {D.Tree.tpl(Fc.Info.args(D.Info.of(ds, k)), k, u) == Some{t} : Maybe<&2, Dr.Tpl>}, a: Li.All(Ps.Side.specs(Nt.Side.tree{}, ns, as, cd), ts)) -> Lo.Found(ts, Nt.Fn.def{Nt.Side.tree{}, k, u}, t):
  match cd:
    case Cd.Def.run{+j, +c}:
      K.none.some(Dr.Tpl, Lo.Found(ts, Nt.Fn.def{Nt.Side.tree{}, k, u}, t), t, (%Cf.run.flags(ds, k, j, c, q) : {D.Tree.tpl(_, k, u) == Some{t} : Maybe<&2, Dr.Tpl>}; e))
    case Cd.Def.fun{+j, +x, +c}:
      tree.two(Fc.Info.args(D.Info.of(ds, k)), u, k, x, c, ns, as, ts, t, e, (%Equal.sym(List<&2, Word(8n)>, k, j, nm) : Li.All(Ps.Side.specs(Nt.Side.tree{}, ns, as, Cd.Def.fun{_, x, c}), ts); a))
