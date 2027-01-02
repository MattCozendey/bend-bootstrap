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
import ./tab_nat.bend as T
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
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/lin.bend as L1
import ./terms.bend as Te
import ../../Flat/proofs/terms.bend as Te2

# A block that is there has the template t
# ----------------------------------------

def There(-bs: List<&2, Fl.Block>, -f: Nt.Fn, -t: Dr.Tpl) -> Data:
  Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(bs, f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}>

# a block that was found has the name
def found.name(bs: List<&2, Fl.Block>, +f: Nt.Fn, +b: Fl.Block, e: Bs.Hit(bs, f, b)) -> K1.Yes(Fl.Block.is_at(b, f)):
  match bs:
    case Nil{}:
      K1.none.some(Fl.Block, K1.Yes(Fl.Block.is_at(b, f)), b, e)
    case Con{+c, +rest}:
      {\{True: q2 => e3 => ih2 => (%K1.some.inj(Fl.Block, c, b, e3) : K1.Yes(Fl.Block.is_at(_, f)); q2); \{False: q2 => e3 => ih2 => ih2(e3); \{}}} : @hit2: Bool -> @q2: {Fl.Block.is_at(c, f) == hit2 : Bool} -> @e3: {Fl.Block.find.if(hit2, c, u => Fl.Block.find(rest, f)) == Some{b} : Maybe<&2, Fl.Block>} -> @ih2: (@e3: {Fl.Block.find(rest, f) == Some{b} : Maybe<&2, Fl.Block>} -> K1.Yes(Fl.Block.is_at(b, f))) -> K1.Yes(Fl.Block.is_at(b, f))}(Fl.Block.is_at(c, f), {==}, e, e2 => found.name(rest, f, b, e2))

# The first block of the calls
# ----------------------------

def takes.there(m: Maybe<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +f: Nt.Fn, +xs: List<&2, Bool>, -c0: Cd.Code, +e: {Fl.Block.find(bs, f) == m : Maybe<&2, Fl.Block>}, h: K1.Yes(Fs.Block.takes(m, List.length(&2, Bool, xs)))) -> There(bs, f, Dr.Def.entry(xs, c0)):
  match m:
    case Some{Fl.Block{+g, Fl.Way.run{}, +n, +c}}:
      +eg = {E.fn.eq(g, f, found.name(bs, f, Fl.Block{g, Fl.Way.run{}, n, c}, e)) : {g == f : Nt.Fn}}
      +en = {Equal.trans(Nat, n, List.length(&2, Bool, xs), Te.vals.args(xs), K1.eq.nat(n, List.length(&2, Bool, xs), h),
        Equal.sym(Nat, Te.vals.args(xs), List.length(&2, Bool, xs), O.entry.vals(xs))) : {n == Te.vals.args(xs) : Nat}}
      (c, Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), m, Some{Fl.Block{f, Fl.Way.run{}, Te.vals.args(xs), c}}, e,
        (%eg : {m == Some{Fl.Block{_, Fl.Way.run{}, Te.vals.args(xs), c}} : Maybe<&2, Fl.Block>};
          (%en : {m == Some{Fl.Block{g, Fl.Way.run{}, _, c}} : Maybe<&2, Fl.Block>}; {==}))))
    case Some{Fl.Block{_, Fl.Way.fun{_}, _, _}}:
      K1.ff(There(bs, f, Dr.Def.entry(xs, c0)), h)
    case Some{Fl.Block{_, Fl.Way.exp{}, _, _}}:
      K1.ff(There(bs, f, Dr.Def.entry(xs, c0)), h)
    case Some{Fl.Block{_, Fl.Way.frame{}, _, _}}:
      K1.ff(There(bs, f, Dr.Def.entry(xs, c0)), h)
    case None{}:
      K1.ff(There(bs, f, Dr.Def.entry(xs, c0)), h)

def info.calls(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, i: Fc.Info, e: {D.Info.of(ds, k) == Some{i} : Maybe<&2, Fc.Info>}) -> A.Calls(ds, k, Te.length.of3(i)):
  match i:
    case Fc.Info{+xs, +a, +b, +c, +il}:
      %Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), Some{i}, e) : K1.Yes(Pl.Info.takes(_, List.length(&2, Bool, xs)))
      K1.eq.refl(List.length(&2, Bool, xs))

# A function that waits for an argument
# -------------------------------------

# all: the arguments of the def; xs: those from the number i on
def vals.at(xs: List<&2, Bool>, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>, j: Nat, +d: Bool, e: {List.get(&2, Bool, xs, j) == Some{d} : Maybe<&2, Bool>}) ->
  Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(Fa.Vals.blocks(xs, k, i, all), Nt.Fn.value(k, Nat.add(j, i))) == Some{Fl.Block{Nt.Fn.value(k, Nat.add(j, i)), Fl.Way.fun{d}, 1n+Nat.add(j, i), c}} : Maybe<&2, Fl.Block>}>:
  match xs j:
    case Nil{} _:
      K1.none.some(Bool, Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(xs, Nt.Fn.value(k, Nat.add(j, i))) == Some{Fl.Block{Nt.Fn.value(k, Nat.add(j, i)), Fl.Way.fun{d}, 1n+Nat.add(j, i), c}} : Maybe<&2, Fl.Block>}>, d, e)
    case Con{+x, +rest} 0n:
      +t2 = Fa.Val.code(Fa.Bools.is_nil(rest), k, i, all)
      +t1 = Nt.Fn.value(k, i)
      (t2,
        (%Equal.sym(Bool, Nt.Fn.is_eq(t1, t1), True{}, O.fn.refl(t1)) :
          {Fl.Block.find.if(_, Te2.Block.value(k, i, x, rest, all), u => Fl.Block.find(Fa.Vals.blocks(rest, k, 1n+i, all), t1)) == Some{Te2.Block.value(k, i, d, rest, all)} : Maybe<&2, Fl.Block>};
          (%K1.some.inj(Bool, x, d, e) : {Some{Te2.Block.value(k, i, x, rest, all)} == Some{Fl.Block{t1, Fl.Way.fun{_}, 1n+i, t2}} : Maybe<&2, Fl.Block>}; {==})))
    case Con{+x, +rest} 1n+(+j2):
      -t3 = Nt.Fn.value(k, 1n+Nat.add(j2, i))
      %Equal.sym(Bool, Nt.Fn.is_eq(Nt.Fn.value(k, i), t3), False{}, L.home.other(Te.def.value(k), i, 1n+Nat.add(j2, i), L.eq.less(i, 1n+Nat.add(j2, i), L1.le.up(j2, i)))) :
        Sigma<&2, &2, Fl.Code, c => {Fl.Block.find.if(_, Te2.Block.value(k, i, x, rest, all), u => Fl.Block.find(Fa.Vals.blocks(rest, k, 1n+i, all), t3)) == Some{Fl.Block{t3, Fl.Way.fun{d}, 2n+Nat.add(j2, i), c}} : Maybe<&2, Fl.Block>}>
      %K1.add.succ(j2, i) : Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(Fa.Vals.blocks(rest, k, 1n+i, all), Nt.Fn.value(k, _)) == Some{Fl.Block{Nt.Fn.value(k, _), Fl.Way.fun{d}, 1n+_, c}} : Maybe<&2, Fl.Block>}>
      vals.at(rest, k, 1n+i, all, j2, d, e)

# its template: the def k waits for the argument u
def part.at(m: Maybe<&2, Bool>, +xs: List<&2, Bool>, +k: List<&2, Word(8n)>, +u: Nat, +t: Dr.Tpl, +g: {List.get(&2, Bool, xs, u) == m : Maybe<&2, Bool>}, e: {D.Value.tpl.of(m, k, u, xs) == Some{t} : Maybe<&2, Dr.Tpl>}) -> There(Fa.Vals.blocks(xs, k, 0n, xs), Nt.Fn.value(k, u), t):
  match m:
    case None{}:
      K1.none.some(Dr.Tpl, There(Fa.Vals.blocks(xs, k, 0n, xs), Nt.Fn.value(k, u), t), t, e)
    case Some{+d}:
      -t1 = Fa.Vals.blocks(xs, k, 0n, xs)
      %K1.some.inj(Dr.Tpl, Dr.Def.part(k, d, u, xs), t, e) : There(t1, Nt.Fn.value(k, u), _)
      %Equal.sym(Nat, Dr.Tab.vals(Dr.Tab.args(1n+u)), 1n+u, (%K1.add.zero(1n+u) : {Dr.Tab.vals(Dr.Tab.args(1n+u)) == _ : Nat}; O.news.vals(1n+u, Dr.Tab{Dr.Ix.tip{}, 0n, 0n}, Dr.Sort.any{}, None{}))) : Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(t1, Nt.Fn.value(k, u)) == Some{Fl.Block{Nt.Fn.value(k, u), Fl.Way.fun{d}, _, c}} : Maybe<&2, Fl.Block>}>
      %K1.add.zero(u) : Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(t1, Nt.Fn.value(k, _)) == Some{Fl.Block{Nt.Fn.value(k, _), Fl.Way.fun{d}, 1n+_, c}} : Maybe<&2, Fl.Block>}>
      vals.at(xs, k, 0n, xs, u, d, g)

# only an argument that the def takes has one
def get.less(xs: List<&2, Bool>, u: Nat, h: K1.Yes(K1.Maybe.is(Bool, List.get(&2, Bool, xs, u)))) -> T.Le(1n+u, List.length(&2, Bool, xs)):
  match xs u:
    case Nil{} _:
      K1.ff(T.Le(1n+u, 0n), h)
    case Con{_, +rest} 0n:
      K1.le.of_zero(List.length(&2, Bool, rest))
    case Con{_, +rest} 1n+(+v):
      get.less(rest, v, h)

def done.there(-p: Fs.Prog, +E: D.Env, +f: Nt.Fn, -b: Fl.Block, -bs: List<&2, Fl.Block>, +t: Dr.Tpl, h: Bs.Hit(bs, f, b), e: {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, d: S.Block.done(p, E, f, b)) -> There(bs, f, t):
  (t2, (+c, (o, _))) = d
  ((a, _), g) = o
  (c, (%K1.some.inj(Dr.Tpl, t2, t, (%a : {_ == Some{t} : Maybe<&2, Dr.Tpl>}; e)) : {Fl.Block.find(bs, f) == Some{Dr.Tpl.block(_, f, c)} : Maybe<&2, Fl.Block>}; (%g : {Fl.Block.find(bs, f) == Some{_} : Maybe<&2, Fl.Block>}; h)))

# each argument of a def has its function
def value.part(m: Nat, +n: Nat, +en: {m == n : Nat}, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), +u: Nat, +t: Dr.Tpl, a: Li.All(B.Def.specs(Nt.Side.value{}, m, ds, d), H.Tpls(n, ds, hs)),
  +e: {D.Value.tpl(Dr.Info.ds(S.Def.info(ds, d)), Ow.Name(ds, d), u) == Some{t} : Maybe<&2, Dr.Tpl>}, s: {D.Spec.at(B.Book.env(n, ds, hs), Nt.Fn.value(Ow.Name(ds, d), u)) == Some{t} : Maybe<&2, Dr.Tpl>}) ->
  There(Bp.Opt.blocks(Dr.Value.opt(m, B.Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d))), Nt.Fn.value(Ow.Name(ds, d), u), t):
  match m:
    case 0n:
      +xs = Dr.Info.ds(S.Def.info(ds, d))
      part.at(List.get(&2, Bool, xs, u), xs, Ow.Name(ds, d), u, t, {==}, e)
    case 1n+(+p):
      +t9 = B.Def.own(ds, d)
      +t6 = S.ctx.value(ds, d)
      +t5 = Ow.Name(ds, d)
      +t4 = S.Def.code(ds, d)
      +t3: Nt.Home = Nt.Home.def{Nt.Side.value{}, t5}
      -t2 = Fa.Def.value(Dr.Info.ds(S.Def.info(ds, d)), t4)
      +t1 = Nt.Fn.value(t5, u)
      +c = t4
      +z = Fc.Def.size(c)
      +t10 = Dr.Oracle.of(1n+p, z)
      +i = S.Def.info(ds, d)
      +ns = t9
      +ow = B.Def.infos(ds, d)
      +xs = Dr.Info.ds(i)
      -t8 = Ps.Side.specs(Nt.Side.value{}, ns, xs, c)
      %Equal.sym(Dr.Opt, B.opt.infos(p, ds, d), Dr.Blocks.opt(S.values.code(ds, d, p), x => t2), Cx.value.opt(p, ds, d)) : There(Bp.Opt.blocks(_), t1, t)
      {\{Dr.Blocks: \{Some: +bs => +w => (+t7 = Fa.Blocks.rev(bs, Nil{}); \{Dr.Chooser: or2 => +lg => q2 => \{Tuple: +g => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => +dn => a3 => By.bool(Dr.Blocks.fit(bs), fit => @a2: Li.All(B.Blocks.specs.if(fit, w, t6, x => t8), H.Tpls(n, ds, hs)) -> There(Bp.Opt.blocks(Dr.Opt.if(fit, bs, lg, x2 => t2)), t1, t), a2 => (+lo = S.length.info(ds, d); {\{Tuple: +b => f0 => (+o = {t3 : Nt.Home}; +rs = t7; +f = {f0 : Bs.Hit(rs, t1, b)}; +p2 = Bp.Book.prog(n, ds, hs); done.there(p2, B.Book.env(n, ds, hs), t1, b, rs, t, f, s, Ow.values.done(n, ds, hs, d, at, t10, Dr.Acts.of(z), bs, w, Dr.Chooser{or2, lg}, q2, g, a2, p2, u, b, Bs.find.get(rs, o, u, b, L.rev.names(bs, Nil{}, o, Dr.World.count(w), dn, {==}), f)))); \{}} : @s2: Bs.Some.block(t7, t1) -> There(t7, t1, t)}((%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Fa.Blocks.rev(bs, Nil{}), Nt.Home.fn(t3, u)), Te.find.fn(bs, t3, u), L.rev.same(bs, t3, Dr.World.count(w), Nt.Home.fn(t3, u), dn)) : Sigma<&2, &2, Fl.Block, b => {_ == Some{b} : Maybe<&2, Fl.Block>}>; Bs.down.has(bs, t3, Dr.World.count(w), u, K1.le.trans(1n+u, lo, Dr.World.count(w), get.less(xs, u, By.maybe(Bool, List.get(&2, Bool, xs, u), m2 => @e2: {D.Value.tpl.of(m2, t5, u, xs) == Some{t} : Maybe<&2, Dr.Tpl>} -> K1.Yes(K1.Maybe.is(Bool, m2)), e2 => K1.none.some(Dr.Tpl, K1.Yes(False{}), t, e2), _ => e2 => {==})(e)), Sx.down.le(S.World.todos(w), Dr.World.count(w), lo, g)), dn)))), a2 => part.at(List.get(&2, Bool, xs, u), xs, t5, u, t, {==}, e))(a3); \{}}; \{}}; \{}}; \{}}; \{}}); \{None: _ => _ => q2 => kn2 => a3 => part.at(List.get(&2, Bool, xs, u), xs, t5, u, t, {==}, e); \{}}}; \{}} : @r2: Dr.Blocks -> @+q2: {Dr.Def.values(t4, S.Def.info(ds, d), t6, t10, Dr.Acts.of(z)) == r2 : Dr.Blocks} -> @kn2: Sx.Kept(r2, t3, t4, t9, S.length.info(ds, d)) -> @a3: Li.All(B.Blocks.specs(r2, t6, x => t8), H.Tpls(n, ds, hs)) -> There(Bp.Opt.blocks(Dr.Blocks.opt(r2, x4 => t2)), t1, t)}(Dr.Def.values(c, i, t6, t10, Dr.Acts.of(z)), {==}, Cx.kept.to(S.values.code(ds, d, p), S.def.value(ds, d), t3, t4, t9, t9, S.length.info(ds, d), {==}, {==}, Cx.value.kept(p, ds, d, H.own.info(ds, d))), (%Cx.specs.value(p, ds, d) : Li.All(_, H.Tpls(n, ds, hs)); a))

# The two functions of a def that takes a list
# --------------------------------------------

def tree.two(xs: List<&2, Bool>, u: Nat, -k: List<&2, Word(8n)>, -x: Bool, -c: Cd.Code, -ns: Nm.Trie<Fc.Info>, -as: List<&2, Bool>, -ts: List<&2, D.Spec>, -t: Dr.Tpl, e: {D.Tree.tpl(xs, k, u) == Some{t} : Maybe<&2, Dr.Tpl>},
  a: Li.All(Ps.Side.specs(Nt.Side.tree{}, ns, as, Cd.Def.fun{k, x, c}), ts)) -> Lo.Found(ts, Nt.Fn.def{Nt.Side.tree{}, k, u}, t):
  match xs u:
    case Con{_, _} 1n:
      (_, ((f, _), _)) = a
      %K1.some.inj(Dr.Tpl, D.Tree.fun(k, False{}), t, e) : Lo.Found(ts, Nt.Fn.def{Nt.Side.tree{}, k, 1n}, _)
      f
    case Con{_, _} 2n:
      (_, (_, ((f, _), _))) = a
      %K1.some.inj(Dr.Tpl, D.Tree.fun(k, True{}), t, e) : Lo.Found(ts, Nt.Fn.def{Nt.Side.tree{}, k, 2n}, _)
      f
    case Con{_, _} 0n:
      K1.none.some(Dr.Tpl, Lo.Found(ts, Nt.Fn.def{Nt.Side.tree{}, k, 0n}, t), t, e)
    case Con{_, _} 3n+v:
      K1.none.some(Dr.Tpl, Lo.Found(ts, Nt.Fn.def{Nt.Side.tree{}, k, 3n+v}, t), t, e)
    case Nil{} _:
      K1.none.some(Dr.Tpl, Lo.Found(ts, Nt.Fn.def{Nt.Side.tree{}, k, u}, t), t, e)

# cd: the code of the def k. A def without arguments has no such functions
def tree.of(cd: Cd.Def, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +u: Nat, -ns: Nm.Trie<Fc.Info>, -as: List<&2, Bool>, -ts: List<&2, D.Spec>, +t: Dr.Tpl, +q: {Bw.find.made2(ds, k) == Some{cd} : Maybe<&2, Cd.Def>}, +nm: {k == Cd.Def.name(cd) : List<&2, Word(8n)>},
  e: {D.Tree.tpl(D.args.of(ds, k), k, u) == Some{t} : Maybe<&2, Dr.Tpl>}, a: Li.All(Ps.Side.specs(Nt.Side.tree{}, ns, as, cd), ts)) -> Lo.Found(ts, Nt.Fn.def{Nt.Side.tree{}, k, u}, t):
  match cd:
    case Cd.Def.run{+j, +c}:
      K1.none.some(Dr.Tpl, Lo.Found(ts, Nt.Fn.def{Nt.Side.tree{}, k, u}, t), t, (%Cf.run.flags(ds, k, j, c, q) : {D.Tree.tpl(_, k, u) == Some{t} : Maybe<&2, Dr.Tpl>}; e))
    case Cd.Def.fun{+j, +x, +c}:
      tree.two(D.args.of(ds, k), u, k, x, c, ns, as, ts, t, e, (%Equal.sym(List<&2, Word(8n)>, k, j, nm) : Li.All(Ps.Side.specs(Nt.Side.tree{}, ns, as, Cd.Def.fun{_, x, c}), ts); a))
