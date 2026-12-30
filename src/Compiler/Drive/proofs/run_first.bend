# Drive: the blocks whose templates each def has
# ==============================================
#
# The first block of the calls, a function for each argument of a def, and the two functions
# of a def that takes a list: here are their blocks, for the optimizer and for Flat.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/tree.bend as Tr
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Face/impl.bend as Fc
import ../../Native/impl.bend as Nt
import ../../Native/proofs/same.bend as Same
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
      +eg = {Same.fn.eq(g, f, found.name(bs, f, Fl.Block{g, Fl.Way.run{}, n, c}, e)) : {g == f : Nt.Fn}}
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

def info.calls(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, i: Fc.Info, e: {D.Info.of(~limits, ds, k) == Some{i} : Maybe<&2, Fc.Info>}) -> A.Calls(~limits, ds, k, List.length(&2, Bool, Dr.Info.ds(i))):
  match i:
    case Fc.Info{+xs, +a, +b, +c, +il}:
      %Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(~limits, ds, k), Some{Fc.Info{xs, a, b, c, il}}, e) : R.True(Pl.Info.takes(_, List.length(&2, Bool, xs)))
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
        (%Equal.sym(Bool, Nt.Fn.is_eq(Nt.Fn.value(k, i), Nt.Fn.value(k, i)), True{}, Same.fn.refl(Nt.Fn.value(k, i))) :
          {Fl.Block.find.if(_, Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{x}, 1n+i, Fa.Val.code(Fa.Bools.is_nil(rest), k, i, all)}, u => Fl.Block.find(Fa.Vals.blocks(rest, k, 1n+i, all), Nt.Fn.value(k, i))) == Some{Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Val.code(Fa.Bools.is_nil(rest), k, i, all)}} : Maybe<&2, Fl.Block>};
          (%K.some.inj(Bool, x, d, e) : {Some{Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{x}, 1n+i, Fa.Val.code(Fa.Bools.is_nil(rest), k, i, all)}} == Some{Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{_}, 1n+i, Fa.Val.code(Fa.Bools.is_nil(rest), k, i, all)}} : Maybe<&2, Fl.Block>}; {==})))
    case Con{+x, +rest} 1n+(+j2):
      %Equal.sym(Bool, Nt.Fn.is_eq(Nt.Fn.value(k, i), Nt.Fn.value(k, 1n+Nat.add(j2, i))), False{}, L.home.other(Nt.Home.def{Nt.Side.value{}, k}, i, 1n+Nat.add(j2, i), L.eq.less(i, 1n+Nat.add(j2, i), T.le.more(j2, i)))) :
        Sigma<&2, &2, Fl.Code, c => {Fl.Block.find.if(_, Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{x}, 1n+i, Fa.Val.code(Fa.Bools.is_nil(rest), k, i, all)}, u => Fl.Block.find(Fa.Vals.blocks(rest, k, 1n+i, all), Nt.Fn.value(k, 1n+Nat.add(j2, i)))) == Some{Fl.Block{Nt.Fn.value(k, 1n+Nat.add(j2, i)), Fl.Way.fun{d}, 2n+Nat.add(j2, i), c}} : Maybe<&2, Fl.Block>}>
      %Kt.add.succ(j2, i) : Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(Fa.Vals.blocks(rest, k, 1n+i, all), Nt.Fn.value(k, _)) == Some{Fl.Block{Nt.Fn.value(k, _), Fl.Way.fun{d}, 1n+_, c}} : Maybe<&2, Fl.Block>}>
      vals.at(rest, k, 1n+i, all, j2, d, e)

def args.vals(+n: Nat) -> {Dr.Tab.vals(Dr.Tab.args(n)) == n : Nat}:
  Equal.trans(Nat, Dr.Tab.vals(Dr.Tab.args(n)), Nat.add(n, 0n), n, O.news.vals(n, Dr.Tab{Tr.Tree.none{}, 0n, 0n}, Dr.Sort.any{}, None{}), Kt.add.zero(n))

# its template: the def k waits for the argument u
def part.at(m: Maybe<&2, Bool>, +xs: List<&2, Bool>, +k: List<&2, Word(8n)>, +u: Nat, +t: Dr.Tpl, +g: {List.get(&2, Bool, xs, u) == m : Maybe<&2, Bool>}, e: {D.Value.tpl.of(m, k, u, xs) == Some{t} : Maybe<&2, Dr.Tpl>}) -> There(Fa.Vals.blocks(xs, k, 0n, xs), Nt.Fn.value(k, u), t):
  match m:
    case None{}:
      K.none.some(Dr.Tpl, There(Fa.Vals.blocks(xs, k, 0n, xs), Nt.Fn.value(k, u), t), t, e)
    case Some{+d}:
      %K.some.inj(Dr.Tpl, Dr.Def.part(k, d, u, xs), t, e) : There(Fa.Vals.blocks(xs, k, 0n, xs), Nt.Fn.value(k, u), _)
      %Equal.sym(Nat, Dr.Tab.vals(Dr.Tab.args(1n+u)), 1n+u, args.vals(1n+u)) : Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(Fa.Vals.blocks(xs, k, 0n, xs), Nt.Fn.value(k, u)) == Some{Fl.Block{Nt.Fn.value(k, u), Fl.Way.fun{d}, _, c}} : Maybe<&2, Fl.Block>}>
      %Kt.add.zero(u) : Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(Fa.Vals.blocks(xs, k, 0n, xs), Nt.Fn.value(k, _)) == Some{Fl.Block{Nt.Fn.value(k, _), Fl.Way.fun{d}, 1n+_, c}} : Maybe<&2, Fl.Block>}>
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

# s: the optimizer has a block of this number
def value.found(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), +or: Dr.Oracle, +z: Nat, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser,
  +q: {Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), or, z) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}, +g: R.True(S.Todos.go_down(S.World.todos(w), Dr.World.count(w), List.length(&2, Bool, Dr.Info.ds(S.Def.info(~limits, ds, d))))),
  a: Li.All(B.Todos.specs(S.World.todos(w), S.Def.ctx(~limits, ds, Nt.Side.value{}, d)), H.Tpls(~limits, n, ds, hs)), +dn: L.Down(bs, Nt.Home.def{Nt.Side.value{}, Ow.Name(ds, d)}, Dr.World.count(w)), +u: Nat, +t: Dr.Tpl,
  e: {D.Spec.at(B.Book.env(~limits, n, ds, hs), Nt.Fn.value(Ow.Name(ds, d), u)) == Some{t} : Maybe<&2, Dr.Tpl>}, s: Bs.Some.block(Fa.Blocks.rev(bs, Nil{}), Nt.Fn.value(Ow.Name(ds, d), u))) -> There(Fa.Blocks.rev(bs, Nil{}), Nt.Fn.value(Ow.Name(ds, d), u), t):
  (+b, f0) = s
  +o = {Nt.Home.def{Nt.Side.value{}, Ow.Name(ds, d)} : Nt.Home}
  +rs = Fa.Blocks.rev(bs, Nil{})
  +f = {f0 : Bs.Hit(rs, Nt.Fn.value(Ow.Name(ds, d), u), b)}
  +p = Bp.Book.prog(~limits, n, ds, hs)
  done.there(p, B.Book.env(~limits, n, ds, hs), Nt.Fn.value(Ow.Name(ds, d), u), b, rs, t, f, e,
    Ow.values.done(~limits, n, ds, hs, d, at, or, z, bs, w, h, q, g, a, p, u, b, Bs.find.get(rs, o, u, b, L.rev.names(bs, Nil{}, o, Dr.World.count(w), dn, {==}), f)))

# r: what the optimizer made of the values of the def d
def value.kept(~limits: Cfg.Limits, fit: Bool, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), +or: Dr.Oracle, +z: Nat, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, -lg: List<&2, Dr.Choice>, -plain: Unit -> List<&2, D.Spec>,
  +q: {Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), or, z) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}, +g: R.True(S.Todos.go_down(S.World.todos(w), Dr.World.count(w), List.length(&2, Bool, Dr.Info.ds(S.Def.info(~limits, ds, d))))),
  a: Li.All(B.Blocks.specs.if(fit, w, S.Def.ctx(~limits, ds, Nt.Side.value{}, d), plain), H.Tpls(~limits, n, ds, hs)), +dn: L.Down(bs, Nt.Home.def{Nt.Side.value{}, Ow.Name(ds, d)}, Dr.World.count(w)), +u: Nat, +t: Dr.Tpl, l: T.Le(1n+u, List.length(&2, Bool, Dr.Info.ds(S.Def.info(~limits, ds, d)))),
  e: {D.Spec.at(B.Book.env(~limits, n, ds, hs), Nt.Fn.value(Ow.Name(ds, d), u)) == Some{t} : Maybe<&2, Dr.Tpl>}, k: There(Fa.Def.value(Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d)), Nt.Fn.value(Ow.Name(ds, d), u), t)) ->
  There(Bp.Opt.blocks(Dr.Opt.if(fit, bs, lg, x => Fa.Def.value(Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d)))), Nt.Fn.value(Ow.Name(ds, d), u), t):
  match fit:
    case True{}:
      +lo = List.length(&2, Bool, Dr.Info.ds(S.Def.info(~limits, ds, d)))
      value.found(~limits, n, ds, hs, d, at, or, z, bs, w, h, q, g, a, dn, u, t, e, Bs.rev.has(bs, Nt.Home.def{Nt.Side.value{}, Ow.Name(ds, d)}, Dr.World.count(w), u, T.le.trans(1n+u, lo, Dr.World.count(w), l, Sx.down.le(S.World.todos(w), Dr.World.count(w), lo, g)), dn))
    case False{}:
      k

def value.made(~limits: Cfg.Limits, r: Dr.Blocks, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), +or: Dr.Oracle, +z: Nat, -plain: Unit -> List<&2, D.Spec>,
  +q: {Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), or, z) == r : Dr.Blocks}, kn: Sx.Kept(~limits, r, Nt.Home.def{Nt.Side.value{}, Ow.Name(ds, d)}, S.Def.code(ds, d), B.Def.own(~limits, ds, d), List.length(&2, Bool, Dr.Info.ds(S.Def.info(~limits, ds, d)))),
  a: Li.All(B.Blocks.specs(r, S.Def.ctx(~limits, ds, Nt.Side.value{}, d), plain), H.Tpls(~limits, n, ds, hs)), +u: Nat, +t: Dr.Tpl, l: T.Le(1n+u, List.length(&2, Bool, Dr.Info.ds(S.Def.info(~limits, ds, d)))),
  e: {D.Spec.at(B.Book.env(~limits, n, ds, hs), Nt.Fn.value(Ow.Name(ds, d), u)) == Some{t} : Maybe<&2, Dr.Tpl>}, k: There(Fa.Def.value(Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d)), Nt.Fn.value(Ow.Name(ds, d), u), t)) ->
  There(Bp.Opt.blocks(Dr.Blocks.opt(r, x => Fa.Def.value(Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d)))), Nt.Fn.value(Ow.Name(ds, d), u), t):
  match r:
    case Dr.Blocks{Some{+bs}, +w, Dr.Chooser{+or2, +lg}}:
      (g, (_, (_, (_, dn)))) = kn
      value.kept(~limits, Dr.Blocks.fit(bs), n, ds, hs, d, at, or, z, bs, w, Dr.Chooser{or2, lg}, lg, plain, q, g, a, dn, u, t, l, e, k)
    case Dr.Blocks{None{}, _, _}:
      k

# each argument of a def has its function
def value.part(~limits: Cfg.Limits, m: Nat, +n: Nat, +en: {m == n : Nat}, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +d: Bk.Def, +at: S.Def.at(ds, Ow.Name(ds, d), d), +u: Nat, +t: Dr.Tpl, a: Li.All(B.Def.specs(~limits, Nt.Side.value{}, m, ds, d), H.Tpls(~limits, n, ds, hs)),
  +e: {D.Value.tpl(Dr.Info.ds(S.Def.info(~limits, ds, d)), Ow.Name(ds, d), u) == Some{t} : Maybe<&2, Dr.Tpl>}, s: {D.Spec.at(B.Book.env(~limits, n, ds, hs), Nt.Fn.value(Ow.Name(ds, d), u)) == Some{t} : Maybe<&2, Dr.Tpl>}) ->
  There(Bp.Opt.blocks(Dr.Value.opt(~limits, m, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d))), Nt.Fn.value(Ow.Name(ds, d), u), t):
  match m:
    case 0n:
      +xs = Dr.Info.ds(S.Def.info(~limits, ds, d))
      part.at(List.get(&2, Bool, xs, u), xs, Ow.Name(ds, d), u, t, {==}, e)
    case 1n+(+p):
      +c = S.Def.code(ds, d)
      +z = Fc.Def.size(c)
      +i = S.Def.info(~limits, ds, d)
      +ns = B.Def.own(~limits, ds, d)
      +ow = B.Def.infos(~limits, ds, d)
      +xs = Dr.Info.ds(i)
      %Equal.sym(Dr.Opt, Dr.Value.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d)), Dr.Blocks.opt(Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(limits, Fc.Def.size(S.Def.code(ds, d)))), x => Fa.Def.value(Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))), Cx.value.opt(~limits, p, ds, d)) : There(Bp.Opt.blocks(_), Nt.Fn.value(Ow.Name(ds, d), u), t)
      value.made(~limits, Dr.Def.values(~limits, c, i, S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, z), Dr.Acts.of(limits, z)), n, ds, hs, d, at, Dr.Oracle.of(~limits, 1n+p, z), Dr.Acts.of(limits, z), x => Ps.Side.specs(Nt.Side.value{}, ns, xs, c), {==},
        Cx.kept.to(~limits, Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(limits, Fc.Def.size(S.Def.code(ds, d)))), Nt.Home.def{Nt.Side.value{}, Cd.Def.name(S.Def.code(ds, d))}, Nt.Home.def{Nt.Side.value{}, Ow.Name(ds, d)}, S.Def.code(ds, d), B.Def.own(~limits, ds, d), B.Def.own(~limits, ds, d), List.length(&2, Bool, Dr.Info.ds(S.Def.info(~limits, ds, d))), {==}, {==}, Cx.value.kept(~limits, p, ds, d, H.own.info(~limits, ds, d))), (%Cx.specs.value(~limits, p, ds, d) : Li.All(_, H.Tpls(~limits, n, ds, hs)); a), u, t, get.less(xs, u, past.if(List.get(&2, Bool, xs, u), xs, Ow.Name(ds, d), u, t, e)), s, part.at(List.get(&2, Bool, xs, u), xs, Ow.Name(ds, d), u, t, {==}, e))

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

def tree.nil(u: Nat, -k: List<&2, Word(8n)>, -t: Dr.Tpl, -G: Type, e: {D.Tree.tpl(Nil{}, k, u) == Some{t} : Maybe<&2, Dr.Tpl>}) -> G:
  K.none.some(Dr.Tpl, G, t, e)

# cd: the code of the def k. A def without arguments has no such functions
def tree.of(~limits: Cfg.Limits, cd: Cd.Def, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +u: Nat, -ns: Nm.Trie<Fc.Info>, -as: List<&2, Bool>, -ts: List<&2, D.Spec>, +t: Dr.Tpl, +q: {Cd.Def.find(Bw.Book.made(ds), k) == Some{cd} : Maybe<&2, Cd.Def>}, +nm: {k == Cd.Def.name(cd) : List<&2, Word(8n)>},
  e: {D.Tree.tpl(Fc.Info.args(D.Info.of(~limits, ds, k)), k, u) == Some{t} : Maybe<&2, Dr.Tpl>}, a: Li.All(Ps.Side.specs(Nt.Side.tree{}, ns, as, cd), ts)) -> Lo.Found(ts, Nt.Fn.def{Nt.Side.tree{}, k, u}, t):
  match cd:
    case Cd.Def.run{+j, +c}:
      tree.nil(u, k, t, Lo.Found(ts, Nt.Fn.def{Nt.Side.tree{}, k, u}, t), (%Cf.run.flags(ds, k, j, c, q) : {D.Tree.tpl(_, k, u) == Some{t} : Maybe<&2, Dr.Tpl>}; e))
    case Cd.Def.fun{+j, +x, +c}:
      tree.two(Fc.Info.args(D.Info.of(~limits, ds, k)), u, k, x, c, ns, as, ts, t, e, (%Equal.sym(List<&2, Word(8n)>, k, j, nm) : Li.All(Ps.Side.specs(Nt.Side.tree{}, ns, as, Cd.Def.fun{_, x, c}), ts); a))
