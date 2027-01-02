# Build: the module of a book is the module of its program
# ========================================================
#
# The homes of the walk are there once, and the program of these homes is closed: a home
# that a block names is one that its object names (walk_sel.bend, walk_obj.bend), and the
# walk went to it, or it has no def.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../Names/impl.bend as Nm
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Flow/spec.bend as Fs
import ../../../Naive/impl.bend as Nv
import ../../../Drive/impl.bend as Dr
import ../../../Drive/proofs/prog_homes.bend as Hm
import ../../../Drive/proofs/prog_whole.bend as W
import ../../../Drive/proofs/prog_bare.bend as Ba
import ../../../Select/impl.bend as Sl
import ../../../Select/proofs/spec.bend as Ss
import ../../../Select/proofs/source.bend as So
import ../../Object/impl.bend as Ob
import ../../../Runtime/impl.bend as Rt
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../../Link/spec.bend as Ls
import ../../../Build/impl.bend as Bd
import ../../../Build/proofs/start_funs.bend as Sf
import ../spec.bend as Sp
import ../../../Build/program.bend as Bp
import ./walk_homes.bend as H
import ./walk_step.bend as S
import ./walk_ends.bend as E
import ./walk_ok.bend as O
import ../../../Build/proofs/walk_bare.bend as B
import ./walk_obj.bend as Wo
import ../../../Build/proofs/join_names.bend as Jn
import ./walk_book.bend as Wb
import ../../../Runtime/program.bend as Rup
import ../../../../Shared/proofs/bools.bend as Boo
import ../impl.bend as Bui
import ../program.bend as Bup
import ../../../Build/proofs/fun_names.bend as Fun
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/kit.bend as K1
import ../../Module/impl.bend as Imp
import ../../../Drive/proofs/terms.bend as Te
import ../../../Spirv/Build/proofs/terms.bend as Te2
import ../../../Select/proofs/terms.bend as Te3
import ./terms.bend as Te4

# The objects of the parts
# ------------------------

# the objects that Link takes for the parts ps
def Objs(ps: List<&2, Fs.Part>) -> List<&2, Nu.Part>:
  Ls.Parts.objs(Ss.Parts.native(ps))

# the homes of the items qs, the oldest first, then r
def Items.old(qs: List<&2, H.Item>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match qs:
    case Nil{}:
      r
    case Con{H.Item{s, k, _}, rest}:
      Items.old(rest, Con{Nt.Home.def{s, k}, r})

# the object o of a home is made of the blocks of its def
def obj.blocks(+kn: Bd.Known, +s: Nt.Side, +d: Bk.Def, +o: Ob.Obj, e: {Sp.Def.obj(kn, s, Some{d}) == Some{o} : Maybe<&2, Ob.Obj>}) -> {o == Ob.Obj.of(Sl.Home.funs(Bp.Def.blocks(kn, s, d))) : Ob.Obj}:
  %e : {By.maybe(Ob.Obj, _, m2 => Ob.Obj, o, o2 => o2) == Ob.Obj.of(Sl.Home.funs(Bp.Def.blocks(kn, s, d))) : Ob.Obj}
  {\{Bd.Known: n => sg => +ifs => fd => {\{Dr.Opt: _ => _ => {==}; \{}} : @o22: Dr.Opt -> {Bui.Out.obj(Bui.Out.of(o22, Bd.Scope.names(Bd.Scope.of(Bd.Def.names(d), ifs)))) == Ob.Obj.of(Sl.Home.funs(Bp.Opt.blocks(o22))) : Ob.Obj}}(Bd.Def.opt(s, n, fd, sg, Bd.Scope.of(Bd.Def.names(d), ifs), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d)); \{}} : @kn2: Bd.Known -> {Bui.Out.obj(Bui.Known.out(kn2, s, d)) == Ob.Obj.of(Sl.Home.funs(Bp.Def.blocks(kn2, s, d))) : Ob.Obj}}(kn)

def none.some(-G: Type, -o: Ob.Obj, e: {None{} == Some{o} : Maybe<&2, Ob.Obj>}) -> G:
  K1.ff(G, (%e : {Maybe.is_some(&2, Ob.Obj, None{}) == Maybe.is_some(&2, Ob.Obj, _) : Bool}; {==}))

def part.same(m: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +kn: Bd.Known, +o: Ob.Obj, +ps: List<&2, Fs.Part>, e: {Sp.Def.obj(kn, s, m) == Some{o} : Maybe<&2, Ob.Obj>}) ->
  {Objs(Bp.Part.con(m, Nt.Home.def{s, k}, s, kn, ps)) == Con{Nu.Part{Nt.Home.def{s, k}, o}, Objs(ps)} : List<&2, Nu.Part>}:
  match m:
    case Some{+d}:
      %Equal.sym(Ob.Obj, o, Ob.Obj.of(Sl.Home.funs(Bp.Def.blocks(kn, s, d))), obj.blocks(kn, s, d, o, e)) : {Objs(Bp.Part.con(m, Nt.Home.def{s, k}, s, kn, ps)) == Con{Nu.Part{Nt.Home.def{s, k}, _}, Objs(ps)} : List<&2, Nu.Part>}
      {==}
    case None{}:
      none.some({Objs(Bp.Part.con(m, Nt.Home.def{s, k}, s, kn, ps)) == Con{Nu.Part{Nt.Home.def{s, k}, o}, Objs(ps)} : List<&2, Nu.Part>}, o, e)

# the parts of the homes are the parts that the walk links
def parts.same(qs: List<&2, H.Item>, +r: List<&2, Nt.Home>, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known, -ss: List<&2, Nt.Home>, h: S.Items.ok(qs, ss, g => Wb.Obj(Bd.Book{t, kn}, g))) ->
  {Objs(Bp.Homes.parts(Items.old(qs, r), t, kn)) == Wb.Items.parts(qs, Objs(Bp.Homes.parts(r, t, kn))) : List<&2, Nu.Part>}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (e, (_, (_, (_, o)))) = h
      %part.same(Nm.Trie.get(Bk.Def, k, t), s, k, kn, S.Seen.obj(v), Bp.Homes.parts(r, t, kn), e) : {Objs(Bp.Homes.parts(Items.old(rest, Con{Nt.Home.def{s, k}, r}), t, kn)) == Wb.Items.parts(rest, _) : List<&2, Nu.Part>}
      parts.same(rest, Con{Nt.Home.def{s, k}, r}, t, kn, ss, o)

# Each home once
# --------------

# r has none of the homes of qs
def Apart(qs: List<&2, H.Item>, -r: List<&2, Nt.Home>) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, _}, rest}:
      K1.P2(K1.No(Te2.has.def(r, s, k)), Apart(rest, r))

def apart.nil(qs: List<&2, H.Item>) -> Apart(qs, Nil{}):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{_, _, _}, +rest}:
      ({==}, apart.nil(rest))

def apart.con(qs: List<&2, H.Item>, +h: Nt.Home, +r: List<&2, Nt.Home>, n: {H.Items.find(qs, h) == None{} : Maybe<&2, Bui.Seen>}, d: Apart(qs, r)) -> Apart(qs, Con{h, r}):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (a, b) = d
      +t1: Nt.Home = Nt.Home.def{s, k}
      {\{Tuple: x => y => (By.bool(Nt.Home.is_eq(h, t1), a2 => @h2: K1.No(a2) -> K1.No(Bool.or(a2, Te2.has.def(r, s, k))), h2 => h2, h2 => a)(E.home.ne(t1, h, Nt.Home.is_eq(h, t1), {==}, x)), apart.con(rest, h, r, y, b)); \{}} : @n2: K1.P2(K1.No(Nt.Home.is_eq(t1, h)), {H.Items.find(rest, h) == None{} : Maybe<&2, Bui.Seen>}) -> Apart(Con{H.Item{s, k, v}, rest}, Con{h, r})}(E.none.ne(Nt.Home.is_eq(t1, h), v, H.Items.find(rest, h), n))

def once.old(qs: List<&2, H.Item>, +r: List<&2, Nt.Home>, o: E.Once(qs), d: Apart(qs, r), a: K1.Yes(Bp.Homes.are_once(r))) -> K1.Yes(Bp.Homes.are_once(Items.old(qs, r))):
  match qs:
    case Nil{}:
      a
    case Con{H.Item{+s, +k, _}, +rest}:
      (n, o2) = o
      (x, d2) = d
      once.old(rest, Con{Nt.Home.def{s, k}, r}, o2, apart.con(rest, Nt.Home.def{s, k}, r, n, d2), (%Equal.sym(Bool, Te2.has.def(r, s, k), False{}, x) : K1.Yes(Bool.and(Bool.not(_), Bp.Homes.are_once(r))); a))

# a home that hs names is there, or it has no object
def covers.get(hs: List<&2, Nt.Home>, +g: Nt.Home, -qs: List<&2, H.Item>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, c: S.Covers(hs, Nil{}, Nil{}, qs, obj), h: K1.Yes(Bp.Homes.has(hs, g))) -> K1.Yes(S.Done(g, qs, obj(g))):
  match hs:
    case Nil{}:
      K1.ff(K1.Yes(S.Done(g, qs, obj(g))), h)
    case Con{+x, +rest}:
      (a, b) = c
      By.bool.of(Nt.Home.is_eq(x, g), hit => @h2: K1.Yes(Bool.or(hit, Bp.Homes.has(rest, g))) -> K1.Yes(S.Done(g, qs, obj(g))), e => h2 => (%H.home.eq(x, g, e) : K1.Yes(S.Done(_, qs, obj(_))); a), e => h2 => covers.get(rest, g, qs, obj, b, h2))(h)

def old.keep(qs: List<&2, H.Item>, +r: List<&2, Nt.Home>, +g: Nt.Home, h: K1.Yes(Bp.Homes.has(r, g))) -> K1.Yes(Bp.Homes.has(Items.old(qs, r), g)):
  match qs:
    case Nil{}:
      h
    case Con{H.Item{+s, +k, _}, +rest}:
      old.keep(rest, Con{Nt.Home.def{s, k}, r}, g, Boo.or.r(Nt.Home.is_eq(Nt.Home.def{s, k}, g), Bp.Homes.has(r, g), h))

# a home that is there is one of the homes
def old.has(qs: List<&2, H.Item>, +r: List<&2, Nt.Home>, +g: Nt.Home, h: K1.Yes(Maybe.is_some(&2, Bui.Seen, H.Items.find(qs, g)))) -> K1.Yes(Bp.Homes.has(Items.old(qs, r), g)):
  match qs:
    case Nil{}:
      K1.ff(K1.Yes(Bp.Homes.has(r, g)), h)
    case Con{H.Item{+s, +k, +v}, +rest}:
      +t1: Nt.Home = Nt.Home.def{s, k}
      By.bool.of(Nt.Home.is_eq(t1, g), hit => @h2: K1.Yes(Maybe.is_some(&2, Bui.Seen, H.Items.find.if(hit, v, u => H.Items.find(rest, g)))) -> K1.Yes(Bp.Homes.has(Items.old(rest, Con{t1, r}), g)), e => h2 => old.keep(rest, Con{t1, r}, g, Boo.or.l(Nt.Home.is_eq(t1, g), Bp.Homes.has(r, g), e)), e => h2 => old.has(rest, Con{t1, r}, g, h2))(h)

# The program is closed
# ---------------------

# the parts of the items qs in the program of ds
def Parts(+qs: List<&2, H.Item>, +n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Fs.Part>:
  W.Parts.of(Items.old(qs, Nil{}), n, ds)

def The.obj(+n: Nat, +ds: List<&2, Bk.Def>, g: Nt.Home) -> Maybe<&2, Ob.Obj>:
  Wb.Obj(Bd.Book{Bd.Defs.of(ds), Bd.Known.of(n, ds)}, g)

# each home of gs that is a side of a def is one of hs
def Named.in(gs: List<&2, Nt.Home>, -hs: List<&2, Nt.Home>) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Nt.Home.def{s, k}, rest}:
      K1.P2(K1.Yes(Te2.has.def(hs, s, k)), Named.in(rest, hs))
    case Con{Nt.Home.rt{}, rest}:
      Named.in(rest, hs)

def within.of(gs: List<&2, Nt.Home>, +hs: List<&2, Nt.Home>, +qs: List<&2, H.Item>, +n: Nat, +ds: List<&2, Bk.Def>, m: Named.in(gs, hs), +c: S.Covers(hs, Nil{}, Nil{}, qs, g => The.obj(n, ds, g))) -> K1.Yes(Bp.Homes.within(gs, Bd.Defs.of(ds), Parts(qs, n, ds))):
  match gs:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      (a, b) = m
      +t1: Nt.Home = Nt.Home.def{s, k}
      K1.and.i(Bool.or(Bool.not(Bp.Home.is_known(t1, Bd.Defs.of(ds))), Fs.Parts.has(Parts(qs, n, ds), t1)), Bp.Homes.within(rest, Bd.Defs.of(ds), Parts(qs, n, ds)), By.maybe.of(Bk.Def, Te.get.of(k, ds), m2 => @d: K1.Yes(S.Done(t1, qs, Sp.Def.obj(Bd.Known.of(n, ds), s, m2))) -> K1.Yes(Bool.or(Bool.not(Maybe.is_some(&2, Bk.Def, m2)), Fs.Parts.has(Parts(qs, n, ds), t1))), +e => d => {==}, x => e => d => W.has.part(Items.old(qs, Nil{}), n, ds, s, k, x, e, old.has(qs, Nil{}, t1, By.bool(Maybe.is_some(&2, Bui.Seen, H.Items.find(qs, t1)), a2 => @h: K1.Yes(Bool.or(a2, False{})) -> K1.Yes(a2), h => {==}, h => h)(d))))(covers.get(hs, t1, qs, g => The.obj(n, ds, g), c, a)), within.of(rest, hs, qs, n, ds, b, c))
    case Con{Nt.Home.rt{}, +rest}:
      within.of(rest, hs, qs, n, ds, m, c)

# what the blocks of the home h name, their object names, but for h
def blocks.named(gs: List<&2, Nt.Home>, +h: Nt.Home, +bs: List<&2, Fl.Block>, +b: K1.Yes(B.Blocks.are_bare(bs)), +o: K1.Yes(Fs.Blocks.are_of(bs, h, 0n)), q: S.Sub(gs, Bp.Blocks.homes(bs))) -> Named.in(gs, Con{h, Ob.Obj.homes(Ob.Obj.of(Sl.Home.funs(bs)), Nil{})}):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      (x, y) = q
      +t1 = Sl.Home.funs(bs)
      (By.bool.of(Nt.Home.is_eq(h, Nt.Home.def{s, k}), own => K1.Yes(Bool.or(own, Bp.Homes.has(Ob.Obj.homes(Ob.Obj.of(t1), Nil{}), Nt.Home.def{s, k}))), +e => {==}, e => Wo.obj.homes(Ob.Obj.of(t1), s, k, Wo.funs.has(t1, Ob.Obj.empty(), s, k, Boo.or.l(Fun.Funs.has(t1, s, k), Wo.Obj.has(Ob.Obj.empty(), s, k), Jn.obj.has(bs, s, k, b, x)), Jn.home.apart(bs, h, 0n, s, k, o, e)))), blocks.named(rest, h, bs, b, o, y))
    case Con{Nt.Home.rt{}, +rest}:
      (_, y) = q
      blocks.named(rest, h, bs, b, o, y)

# the same for the blocks that start the program: rt has the functions of the runtime
def start.named(gs: List<&2, Nt.Home>, +rt: Ob.Obj, +bs: List<&2, Fl.Block>, +b: K1.Yes(B.Blocks.are_bare(bs)), +o: K1.Yes(Te3.are_of.rt(bs)), q: S.Sub(gs, Bp.Blocks.homes(bs))) -> Named.in(gs, Ob.Obj.homes(Lk.Runtime.with(rt, Sl.Home.funs(bs)), Nil{})):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      (x, y) = q
      +t1 = Sl.Home.funs(bs)
      (Wo.obj.homes(Lk.Runtime.with(rt, t1), s, k, (+o0 = Ob.Obj.funs(t1, rt); +o1 = Ob.Obj.add(Imp.Export.alloc(), o0); +o2 = Ob.Obj.add(Imp.Export.run(), o1); +o3 = Ob.Obj.add(Imp.Export.save(), o2); Wo.add.keeps(Imp.Export.load(), o3, s, k, Wo.add.keeps(Imp.Export.save(), o2, s, k, Wo.add.keeps(Imp.Export.run(), o1, s, k, Wo.add.keeps(Imp.Export.alloc(), o0, s, k, Wo.funs.has(t1, rt, s, k, Boo.or.l(Fun.Funs.has(t1, s, k), Wo.Obj.has(rt, s, k), Jn.obj.has(bs, s, k, b, x)), Jn.home.apart(bs, Nt.Home.rt{}, Fs.Prog.start(), s, k, o, {==})))))))), start.named(rest, rt, bs, b, o, y))
    case Con{Nt.Home.rt{}, +rest}:
      (_, y) = q
      start.named(rest, rt, bs, b, o, y)

# the blocks bs name only homes that the program has. hs: what their object names
def blocks.within(+bs: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +qs: List<&2, H.Item>, +n: Nat, +ds: List<&2, Bk.Def>, m: Named.in(Bp.Blocks.homes(bs), hs), c: S.Covers(hs, Nil{}, Nil{}, qs, g => The.obj(n, ds, g))) -> K1.Yes(Hm.Blocks.in(bs, Bd.Defs.of(ds), Parts(qs, n, ds))):
  %Hm.blocks.in(bs, Bd.Defs.of(ds), Parts(qs, n, ds)) : K1.Yes(_)
  within.of(Bp.Blocks.homes(bs), hs, qs, n, ds, m, c)

def in.app(xs: List<&2, Fl.Block>, +ys: List<&2, Fl.Block>, +t: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +a: K1.Yes(Hm.Blocks.in(xs, t, ps)), b: K1.Yes(Hm.Blocks.in(ys, t, ps))) -> K1.Yes(Hm.Blocks.in(Te.append.of2(xs, ys), t, ps)):
  match xs:
    case Nil{}:
      b
    case Con{Fl.Block{_, _, _, +c}, +rest}:
      K1.and.i(Hm.Code.in(c, t, ps), Hm.Blocks.in(Te.append.of2(rest, ys), t, ps), K1.and.l(Hm.Code.in(c, t, ps), Hm.Blocks.in(rest, t, ps), a), in.app(rest, ys, t, ps, K1.and.r(Hm.Code.in(c, t, ps), Hm.Blocks.in(rest, t, ps), a), b))

# the items ms are some of qs
def There(ms: List<&2, H.Item>, -qs: List<&2, H.Item>) -> Data:
  match ms:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, _}, rest}:
      K1.P2(K1.Yes(Maybe.is_some(&2, Bui.Seen, H.Items.find(qs, Nt.Home.def{s, k}))), There(rest, qs))

def there.weak(ms: List<&2, H.Item>, +t: Nt.Side, +j: List<&2, Word(8n)>, +w: Bui.Seen, +qs: List<&2, H.Item>, h: There(ms, qs)) -> There(ms, Con{H.Item{t, j, w}, qs}):
  match ms:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, _}, +rest}:
      (a, b) = h
      (By.bool(Te4.is_eq.def(t, j, s, k), hit => K1.Yes(Maybe.is_some(&2, Bui.Seen, H.Items.find.if(hit, w, u => H.Items.find(qs, Nt.Home.def{s, k})))), {==}, a), there.weak(rest, t, j, w, qs, b))

def there.refl(qs: List<&2, H.Item>) -> There(qs, qs):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      ((%Equal.sym(Bool, Te2.is_eq.def(s, k), True{}, H.home.refl(Nt.Home.def{s, k})) : K1.Yes(Maybe.is_some(&2, Bui.Seen, H.Items.find.if(_, v, u => H.Items.find(rest, Nt.Home.def{s, k})))); {==}), there.weak(rest, s, k, v, rest, there.refl(rest)))

# the parts of the items ms, before those of r
def items.in(ms: List<&2, H.Item>, +r: List<&2, Nt.Home>, +qs: List<&2, H.Item>, +n: Nat, +ds: List<&2, Bk.Def>, -ss: List<&2, Nt.Home>, h: S.Items.ok(ms, ss, g => The.obj(n, ds, g)), c: S.Closed(ms, Nil{}, Nil{}, qs, g => The.obj(n, ds, g)), t: There(ms, qs),
  +a: K1.Yes(Hm.Blocks.in(W.blocks.of(r, n, ds), Bd.Defs.of(ds), Parts(qs, n, ds)))) -> K1.Yes(Hm.Blocks.in(Fs.Parts.blocks(W.Parts.of(Items.old(ms, r), n, ds)), Bd.Defs.of(ds), Parts(qs, n, ds))):
  match ms:
    case Nil{}:
      a
    case Con{H.Item{+s, +k, +v}, +rest}:
      (e, (_, (_, (_, o)))) = h
      (c1, c2) = c
      (t1, t2) = t
      +t4 = Bd.Known.of(n, ds)
      +t3: Nt.Home = Nt.Home.def{s, k}
      items.in(rest, Con{t3, r}, qs, n, ds, ss, o, c2, t2, By.maybe.of(Bk.Def, Te.get.of(k, ds), m => @e2: {Sp.Def.obj(t4, s, m) == Some{S.Seen.obj(v)} : Maybe<&2, Ob.Obj>} -> K1.Yes(Hm.Blocks.in(Fs.Parts.blocks(Bp.Part.con(m, t3, s, t4, W.Parts.of(r, n, ds))), Bd.Defs.of(ds), Parts(qs, n, ds))), +g2 => e2 => a, +d => +g2 => e2 => (+bs = Bp.Def.blocks(t4, s, d); +b = {(%g2 : K1.Yes(B.Blocks.are_bare(W.Side.blocks(_, s, t4))); Ba.home.bare(t3, n, ds)) : K1.Yes(B.Blocks.are_bare(bs))}; +w = {(%g2 : K1.Yes(Fs.Blocks.are_of(W.Side.blocks(_, s, t4), t3, 0n)); W.home.named(t3, n, ds)) : K1.Yes(Fs.Blocks.are_of(bs, t3, 0n))}; in.app(bs, W.blocks.of(r, n, ds), Bd.Defs.of(ds), Parts(qs, n, ds), blocks.within(bs, Con{t3, Ob.Obj.homes(Ob.Obj.of(Sl.Home.funs(bs)), Nil{})}, qs, n, ds, blocks.named(Bp.Blocks.homes(bs), t3, bs, b, w, S.sub.refl(Bp.Blocks.homes(bs))), (Boo.or.l(Maybe.is_some(&2, Bui.Seen, H.Items.find(qs, t3)), Bool.not(Maybe.is_some(&2, Ob.Obj, The.obj(n, ds, t3))), t1), (%obj.blocks(t4, s, d, S.Seen.obj(v), e2) : S.Covers(Ob.Obj.homes(_, Nil{}), Nil{}, Nil{}, qs, x => The.obj(n, ds, x)); c1))), a)))(e))

# the homes that start the walk: those of the runtime, with the functions that start the program
def Start.homes(+rt: Ob.Obj, +kn: Bd.Known) -> List<&2, Nt.Home>:
  Ob.Obj.homes(Lk.Runtime.with(rt, Sl.Home.funs(Bp.Start.blocks(kn))), Nil{})

# The module
# ----------

def start.same(kn: Bd.Known) -> {Bd.Start.funs(kn) == Sl.Home.funs(Bp.Start.blocks(kn)) : List<&2, Nt.Fun>}:
  match kn:
    case Bd.Known{+n, +sg, +ifs, +fd}:
      Sf.funs.is(kn, Bd.Scope.infos(Bd.Scope.of([Pg.Program.name.main()], ifs)))

# w is the module of the program of the book ds with some homes. rt: the object of the runtime
def Module.from(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, hs => Sigma<&2, &2, Bp.Homes.are_ok(n, ds, hs), _ =>
    {Lk.Linked.module(Nu.Parts.linked(Lk.Runtime.with(rt, Te4.funs.blocks(n, ds)), Ls.Parts.objs(Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(n, ds)))))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}>>

def walk.facts(w: Bui.Walk<Bd.Book>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, -I: Bd.Book -> List<&2, H.Item> -> Data, -qs: List<&2, H.Item>, h: O.Ended(Bd.Book, w, ss, obj, I, qs)) -> O.Facts(qs, ss, obj):
  match w:
    case Bui.Walk{_, _, _, _, _}:
      (_, (_, (_, (_, f)))) = h
      f

def facts.items(+qs: List<&2, H.Item>, +ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, f: O.Facts(qs, ss, obj)) -> S.Items.ok(qs, ss, obj):
  (io, _) = f
  io

# a walk k of the book ds that starts with the homes of rt, and the module w of what it links
def module.from(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, +k: Bui.Walk<Bd.Book>, h: O.Walked(Bd.Book, k, Start.homes(rt, Bd.Known.of(n, ds)), g => The.obj(n, ds, g), y => q => {y == Bd.Book{Bd.Defs.of(ds), Bd.Known.of(n, ds)} : Bd.Book}),
  e: {Lk.Linked.module(Bui.Walk.linked(k, Lk.Runtime.with(rt, Te4.funs.blocks(n, ds)))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Module.from(rt, n, ds, w):
  (+qs, +x) = h
  -t5 = Lk.Runtime.with(rt, Te4.funs.blocks(n, ds))
  +t3 = Items.old(qs, Nil{})
  +t2 = Bd.Defs.of(ds)
  +t1 = Bd.Known.of(n, ds)
  +t4 = Start.homes(rt, t1)
  +f = {walk.facts(k, t4, g => The.obj(n, ds, g), y => q => {y == Bd.Book{t2, t1} : Bd.Book}, qs, x) : O.Facts(qs, t4, g => The.obj(n, ds, g))}
  (t3, ({\{Tuple: +io => \{Tuple: cs => cl => (+kn = t1; +st = Bp.Start.blocks(kn); +ps = Parts(qs, n, ds); +bs = Te3.append.of2(st, ps); K1.and.i(Bp.Homes.are_once(t3), Bp.Prog.is_closed(Bp.Book.prog(n, ds, t3), t2), once.old(qs, Nil{}, E.ok.once(qs, Start.homes(rt, kn), g2 => The.obj(n, ds, g2), io), apart.nil(qs), {==}), (%Equal.sym(Bool, Bp.Homes.within(Bp.Blocks.homes(bs), t2, ps), Hm.Blocks.in(bs, t2, ps), Hm.blocks.in(bs, t2, ps)) : K1.Yes(_); in.app(st, Fs.Parts.blocks(ps), t2, ps, blocks.within(st, Start.homes(rt, kn), qs, n, ds, start.named(Bp.Blocks.homes(st), rt, st, Ba.start.bare(n, ds), W.start.names(Nm.Trie.get(Nv.Sig, W.Main(), Nv.Sigs.of(ds)), W.Start.infos(ds)), S.sub.refl(Bp.Blocks.homes(st))), cs), items.in(qs, Nil{}, qs, n, ds, Start.homes(rt, kn), io, cl, there.refl(qs), {==}))))); \{}}; \{}} : @f2: O.Facts(qs, t4, g3 => The.obj(n, ds, g3)) -> Bp.Homes.are_ok(n, ds, t3)}(f),
    (%{(+kn2 = t1; +r2 = Lk.Runtime.with(rt, Sl.Home.funs(Bp.Start.blocks(kn2))); %Equal.sym(List<&2, Nu.Part>, Ls.Parts.objs(Ss.Parts.native(Bp.Homes.parts(t3, t2, kn2))), Wb.Items.parts(qs, Nil{}), parts.same(qs, Nil{}, t2, kn2, Start.homes(rt, kn2), facts.items(qs, t4, g => The.obj(n, ds, g), f))) : {Bui.Walk.linked(k, r2) == Nu.Parts.linked(r2, _) : Lk.Linked}; Wb.linked.same(k, r2, qs, Start.homes(rt, kn2), g4 => The.obj(n, ds, g4), y2 => q2 => {y2 == Bd.Book{t2, kn2} : Bd.Book}, x)) : {Bui.Walk.linked(k, t5) == Nu.Parts.linked(t5, Ls.Parts.objs(Ss.Parts.native(Bp.Homes.parts(t3, t2, t1)))) : Lk.Linked}} : {Lk.Linked.module(_) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; e)))

# the module of a source is that of its program
def source.module(+c: Rup.Source) -> {Lk.Linked.module(Ls.Source.linked(c)) == Ls.Source.module(c) : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

def source.linked(+rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>, +ps: List<&2, Nt.Part>) -> {Nu.Parts.linked(Lk.Runtime.with(Ob.Obj.of(rs), ss), Ls.Parts.objs(ps)) == Ls.Source.linked(Rup.Source{rs, ss, ps}) : Lk.Linked}:
  Wb.linked.eq(Nu.Parts.linked(Lk.Runtime.with(Ob.Obj.of(rs), ss), Ls.Parts.objs(ps)), Ls.Source.linked(Rup.Source{rs, ss, ps}), ({==}, ({==}, ({==}, ({==}, {==})))))

# what the walk of the book links
def book.same(+rt: Ob.Obj, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known) ->
  {Bui.Book.module(rt, t, kn) == Lk.Linked.module(Bui.Walk.linked(Bui.Program.walk(~Bd.Book, ~Bui.Book.get, t, Ob.Obj.homes(Lk.Runtime.with(rt, Bd.Start.funs(kn)), Nil{}), Bd.Book{t, kn}), Lk.Runtime.with(rt, Bd.Start.funs(kn)))) : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

# the law, for a module of Module.from
def from.law(+n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, h: Module.from(Ob.Obj.of(Rt.Runtime.funs()), n, ds, w)) -> Bup.Module.of(n, ds, w):
  (+hs, (ok, e)) = h
  +t1 = Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(n, ds)))
  +fs = Te4.funs.blocks(n, ds)
  +ps = t1
  (hs, (ok, (%So.source.same(Rup.Source{Rt.Runtime.funs(), Te4.funs.blocks(n, ds), t1}, Ss.Prog.source(Bp.Book.prog(n, ds, hs)), ({==}, ({==}, {==}))) : {Ls.Source.module(_) == Some{w} : Maybe<&2, List<&2, Word(8n)>>};
    (%source.module(Rup.Source{Rt.Runtime.funs(), fs, ps}) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>};
      (%source.linked(Rt.Runtime.funs(), fs, ps) : {Lk.Linked.module(_) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; e)))))

def homes.is(+rt: Ob.Obj, +kn: Bd.Known) -> {Ob.Obj.homes(Lk.Runtime.with(rt, Sl.Home.funs(Bp.Start.blocks(kn))), Nil{}) == Start.homes(rt, kn) : List<&2, Nt.Home>}:
  {==}

def obj.is(+n: Nat, +ds: List<&2, Bk.Def>) -> {(g => Wb.Obj(Bd.Book{Bd.Defs.of(ds), Bd.Known.of(n, ds)}, g)) == (g => The.obj(n, ds, g)) : @g: Nt.Home -> Maybe<&2, Ob.Obj>}:
  {==}

# a module of the book. rt: the object of the runtime, which Bend must not evaluate
def book.from(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, e: {Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(n, ds)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Module.from(rt, n, ds, w):
  +t2 = Bd.Defs.of(ds)
  +t1 = Bd.Known.of(n, ds)
  +t3 = Bui.Program.walk(~Bd.Book, ~Bui.Book.get, t2, Start.homes(rt, t1), Bd.Book{t2, t1})
  module.from(rt, n, ds, w, t3,
    (%obj.is(n, ds) : O.Walked(Bd.Book, t3, Start.homes(rt, t1), g => _(g), y => q => {y == Bd.Book{t2, t1} : Bd.Book});
      Wb.defs.walk(t2, t1, Start.homes(rt, t1))),
    (%homes.is(rt, t1) : {Lk.Linked.module(Bui.Walk.linked(Bui.Program.walk(~Bd.Book, ~Bui.Book.get, t2, _, Bd.Book{t2, t1}), Lk.Runtime.with(rt, Te4.funs.blocks(n, ds)))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>};
      %start.same(t1) : {Lk.Linked.module(Bui.Walk.linked(Bui.Program.walk(~Bd.Book, ~Bui.Book.get, t2, Ob.Obj.homes(Lk.Runtime.with(rt, _), Nil{}), Bd.Book{t2, t1}), Lk.Runtime.with(rt, _))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>};
      %book.same(rt, t2, t1) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; e))

# LAW
def Bup.module.prog(n, ds, w, e):
  from.law(n, ds, w, book.from(Ob.Obj.of(Rt.Runtime.funs()), n, ds, w, e))
