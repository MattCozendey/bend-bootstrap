# Build: the module of a book is the module of its program
# ========================================================
#
# The homes of the walk are there once, and the program of these homes is closed: a home
# that a block names is one that its object names (walk_sel.bend, walk_obj.bend), and the
# walk went to it, or it has no def.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Compiler/Drive/impl.bend as Dr
import ../../../../Compiler/Drive/proofs/prog_homes.bend as Hm
import ../../../../Compiler/Drive/proofs/prog_whole.bend as W
import ../../../../Compiler/Drive/proofs/prog_bare.bend as Ba
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../../Compiler/Select/proofs/source.bend as So
import ../../Object/impl.bend as Ob
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../../Link/spec.bend as Ls
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/proofs/start_funs.bend as Sf
import ../spec.bend as Sp
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Build/proofs/kit.bend as K
import ./walk_homes.bend as H
import ./walk_step.bend as S
import ./walk_ends.bend as E
import ./walk_ok.bend as O
import ../../../../Compiler/Build/proofs/walk_bare.bend as B
import ./walk_obj.bend as Wo
import ../../../../Compiler/Build/proofs/join_names.bend as Jn
import ./walk_book.bend as Wb
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Shared/proofs/bools.bend as Boo
import ../impl.bend as Bui
import ../program.bend as Bup
import ../../../../Compiler/Build/proofs/fun_names.bend as Fun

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

def opt.blocks(o: Dr.Opt, -ks: List<&2, List<&2, Word(8n)>>) -> {Bui.Out.obj(Bui.Out.of(o, ks)) == Ob.Obj.of(Sl.Home.funs(Bp.Opt.blocks(o))) : Ob.Obj}:
  match o:
    case Dr.Opt{_, _}:
      {==}

def out.blocks(kn: Bd.Known, +s: Nt.Side, +d: Bk.Def) -> {Bui.Out.obj(Bui.Known.out(kn, s, d)) == Ob.Obj.of(Sl.Home.funs(Bp.Def.blocks(kn, s, d))) : Ob.Obj}:
  match kn:
    case Bd.Known{+n, +sg, +ifs, +fd}:
      opt.blocks(Bd.Def.opt(s, n, fd, sg, Bd.Scope.of(Bd.Def.names(d), ifs), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d), Bd.Scope.names(Bd.Scope.of(Bd.Def.names(d), ifs)))

def obj.or(m: Maybe<&2, Ob.Obj>, d: Ob.Obj) -> Ob.Obj:
  match m:
    case Some{o}:
      o
    case None{}:
      d

# the object o of a home is made of the blocks of its def
def obj.blocks(+kn: Bd.Known, +s: Nt.Side, +d: Bk.Def, +o: Ob.Obj, e: {Sp.Def.obj(kn, s, Some{d}) == Some{o} : Maybe<&2, Ob.Obj>}) -> {o == Ob.Obj.of(Sl.Home.funs(Bp.Def.blocks(kn, s, d))) : Ob.Obj}:
  Equal.trans(Ob.Obj, o, Bui.Out.obj(Bui.Known.out(kn, s, d)), Ob.Obj.of(Sl.Home.funs(Bp.Def.blocks(kn, s, d))),
    Equal.sym(Ob.Obj, Bui.Out.obj(Bui.Known.out(kn, s, d)), o, Equal.cong(Maybe<&2, Ob.Obj>, Ob.Obj, m => obj.or(m, o), Some{Bui.Out.obj(Bui.Known.out(kn, s, d))}, Some{o}, e)), out.blocks(kn, s, d))

def none.some(-G: Type, -o: Ob.Obj, e: {None{} == Some{o} : Maybe<&2, Ob.Obj>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, Ob.Obj>, Bool, m => Maybe.is_some(&2, Ob.Obj, m), None{}, Some{o}, e))

def part.same(m: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +kn: Bd.Known, +o: Ob.Obj, +ps: List<&2, Fs.Part>, e: {Sp.Def.obj(kn, s, m) == Some{o} : Maybe<&2, Ob.Obj>}) ->
  {Objs(Bp.Part.con(m, Nt.Home.def{s, k}, s, kn, ps)) == Con{Nu.Part{Nt.Home.def{s, k}, o}, Objs(ps)} : List<&2, Nu.Part>}:
  match m:
    case Some{+d}:
      %Equal.sym(Ob.Obj, o, Ob.Obj.of(Sl.Home.funs(Bp.Def.blocks(kn, s, d))), obj.blocks(kn, s, d, o, e)) : {Objs(Bp.Part.con(Some{d}, Nt.Home.def{s, k}, s, kn, ps)) == Con{Nu.Part{Nt.Home.def{s, k}, _}, Objs(ps)} : List<&2, Nu.Part>}
      {==}
    case None{}:
      none.some({Objs(Bp.Part.con(None{}, Nt.Home.def{s, k}, s, kn, ps)) == Con{Nu.Part{Nt.Home.def{s, k}, o}, Objs(ps)} : List<&2, Nu.Part>}, o, e)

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
      K.P2({Bp.Homes.has(r, Nt.Home.def{s, k}) == False{} : Bool}, Apart(rest, r))

def apart.nil(qs: List<&2, H.Item>) -> Apart(qs, Nil{}):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{_, _, _}, +rest}:
      ({==}, apart.nil(rest))

def or.no(a: Bool, -b: Bool, h: {a == False{} : Bool}, g: {b == False{} : Bool}) -> {Bool.or(a, b) == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      g

def apart.if(+s: Nt.Side, +k: List<&2, Word(8n)>, -v: Bui.Seen, +rest: List<&2, H.Item>, +h: Nt.Home, +r: List<&2, Nt.Home>, n: K.P2({Nt.Home.is_eq(Nt.Home.def{s, k}, h) == False{} : Bool}, {H.Items.find(rest, h) == None{} : Maybe<&2, Bui.Seen>}), a: {Bp.Homes.has(r, Nt.Home.def{s, k}) == False{} : Bool},
  f: @c: {H.Items.find(rest, h) == None{} : Maybe<&2, Bui.Seen>} -> Apart(rest, Con{h, r})) -> Apart(Con{H.Item{s, k, v}, rest}, Con{h, r}):
  (x, y) = n
  (or.no(Nt.Home.is_eq(h, Nt.Home.def{s, k}), Bp.Homes.has(r, Nt.Home.def{s, k}), E.home.ne(Nt.Home.def{s, k}, h, Nt.Home.is_eq(h, Nt.Home.def{s, k}), {==}, x), a), f(y))

def apart.con(qs: List<&2, H.Item>, +h: Nt.Home, +r: List<&2, Nt.Home>, n: {H.Items.find(qs, h) == None{} : Maybe<&2, Bui.Seen>}, d: Apart(qs, r)) -> Apart(qs, Con{h, r}):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (a, b) = d
      apart.if(s, k, v, rest, h, r, E.none.ne(Nt.Home.is_eq(Nt.Home.def{s, k}, h), v, H.Items.find(rest, h), n), a, c => apart.con(rest, h, r, c, b))

def once.old(qs: List<&2, H.Item>, +r: List<&2, Nt.Home>, o: E.Once(qs), d: Apart(qs, r), a: Boo.True(Bp.Homes.are_once(r))) -> Boo.True(Bp.Homes.are_once(Items.old(qs, r))):
  match qs:
    case Nil{}:
      a
    case Con{H.Item{+s, +k, +v}, +rest}:
      (n, o2) = o
      (x, d2) = d
      once.old(rest, Con{Nt.Home.def{s, k}, r}, o2, apart.con(rest, Nt.Home.def{s, k}, r, n, d2), (%Equal.sym(Bool, Bp.Homes.has(r, Nt.Home.def{s, k}), False{}, x) : Boo.True(Bool.and(Bool.not(_), Bp.Homes.are_once(r))); a))

# Where the walk went
# -------------------

def covers.if(hit: Bool, +x: Nt.Home, +g: Nt.Home, -r: Bool, -qs: List<&2, H.Item>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, e: {Nt.Home.is_eq(x, g) == hit : Bool}, c: Boo.True(S.Done(x, qs, obj(x))), h: Boo.True(Bool.or(hit, r)), f: @q: Boo.True(r) -> Boo.True(S.Done(g, qs, obj(g)))) -> Boo.True(S.Done(g, qs, obj(g))):
  match hit:
    case True{}:
      %H.home.eq(x, g, e) : Boo.True(S.Done(_, qs, obj(_)))
      c
    case False{}:
      f(h)

# a home that hs names is there, or it has no object
def covers.get(hs: List<&2, Nt.Home>, +g: Nt.Home, -qs: List<&2, H.Item>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, c: S.Covers(hs, Nil{}, Nil{}, qs, obj), h: Boo.True(Bp.Homes.has(hs, g))) -> Boo.True(S.Done(g, qs, obj(g))):
  match hs:
    case Nil{}:
      K.ff(Boo.True(S.Done(g, qs, obj(g))), h)
    case Con{+x, +rest}:
      (a, b) = c
      covers.if(Nt.Home.is_eq(x, g), x, g, Bp.Homes.has(rest, g), qs, obj, {==}, a, h, q => covers.get(rest, g, qs, obj, b, q))

def old.keep(qs: List<&2, H.Item>, +r: List<&2, Nt.Home>, +g: Nt.Home, h: Boo.True(Bp.Homes.has(r, g))) -> Boo.True(Bp.Homes.has(Items.old(qs, r), g)):
  match qs:
    case Nil{}:
      h
    case Con{H.Item{+s, +k, _}, +rest}:
      old.keep(rest, Con{Nt.Home.def{s, k}, r}, g, Boo.or.r(Nt.Home.is_eq(Nt.Home.def{s, k}, g), Bp.Homes.has(r, g), h))

def old.if(hit: Bool, +s: Nt.Side, +k: List<&2, Word(8n)>, -v: Bui.Seen, +rest: List<&2, H.Item>, +r: List<&2, Nt.Home>, +g: Nt.Home, -m: Maybe<&2, Bui.Seen>, e: {Nt.Home.is_eq(Nt.Home.def{s, k}, g) == hit : Bool}, h: Boo.True(Maybe.is_some(&2, Bui.Seen, H.Items.find.if(hit, v, u => m))),
  f: @q: Boo.True(Maybe.is_some(&2, Bui.Seen, m)) -> Boo.True(Bp.Homes.has(Items.old(rest, Con{Nt.Home.def{s, k}, r}), g))) -> Boo.True(Bp.Homes.has(Items.old(rest, Con{Nt.Home.def{s, k}, r}), g)):
  match hit:
    case True{}:
      old.keep(rest, Con{Nt.Home.def{s, k}, r}, g, Boo.or.l(Nt.Home.is_eq(Nt.Home.def{s, k}, g), Bp.Homes.has(r, g), e))
    case False{}:
      f(h)

# a home that is there is one of the homes
def old.has(qs: List<&2, H.Item>, +r: List<&2, Nt.Home>, +g: Nt.Home, h: Boo.True(Maybe.is_some(&2, Bui.Seen, H.Items.find(qs, g)))) -> Boo.True(Bp.Homes.has(Items.old(qs, r), g)):
  match qs:
    case Nil{}:
      K.ff(Boo.True(Bp.Homes.has(r, g)), h)
    case Con{H.Item{+s, +k, +v}, +rest}:
      old.if(Nt.Home.is_eq(Nt.Home.def{s, k}, g), s, k, v, rest, r, g, H.Items.find(rest, g), {==}, h, q => old.has(rest, Con{Nt.Home.def{s, k}, r}, g, q))

# The program is closed
# ---------------------

# the parts of the items qs in the program of ds
def Parts(+qs: List<&2, H.Item>, +n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Fs.Part>:
  W.Parts.of(Items.old(qs, Nil{}), n, ds)

def The.obj(+n: Nat, +ds: List<&2, Bk.Def>, g: Nt.Home) -> Maybe<&2, Ob.Obj>:
  Wb.Obj(Bd.Book{Bd.Defs.of(ds), Bd.Known.of(n, ds)}, g)

def or.f(a: Bool, h: Boo.True(Bool.or(a, False{}))) -> Boo.True(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

# a home that has a def, and that the walk had to go to, has a part
def known.part(m: Maybe<&2, Bk.Def>, +qs: List<&2, H.Item>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}, d: Boo.True(S.Done(Nt.Home.def{s, k}, qs, Sp.Def.obj(Bd.Known.of(n, ds), s, m)))) ->
  Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, Bk.Def, m)), Fs.Parts.has(Parts(qs, n, ds), Nt.Home.def{s, k}))):
  match m:
    case Some{+x}:
      W.has.part(Items.old(qs, Nil{}), n, ds, s, k, x, e, old.has(qs, Nil{}, Nt.Home.def{s, k}, or.f(Maybe.is_some(&2, Bui.Seen, H.Items.find(qs, Nt.Home.def{s, k})), d)))
    case None{}:
      {==}

# each home of gs that is a side of a def is one of hs
def Named.in(gs: List<&2, Nt.Home>, -hs: List<&2, Nt.Home>) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Nt.Home.def{s, k}, rest}:
      K.P2(Boo.True(Bp.Homes.has(hs, Nt.Home.def{s, k})), Named.in(rest, hs))
    case Con{Nt.Home.rt{}, rest}:
      Named.in(rest, hs)

def within.of(gs: List<&2, Nt.Home>, +hs: List<&2, Nt.Home>, +qs: List<&2, H.Item>, +n: Nat, +ds: List<&2, Bk.Def>, m: Named.in(gs, hs), +c: S.Covers(hs, Nil{}, Nil{}, qs, g => The.obj(n, ds, g))) -> Boo.True(Bp.Homes.within(gs, Bd.Defs.of(ds), Parts(qs, n, ds))):
  match gs:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      (a, b) = m
      Boo.and.i(Bool.or(Bool.not(Bp.Home.is_known(Nt.Home.def{s, k}, Bd.Defs.of(ds))), Fs.Parts.has(Parts(qs, n, ds), Nt.Home.def{s, k})), Bp.Homes.within(rest, Bd.Defs.of(ds), Parts(qs, n, ds)),
        known.part(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), qs, n, ds, s, k, {==}, covers.get(hs, Nt.Home.def{s, k}, qs, g => The.obj(n, ds, g), c, a)), within.of(rest, hs, qs, n, ds, b, c))
    case Con{Nt.Home.rt{}, +rest}:
      within.of(rest, hs, qs, n, ds, m, c)

def named.if(own: Bool, +h: Nt.Home, +bs: List<&2, Fl.Block>, +s: Nt.Side, +k: List<&2, Word(8n)>, +o: Boo.True(Fs.Blocks.are_of(bs, h, 0n)), +e: {Nt.Home.is_eq(h, Nt.Home.def{s, k}) == own : Bool}, x: Boo.True(Fun.Funs.has(Sl.Home.funs(bs), s, k))) -> Boo.True(Bool.or(own, Bp.Homes.has(Ob.Obj.homes(Ob.Obj.of(Sl.Home.funs(bs)), Nil{}), Nt.Home.def{s, k}))):
  match own:
    case True{}:
      {==}
    case False{}:
      Wo.obj.homes(Ob.Obj.of(Sl.Home.funs(bs)), s, k, Wo.funs.has(Sl.Home.funs(bs), Ob.Obj.empty(), s, k, Boo.or.l(Fun.Funs.has(Sl.Home.funs(bs), s, k), Wo.Obj.has(Ob.Obj.empty(), s, k), x), Jn.home.apart(bs, h, 0n, s, k, o, e)))

# what the blocks of the home h name, their object names, but for h
def blocks.named(gs: List<&2, Nt.Home>, +h: Nt.Home, +bs: List<&2, Fl.Block>, +b: Boo.True(B.Blocks.are_bare(bs)), +o: Boo.True(Fs.Blocks.are_of(bs, h, 0n)), q: S.Sub(gs, Bp.Blocks.homes(bs))) -> Named.in(gs, Con{h, Ob.Obj.homes(Ob.Obj.of(Sl.Home.funs(bs)), Nil{})}):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      (x, y) = q
      (named.if(Nt.Home.is_eq(h, Nt.Home.def{s, k}), h, bs, s, k, o, {==}, Jn.obj.has(bs, s, k, b, x)), blocks.named(rest, h, bs, b, o, y))
    case Con{Nt.Home.rt{}, +rest}:
      (_, y) = q
      blocks.named(rest, h, bs, b, o, y)

# the same for the blocks that start the program: rt has the functions of the runtime
def start.named(gs: List<&2, Nt.Home>, +rt: Ob.Obj, +bs: List<&2, Fl.Block>, +b: Boo.True(B.Blocks.are_bare(bs)), +o: Boo.True(Fs.Blocks.are_of(bs, Nt.Home.rt{}, Fs.Prog.start())), q: S.Sub(gs, Bp.Blocks.homes(bs))) -> Named.in(gs, Ob.Obj.homes(Lk.Runtime.with(rt, Sl.Home.funs(bs)), Nil{})):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      (x, y) = q
      (Wo.obj.homes(Lk.Runtime.with(rt, Sl.Home.funs(bs)), s, k, Wo.with.start(rt, Sl.Home.funs(bs), s, k, Jn.obj.has(bs, s, k, b, x), Jn.home.apart(bs, Nt.Home.rt{}, Fs.Prog.start(), s, k, o, {==}))), start.named(rest, rt, bs, b, o, y))
    case Con{Nt.Home.rt{}, +rest}:
      (_, y) = q
      start.named(rest, rt, bs, b, o, y)

# the blocks bs name only homes that the program has. hs: what their object names
def blocks.within(+bs: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +qs: List<&2, H.Item>, +n: Nat, +ds: List<&2, Bk.Def>, m: Named.in(Bp.Blocks.homes(bs), hs), c: S.Covers(hs, Nil{}, Nil{}, qs, g => The.obj(n, ds, g))) -> Boo.True(Hm.Blocks.in(bs, Bd.Defs.of(ds), Parts(qs, n, ds))):
  %Hm.blocks.in(bs, Bd.Defs.of(ds), Parts(qs, n, ds)) : Boo.True(_)
  within.of(Bp.Blocks.homes(bs), hs, qs, n, ds, m, c)

def and.assoc(a: Bool, -b: Bool, -c: Bool, h: Boo.True(Bool.and(Bool.and(a, b), c))) -> Boo.True(Bool.and(a, Bool.and(b, c))):
  match a:
    case True{}:
      h
    case False{}:
      h

def in.app(xs: List<&2, Fl.Block>, +ys: List<&2, Fl.Block>, +t: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +a: Boo.True(Hm.Blocks.in(xs, t, ps)), b: Boo.True(Hm.Blocks.in(ys, t, ps))) -> Boo.True(Hm.Blocks.in(List.append(&2, Fl.Block, xs, ys), t, ps)):
  match xs:
    case Nil{}:
      b
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      Boo.and.i(Hm.Code.in(c, t, ps), Hm.Blocks.in(List.append(&2, Fl.Block, rest, ys), t, ps), K.and.l(Hm.Code.in(c, t, ps), Hm.Blocks.in(rest, t, ps), a), in.app(rest, ys, t, ps, K.and.r(Hm.Code.in(c, t, ps), Hm.Blocks.in(rest, t, ps), a), b))

# the items ms are some of qs
def There(ms: List<&2, H.Item>, -qs: List<&2, H.Item>) -> Data:
  match ms:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, _}, rest}:
      K.P2(Boo.True(Maybe.is_some(&2, Bui.Seen, H.Items.find(qs, Nt.Home.def{s, k}))), There(rest, qs))

def find.if(hit: Bool, +v: Bui.Seen, -m: Maybe<&2, Bui.Seen>, h: Boo.True(Maybe.is_some(&2, Bui.Seen, m))) -> Boo.True(Maybe.is_some(&2, Bui.Seen, H.Items.find.if(hit, v, u => m))):
  match hit:
    case True{}:
      {==}
    case False{}:
      h

def there.weak(ms: List<&2, H.Item>, +t: Nt.Side, +j: List<&2, Word(8n)>, +w: Bui.Seen, +qs: List<&2, H.Item>, h: There(ms, qs)) -> There(ms, Con{H.Item{t, j, w}, qs}):
  match ms:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, _}, +rest}:
      (a, b) = h
      (find.if(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), w, H.Items.find(qs, Nt.Home.def{s, k}), a), there.weak(rest, t, j, w, qs, b))

def there.refl(qs: List<&2, H.Item>) -> There(qs, qs):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      ((%Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{s, k}), True{}, H.home.refl(Nt.Home.def{s, k})) : Boo.True(Maybe.is_some(&2, Bui.Seen, H.Items.find.if(_, v, u => H.Items.find(rest, Nt.Home.def{s, k})))); {==}), there.weak(rest, s, k, v, rest, there.refl(rest)))

# the part of one item, before the parts ps
def part.in(m: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +o: Ob.Obj, +qs: List<&2, H.Item>, +n: Nat, +ds: List<&2, Bk.Def>, +ps: List<&2, Fs.Part>, +g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}, e: {Sp.Def.obj(Bd.Known.of(n, ds), s, m) == Some{o} : Maybe<&2, Ob.Obj>},
  i: Boo.True(Maybe.is_some(&2, Bui.Seen, H.Items.find(qs, Nt.Home.def{s, k}))), c: S.Covers(Ob.Obj.homes(o, Nil{}), Nil{}, Nil{}, qs, x => The.obj(n, ds, x)), a: Boo.True(Hm.Blocks.in(Fs.Parts.blocks(ps), Bd.Defs.of(ds), Parts(qs, n, ds)))) ->
  Boo.True(Hm.Blocks.in(Fs.Parts.blocks(Bp.Part.con(m, Nt.Home.def{s, k}, s, Bd.Known.of(n, ds), ps)), Bd.Defs.of(ds), Parts(qs, n, ds))):
  match m:
    case Some{+d}:
      +bs = Bp.Def.blocks(Bd.Known.of(n, ds), s, d)
      +b = {(%g : Boo.True(B.Blocks.are_bare(W.Side.blocks(_, s, Bd.Known.of(n, ds)))); Ba.home.bare(Nt.Home.def{s, k}, n, ds)) : Boo.True(B.Blocks.are_bare(bs))}
      +w = {(%g : Boo.True(Fs.Blocks.are_of(W.Side.blocks(_, s, Bd.Known.of(n, ds)), Nt.Home.def{s, k}, 0n)); W.home.named(Nt.Home.def{s, k}, n, ds)) : Boo.True(Fs.Blocks.are_of(bs, Nt.Home.def{s, k}, 0n))}
      in.app(bs, Fs.Parts.blocks(ps), Bd.Defs.of(ds), Parts(qs, n, ds),
        blocks.within(bs, Con{Nt.Home.def{s, k}, Ob.Obj.homes(Ob.Obj.of(Sl.Home.funs(bs)), Nil{})}, qs, n, ds, blocks.named(Bp.Blocks.homes(bs), Nt.Home.def{s, k}, bs, b, w, S.sub.refl(Bp.Blocks.homes(bs))),
          (Boo.or.l(Maybe.is_some(&2, Bui.Seen, H.Items.find(qs, Nt.Home.def{s, k})), Bool.not(Maybe.is_some(&2, Ob.Obj, The.obj(n, ds, Nt.Home.def{s, k}))), i),
            (%obj.blocks(Bd.Known.of(n, ds), s, d, o, e) : S.Covers(Ob.Obj.homes(_, Nil{}), Nil{}, Nil{}, qs, x => The.obj(n, ds, x)); c))), a)
    case None{}:
      a

# the parts of the items ms, before those of r
def items.in(ms: List<&2, H.Item>, +r: List<&2, Nt.Home>, +qs: List<&2, H.Item>, +n: Nat, +ds: List<&2, Bk.Def>, -ss: List<&2, Nt.Home>, h: S.Items.ok(ms, ss, g => The.obj(n, ds, g)), c: S.Closed(ms, Nil{}, Nil{}, qs, g => The.obj(n, ds, g)), t: There(ms, qs),
  a: Boo.True(Hm.Blocks.in(Fs.Parts.blocks(W.Parts.of(r, n, ds)), Bd.Defs.of(ds), Parts(qs, n, ds)))) -> Boo.True(Hm.Blocks.in(Fs.Parts.blocks(W.Parts.of(Items.old(ms, r), n, ds)), Bd.Defs.of(ds), Parts(qs, n, ds))):
  match ms:
    case Nil{}:
      a
    case Con{H.Item{+s, +k, +v}, +rest}:
      (e, (_, (_, (_, o)))) = h
      (c1, c2) = c
      (t1, t2) = t
      items.in(rest, Con{Nt.Home.def{s, k}, r}, qs, n, ds, ss, o, c2, t2, part.in(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), s, k, S.Seen.obj(v), qs, n, ds, W.Parts.of(r, n, ds), {==}, e, t1, c1, a))

# the homes that start the walk: those of the runtime, with the functions that start the program
def Start.homes(+rt: Ob.Obj, +kn: Bd.Known) -> List<&2, Nt.Home>:
  Ob.Obj.homes(Lk.Runtime.with(rt, Sl.Home.funs(Bp.Start.blocks(kn))), Nil{})

# FACT: the homes of the walk are a program of the book
def homes.ok(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +qs: List<&2, H.Item>, f: O.Facts(qs, Start.homes(rt, Bd.Known.of(n, ds)), g => The.obj(n, ds, g))) -> Bp.Homes.are_ok(n, ds, Items.old(qs, Nil{})):
  (+io, (cs, cl)) = f
  +kn = Bd.Known.of(n, ds)
  +st = Bp.Start.blocks(kn)
  +ps = Parts(qs, n, ds)
  +bs = List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps))
  Boo.and.i(Bp.Homes.are_once(Items.old(qs, Nil{})), Bp.Prog.is_closed(Bp.Book.prog(n, ds, Items.old(qs, Nil{})), Bd.Defs.of(ds)),
    once.old(qs, Nil{}, E.ok.once(qs, Start.homes(rt, kn), g => The.obj(n, ds, g), io), apart.nil(qs), {==}),
    (%Equal.sym(Bool, Bp.Homes.within(Bp.Blocks.homes(bs), Bd.Defs.of(ds), ps), Hm.Blocks.in(bs, Bd.Defs.of(ds), ps), Hm.blocks.in(bs, Bd.Defs.of(ds), ps)) : Boo.True(_);
      in.app(st, Fs.Parts.blocks(ps), Bd.Defs.of(ds), ps, blocks.within(st, Start.homes(rt, kn), qs, n, ds, start.named(Bp.Blocks.homes(st), rt, st, Ba.start.bare(n, ds), W.start.names(Nm.Trie.get(Nv.Sig, W.Main(), Nv.Sigs.of(ds)), W.Start.infos(ds)), S.sub.refl(Bp.Blocks.homes(st))), cs), items.in(qs, Nil{}, qs, n, ds, Start.homes(rt, kn), io, cl, there.refl(qs), {==}))))

# The module
# ----------

def start.same(kn: Bd.Known) -> {Bd.Start.funs(kn) == Sl.Home.funs(Bp.Start.blocks(kn)) : List<&2, Nt.Fun>}:
  match kn:
    case Bd.Known{+n, +sg, +ifs, +fd}:
      Sf.funs.is(Bd.Known{n, sg, ifs, fd}, Bd.Scope.infos(Bd.Scope.of([Pg.Program.name.main()], ifs)))

# the program that Build links for the book ds
def linked.prog(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +qs: List<&2, H.Item>, +w: Bui.Walk<Bd.Book>, h: O.Ended(Bd.Book, w, Start.homes(rt, Bd.Known.of(n, ds)), g => The.obj(n, ds, g), y => q => {y == Bd.Book{Bd.Defs.of(ds), Bd.Known.of(n, ds)} : Bd.Book}, qs), io: S.Items.ok(qs, Start.homes(rt, Bd.Known.of(n, ds)), g => The.obj(n, ds, g))) ->
  {Bui.Walk.linked(w, Lk.Runtime.with(rt, Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(n, ds))))) == Nu.Parts.linked(Lk.Runtime.with(rt, Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(n, ds)))), Ls.Parts.objs(Ss.Parts.native(Bp.Homes.parts(Items.old(qs, Nil{}), Bd.Defs.of(ds), Bd.Known.of(n, ds))))) : Lk.Linked}:
  +kn = Bd.Known.of(n, ds)
  +r2 = Lk.Runtime.with(rt, Sl.Home.funs(Bp.Start.blocks(kn)))
  %Equal.sym(List<&2, Nu.Part>, Ls.Parts.objs(Ss.Parts.native(Bp.Homes.parts(Items.old(qs, Nil{}), Bd.Defs.of(ds), kn))), Wb.Items.parts(qs, Nil{}), parts.same(qs, Nil{}, Bd.Defs.of(ds), kn, Start.homes(rt, kn), io)) : {Bui.Walk.linked(w, r2) == Nu.Parts.linked(r2, _) : Lk.Linked}
  Wb.linked.same(w, r2, qs, Start.homes(rt, kn), g => The.obj(n, ds, g), y => q => {y == Bd.Book{Bd.Defs.of(ds), kn} : Bd.Book}, h)

# w is the module of the program of the book ds with some homes. rt: the object of the runtime
def Module.from(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, hs => Sigma<&2, &2, Bp.Homes.are_ok(n, ds, hs), _ =>
    {Lk.Linked.module(Nu.Parts.linked(Lk.Runtime.with(rt, Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(n, ds)))), Ls.Parts.objs(Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(n, ds)))))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}>>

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
  e: {Lk.Linked.module(Bui.Walk.linked(k, Lk.Runtime.with(rt, Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(n, ds)))))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Module.from(rt, n, ds, w):
  (+qs, +x) = h
  +f = {walk.facts(k, Start.homes(rt, Bd.Known.of(n, ds)), g => The.obj(n, ds, g), y => q => {y == Bd.Book{Bd.Defs.of(ds), Bd.Known.of(n, ds)} : Bd.Book}, qs, x) : O.Facts(qs, Start.homes(rt, Bd.Known.of(n, ds)), g => The.obj(n, ds, g))}
  (Items.old(qs, Nil{}), (homes.ok(rt, n, ds, qs, f),
    (%linked.prog(rt, n, ds, qs, k, x, facts.items(qs, Start.homes(rt, Bd.Known.of(n, ds)), g => The.obj(n, ds, g), f)) : {Lk.Linked.module(_) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; e)))

# the module of a source is that of its program
def source.module(+c: Rup.Source) -> {Lk.Linked.module(Ls.Source.linked(c)) == Ls.Source.module(c) : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

def source.linked(+rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>, +ps: List<&2, Nt.Part>) -> {Nu.Parts.linked(Lk.Runtime.with(Ob.Obj.of(rs), ss), Ls.Parts.objs(ps)) == Ls.Source.linked(Rup.Source{rs, ss, ps}) : Lk.Linked}:
  Wb.linked.eq(Nu.Parts.linked(Lk.Runtime.with(Ob.Obj.of(rs), ss), Ls.Parts.objs(ps)), Ls.Source.linked(Rup.Source{rs, ss, ps}), ({==}, ({==}, ({==}, ({==}, {==})))))

def prog.source(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) ->
  {Rup.Source{Rt.Runtime.funs(), Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(n, ds)))} == Ss.Prog.source(Bp.Book.prog(n, ds, hs)) : Rup.Source}:
  So.source.same(Rup.Source{Rt.Runtime.funs(), Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(n, ds)))}, Ss.Prog.source(Bp.Book.prog(n, ds, hs)), ({==}, ({==}, {==})))

# what the walk of the book links
def book.same(+rt: Ob.Obj, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known) ->
  {Bui.Book.module(rt, t, kn) == Lk.Linked.module(Bui.Walk.linked(Bui.Program.walk(~Bd.Book, ~Bui.Book.get, t, Ob.Obj.homes(Lk.Runtime.with(rt, Bd.Start.funs(kn)), Nil{}), Bd.Book{t, kn}), Lk.Runtime.with(rt, Bd.Start.funs(kn)))) : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

# the law, for a module of Module.from
def from.law(+n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, h: Module.from(Ob.Obj.of(Rt.Runtime.funs()), n, ds, w)) -> Bup.Module.of(n, ds, w):
  (+hs, (ok, e)) = h
  +fs = Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(n, ds)))
  +ps = Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(n, ds)))
  (hs, (ok, (%prog.source(n, ds, hs) : {Ls.Source.module(_) == Some{w} : Maybe<&2, List<&2, Word(8n)>>};
    (%source.module(Rup.Source{Rt.Runtime.funs(), fs, ps}) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>};
      (%source.linked(Rt.Runtime.funs(), fs, ps) : {Lk.Linked.module(_) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; e)))))

def homes.is(+rt: Ob.Obj, +kn: Bd.Known) -> {Ob.Obj.homes(Lk.Runtime.with(rt, Sl.Home.funs(Bp.Start.blocks(kn))), Nil{}) == Start.homes(rt, kn) : List<&2, Nt.Home>}:
  {==}

def obj.is(+n: Nat, +ds: List<&2, Bk.Def>) -> {(g => Wb.Obj(Bd.Book{Bd.Defs.of(ds), Bd.Known.of(n, ds)}, g)) == (g => The.obj(n, ds, g)) : @g: Nt.Home -> Maybe<&2, Ob.Obj>}:
  {==}

# a module of the book. rt: the object of the runtime, which Bend must not evaluate
def book.from(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, e: {Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(n, ds)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Module.from(rt, n, ds, w):
  module.from(rt, n, ds, w, Bui.Program.walk(~Bd.Book, ~Bui.Book.get, Bd.Defs.of(ds), Start.homes(rt, Bd.Known.of(n, ds)), Bd.Book{Bd.Defs.of(ds), Bd.Known.of(n, ds)}),
    (%obj.is(n, ds) : O.Walked(Bd.Book, Bui.Program.walk(~Bd.Book, ~Bui.Book.get, Bd.Defs.of(ds), Start.homes(rt, Bd.Known.of(n, ds)), Bd.Book{Bd.Defs.of(ds), Bd.Known.of(n, ds)}), Start.homes(rt, Bd.Known.of(n, ds)), g => _(g), y => q => {y == Bd.Book{Bd.Defs.of(ds), Bd.Known.of(n, ds)} : Bd.Book});
      Wb.defs.walk(Bd.Defs.of(ds), Bd.Known.of(n, ds), Start.homes(rt, Bd.Known.of(n, ds)))),
    (%homes.is(rt, Bd.Known.of(n, ds)) : {Lk.Linked.module(Bui.Walk.linked(Bui.Program.walk(~Bd.Book, ~Bui.Book.get, Bd.Defs.of(ds), _, Bd.Book{Bd.Defs.of(ds), Bd.Known.of(n, ds)}), Lk.Runtime.with(rt, Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(n, ds)))))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>};
      %start.same(Bd.Known.of(n, ds)) : {Lk.Linked.module(Bui.Walk.linked(Bui.Program.walk(~Bd.Book, ~Bui.Book.get, Bd.Defs.of(ds), Ob.Obj.homes(Lk.Runtime.with(rt, _), Nil{}), Bd.Book{Bd.Defs.of(ds), Bd.Known.of(n, ds)}), Lk.Runtime.with(rt, _))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>};
      %book.same(rt, Bd.Defs.of(ds), Bd.Known.of(n, ds)) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; e))

# LAW
def Bup.module.prog(n, ds, w, e):
  from.law(n, ds, w, book.from(Ob.Obj.of(Rt.Runtime.funs()), n, ds, w, e))
