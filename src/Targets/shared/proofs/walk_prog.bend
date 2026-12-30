# Build: the homes of a walk are a program of the book
# ====================================================
#
# The homes of the walk are there once, and the program of these homes is closed: a home that a
# block names is one that its object names (names, which each target proves), and the walk went to
# it, or it has no def. A target takes the homes the newest first (Items.homes) or the oldest
# first (Items.old), and both are a program (new.ok, old.ok).

import Base
import ../../../Compiler/shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Native/proofs/same.bend as Same
import ../../../Compiler/Flow/impl.bend as Fl
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Drive/proofs/prog_homes.bend as Hm
import ../../../Compiler/Drive/proofs/prog_whole.bend as W
import ../../../Compiler/Drive/proofs/prog_bare.bend as Ba
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Runtime/program.bend as Rup
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../Compiler/Select/proofs/source.bend as So
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Compiler/Build/proofs/start_funs.bend as Sf
import ../../../Compiler/Build/proofs/walk_bare.bend as B
import ../../../Compiler/Build/proofs/join_names.bend as Jn
import ../../../Compiler/Build/proofs/fun_names.bend as Fun
import ../../../Shared/proofs/kit.bend as Sk
import ../../../Shared/proofs/bools.bend as Boo
import ../walk.bend as Wk
import ./walk_homes.bend as H
import ./walk_step.bend as S
import ./walk_ends.bend as E
import ./walk_ok.bend as O
import ./walk_book.bend as Wb

# What a target proves
# --------------------

# the object of the blocks bs of the home h names def{s, k}, when these blocks name it and it is not
# h. This is one Bool, so that a template can take the proof of it (walk_step.bend: known.by)
def Names(~limits: Cfg.Limits, -O: Data, homes: O -> List<&2, Nt.Home>, of: List<&2, Nt.Fun> -> O, +h: Nt.Home, +bs: List<&2, Fl.Block>, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Bool:
  Bool.or(Bool.not(Fs.Blocks.are_of(bs, h, 0n)), Bool.or(Nt.Home.is_eq(h, Nt.Home.def{s, k}), Bool.or(Bool.not(Fun.Funs.has(Sl.Home.funs(~limits, bs), s, k)), Bp.Homes.has(homes(of(Sl.Home.funs(~limits, bs))), Nt.Home.def{s, k}))))

def not.or(a: Bool, -b: Bool, h: Boo.True(a), o: Boo.True(Bool.or(Bool.not(a), b))) -> Boo.True(b):
  match a:
    case True{}:
      o
    case False{}:
      K.ff(Boo.True(b), h)

# each home of gs that is a side of a def is one of hs
def Named.in(gs: List<&2, Nt.Home>, -hs: List<&2, Nt.Home>) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Nt.Home.def{s, k}, rest}:
      K.P2(Boo.True(Bp.Homes.has(hs, Nt.Home.def{s, k})), Named.in(rest, hs))
    case Con{Nt.Home.rt{}, rest}:
      Named.in(rest, hs)

# the homes that the blocks bs name are in hs, when hs has each home that their functions name
def named.start(~limits: Cfg.Limits, ~X: Data, ~hs: X -> List<&2, Fl.Block> -> List<&2, Nt.Home>, ~has: @+x: X -> @+bs: List<&2, Fl.Block> -> @+s: Nt.Side -> @+k: List<&2, Word(8n)> -> Boo.True(Bool.or(Bool.not(Bool.and(Fs.Blocks.are_of(bs, Nt.Home.rt{}, Fs.Prog.start()), Fun.Funs.has(Sl.Home.funs(~limits, bs), s, k))), Bp.Homes.has(hs(x, bs), Nt.Home.def{s, k}))),
  gs: List<&2, Nt.Home>, +x: X, +bs: List<&2, Fl.Block>, +b: Boo.True(B.Blocks.are_bare(bs)), +o: Boo.True(Fs.Blocks.are_of(bs, Nt.Home.rt{}, Fs.Prog.start())), q: S.Sub(gs, Bp.Blocks.homes(bs))) -> Named.in(gs, hs(x, bs)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      (y, z) = q
      (not.or(Bool.and(Fs.Blocks.are_of(bs, Nt.Home.rt{}, Fs.Prog.start()), Fun.Funs.has(Sl.Home.funs(~limits, bs), s, k)), Bp.Homes.has(hs(x, bs), Nt.Home.def{s, k}), Boo.and.i(Fs.Blocks.are_of(bs, Nt.Home.rt{}, Fs.Prog.start()), Fun.Funs.has(Sl.Home.funs(~limits, bs), s, k), o, Jn.obj.has(~limits, bs, s, k, b, y)), has(x, bs, s, k)),
        named.start(~limits, ~X, ~hs, ~has, rest, x, bs, b, o, z))
    case Con{Nt.Home.rt{}, +rest}:
      (_, z) = q
      named.start(~limits, ~X, ~hs, ~has, rest, x, bs, b, o, z)

# Where the walk went
# -------------------

def covers.if(-O: Data, hit: Bool, +x: Nt.Home, +g: Nt.Home, -r: Bool, -qs: List<&2, H.Item<O>>, -obj: Nt.Home -> Maybe<&2, O>, e: {Nt.Home.is_eq(x, g) == hit : Bool}, c: Boo.True(S.Done(O, x, qs, obj(x))), h: Boo.True(Bool.or(hit, r)), f: @q: Boo.True(r) -> Boo.True(S.Done(O, g, qs, obj(g)))) -> Boo.True(S.Done(O, g, qs, obj(g))):
  match hit:
    case True{}:
      %Same.home.eq(x, g, e) : Boo.True(S.Done(O, _, qs, obj(_)))
      c
    case False{}:
      f(h)

# a home that hs names is there, or it has no object
def covers.get(-O: Data, hs: List<&2, Nt.Home>, +g: Nt.Home, -qs: List<&2, H.Item<O>>, -obj: Nt.Home -> Maybe<&2, O>, c: S.Covers(O, hs, Nil{}, Nil{}, qs, obj), h: Boo.True(Bp.Homes.has(hs, g))) -> Boo.True(S.Done(O, g, qs, obj(g))):
  match hs:
    case Nil{}:
      K.ff(Boo.True(S.Done(O, g, qs, obj(g))), h)
    case Con{+x, +rest}:
      (a, b) = c
      covers.if(O, Nt.Home.is_eq(x, g), x, g, Bp.Homes.has(rest, g), qs, obj, {==}, a, h, q => covers.get(O, rest, g, qs, obj, b, q))

# Homes for items
# ---------------
#
# hs are the homes of the items qs, in some order: each one is there with its object (Shut), and
# each item is there (Has)

def Has(-O: Data, ms: List<&2, H.Item<O>>, -hs: List<&2, Nt.Home>) -> Data:
  match ms:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, _}, rest}:
      K.P2(Boo.True(Bp.Homes.has(hs, Nt.Home.def{s, k})), Has(O, rest, hs))

def Shut(-O: Data, -homes: O -> List<&2, Nt.Home>, hs: List<&2, Nt.Home>, -qs: List<&2, H.Item<O>>, -obj: Nt.Home -> Maybe<&2, O>) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{+h, rest}:
      K.P2(Sigma<&2, &2, O, o => H.P3({obj(h) == Some{o} : Maybe<&2, O>}, Boo.True(Maybe.is_some(&2, Wk.Seen<O>, H.Items.find(O, qs, h))), S.Covers(O, homes(o), Nil{}, Nil{}, qs, obj))>, Shut(O, homes, rest, qs, obj))

def has.if(-O: Data, hit: Bool, +i: Nt.Home, +g: Nt.Home, -v: Wk.Seen<O>, -m: Maybe<&2, Wk.Seen<O>>, -hs: List<&2, Nt.Home>, e: {Nt.Home.is_eq(i, g) == hit : Bool}, a: Boo.True(Bp.Homes.has(hs, i)), h: Boo.True(Maybe.is_some(&2, Wk.Seen<O>, H.Items.find.if(O, hit, v, u => m))),
  f: @q: Boo.True(Maybe.is_some(&2, Wk.Seen<O>, m)) -> Boo.True(Bp.Homes.has(hs, g))) -> Boo.True(Bp.Homes.has(hs, g)):
  match hit:
    case True{}:
      %Same.home.eq(i, g, e) : Boo.True(Bp.Homes.has(hs, _))
      a
    case False{}:
      f(h)

# a home that is there is one of the homes
def has.get(-O: Data, ms: List<&2, H.Item<O>>, +hs: List<&2, Nt.Home>, +g: Nt.Home, a: Has(O, ms, hs), h: Boo.True(Maybe.is_some(&2, Wk.Seen<O>, H.Items.find(O, ms, g)))) -> Boo.True(Bp.Homes.has(hs, g)):
  match ms:
    case Nil{}:
      K.ff(Boo.True(Bp.Homes.has(hs, g)), h)
    case Con{H.Item{+s, +k, +v}, +rest}:
      (x, y) = a
      has.if(O, Nt.Home.is_eq(Nt.Home.def{s, k}, g), Nt.Home.def{s, k}, g, v, H.Items.find(O, rest, g), hs, {==}, x, h, q => has.get(O, rest, hs, g, y, q))

# The program is closed
# ---------------------

# the object that the walk finds for the home g of the book ds
def The(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, +n: Nat, +ds: List<&2, Bk.Def>, g: Nt.Home) -> Maybe<&2, O>:
  Wb.Obj(~limits, ~O, ~of, Bd.Book{Bd.Defs.of(ds), Bd.Known.of(~limits, n, ds)}, g)

# a home that has a def, and that the walk had to go to, has a part
def known.part(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, m: Maybe<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +qs: List<&2, H.Item<O>>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}, a: Has(O, qs, hs), d: Boo.True(S.Done(O, Nt.Home.def{s, k}, qs, Wb.Def.obj(~limits, ~O, ~of, Bd.Known.of(~limits, n, ds), s, m)))) ->
  Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, Bk.Def, m)), Fs.Parts.has(W.Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k}))):
  match m:
    case Some{+x}:
      W.has.part(~limits, hs, n, ds, s, k, x, e, has.get(O, qs, hs, Nt.Home.def{s, k}, a, (%Sk.or.f(Maybe.is_some(&2, Wk.Seen<O>, H.Items.find(O, qs, Nt.Home.def{s, k}))) : Boo.True(_); d)))
    case None{}:
      {==}

# js: homes that the walk covers
def within.of(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, gs: List<&2, Nt.Home>, +js: List<&2, Nt.Home>, +hs: List<&2, Nt.Home>, +qs: List<&2, H.Item<O>>, +n: Nat, +ds: List<&2, Bk.Def>, +a: Has(O, qs, hs), m: Named.in(gs, js), +c: S.Covers(O, js, Nil{}, Nil{}, qs, g => The(~limits, ~O, ~of, n, ds, g))) -> Boo.True(Bp.Homes.within(gs, Bd.Defs.of(ds), W.Parts.of(~limits, hs, n, ds))):
  match gs:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      (x, y) = m
      Boo.and.i(Bool.or(Bool.not(Bp.Home.is_known(Nt.Home.def{s, k}, Bd.Defs.of(ds))), Fs.Parts.has(W.Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k})), Bp.Homes.within(rest, Bd.Defs.of(ds), W.Parts.of(~limits, hs, n, ds)),
        known.part(~limits, ~O, ~of, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), hs, qs, n, ds, s, k, {==}, a, covers.get(O, js, Nt.Home.def{s, k}, qs, g => The(~limits, ~O, ~of, n, ds, g), c, x)), within.of(~limits, ~O, ~of, rest, js, hs, qs, n, ds, a, y, c))
    case Con{Nt.Home.rt{}, +rest}:
      within.of(~limits, ~O, ~of, rest, js, hs, qs, n, ds, a, m, c)

def or.drop(a: Bool, b: Bool, -c: Bool, h: Boo.True(b), o: Boo.True(Bool.or(a, Bool.or(Bool.not(b), c)))) -> Boo.True(Bool.or(a, c)):
  match a:
    case True{}:
      {==}
    case False{}:
      not.or(b, c, h, o)

# what the blocks of the home h name, their object names, but for h
def blocks.named(~limits: Cfg.Limits, ~O: Data, ~homes: O -> List<&2, Nt.Home>, ~of: List<&2, Nt.Fun> -> O, ~names: @+h: Nt.Home -> @+bs: List<&2, Fl.Block> -> @+s: Nt.Side -> @+k: List<&2, Word(8n)> -> Boo.True(Names(~limits, O, homes, of, h, bs, s, k)),
  gs: List<&2, Nt.Home>, +h: Nt.Home, +bs: List<&2, Fl.Block>, +b: Boo.True(B.Blocks.are_bare(bs)), +o: Boo.True(Fs.Blocks.are_of(bs, h, 0n)), q: S.Sub(gs, Bp.Blocks.homes(bs))) -> Named.in(gs, Con{h, homes(of(Sl.Home.funs(~limits, bs)))}):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      (x, y) = q
      +hs = {homes(of(Sl.Home.funs(~limits, bs))) : List<&2, Nt.Home>}
      (or.drop(Nt.Home.is_eq(h, Nt.Home.def{s, k}), Fun.Funs.has(Sl.Home.funs(~limits, bs), s, k), Bp.Homes.has(hs, Nt.Home.def{s, k}), Jn.obj.has(~limits, bs, s, k, b, x),
        not.or(Fs.Blocks.are_of(bs, h, 0n), Bool.or(Nt.Home.is_eq(h, Nt.Home.def{s, k}), Bool.or(Bool.not(Fun.Funs.has(Sl.Home.funs(~limits, bs), s, k)), Bp.Homes.has(hs, Nt.Home.def{s, k}))), o, names(h, bs, s, k))),
        blocks.named(~limits, ~O, ~homes, ~of, ~names, rest, h, bs, b, o, y))
    case Con{Nt.Home.rt{}, +rest}:
      (_, y) = q
      blocks.named(~limits, ~O, ~homes, ~of, ~names, rest, h, bs, b, o, y)

# the blocks bs name only homes that the program has. js: what their object names
def blocks.within(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, +bs: List<&2, Fl.Block>, +js: List<&2, Nt.Home>, +hs: List<&2, Nt.Home>, +qs: List<&2, H.Item<O>>, +n: Nat, +ds: List<&2, Bk.Def>, a: Has(O, qs, hs), m: Named.in(Bp.Blocks.homes(bs), js), c: S.Covers(O, js, Nil{}, Nil{}, qs, g => The(~limits, ~O, ~of, n, ds, g))) -> Boo.True(Hm.Blocks.in(bs, Bd.Defs.of(ds), W.Parts.of(~limits, hs, n, ds))):
  %Hm.blocks.in(bs, Bd.Defs.of(ds), W.Parts.of(~limits, hs, n, ds)) : Boo.True(_)
  within.of(~limits, ~O, ~of, Bp.Blocks.homes(bs), js, hs, qs, n, ds, a, m, c)

def in.app(xs: List<&2, Fl.Block>, +ys: List<&2, Fl.Block>, +t: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +a: Boo.True(Hm.Blocks.in(xs, t, ps)), b: Boo.True(Hm.Blocks.in(ys, t, ps))) -> Boo.True(Hm.Blocks.in(List.append(&2, Fl.Block, xs, ys), t, ps)):
  match xs:
    case Nil{}:
      b
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      Boo.and.i(Hm.Code.in(c, t, ps), Hm.Blocks.in(List.append(&2, Fl.Block, rest, ys), t, ps), Sk.and.l(Hm.Code.in(c, t, ps), Hm.Blocks.in(rest, t, ps), a), in.app(rest, ys, t, ps, K.and.r(Hm.Code.in(c, t, ps), Hm.Blocks.in(rest, t, ps), a), b))

# the part of one home, before the parts ps
def part.in(~limits: Cfg.Limits, ~O: Data, ~homes: O -> List<&2, Nt.Home>, ~of: List<&2, Nt.Fun> -> O, ~names: @+h: Nt.Home -> @+bs: List<&2, Fl.Block> -> @+s: Nt.Side -> @+k: List<&2, Word(8n)> -> Boo.True(Names(~limits, O, homes, of, h, bs, s, k)),
  m: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +o: O, +hs: List<&2, Nt.Home>, +qs: List<&2, H.Item<O>>, +n: Nat, +ds: List<&2, Bk.Def>, +ps: List<&2, Fs.Part>, +g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}, h: Has(O, qs, hs), e: {Wb.Def.obj(~limits, ~O, ~of, Bd.Known.of(~limits, n, ds), s, m) == Some{o} : Maybe<&2, O>},
  i: Boo.True(Maybe.is_some(&2, Wk.Seen<O>, H.Items.find(O, qs, Nt.Home.def{s, k}))), c: S.Covers(O, homes(o), Nil{}, Nil{}, qs, x => The(~limits, ~O, ~of, n, ds, x)), a: Boo.True(Hm.Blocks.in(Fs.Parts.blocks(ps), Bd.Defs.of(ds), W.Parts.of(~limits, hs, n, ds)))) ->
  Boo.True(Hm.Blocks.in(Fs.Parts.blocks(Bp.Part.con(~limits, m, Nt.Home.def{s, k}, s, Bd.Known.of(~limits, n, ds), ps)), Bd.Defs.of(ds), W.Parts.of(~limits, hs, n, ds))):
  match m:
    case Some{+d}:
      +bs = Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), s, d)
      +b = {(%g : Boo.True(B.Blocks.are_bare(W.Side.blocks(~limits, _, s, Bd.Known.of(~limits, n, ds)))); Ba.home.bare(~limits, Nt.Home.def{s, k}, n, ds)) : Boo.True(B.Blocks.are_bare(bs))}
      +w = {(%g : Boo.True(Fs.Blocks.are_of(W.Side.blocks(~limits, _, s, Bd.Known.of(~limits, n, ds)), Nt.Home.def{s, k}, 0n)); W.home.named(~limits, Nt.Home.def{s, k}, n, ds)) : Boo.True(Fs.Blocks.are_of(bs, Nt.Home.def{s, k}, 0n))}
      in.app(bs, Fs.Parts.blocks(ps), Bd.Defs.of(ds), W.Parts.of(~limits, hs, n, ds),
        blocks.within(~limits, ~O, ~of, bs, Con{Nt.Home.def{s, k}, homes(of(Sl.Home.funs(~limits, bs)))}, hs, qs, n, ds, h, blocks.named(~limits, ~O, ~homes, ~of, ~names, Bp.Blocks.homes(bs), Nt.Home.def{s, k}, bs, b, w, S.sub.refl(Bp.Blocks.homes(bs))),
          (Boo.or.l(Maybe.is_some(&2, Wk.Seen<O>, H.Items.find(O, qs, Nt.Home.def{s, k})), Bool.not(Maybe.is_some(&2, O, The(~limits, ~O, ~of, n, ds, Nt.Home.def{s, k}))), i),
            (%Wb.obj.blocks(~limits, ~O, ~of, Bd.Known.of(~limits, n, ds), s, d, o, e) : S.Covers(O, homes(_), Nil{}, Nil{}, qs, x => The(~limits, ~O, ~of, n, ds, x)); c))), a)
    case None{}:
      a

# the parts of the homes ms
def parts.in(~limits: Cfg.Limits, ~O: Data, ~homes: O -> List<&2, Nt.Home>, ~of: List<&2, Nt.Fun> -> O, ~names: @+h: Nt.Home -> @+bs: List<&2, Fl.Block> -> @+s: Nt.Side -> @+k: List<&2, Word(8n)> -> Boo.True(Names(~limits, O, homes, of, h, bs, s, k)),
  ms: List<&2, Nt.Home>, +hs: List<&2, Nt.Home>, +qs: List<&2, H.Item<O>>, +n: Nat, +ds: List<&2, Bk.Def>, +a: Has(O, qs, hs), c: Shut(O, homes, ms, qs, g => The(~limits, ~O, ~of, n, ds, g))) -> Boo.True(Hm.Blocks.in(Fs.Parts.blocks(W.Parts.of(~limits, ms, n, ds)), Bd.Defs.of(ds), W.Parts.of(~limits, hs, n, ds))):
  match ms:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      ((+o, (e, (i, v))), y) = c
      part.in(~limits, ~O, ~homes, ~of, ~names, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), s, k, o, hs, qs, n, ds, W.Parts.of(~limits, rest, n, ds), {==}, a, e, i, v, parts.in(~limits, ~O, ~homes, ~of, ~names, rest, hs, qs, n, ds, a, y))
    case Con{Nt.Home.rt{}, +rest}:
      (_, y) = c
      parts.in(~limits, ~O, ~homes, ~of, ~names, rest, hs, qs, n, ds, a, y)

# FACT: the homes hs of the items are a program of the book. ss: the homes of the start
def homes.ok(~limits: Cfg.Limits, ~O: Data, ~homes: O -> List<&2, Nt.Home>, ~of: List<&2, Nt.Fun> -> O, ~names: @+h: Nt.Home -> @+bs: List<&2, Fl.Block> -> @+s: Nt.Side -> @+k: List<&2, Word(8n)> -> Boo.True(Names(~limits, O, homes, of, h, bs, s, k)),
  +hs: List<&2, Nt.Home>, +qs: List<&2, H.Item<O>>, +n: Nat, +ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>, o: Boo.True(Bp.Homes.are_once(hs)), +a: Has(O, qs, hs), c: Shut(O, homes, hs, qs, g => The(~limits, ~O, ~of, n, ds, g)),
  m: Named.in(Bp.Blocks.homes(Bp.Start.blocks(~limits, Bd.Known.of(~limits, n, ds))), ss), v: S.Covers(O, ss, Nil{}, Nil{}, qs, g => The(~limits, ~O, ~of, n, ds, g))) -> Bp.Homes.are_ok(~limits, n, ds, hs):
  +st = Bp.Start.blocks(~limits, Bd.Known.of(~limits, n, ds))
  +ps = W.Parts.of(~limits, hs, n, ds)
  +bs = List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps))
  Boo.and.i(Bp.Homes.are_once(hs), Bp.Prog.is_closed(Bp.Book.prog(~limits, n, ds, hs), Bd.Defs.of(ds)), o,
    (%Equal.sym(Bool, Bp.Homes.within(Bp.Blocks.homes(bs), Bd.Defs.of(ds), ps), Hm.Blocks.in(bs, Bd.Defs.of(ds), ps), Hm.blocks.in(bs, Bd.Defs.of(ds), ps)) : Boo.True(_);
      in.app(st, Fs.Parts.blocks(ps), Bd.Defs.of(ds), ps, blocks.within(~limits, ~O, ~of, st, ss, hs, qs, n, ds, a, m, v), parts.in(~limits, ~O, ~homes, ~of, ~names, hs, hs, qs, n, ds, a, c))))

# The orders
# ----------

# the homes of the items qs, the oldest first, then r
def Items.old(-O: Data, qs: List<&2, H.Item<O>>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match qs:
    case Nil{}:
      r
    case Con{H.Item{s, k, _}, rest}:
      Items.old(O, rest, Con{Nt.Home.def{s, k}, r})

# the items ms are some of qs
def There(-O: Data, ms: List<&2, H.Item<O>>, -qs: List<&2, H.Item<O>>) -> Data:
  match ms:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, _}, rest}:
      K.P2(Boo.True(Maybe.is_some(&2, Wk.Seen<O>, H.Items.find(O, qs, Nt.Home.def{s, k}))), There(O, rest, qs))

def there.weak(-O: Data, ms: List<&2, H.Item<O>>, +t: Nt.Side, +j: List<&2, Word(8n)>, +w: Wk.Seen<O>, +qs: List<&2, H.Item<O>>, h: There(O, ms, qs)) -> There(O, ms, Con{H.Item{t, j, w}, qs}):
  match ms:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, _}, +rest}:
      (a, b) = h
      (S.has.if(O, Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), w, H.Items.find(O, qs, Nt.Home.def{s, k}), a), there.weak(O, rest, t, j, w, qs, b))

def there.refl(-O: Data, qs: List<&2, H.Item<O>>) -> There(O, qs, qs):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      ((%Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{s, k}), True{}, Same.home.refl(Nt.Home.def{s, k})) : Boo.True(Maybe.is_some(&2, Wk.Seen<O>, H.Items.find.if(O, _, v, u => H.Items.find(O, rest, Nt.Home.def{s, k})))); {==}), there.weak(O, rest, s, k, v, rest, there.refl(O, rest)))

def has.weak(-O: Data, ms: List<&2, H.Item<O>>, +h: Nt.Home, +hs: List<&2, Nt.Home>, a: Has(O, ms, hs)) -> Has(O, ms, Con{h, hs}):
  match ms:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, _}, +rest}:
      (x, y) = a
      (Boo.or.r(Nt.Home.is_eq(h, Nt.Home.def{s, k}), Bp.Homes.has(hs, Nt.Home.def{s, k}), x), has.weak(O, rest, h, hs, y))

def has.new(-O: Data, qs: List<&2, H.Item<O>>) -> Has(O, qs, H.Items.homes(O, qs)):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, _}, +rest}:
      (Boo.or.l(Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{s, k}), Bp.Homes.has(H.Items.homes(O, rest), Nt.Home.def{s, k}), Same.home.refl(Nt.Home.def{s, k})), has.weak(O, rest, Nt.Home.def{s, k}, H.Items.homes(O, rest), has.new(O, rest)))

def old.keep(-O: Data, qs: List<&2, H.Item<O>>, +r: List<&2, Nt.Home>, +g: Nt.Home, h: Boo.True(Bp.Homes.has(r, g))) -> Boo.True(Bp.Homes.has(Items.old(O, qs, r), g)):
  match qs:
    case Nil{}:
      h
    case Con{H.Item{+s, +k, _}, +rest}:
      old.keep(O, rest, Con{Nt.Home.def{s, k}, r}, g, Boo.or.r(Nt.Home.is_eq(Nt.Home.def{s, k}, g), Bp.Homes.has(r, g), h))

def has.old(-O: Data, qs: List<&2, H.Item<O>>, +r: List<&2, Nt.Home>) -> Has(O, qs, Items.old(O, qs, r)):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, _}, +rest}:
      (old.keep(O, rest, Con{Nt.Home.def{s, k}, r}, Nt.Home.def{s, k}, Boo.or.l(Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{s, k}), Bp.Homes.has(r, Nt.Home.def{s, k}), Same.home.refl(Nt.Home.def{s, k}))), has.old(O, rest, Con{Nt.Home.def{s, k}, r}))

def shut.new(~O: Data, ~homes: O -> List<&2, Nt.Home>, ms: List<&2, H.Item<O>>, +qs: List<&2, H.Item<O>>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, O>, h: S.Items.ok(O, homes, ms, ss, obj), c: S.Closed(O, homes, ms, Nil{}, Nil{}, qs, obj), t: There(O, ms, qs)) -> Shut(O, homes, H.Items.homes(O, ms), qs, obj):
  match ms:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (e, (_, (_, (_, o)))) = h
      (c1, c2) = c
      (t1, t2) = t
      ((S.Seen.obj(O, v), (e, (t1, c1))), shut.new(~O, ~homes, rest, qs, ss, obj, o, c2, t2))

def shut.old(~O: Data, ~homes: O -> List<&2, Nt.Home>, ms: List<&2, H.Item<O>>, +r: List<&2, Nt.Home>, +qs: List<&2, H.Item<O>>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, O>, h: S.Items.ok(O, homes, ms, ss, obj), c: S.Closed(O, homes, ms, Nil{}, Nil{}, qs, obj), t: There(O, ms, qs), a: Shut(O, homes, r, qs, obj)) -> Shut(O, homes, Items.old(O, ms, r), qs, obj):
  match ms:
    case Nil{}:
      a
    case Con{H.Item{+s, +k, +v}, +rest}:
      (e, (_, (_, (_, o)))) = h
      (c1, c2) = c
      (t1, t2) = t
      shut.old(~O, ~homes, rest, Con{Nt.Home.def{s, k}, r}, qs, ss, obj, o, c2, t2, ((S.Seen.obj(O, v), (e, (t1, c1))), a))

# Each home once
# --------------

# r has none of the homes of qs
def Apart(-O: Data, qs: List<&2, H.Item<O>>, -r: List<&2, Nt.Home>) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, _}, rest}:
      K.P2({Bp.Homes.has(r, Nt.Home.def{s, k}) == False{} : Bool}, Apart(O, rest, r))

def apart.nil(-O: Data, qs: List<&2, H.Item<O>>) -> Apart(O, qs, Nil{}):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{_, _, _}, +rest}:
      ({==}, apart.nil(O, rest))

def apart.con(-O: Data, qs: List<&2, H.Item<O>>, +h: Nt.Home, +r: List<&2, Nt.Home>, n: {H.Items.find(O, qs, h) == None{} : Maybe<&2, Wk.Seen<O>>}, d: Apart(O, qs, r)) -> Apart(O, qs, Con{h, r}):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (a, b) = d
      +p = E.none.ne(O, Nt.Home.is_eq(Nt.Home.def{s, k}, h), v, H.Items.find(O, rest, h), n)
      (Boo.or.f.i(Nt.Home.is_eq(h, Nt.Home.def{s, k}), Bp.Homes.has(r, Nt.Home.def{s, k}),
         E.home.ne(Nt.Home.def{s, k}, h, Nt.Home.is_eq(h, Nt.Home.def{s, k}), {==}, Sk.p2.fst({Nt.Home.is_eq(Nt.Home.def{s, k}, h) == False{} : Bool}, {H.Items.find(O, rest, h) == None{} : Maybe<&2, Wk.Seen<O>>}, p)), a),
       apart.con(O, rest, h, r, Sk.p2.snd({Nt.Home.is_eq(Nt.Home.def{s, k}, h) == False{} : Bool}, {H.Items.find(O, rest, h) == None{} : Maybe<&2, Wk.Seen<O>>}, p), b))

def once.old(-O: Data, qs: List<&2, H.Item<O>>, +r: List<&2, Nt.Home>, o: E.Once(O, qs), d: Apart(O, qs, r), a: Boo.True(Bp.Homes.are_once(r))) -> Boo.True(Bp.Homes.are_once(Items.old(O, qs, r))):
  match qs:
    case Nil{}:
      a
    case Con{H.Item{+s, +k, +v}, +rest}:
      (n, o2) = o
      (x, d2) = d
      once.old(O, rest, Con{Nt.Home.def{s, k}, r}, o2, apart.con(O, rest, Nt.Home.def{s, k}, r, n, d2), (%Equal.sym(Bool, Bp.Homes.has(r, Nt.Home.def{s, k}), False{}, x) : Boo.True(Bool.and(Bool.not(_), Bp.Homes.are_once(r))); a))

def miss.new(-O: Data, qs: List<&2, H.Item<O>>, +h: Nt.Home, n: {H.Items.find(O, qs, h) == None{} : Maybe<&2, Wk.Seen<O>>}) -> {Bp.Homes.has(H.Items.homes(O, qs), h) == False{} : Bool}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, +v}, +rest}:
      +p = E.none.ne(O, Nt.Home.is_eq(Nt.Home.def{s, k}, h), v, H.Items.find(O, rest, h), n)
      Boo.or.f.i(Nt.Home.is_eq(Nt.Home.def{s, k}, h), Bp.Homes.has(H.Items.homes(O, rest), h),
        Sk.p2.fst({Nt.Home.is_eq(Nt.Home.def{s, k}, h) == False{} : Bool}, {H.Items.find(O, rest, h) == None{} : Maybe<&2, Wk.Seen<O>>}, p),
        miss.new(O, rest, h, Sk.p2.snd({Nt.Home.is_eq(Nt.Home.def{s, k}, h) == False{} : Bool}, {H.Items.find(O, rest, h) == None{} : Maybe<&2, Wk.Seen<O>>}, p)))

def once.new(-O: Data, qs: List<&2, H.Item<O>>, o: E.Once(O, qs)) -> Boo.True(Bp.Homes.are_once(H.Items.homes(O, qs))):
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (n, o2) = o
      %Equal.sym(Bool, Bp.Homes.has(H.Items.homes(O, rest), Nt.Home.def{s, k}), False{}, miss.new(O, rest, Nt.Home.def{s, k}, n)) : Boo.True(Bool.and(Bool.not(_), Bp.Homes.are_once(H.Items.homes(O, rest))))
      once.new(O, rest, o2)

# The program
# -----------

# FACT: the homes of a walk are a program of the book, the oldest first
def old.ok(~limits: Cfg.Limits, ~O: Data, ~homes: O -> List<&2, Nt.Home>, ~of: List<&2, Nt.Fun> -> O, ~names: @+h: Nt.Home -> @+bs: List<&2, Fl.Block> -> @+s: Nt.Side -> @+k: List<&2, Word(8n)> -> Boo.True(Names(~limits, O, homes, of, h, bs, s, k)),
  +qs: List<&2, H.Item<O>>, +n: Nat, +ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>, m: Named.in(Bp.Blocks.homes(Bp.Start.blocks(~limits, Bd.Known.of(~limits, n, ds))), ss), f: O.Facts(O, homes, qs, ss, g => The(~limits, ~O, ~of, n, ds, g))) -> Bp.Homes.are_ok(~limits, n, ds, Items.old(O, qs, Nil{})):
  (+io, (cs, cl)) = f
  homes.ok(~limits, ~O, ~homes, ~of, ~names, Items.old(O, qs, Nil{}), qs, n, ds, ss, once.old(O, qs, Nil{}, E.ok.once(~O, ~homes, qs, ss, g => The(~limits, ~O, ~of, n, ds, g), io), apart.nil(O, qs), {==}), has.old(O, qs, Nil{}),
    shut.old(~O, ~homes, qs, Nil{}, qs, ss, g => The(~limits, ~O, ~of, n, ds, g), io, cl, there.refl(O, qs), Unit{}), m, cs)

# FACT: and the newest first
def new.ok(~limits: Cfg.Limits, ~O: Data, ~homes: O -> List<&2, Nt.Home>, ~of: List<&2, Nt.Fun> -> O, ~names: @+h: Nt.Home -> @+bs: List<&2, Fl.Block> -> @+s: Nt.Side -> @+k: List<&2, Word(8n)> -> Boo.True(Names(~limits, O, homes, of, h, bs, s, k)),
  +qs: List<&2, H.Item<O>>, +n: Nat, +ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>, m: Named.in(Bp.Blocks.homes(Bp.Start.blocks(~limits, Bd.Known.of(~limits, n, ds))), ss), f: O.Facts(O, homes, qs, ss, g => The(~limits, ~O, ~of, n, ds, g))) -> Bp.Homes.are_ok(~limits, n, ds, H.Items.homes(O, qs)):
  (+io, (cs, cl)) = f
  homes.ok(~limits, ~O, ~homes, ~of, ~names, H.Items.homes(O, qs), qs, n, ds, ss, once.new(O, qs, E.ok.once(~O, ~homes, qs, ss, g => The(~limits, ~O, ~of, n, ds, g), io)), has.new(O, qs),
    shut.new(~O, ~homes, qs, qs, ss, g => The(~limits, ~O, ~of, n, ds, g), io, cl, there.refl(O, qs)), m, cs)

# FACT: the homes ss name what the start names, when they have each home that its functions name
def start.named(~limits: Cfg.Limits, ~X: Data, ~hs: X -> List<&2, Fl.Block> -> List<&2, Nt.Home>, ~has: @+x: X -> @+bs: List<&2, Fl.Block> -> @+s: Nt.Side -> @+k: List<&2, Word(8n)> -> Boo.True(Bool.or(Bool.not(Bool.and(Fs.Blocks.are_of(bs, Nt.Home.rt{}, Fs.Prog.start()), Fun.Funs.has(Sl.Home.funs(~limits, bs), s, k))), Bp.Homes.has(hs(x, bs), Nt.Home.def{s, k}))),
  +x: X, +n: Nat, +ds: List<&2, Bk.Def>) -> Named.in(Bp.Blocks.homes(Bp.Start.blocks(~limits, Bd.Known.of(~limits, n, ds))), hs(x, Bp.Start.blocks(~limits, Bd.Known.of(~limits, n, ds)))):
  +st = Bp.Start.blocks(~limits, Bd.Known.of(~limits, n, ds))
  named.start(~limits, ~X, ~hs, ~has, Bp.Blocks.homes(st), x, st, Ba.start.bare(~limits, n, ds), W.start.names(Nm.Trie.get(Nv.Sig, W.Main(), Nv.Sigs.of(ds)), W.Start.infos(~limits, ds)), S.sub.refl(Bp.Blocks.homes(st)))

def start.same(~limits: Cfg.Limits, kn: Bd.Known) -> {Bd.Start.funs(kn) == Sl.Home.funs(~limits, Bp.Start.blocks(~limits, kn)) : List<&2, Nt.Fun>}:
  match kn:
    case Bd.Known{+n, +sg, +ifs, +fd}:
      Sf.funs.is(~limits, Bd.Known{n, sg, ifs, fd}, Bd.Scope.infos(Bd.Scope.of(~limits, [Pg.Program.name.main()], ifs)))

# the source of the program with the homes hs
def prog.source(~memory: Rt.Layout, ~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) ->
  {Rup.Source{Rt.Runtime.funs(~memory), Sl.Home.funs(~limits, Bp.Start.blocks(~limits, Bd.Known.of(~limits, n, ds))), Ss.Parts.native(~limits, Bp.Homes.parts(~limits, hs, Bd.Defs.of(ds), Bd.Known.of(~limits, n, ds)))} == Ss.Prog.source(~memory, ~limits, Bp.Book.prog(~limits, n, ds, hs)) : Rup.Source}:
  So.source.same(Rup.Source{Rt.Runtime.funs(~memory), Sl.Home.funs(~limits, Bp.Start.blocks(~limits, Bd.Known.of(~limits, n, ds))), Ss.Parts.native(~limits, Bp.Homes.parts(~limits, hs, Bd.Defs.of(ds), Bd.Known.of(~limits, n, ds)))}, Ss.Prog.source(~memory, ~limits, Bp.Book.prog(~limits, n, ds, hs)), ({==}, ({==}, {==})))
