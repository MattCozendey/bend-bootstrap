# The walk of a book by the lane compiler
# =======================================
#
# ../group.bend makes the object of a home from its blocks, and not from its functions as ../../../shared/walk.bend does. So here are the facts of
# ../../../shared/proofs/walk_book.bend and walk_prog.bend for these objects: the homes of the walk are a program of the book, and the bodies
# are those of its homes.

import Base
import ../../tuning.bend as Tune
import ../../../../Book/impl.bend as Bk
import ../../../../Shared/proofs/kit.bend as Sk
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Drive/impl.bend as Dr
import ../../../../Compiler/Drive/proofs/prog_homes.bend as Hm
import ../../../../Compiler/Drive/proofs/prog_whole.bend as W
import ../../../../Compiler/Drive/proofs/prog_bare.bend as Ba
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Build/proofs/kit.bend as K
import ../../../../Compiler/Build/proofs/walk_bare.bend as B
import ../../../../Compiler/Build/proofs/join_names.bend as Jn
import ../../../../Compiler/Build/proofs/fun_names.bend as Fun
import ../../../shared/walk.bend as Wk
import ../../../shared/homes.bend as Wl
import ../../../shared/proofs/walk_homes.bend as H
import ../../../shared/proofs/walk_step.bend as S
import ../../../shared/proofs/walk_go.bend as G
import ../../../shared/proofs/walk_ok.bend as O
import ../../../shared/proofs/walk_ends.bend as En
import ../../../shared/proofs/walk_book.bend as Wb
import ../../../shared/proofs/walk_prog.bend as P
import ../../Code/impl.bend as Cd
import ../impl.bend as Bui
import ../group.bend as Bg
import ./lanes_body_names.bend as Ln

def Bs() -> Data:
  List<&2, Cd.Body>

def Homes.of(b: Bs()) -> List<&2, Nt.Home>:
  Bui.Bodies.homes(b)

# what the functions of the blocks name, their object names (lanes_body_names.bend)
def names(+bs: List<&2, Fl.Block>, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Boo.True(Bool.or(Bool.not(Bool.and(Fun.Funs.are_apart(Sl.Home.funs(~Tune.limits(), bs), s, k), Fun.Funs.has(Sl.Home.funs(~Tune.limits(), bs), s, k))), Bp.Homes.has(Homes.of(Bg.Obj.of(bs)), Nt.Home.def{s, k}))):
  Ln.names(bs, s, k)

def Def.obj(kn: Bd.Known, s: Nt.Side, d: Maybe<&2, Bk.Def>) -> Maybe<&2, Bs()>:
  match d:
    case Some{+d0}:
      Some{Wk.Out.obj(Bs(), Bg.Known.out(kn, s, d0))}
    case None{}:
      None{}

def Obj(b: Bd.Book, h: Nt.Home) -> Maybe<&2, Bs()>:
  match b h:
    case Bd.Book{ds, kn} Nt.Home.def{s, k}:
      Def.obj(kn, s, Nm.Trie.get(Bk.Def, k, ds))
    case Bd.Book{_, _} Nt.Home.rt{}:
      None{}

def opt.blocks(o: Dr.Opt, -ks: List<&2, List<&2, Word(8n)>>) -> {Wk.Out.obj(Bs(), Bg.Out.of(o, ks)) == Bg.Obj.of(Bp.Opt.blocks(o)) : Bs()}:
  match o:
    case Dr.Opt{_, _}:
      {==}

def out.blocks(kn: Bd.Known, +s: Nt.Side, +d: Bk.Def) -> {Wk.Out.obj(Bs(), Bg.Known.out(kn, s, d)) == Bg.Obj.of(Bp.Def.blocks(~Tune.limits(), kn, s, d)) : Bs()}:
  match kn:
    case Bd.Known{+n, +sg, +ifs, +fd}:
      opt.blocks(Bd.Def.opt(~Tune.limits(), s, n, fd, sg, Bd.Scope.of(~Tune.limits(), Bd.Def.names(d), ifs), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d), Bd.Scope.names(Bd.Scope.of(~Tune.limits(), Bd.Def.names(d), ifs)))

def obj.blocks(+kn: Bd.Known, +s: Nt.Side, +d: Bk.Def, +o: Bs(), e: {Def.obj(kn, s, Some{d}) == Some{o} : Maybe<&2, Bs()>}) -> {o == Bg.Obj.of(Bp.Def.blocks(~Tune.limits(), kn, s, d)) : Bs()}:
  %Sk.some.inj(Bs(), Wk.Out.obj(Bs(), Bg.Known.out(kn, s, d)), o, e) : {_ == Bg.Obj.of(Bp.Def.blocks(~Tune.limits(), kn, s, d)) : Bs()}
  out.blocks(kn, s, d)

def made.right(m: Maybe<&2, Bk.Def>, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +s: Nt.Side, +k: List<&2, Word(8n)>, -p: Maybe<&2, Nt.Home>, -qs: List<&2, H.Item<Bs()>>, e: {Nm.Trie.get(Bk.Def, k, ds) == m : Maybe<&2, Bk.Def>}) ->
  G.Right(Bs(), Bd.Book, Wk.Got{Bg.Known.made(m, kn, s), Bd.Book{ds, kn}}, Nt.Home.def{s, k}, p, qs, g => Obj(Bd.Book{ds, kn}, g), y => q => {y == Bd.Book{ds, kn} : Bd.Book}):
  match m:
    case Some{+d}:
      Wb.out.right(Bs(), Bg.Known.out(kn, s, d), Bd.Book{ds, kn}, s, k, p, qs, g => Obj(Bd.Book{ds, kn}, g), y => {y == Bd.Book{ds, kn} : Bd.Book},
        (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, ds), Some{d}, e) : {Def.obj(kn, s, _) == Some{Wk.Out.obj(Bs(), Bg.Known.out(kn, s, d))} : Maybe<&2, Bs()>}; {==}), {==})
    case None{}:
      ((%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, ds), None{}, e) : {Def.obj(kn, s, _) == None{} : Maybe<&2, Bs()>}; {==}), {==})

def get.of(x: Bd.Book, h: Nt.Home, -p: Maybe<&2, Nt.Home>, -qs: List<&2, H.Item<Bs()>>) -> G.Right(Bs(), Bd.Book, Bg.Book.get(x, h), h, p, qs, g => Obj(x, g), y => q => {y == x : Bd.Book}):
  match x h:
    case Bd.Book{+ds, +kn} Nt.Home.def{+s, +k}:
      made.right(Nm.Trie.get(Bk.Def, k, ds), ds, kn, s, k, p, qs, {==})
    case Bd.Book{_, _} Nt.Home.rt{}:
      ({==}, {==})

def get.right(+x: Bd.Book, +st: Bd.Book, h: Nt.Home, -p: Maybe<&2, Nt.Home>, -qs: List<&2, H.Item<Bs()>>, i: {st == x : Bd.Book}) -> G.Right(Bs(), Bd.Book, Bg.Book.get(st, h), h, p, qs, g => Obj(x, g), y => q => {y == x : Bd.Book}):
  match h:
    case Nt.Home.def{+s, +k}:
      %Equal.sym(Bd.Book, st, x, i) : G.Right(Bs(), Bd.Book, Bg.Book.get(_, Nt.Home.def{s, k}), Nt.Home.def{s, k}, p, qs, g => Obj(x, g), y => q => {y == x : Bd.Book})
      get.of(x, Nt.Home.def{s, k}, p, qs)
    case Nt.Home.rt{}:
      %Equal.sym(Bd.Book, st, x, i) : G.Right(Bs(), Bd.Book, Bg.Book.get(_, Nt.Home.rt{}), Nt.Home.rt{}, p, qs, g => Obj(x, g), y => q => {y == x : Bd.Book})
      get.of(x, Nt.Home.rt{}, p, qs)

def known.if(m: Maybe<&2, Bk.Def>, -kn: Bd.Known, -s: Nt.Side, -o: Bs(), e: {Def.obj(kn, s, m) == Some{o} : Maybe<&2, Bs()>}) -> Boo.True(Maybe.is_some(&2, Bk.Def, m)):
  match m:
    case None{}:
      Sk.none.some(Bs(), Boo.True(Maybe.is_some(&2, Bk.Def, None{})), o, e)
    case Some{value}:
      {==}

def known.of(x: Bd.Book, h: Nt.Home, -o: Bs(), e: {Obj(x, h) == Some{o} : Maybe<&2, Bs()>}) -> Boo.True(Bp.Home.is_known(h, Bd.Book.defs(x))):
  match x h:
    case Bd.Book{ds, kn} Nt.Home.def{s, +k}:
      known.if(Nm.Trie.get(Bk.Def, k, ds), kn, s, o, e)
    case Bd.Book{ds, kn} Nt.Home.rt{}:
      Sk.none.some(Bs(), Boo.True(Bp.Home.is_known(Nt.Home.rt{}, Bd.Book.defs(Bd.Book{ds, kn}))), o, e)

def book.walk(+b: Bd.Book, +ss: List<&2, Nt.Home>) ->
  O.Walked(Bs(), Homes.of, Bd.Book, Wk.Program.walk(~Bd.Book, ~Bs(), ~Homes.of, ~(st => h => Bg.Book.get(st, h)), Bd.Book.defs(b), ss, b), ss, g => Obj(b, g), y => q => {y == b : Bd.Book}):
  O.walk.ok(~Bs(), ~Homes.of, ~Bd.Book, ~Bd.Book, ~(st => h => Bg.Book.get(st, h)), ~(x => st => q => {st == x : Bd.Book}), ~(x => h => Obj(x, h)), ~(x => Bd.Book.defs(x)), ~(+x => +st => +h => +p => +qs => i => get.right(x, st, h, p, qs, i)),
    ~(+x => +h => S.known.or(Bs(), Obj(x, h), Bp.Home.is_known(h, Bd.Book.defs(x)), +o => e => known.of(x, h, o, e))), b, ss, b, {==})

def The(+n: Nat, +ds: List<&2, Bk.Def>, g: Nt.Home) -> Maybe<&2, Bs()>:
  Obj(Bd.Book{Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)}, g)

def known.part(m: Maybe<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +qs: List<&2, H.Item<Bs()>>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}, a: P.Has(Bs(), qs, hs), d: Boo.True(S.Done(Bs(), Nt.Home.def{s, k}, qs, Def.obj(Bd.Known.of(~Tune.limits(), n, ds), s, m)))) ->
  Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, Bk.Def, m)), Fs.Parts.has(W.Parts.of(~Tune.limits(), hs, n, ds), Nt.Home.def{s, k}))):
  match m:
    case Some{+x}:
      W.has.part(~Tune.limits(), hs, n, ds, s, k, x, e, P.has.get(Bs(), qs, hs, Nt.Home.def{s, k}, a, (%Sk.or.f(Maybe.is_some(&2, Wk.Seen<Bs()>, H.Items.find(Bs(), qs, Nt.Home.def{s, k}))) : Boo.True(_); d)))
    case None{}:
      {==}

def within.of(gs: List<&2, Nt.Home>, +js: List<&2, Nt.Home>, +hs: List<&2, Nt.Home>, +qs: List<&2, H.Item<Bs()>>, +n: Nat, +ds: List<&2, Bk.Def>, +a: P.Has(Bs(), qs, hs), m: P.Named.in(gs, js), +c: S.Covers(Bs(), js, Nil{}, Nil{}, qs, g => The(n, ds, g))) -> Boo.True(Bp.Homes.within(gs, Bd.Defs.of(ds), W.Parts.of(~Tune.limits(), hs, n, ds))):
  match gs:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      (x, y) = m
      Boo.and.i(Bool.or(Bool.not(Bp.Home.is_known(Nt.Home.def{s, k}, Bd.Defs.of(ds))), Fs.Parts.has(W.Parts.of(~Tune.limits(), hs, n, ds), Nt.Home.def{s, k})), Bp.Homes.within(rest, Bd.Defs.of(ds), W.Parts.of(~Tune.limits(), hs, n, ds)),
        known.part(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), hs, qs, n, ds, s, k, {==}, a, P.covers.get(Bs(), js, Nt.Home.def{s, k}, qs, g => The(n, ds, g), c, x)), within.of(rest, js, hs, qs, n, ds, a, y, c))
    case Con{Nt.Home.rt{}, +rest}:
      within.of(rest, js, hs, qs, n, ds, a, m, c)

def blocks.named(gs: List<&2, Nt.Home>, +h: Nt.Home, +bs: List<&2, Fl.Block>, +b: Boo.True(B.Blocks.are_bare(bs)), +o: Boo.True(Fs.Blocks.are_of(bs, h, 0n)), q: S.Sub(gs, Bp.Blocks.homes(bs))) -> P.Named.in(gs, Con{h, Homes.of(Bg.Obj.of(bs))}):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      (x, y) = q
      +fs = {Sl.Home.funs(~Tune.limits(), bs) : List<&2, Nt.Fun>}
      (P.or.unless(Nt.Home.is_eq(h, Nt.Home.def{s, k}), Bp.Homes.has(Homes.of(Bg.Obj.of(bs)), Nt.Home.def{s, k}),
        e => P.named.by(fs, s, k, Bp.Homes.has(Homes.of(Bg.Obj.of(bs)), Nt.Home.def{s, k}), Jn.home.apart(~Tune.limits(), bs, h, 0n, s, k, o, e), Jn.obj.has(~Tune.limits(), bs, s, k, b, x), names(bs, s, k))),
        blocks.named(rest, h, bs, b, o, y))
    case Con{Nt.Home.rt{}, +rest}:
      (_, y) = q
      blocks.named(rest, h, bs, b, o, y)

def blocks.within(+bs: List<&2, Fl.Block>, +js: List<&2, Nt.Home>, +hs: List<&2, Nt.Home>, +qs: List<&2, H.Item<Bs()>>, +n: Nat, +ds: List<&2, Bk.Def>, a: P.Has(Bs(), qs, hs), m: P.Named.in(Bp.Blocks.homes(bs), js), c: S.Covers(Bs(), js, Nil{}, Nil{}, qs, g => The(n, ds, g))) -> Boo.True(Hm.Blocks.in(bs, Bd.Defs.of(ds), W.Parts.of(~Tune.limits(), hs, n, ds))):
  %Hm.blocks.in(bs, Bd.Defs.of(ds), W.Parts.of(~Tune.limits(), hs, n, ds)) : Boo.True(_)
  within.of(Bp.Blocks.homes(bs), js, hs, qs, n, ds, a, m, c)

def part.in(m: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +o: Bs(), +hs: List<&2, Nt.Home>, +qs: List<&2, H.Item<Bs()>>, +n: Nat, +ds: List<&2, Bk.Def>, +ps: List<&2, Fs.Part>, +g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}, h: P.Has(Bs(), qs, hs), e: {Def.obj(Bd.Known.of(~Tune.limits(), n, ds), s, m) == Some{o} : Maybe<&2, Bs()>},
  i: Boo.True(Maybe.is_some(&2, Wk.Seen<Bs()>, H.Items.find(Bs(), qs, Nt.Home.def{s, k}))), c: S.Covers(Bs(), Homes.of(o), Nil{}, Nil{}, qs, x => The(n, ds, x)), a: Boo.True(Hm.Blocks.in(Fs.Parts.blocks(ps), Bd.Defs.of(ds), W.Parts.of(~Tune.limits(), hs, n, ds)))) ->
  Boo.True(Hm.Blocks.in(Fs.Parts.blocks(Bp.Part.con(~Tune.limits(), m, Nt.Home.def{s, k}, s, Bd.Known.of(~Tune.limits(), n, ds), ps)), Bd.Defs.of(ds), W.Parts.of(~Tune.limits(), hs, n, ds))):
  match m:
    case Some{+d}:
      +bs = Bp.Def.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds), s, d)
      +b = {(%g : Boo.True(B.Blocks.are_bare(W.Side.blocks(~Tune.limits(), _, s, Bd.Known.of(~Tune.limits(), n, ds)))); Ba.home.bare(~Tune.limits(), Nt.Home.def{s, k}, n, ds)) : Boo.True(B.Blocks.are_bare(bs))}
      +w = {(%g : Boo.True(Fs.Blocks.are_of(W.Side.blocks(~Tune.limits(), _, s, Bd.Known.of(~Tune.limits(), n, ds)), Nt.Home.def{s, k}, 0n)); W.home.named(~Tune.limits(), Nt.Home.def{s, k}, n, ds)) : Boo.True(Fs.Blocks.are_of(bs, Nt.Home.def{s, k}, 0n))}
      P.in.app(bs, Fs.Parts.blocks(ps), Bd.Defs.of(ds), W.Parts.of(~Tune.limits(), hs, n, ds),
        blocks.within(bs, Con{Nt.Home.def{s, k}, Homes.of(Bg.Obj.of(bs))}, hs, qs, n, ds, h, blocks.named(Bp.Blocks.homes(bs), Nt.Home.def{s, k}, bs, b, w, S.sub.refl(Bp.Blocks.homes(bs))),
          (Boo.or.l(Maybe.is_some(&2, Wk.Seen<Bs()>, H.Items.find(Bs(), qs, Nt.Home.def{s, k})), Bool.not(Maybe.is_some(&2, Bs(), The(n, ds, Nt.Home.def{s, k}))), i),
            (%obj.blocks(Bd.Known.of(~Tune.limits(), n, ds), s, d, o, e) : S.Covers(Bs(), Homes.of(_), Nil{}, Nil{}, qs, x => The(n, ds, x)); c))), a)
    case None{}:
      a

def parts.in(ms: List<&2, Nt.Home>, +hs: List<&2, Nt.Home>, +qs: List<&2, H.Item<Bs()>>, +n: Nat, +ds: List<&2, Bk.Def>, +a: P.Has(Bs(), qs, hs), c: P.Shut(Bs(), Homes.of, ms, qs, g => The(n, ds, g))) -> Boo.True(Hm.Blocks.in(Fs.Parts.blocks(W.Parts.of(~Tune.limits(), ms, n, ds)), Bd.Defs.of(ds), W.Parts.of(~Tune.limits(), hs, n, ds))):
  match ms:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      ((+o, (e, (i, v))), y) = c
      part.in(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), s, k, o, hs, qs, n, ds, W.Parts.of(~Tune.limits(), rest, n, ds), {==}, a, e, i, v, parts.in(rest, hs, qs, n, ds, a, y))
    case Con{Nt.Home.rt{}, +rest}:
      (_, y) = c
      parts.in(rest, hs, qs, n, ds, a, y)

def homes.ok(+hs: List<&2, Nt.Home>, +qs: List<&2, H.Item<Bs()>>, +n: Nat, +ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>, o: Boo.True(Bp.Homes.are_once(hs)), +a: P.Has(Bs(), qs, hs), c: P.Shut(Bs(), Homes.of, hs, qs, g => The(n, ds, g)),
  m: P.Named.in(Bp.Blocks.homes(Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds))), ss), v: S.Covers(Bs(), ss, Nil{}, Nil{}, qs, g => The(n, ds, g))) -> Bp.Homes.are_ok(~Tune.limits(), n, ds, hs):
  +st = Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds))
  +ps = W.Parts.of(~Tune.limits(), hs, n, ds)
  +bs = List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps))
  Boo.and.i(Bp.Homes.are_once(hs), Bp.Prog.is_closed(Bp.Book.prog(~Tune.limits(), n, ds, hs), Bd.Defs.of(ds)), o,
    (%Equal.sym(Bool, Bp.Homes.within(Bp.Blocks.homes(bs), Bd.Defs.of(ds), ps), Hm.Blocks.in(bs, Bd.Defs.of(ds), ps), Hm.blocks.in(bs, Bd.Defs.of(ds), ps)) : Boo.True(_);
      P.in.app(st, Fs.Parts.blocks(ps), Bd.Defs.of(ds), ps, blocks.within(st, ss, hs, qs, n, ds, a, m, v), parts.in(hs, hs, qs, n, ds, a, c))))

def new.ok(+qs: List<&2, H.Item<Bs()>>, +n: Nat, +ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>, m: P.Named.in(Bp.Blocks.homes(Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds))), ss), f: O.Facts(Bs(), Homes.of, qs, ss, g => The(n, ds, g))) -> Bp.Homes.are_ok(~Tune.limits(), n, ds, H.Items.homes(Bs(), qs)):
  (+io, (cs, cl)) = f
  homes.ok(H.Items.homes(Bs(), qs), qs, n, ds, ss, P.once.new(Bs(), qs, En.ok.once(~Bs(), ~Homes.of, qs, ss, g => The(n, ds, g), io)), P.has.new(Bs(), qs),
    P.shut.new(~Bs(), ~Homes.of, qs, qs, ss, g => The(n, ds, g), io, cl, P.there.refl(Bs(), qs)), m, cs)

