# Build: the module of a book is the module of its program
# ========================================================
#
# The homes of the walk are there once, and the program of these homes is closed: a home
# that a block names is one that its object names (walk_sel.bend, walk_obj.bend), and the
# walk went to it, or it has no def.

import Base
import ../../tuning.bend as Tune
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
import ../../../shared/proofs/walk_homes.bend as H
import ../../../shared/proofs/walk_step.bend as S
import ../../../shared/proofs/walk_ends.bend as E
import ../../../shared/proofs/walk_ok.bend as O
import ./walk_obj.bend as Wo
import ../../../../Compiler/Build/proofs/join_names.bend as Jn
import ./walk_book.bend as Wb
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Shared/proofs/kit.bend as K1
import ../impl.bend as Bui
import ../../../shared/walk.bend as Wk
import ../../../shared/proofs/walk_book.bend as Swb
import ../../../shared/proofs/walk_prog.bend as P
import ../program.bend as Bup
import ../../../../Compiler/Build/proofs/fun_names.bend as Fun
import ../../../shared/parts.bend as Pt

# The objects of the parts
# ------------------------

# the objects that Link takes for the parts ps
def Objs(ps: List<&2, Fs.Part>) -> List<&2, Nu.Part>:
  Ls.Parts.objs(Ss.Parts.native(~Tune.limits(), ps))

def part.same(m: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +kn: Bd.Known, +o: Ob.Obj, +ps: List<&2, Fs.Part>, e: {Swb.Def.obj(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, kn, s, m) == Some{o} : Maybe<&2, Ob.Obj>}) ->
  {Objs(Bp.Part.con(~Tune.limits(), m, Nt.Home.def{s, k}, s, kn, ps)) == Con{Pt.Part{Nt.Home.def{s, k}, o}, Objs(ps)} : List<&2, Nu.Part>}:
  match m:
    case Some{+d}:
      %Equal.sym(Ob.Obj, o, Ob.Obj.of(Sl.Home.funs(~Tune.limits(), Bp.Def.blocks(~Tune.limits(), kn, s, d))), Swb.obj.blocks(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, kn, s, d, o, e)) : {Objs(Bp.Part.con(~Tune.limits(), Some{d}, Nt.Home.def{s, k}, s, kn, ps)) == Con{Pt.Part{Nt.Home.def{s, k}, _}, Objs(ps)} : List<&2, Nu.Part>}
      {==}
    case None{}:
      K1.none.some(Ob.Obj, {Objs(Bp.Part.con(~Tune.limits(), None{}, Nt.Home.def{s, k}, s, kn, ps)) == Con{Pt.Part{Nt.Home.def{s, k}, o}, Objs(ps)} : List<&2, Nu.Part>}, o, e)

# the parts of the homes are the parts that the walk links
def parts.same(qs: List<&2, H.Item<Ob.Obj>>, +r: List<&2, Nt.Home>, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known, -ss: List<&2, Nt.Home>, h: S.Items.ok(Ob.Obj, Bui.Obj.homes, qs, ss, g => Wb.Obj(Bd.Book{t, kn}, g))) ->
  {Objs(Bp.Homes.parts(~Tune.limits(), P.Items.old(Ob.Obj, qs, r), t, kn)) == Wb.Items.parts(qs, Objs(Bp.Homes.parts(~Tune.limits(), r, t, kn))) : List<&2, Nu.Part>}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (e, (_, (_, (_, o)))) = h
      %part.same(Nm.Trie.get(Bk.Def, k, t), s, k, kn, S.Seen.obj(Ob.Obj, v), Bp.Homes.parts(~Tune.limits(), r, t, kn), e) : {Objs(Bp.Homes.parts(~Tune.limits(), P.Items.old(Ob.Obj, rest, Con{Nt.Home.def{s, k}, r}), t, kn)) == Wb.Items.parts(rest, _) : List<&2, Nu.Part>}
      parts.same(rest, Con{Nt.Home.def{s, k}, r}, t, kn, ss, o)

# The program is closed
# ---------------------

def The.obj(+n: Nat, +ds: List<&2, Bk.Def>, g: Nt.Home) -> Maybe<&2, Ob.Obj>:
  P.The(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, n, ds, g)

# x, when the tests before it hold
def names.if(a: Bool, b: Bool, c: Bool, -x: Bool, f: @p: Boo.True(a) -> @q: {b == False{} : Bool} -> @r: Boo.True(c) -> Boo.True(x)) -> Boo.True(Bool.or(Bool.not(a), Bool.or(b, Bool.or(Bool.not(c), x)))):
  match a b c:
    case False{} _ _:
      {==}
    case True{} True{} _:
      {==}
    case True{} False{} False{}:
      {==}
    case True{} False{} True{}:
      f({==}, {==}, {==})

def start.if(a: Bool, b: Bool, -x: Bool, f: @p: Boo.True(a) -> @r: Boo.True(b) -> Boo.True(x)) -> Boo.True(Bool.or(Bool.not(Bool.and(a, b)), x)):
  match a b:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      f({==}, {==})

# the object of the blocks bs of the home h names what these name, but for h
def names(+h: Nt.Home, +bs: List<&2, Fl.Block>, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Boo.True(P.Names(~Tune.limits(), Ob.Obj, Bui.Obj.homes, Ob.Obj.of, h, bs, s, k)):
  names.if(Fs.Blocks.are_of(bs, h, 0n), Nt.Home.is_eq(h, Nt.Home.def{s, k}), Fun.Funs.has(Sl.Home.funs(~Tune.limits(), bs), s, k), Bp.Homes.has(Bui.Obj.homes(Ob.Obj.of(Sl.Home.funs(~Tune.limits(), bs))), Nt.Home.def{s, k}),
    o => e => x => Wo.obj.homes(Ob.Obj.of(Sl.Home.funs(~Tune.limits(), bs)), s, k, Wo.funs.has(Sl.Home.funs(~Tune.limits(), bs), Ob.Obj.empty(), s, k, Boo.or.l(Fun.Funs.has(Sl.Home.funs(~Tune.limits(), bs), s, k), Wo.Obj.has(Ob.Obj.empty(), s, k), x), Jn.home.apart(~Tune.limits(), bs, h, 0n, s, k, o, e))))

# the object of the runtime rt, with the functions of the blocks bs
def Start.of(rt: Ob.Obj, bs: List<&2, Fl.Block>) -> List<&2, Nt.Home>:
  Bui.Obj.homes(Lk.Runtime.with(rt, Sl.Home.funs(~Tune.limits(), bs)))

def start.names(+rt: Ob.Obj, +bs: List<&2, Fl.Block>, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Boo.True(Bool.or(Bool.not(Bool.and(Fs.Blocks.are_of(bs, Nt.Home.rt{}, Fs.Prog.start()), Fun.Funs.has(Sl.Home.funs(~Tune.limits(), bs), s, k))), Bp.Homes.has(Start.of(rt, bs), Nt.Home.def{s, k}))):
  start.if(Fs.Blocks.are_of(bs, Nt.Home.rt{}, Fs.Prog.start()), Fun.Funs.has(Sl.Home.funs(~Tune.limits(), bs), s, k), Bp.Homes.has(Start.of(rt, bs), Nt.Home.def{s, k}),
    o => x => Wo.obj.homes(Lk.Runtime.with(rt, Sl.Home.funs(~Tune.limits(), bs)), s, k, Wo.with.start(rt, Sl.Home.funs(~Tune.limits(), bs), s, k, x, Jn.home.apart(~Tune.limits(), bs, Nt.Home.rt{}, Fs.Prog.start(), s, k, o, {==}))))

# the homes that start the walk: those of the runtime, with the functions that start the program
def Start.homes(+rt: Ob.Obj, +kn: Bd.Known) -> List<&2, Nt.Home>:
  Ob.Obj.homes(Lk.Runtime.with(rt, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), kn))), Nil{})

# FACT: the homes of the walk are a program of the book
def homes.ok(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +qs: List<&2, H.Item<Ob.Obj>>, f: O.Facts(Ob.Obj, Bui.Obj.homes, qs, Start.homes(rt, Bd.Known.of(~Tune.limits(), n, ds)), g => The.obj(n, ds, g))) -> Bp.Homes.are_ok(~Tune.limits(), n, ds, P.Items.old(Ob.Obj, qs, Nil{})):
  P.old.ok(~Tune.limits(), ~Ob.Obj, ~Bui.Obj.homes, ~Ob.Obj.of, ~names, qs, n, ds, Start.homes(rt, Bd.Known.of(~Tune.limits(), n, ds)), P.start.named(~Tune.limits(), ~Ob.Obj, ~Start.of, ~start.names, rt, n, ds), f)

# The module
# ----------

# the program that Build links for the book ds
def linked.prog(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +qs: List<&2, H.Item<Ob.Obj>>, +w: Wk.Walk<Bd.Book, Ob.Obj>, h: O.Ended(Ob.Obj, Bui.Obj.homes, Bd.Book, w, Start.homes(rt, Bd.Known.of(~Tune.limits(), n, ds)), g => The.obj(n, ds, g), y => q => {y == Bd.Book{Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)} : Bd.Book}, qs), io: S.Items.ok(Ob.Obj, Bui.Obj.homes, qs, Start.homes(rt, Bd.Known.of(~Tune.limits(), n, ds)), g => The.obj(n, ds, g))) ->
  {Bui.Walk.linked(w, Lk.Runtime.with(rt, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds))))) == Nu.Parts.linked(Lk.Runtime.with(rt, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds)))), Ls.Parts.objs(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), P.Items.old(Ob.Obj, qs, Nil{}), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds))))) : Lk.Linked}:
  +kn = Bd.Known.of(~Tune.limits(), n, ds)
  +r2 = Lk.Runtime.with(rt, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), kn)))
  %Equal.sym(List<&2, Nu.Part>, Ls.Parts.objs(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), P.Items.old(Ob.Obj, qs, Nil{}), Bd.Defs.of(ds), kn))), Wb.Items.parts(qs, Nil{}), parts.same(qs, Nil{}, Bd.Defs.of(ds), kn, Start.homes(rt, kn), io)) : {Bui.Walk.linked(w, r2) == Nu.Parts.linked(r2, _) : Lk.Linked}
  Wb.linked.same(w, r2, qs, Start.homes(rt, kn), g => The.obj(n, ds, g), y => q => {y == Bd.Book{Bd.Defs.of(ds), kn} : Bd.Book}, h)

# w is the module of the program of the book ds with some homes. rt: the object of the runtime
def Module.from(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, hs => Sigma<&2, &2, Bp.Homes.are_ok(~Tune.limits(), n, ds, hs), _ =>
    {Lk.Linked.module(Nu.Parts.linked(Lk.Runtime.with(rt, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds)))), Ls.Parts.objs(Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)))))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}>>

def facts.items(+qs: List<&2, H.Item<Ob.Obj>>, +ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, f: O.Facts(Ob.Obj, Bui.Obj.homes, qs, ss, obj)) -> S.Items.ok(Ob.Obj, Bui.Obj.homes, qs, ss, obj):
  (io, _) = f
  io

# a walk k of the book ds that starts with the homes of rt, and the module w of what it links
def module.from(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, +k: Wk.Walk<Bd.Book, Ob.Obj>, h: O.Walked(Ob.Obj, Bui.Obj.homes, Bd.Book, k, Start.homes(rt, Bd.Known.of(~Tune.limits(), n, ds)), g => The.obj(n, ds, g), y => q => {y == Bd.Book{Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)} : Bd.Book}),
  e: {Lk.Linked.module(Bui.Walk.linked(k, Lk.Runtime.with(rt, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds)))))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Module.from(rt, n, ds, w):
  (+qs, +x) = h
  +f = {Swb.ended.facts(Ob.Obj, Bui.Obj.homes, Bd.Book, k, Start.homes(rt, Bd.Known.of(~Tune.limits(), n, ds)), g => The.obj(n, ds, g), y => q => {y == Bd.Book{Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)} : Bd.Book}, qs, x) : O.Facts(Ob.Obj, Bui.Obj.homes, qs, Start.homes(rt, Bd.Known.of(~Tune.limits(), n, ds)), g => The.obj(n, ds, g))}
  (P.Items.old(Ob.Obj, qs, Nil{}), (homes.ok(rt, n, ds, qs, f),
    (%linked.prog(rt, n, ds, qs, k, x, facts.items(qs, Start.homes(rt, Bd.Known.of(~Tune.limits(), n, ds)), g => The.obj(n, ds, g), f)) : {Lk.Linked.module(_) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; e)))

# the module of a source is that of its program
def source.module(+c: Rup.Source) -> {Lk.Linked.module(Ls.Source.linked(c)) == Ls.Source.module(c) : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

def source.linked(+rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>, +ps: List<&2, Nt.Part>) -> {Nu.Parts.linked(Lk.Runtime.with(Ob.Obj.of(rs), ss), Ls.Parts.objs(ps)) == Ls.Source.linked(Rup.Source{rs, ss, ps}) : Lk.Linked}:
  Wb.linked.eq(Nu.Parts.linked(Lk.Runtime.with(Ob.Obj.of(rs), ss), Ls.Parts.objs(ps)), Ls.Source.linked(Rup.Source{rs, ss, ps}), ({==}, ({==}, ({==}, ({==}, {==})))))

# what the walk of the book links
def book.same(+rt: Ob.Obj, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known) ->
  {Bui.Book.module(rt, t, kn) == Lk.Linked.module(Bui.Walk.linked(Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, t, Ob.Obj.homes(Lk.Runtime.with(rt, Bd.Start.funs(kn)), Nil{}), Bd.Book{t, kn}), Lk.Runtime.with(rt, Bd.Start.funs(kn)))) : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

# the law, for a module of Module.from
def from.law(+n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, h: Module.from(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), n, ds, w)) -> Bup.Module.of(n, ds, w):
  (+hs, (ok, e)) = h
  +fs = Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds)))
  +ps = Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)))
  (hs, (ok, (%P.prog.source(~Tune.layout(), ~Tune.limits(), n, ds, hs) : {Ls.Source.module(_) == Some{w} : Maybe<&2, List<&2, Word(8n)>>};
    (%source.module(Rup.Source{Rt.Runtime.funs(~Tune.layout()), fs, ps}) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>};
      (%source.linked(Rt.Runtime.funs(~Tune.layout()), fs, ps) : {Lk.Linked.module(_) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; e)))))

def homes.is(+rt: Ob.Obj, +kn: Bd.Known) -> {Ob.Obj.homes(Lk.Runtime.with(rt, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), kn))), Nil{}) == Start.homes(rt, kn) : List<&2, Nt.Home>}:
  {==}

def obj.is(+n: Nat, +ds: List<&2, Bk.Def>) -> {(g => Wb.Obj(Bd.Book{Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)}, g)) == (g => The.obj(n, ds, g)) : @g: Nt.Home -> Maybe<&2, Ob.Obj>}:
  {==}

# a module of the book. rt: the object of the runtime, which Bend must not evaluate
def book.from(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>, e: {Bui.Book.module(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Module.from(rt, n, ds, w):
  module.from(rt, n, ds, w, Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Defs.of(ds), Start.homes(rt, Bd.Known.of(~Tune.limits(), n, ds)), Bd.Book{Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)}),
    (%obj.is(n, ds) : O.Walked(Ob.Obj, Bui.Obj.homes, Bd.Book, Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Defs.of(ds), Start.homes(rt, Bd.Known.of(~Tune.limits(), n, ds)), Bd.Book{Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)}), Start.homes(rt, Bd.Known.of(~Tune.limits(), n, ds)), g => _(g), y => q => {y == Bd.Book{Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)} : Bd.Book});
      Wb.defs.walk(Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds), Start.homes(rt, Bd.Known.of(~Tune.limits(), n, ds)))),
    (%homes.is(rt, Bd.Known.of(~Tune.limits(), n, ds)) : {Lk.Linked.module(Bui.Walk.linked(Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Defs.of(ds), _, Bd.Book{Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)}), Lk.Runtime.with(rt, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds)))))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>};
      %P.start.same(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds)) : {Lk.Linked.module(Bui.Walk.linked(Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Defs.of(ds), Ob.Obj.homes(Lk.Runtime.with(rt, _), Nil{}), Bd.Book{Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)}), Lk.Runtime.with(rt, _))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>};
      %book.same(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; e))

# LAW
def Bup.module.prog(n, ds, w, e):
  from.law(n, ds, w, book.from(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), n, ds, w, e))
