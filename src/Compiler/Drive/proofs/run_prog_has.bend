# Drive: book.has, each template of a program has its block
# =========================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/ghost.bend as Gh
import ../../Face/impl.bend as Fc
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flat/proofs/run_spec.bend as Pr
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../impl.bend as Dr
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_nat.bend as T
import ./val_num.bend as Nu
import ./call_defs.bend as Cf
import ./run.bend as N
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_lists.bend as Li
import ./run_plain.bend as Px
import ./run_homes.bend as H
import ./run_look.bend as Lo
import ./run_blocks.bend as Bs
import ./run_known.bend as Kn
import ./run_owns.bend as Ow
import ./run_has.bend as Ha
import ./run_first.bend as Fi
import ./prog_find.bend as P
import ./prog_rt.bend as Pt
import ./prog_homes.bend as Ph
import ./prog_whole.bend as W

# The program of a book
# ---------------------

def Blocks(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> List<&2, Fl.Block>:
  Fs.Prog.blocks(Bp.Book.prog(n, ds, hs))

# the blocks that start it
def Start(+ds: List<&2, Bk.Def>) -> List<&2, Fl.Block>:
  W.Start.of(Nm.Trie.get(Nv.Sig, W.Main(), Nv.Sigs.of(ds)), W.Start.infos(ds))

def start.named(+ds: List<&2, Bk.Def>) -> R.True(Fs.Blocks.are_of(Start(ds), Nt.Home.rt{}, Fs.Prog.start())):
  W.start.names(Nm.Trie.get(Nv.Sig, W.Main(), Nv.Sigs.of(ds)), W.Start.infos(ds))

def parts.named(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, ok: Bp.Homes.are_ok(n, ds, hs)) -> R.True(Fs.Parts.are_named(W.Parts.of(hs, n, ds))):
  W.parts.named(hs, n, ds, K.and.l(Bp.Homes.are_once(hs), Bp.Prog.is_closed(Bp.Book.prog(n, ds, hs), Bd.Defs.of(ds)), ok))

# a home that has a part is one of hs
def part.if(b: Bool, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +h: Nt.Home, +e: {Bp.Homes.has(hs, h) == b : Bool}, p: R.True(Fs.Parts.has(W.Parts.of(hs, n, ds), h))) -> R.True(b):
  match b:
    case True{}:
      {==}
    case False{}:
      %W.parts.none(hs, n, ds, h, e) : R.True(_)
      p

def part.home(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +h: Nt.Home, p: R.True(Fs.Parts.has(W.Parts.of(hs, n, ds), h))) -> R.True(Bp.Homes.has(hs, h)):
  part.if(Bp.Homes.has(hs, h), n, ds, hs, h, {==}, p)

# the block of a def is the one of its home
def home.block(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, ok: Bp.Homes.are_ok(n, ds, hs), +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, p: R.True(Fs.Parts.has(W.Parts.of(hs, n, ds), Nt.Home.def{s, k}))) ->
  {Fl.Block.find(Blocks(n, ds, hs), Nt.Fn.def{s, k, u}) == Fl.Block.find(W.Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Fn.def{s, k, u}) : Maybe<&2, Fl.Block>}:
  W.all.find(Start(ds), hs, n, ds, s, k, u, start.named(ds), p, parts.named(n, ds, hs, ok))

def home.there(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, ok: Bp.Homes.are_ok(n, ds, hs), +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +t: Dr.Tpl, p: R.True(Fs.Parts.has(W.Parts.of(hs, n, ds), Nt.Home.def{s, k})),
  h: Fi.There(W.Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Fn.def{s, k, u}, t)) -> Fi.There(Blocks(n, ds, hs), Nt.Fn.def{s, k, u}, t):
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Blocks(n, ds, hs), Nt.Fn.def{s, k, u}), Fl.Block.find(W.Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Fn.def{s, k, u}), home.block(n, ds, hs, ok, s, k, u, p)) :
    Sigma<&2, &2, Fl.Code, c => {_ == Some{Dr.Tpl.block(t, Nt.Fn.def{s, k, u}, c)} : Maybe<&2, Fl.Block>}>
  h

# Names of defs
# -------------

# what each case has: the def d of the book, and its home in the program
def Asks(-n: Nat, +ds: List<&2, Bk.Def>, -hs: List<&2, Nt.Home>, -s: Nt.Side, -k: List<&2, Word(8n)>, -d: Bk.Def) -> Data:
  R.P3(Bp.Homes.are_ok(n, ds, hs), S.Def.at(ds, k, d), R.True(Fs.Parts.has(W.Parts.of(hs, n, ds), Nt.Home.def{s, k})))

def asks.at(-n: Nat, -ds: List<&2, Bk.Def>, -hs: List<&2, Nt.Home>, -s: Nt.Side, -k: List<&2, Word(8n)>, -d: Bk.Def, a: Asks(n, ds, hs, s, k, d)) -> S.Def.at(ds, k, d):
  (_, (at, _)) = a
  at

# a template of the list, from a number that no other home has
def list.has(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +s: Nt.Side, +k: List<&2, Word(8n)>, -d: Bk.Def, a: Asks(n, ds, hs, s, k, d), +u: Nat, +t: Dr.Tpl, l: T.Le(Px.Side.first(s), u), e: Lo.Found(H.Tpls(n, ds, hs), Nt.Fn.def{s, k, u}, t)) ->
  Fi.There(Blocks(n, ds, hs), Nt.Fn.def{s, k, u}, t):
  (ok, (_, p)) = a
  home.there(n, ds, hs, ok, s, k, u, t, p, Ha.home.has(s, k, n, ds, u, t, Lo.def.find(n, ds, hs, s, k, u, t, l, e)))

def own.is(-E: D.Env, -f: Nt.Fn, -t: Dr.Tpl, o: S.Own(E, f, t)) -> {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}:
  (a, _) = o
  a

# the block that a call jumps to
def call.zero(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +d: Bk.Def, a: Asks(n, ds, hs, Nt.Side.call{}, k, d), +t: Dr.Tpl, w: R.True(Ph.Fn.in(Nt.Fn.call(k), Bd.Defs.of(ds), W.Parts.of(hs, n, ds))),
  e: {D.Spec.at(B.Book.env(n, ds, hs), Nt.Fn.call(k)) == Some{t} : Maybe<&2, Dr.Tpl>}) -> Fi.There(Blocks(n, ds, hs), Nt.Fn.call(k), t):
  (+ok, (+at, _)) = a
  +E = B.Book.env(n, ds, hs)
  +xs = Dr.Info.ds(S.Def.info(ds, d))
  +c = Dr.Def.code(S.Def.code(ds, d))
  %K.some.inj(Dr.Tpl, S.Call.entry(ds, d), t, Equal.trans(Maybe<&2, Dr.Tpl>, Some{S.Call.entry(ds, d)}, D.Spec.at(E, Nt.Fn.call(k)), Some{t}, Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(E, Nt.Fn.call(k)), Some{S.Call.entry(ds, d)},
    own.is(E, Nt.Fn.call(k), S.Call.entry(ds, d), Ow.first.call(ds, H.Tpls(n, ds, hs), k, d, at, B.book.entries(n, ds, hs)))), e)) : Fi.There(Blocks(n, ds, hs), Nt.Fn.call(k), _)
  Fi.takes.there(Fl.Block.find(Blocks(n, ds, hs), Nt.Fn.call(k)), Blocks(n, ds, hs), Nt.Fn.call(k), xs, c, {==},
    W.call.jump(Gh.bod(El.Book.get(ds, k)), Start(ds), hs, n, ds, k, List.length(&2, Bool, xs), (start.named(ds), parts.named(n, ds, hs, ok)), {==}, Cf.get(ds, k), Fi.info.calls(ds, k, S.Def.info(ds, d), Kn.info(ds, k, d, at)), w))

# the templates of a home are in the list of the program
def side.all(m: Maybe<&2, Bk.Def>, -s: Nt.Side, -k: List<&2, Word(8n)>, -n: Nat, -ds: List<&2, Bk.Def>, -ts: List<&2, D.Spec>, -d: Bk.Def, q: {m == Some{d} : Maybe<&2, Bk.Def>}, a: Li.All(B.Home.specs.of(m, s, n, ds), ts)) -> Li.All(B.Def.specs(s, n, ds, d), ts):
  match m:
    case Some{+d2}:
      %K.some.inj(Bk.Def, d2, d, q) : Li.All(B.Def.specs(s, n, ds, _), ts)
      a
    case None{}:
      K.none.some(Bk.Def, Li.All(B.Def.specs(s, n, ds, d), ts), d, q)

def def.all(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +s: Nt.Side, +k: List<&2, Word(8n)>, -d: Bk.Def, a: Asks(n, ds, hs, s, k, d)) -> Li.All(B.Def.specs(s, n, ds, d), H.Tpls(n, ds, hs)):
  (_, (at, p)) = a
  side.all(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), s, k, n, ds, H.Tpls(n, ds, hs), d, at, H.home.all(n, ds, hs, s, k, part.home(n, ds, hs, Nt.Home.def{s, k}, p)))

# Arguments
# ---------

def value.at(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +d: Bk.Def, a: Asks(n, ds, hs, Nt.Side.value{}, Ow.Name(ds, d), d), +u: Nat, +t: Dr.Tpl, +e: {D.Value.tpl(Dr.Info.ds(S.Def.info(ds, d)), Ow.Name(ds, d), u) == Some{t} : Maybe<&2, Dr.Tpl>},
  s: {D.Spec.at(B.Book.env(n, ds, hs), Nt.Fn.value(Ow.Name(ds, d), u)) == Some{t} : Maybe<&2, Dr.Tpl>}) -> Fi.There(Blocks(n, ds, hs), Nt.Fn.value(Ow.Name(ds, d), u), t):
  (+ok, (+at, p0)) = a
  +k = Ow.Name(ds, d)
  +p = {p0 : R.True(Fs.Parts.has(W.Parts.of(hs, n, ds), Nt.Home.def{Nt.Side.value{}, k}))}
  home.there(n, ds, hs, ok, Nt.Side.value{}, k, u, t, p,
    (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{d}, at) : Fi.There(W.Side.blocks(_, Nt.Side.value{}, Bd.Known.of(n, ds)), Nt.Fn.value(k, u), t);
      Fi.value.part(n, n, {==}, ds, hs, d, at, u, t, def.all(n, ds, hs, Nt.Side.value{}, k, d, (ok, (at, p))), e, s)))

def value.zero(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +d: Bk.Def, a: Asks(n, ds, hs, Nt.Side.value{}, k, d), +u: Nat, +t: Dr.Tpl, +e: {D.Value.tpl(Fc.Info.args(D.Info.of(ds, k)), k, u) == Some{t} : Maybe<&2, Dr.Tpl>}) ->
  Fi.There(Blocks(n, ds, hs), Nt.Fn.value(k, u), t):
  (ok, (+at, p)) = a
  +g = {Kn.name(ds, k, d, at) : {k == Ow.Name(ds, d) : List<&2, Word(8n)>}}
  +s = {own.is(B.Book.env(n, ds, hs), Nt.Fn.value(k, u), t, Ow.own.part(ds, H.Tpls(n, ds, hs), k, u, t, e)) : {D.Spec.at(B.Book.env(n, ds, hs), Nt.Fn.value(k, u)) == Some{t} : Maybe<&2, Dr.Tpl>}}
  %Equal.sym(List<&2, Word(8n)>, k, Ow.Name(ds, d), g) : Fi.There(Blocks(n, ds, hs), Nt.Fn.value(_, u), t)
  value.at(n, ds, hs, d, (%g : Asks(n, ds, hs, Nt.Side.value{}, _, d); (ok, (at, p))), u, t,
    (%g : {D.Value.tpl(Dr.Info.ds(S.Def.info(ds, d)), _, u) == Some{t} : Maybe<&2, Dr.Tpl>}; (%Kn.args(ds, k, d, at) : {D.Value.tpl(_, k, u) == Some{t} : Maybe<&2, Dr.Tpl>}; e)),
    (%g : {D.Spec.at(B.Book.env(n, ds, hs), Nt.Fn.value(_, u)) == Some{t} : Maybe<&2, Dr.Tpl>}; s))

# Lists of arguments
# ------------------

def tree.zero(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +d: Bk.Def, +a: Asks(n, ds, hs, Nt.Side.tree{}, k, d), +u: Nat, +t: Dr.Tpl, e: {D.Tree.tpl(Fc.Info.args(D.Info.of(ds, k)), k, u) == Some{t} : Maybe<&2, Dr.Tpl>}) ->
  Fi.There(Blocks(n, ds, hs), Nt.Fn.def{Nt.Side.tree{}, k, u}, t):
  +at = {asks.at(n, ds, hs, Nt.Side.tree{}, k, d, a) : S.Def.at(ds, k, d)}
  list.has(n, ds, hs, Nt.Side.tree{}, k, d, a, u, t, T.le.zero(u),
    Fi.tree.of(S.Def.code(ds, d), ds, k, u, B.Def.scope(ds, d), Dr.Info.ds(S.Def.info(ds, d)), H.Tpls(n, ds, hs), t, Kn.code(ds, k, d, at), Kn.name(ds, k, d, at), e, def.all(n, ds, hs, Nt.Side.tree{}, k, d, a)))

# The runtime and the start
# -------------------------

def rt.there(-bs: List<&2, Fl.Block>, -p: Fs.Prog, -E: D.Env, +u: Nat, -t: Dr.Tpl, h: &c: Fl.Code -> &_: {Fl.Block.find(bs, Nt.Fn.rt{u}) == Some{Dr.Tpl.block(t, Nt.Fn.rt{u}, c)} : Maybe<&2, Fl.Block>} -> N.Block.right(p, E, Nt.Fn.rt{u}, t, c)) -> Fi.There(bs, Nt.Fn.rt{u}, t):
  (+c, (e, _)) = h
  (c, e)

def start.there(-bs: List<&2, Fl.Block>, +u: Nat, -t: Dr.Tpl, h: &c: Fl.Code -> {Fl.Block.find(bs, Nt.Fn.rt{u}) == Some{Dr.Tpl.block(t, Nt.Fn.rt{u}, c)} : Maybe<&2, Fl.Block>}) -> Fi.There(bs, Nt.Fn.rt{u}, t):
  (+c, e) = h
  (c, e)

# the runtime has the numbers below the start
def start.prog(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +i: Nat, -t: Dr.Tpl, h: Fi.There(Start(ds), Nt.Fn.rt{Nat.add(Fs.Prog.start(), i)}, t)) -> Fi.There(Blocks(n, ds, hs), Nt.Fn.rt{Nat.add(Fs.Prog.start(), i)}, t):
  (+c, e) = h
  +f = {Nt.Fn.rt{Nat.add(Fs.Prog.start(), i)} : Nt.Fn}
  +ps = Fs.Parts.blocks(W.Parts.of(hs, n, ds))
  (c, (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(List.append(&2, Fl.Block, Start(ds), ps), f), P.Find.or(Fl.Block.find(Start(ds), f), Fl.Block.find(ps, f)), P.find.append(Start(ds), ps, f)) : {_ == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>};
    (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Start(ds), f), Some{Dr.Tpl.block(t, f, c)}, e) : {P.Find.or(_, Fl.Block.find(ps, f)) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}; {==})))

def from.if(hit: Bool, +j: Nt.Fn, +h: Nt.Home, +lo: Nat, +u: Nat, +v: Nat, +t0: Dr.Tpl, +rest: List<&2, D.Spec>, +t: Dr.Tpl, +a: {j == Nt.Home.fn(h, u) : Nt.Fn}, l: T.Le(lo, u), q: {Nt.Fn.is_eq(j, Nt.Home.fn(h, v)) == hit : Bool},
  e: {D.Spec.find.if(hit, t0, z => D.Spec.find(rest, Nt.Home.fn(h, v))) == Some{t} : Maybe<&2, Dr.Tpl>}, ih: Lo.Found(rest, Nt.Home.fn(h, v), t) -> T.Le(lo, v)) -> T.Le(lo, v):
  match hit:
    case True{}:
      T.le.to(lo, u, v, l, Nu.eq.nat(u, v, (%Bs.fn.number(h, u, v) : R.True(_); (%a : {Nt.Fn.is_eq(_, Nt.Home.fn(h, v)) == True{} : Bool}; q))))
    case False{}:
      ih(e)

# a name that the list has, has a number from lo on
def found.from(ss: List<&2, D.Spec>, +h: Nt.Home, +lo: Nat, +v: Nat, +t: Dr.Tpl, n: Li.Named(ss, h, lo), e: Lo.Found(ss, Nt.Home.fn(h, v), t)) -> T.Le(lo, v):
  match ss:
    case Nil{}:
      K.none.some(Dr.Tpl, T.Le(lo, v), t, e)
    case Con{D.Spec{+j, +t0, _, _}, +rest}:
      ((+u, (+a, l)), r) = n
      from.if(Nt.Fn.is_eq(j, Nt.Home.fn(h, v)), j, h, lo, u, v, t0, rest, t, a, l, {==}, e, e2 => found.from(rest, h, lo, v, t, r, e2))

def le.up(-a: Nat, -b: Nat, s: Sigma<&2, &2, Nat, i => {Nat.add(a, i) == b : Nat}>) -> Sigma<&2, &2, Nat, i => {Nat.add(1n+a, i) == 1n+b : Nat}>:
  (+i, e) = s
  (i, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(a, i), b, e))

def le.split(a: Nat, b: Nat, l: T.Le(a, b)) -> Sigma<&2, &2, Nat, i => {Nat.add(a, i) == b : Nat}>:
  match a b:
    case 0n _:
      (b, {==})
    case 1n+a2 0n:
      K.ff(Sigma<&2, &2, Nat, i => {Nat.add(1n+a2, i) == 0n : Nat}>, l)
    case 1n+(+a2) 1n+(+b2):
      le.up(a2, b2, le.split(a2, b2, l))

def start.at(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +u: Nat, +t: Dr.Tpl, e: Lo.Found(B.Start.specs(ds), Nt.Fn.rt{u}, t), s: Sigma<&2, &2, Nat, i => {Nat.add(Fs.Prog.start(), i) == u : Nat}>) -> Fi.There(Blocks(n, ds, hs), Nt.Fn.rt{u}, t):
  (+i, g0) = s
  +g = {g0 : {Nat.add(Fs.Prog.start(), i) == u : Nat}}
  %g : Fi.There(Blocks(n, ds, hs), Nt.Fn.rt{_}, t)
  start.prog(n, ds, hs, i, t, start.there(Start(ds), Nat.add(Fs.Prog.start(), i), t, Pr.start.has(ds, Pg.Program.name.main(), W.Start.infos(ds), Nt.Fn.rt{Nat.add(Fs.Prog.start(), i)}, t, (%Equal.sym(Nat, Nat.add(Fs.Prog.start(), i), u, g) : Lo.Found(B.Start.specs(ds), Nt.Fn.rt{_}, t); e))))

def start.case(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +u: Nat, +t: Dr.Tpl, +e: Lo.Found(B.Start.specs(ds), Nt.Fn.rt{u}, t)) -> Fi.There(Blocks(n, ds, hs), Nt.Fn.rt{u}, t):
  start.at(n, ds, hs, u, t, e, le.split(Fs.Prog.start(), u, found.from(B.Start.specs(ds), Nt.Home.rt{}, Fs.Prog.start(), u, t, H.fine.named(B.Start.specs(ds), Nt.Home.rt{}, Fs.Prog.start(), H.start.fine(ds)), e)))

# Each template
# -------------

def rt.case(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +u: Nat, +t: Dr.Tpl, e: {D.Spec.at(B.Book.env(n, ds, hs), Nt.Fn.rt{u}) == Some{t} : Maybe<&2, Dr.Tpl>}) -> Fi.There(Blocks(n, ds, hs), Nt.Fn.rt{u}, t):
  Lo.or.first(D.Rt.tpl(u), D.Spec.find(H.Tpls(n, ds, hs), Nt.Fn.rt{u}), t, Fi.There(Blocks(n, ds, hs), Nt.Fn.rt{u}, t), e,
    a => rt.there(Blocks(n, ds, hs), Bp.Book.prog(n, ds, hs), B.Book.env(n, ds, hs), u, t, S.rt.ok(Bp.Book.prog(n, ds, hs), B.Book.env(n, ds, hs), u, t, a)),
    b => start.case(n, ds, hs, u, t, Lo.rt.find(n, ds, hs, u, t, b)))

# s: the side of the block; k has the def d
def def.case(s: Nt.Side, u: Nat, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +d: Bk.Def, +a: Asks(n, ds, hs, s, k, d), +t: Dr.Tpl, w: R.True(Ph.Fn.in(Nt.Fn.def{s, k, u}, Bd.Defs.of(ds), W.Parts.of(hs, n, ds))),
  e: {D.Spec.at(B.Book.env(n, ds, hs), Nt.Fn.def{s, k, u}) == Some{t} : Maybe<&2, Dr.Tpl>}) -> Fi.There(Blocks(n, ds, hs), Nt.Fn.def{s, k, u}, t):
  match s u:
    case Nt.Side.call{} 0n:
      call.zero(n, ds, hs, k, d, a, t, w, e)
    case Nt.Side.call{} 1n+(+v):
      list.has(n, ds, hs, Nt.Side.call{}, k, d, a, 1n+v, t, T.le.zero(v), e)
    case Nt.Side.value{} +v:
      Lo.or.first(D.Value.tpl(Fc.Info.args(D.Info.of(ds, k)), k, v), D.Spec.find(H.Tpls(n, ds, hs), Nt.Fn.value(k, v)), t, Fi.There(Blocks(n, ds, hs), Nt.Fn.value(k, v), t), e,
        x => value.zero(n, ds, hs, k, d, a, v, t, x), y => list.has(n, ds, hs, Nt.Side.value{}, k, d, a, v, t, T.le.zero(v), y))
    case Nt.Side.tree{} +v:
      Lo.or.first(D.Tree.tpl(Fc.Info.args(D.Info.of(ds, k)), k, v), D.Spec.find(H.Tpls(n, ds, hs), Nt.Fn.def{Nt.Side.tree{}, k, v}), t, Fi.There(Blocks(n, ds, hs), Nt.Fn.def{Nt.Side.tree{}, k, v}, t), e,
        x => tree.zero(n, ds, hs, k, d, a, v, t, x), y => list.has(n, ds, hs, Nt.Side.tree{}, k, d, a, v, t, T.le.zero(v), y))

# a name without a def has no template
def none.case(-G: Type, s: Nt.Side, +u: Nat, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +t: Dr.Tpl, +g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>}, +f: {Cd.Def.find(Bw.Book.made(ds), k) == None{} : Maybe<&2, Cd.Def>},
  e: {D.Spec.at(B.Book.env(n, ds, hs), Nt.Fn.def{s, k, u}) == Some{t} : Maybe<&2, Dr.Tpl>}) -> G:
  match s:
    case Nt.Side.call{}:
      Kn.unknown(G, n, ds, hs, Nt.Side.call{}, k, u, t, g, f, e)
    case Nt.Side.value{}:
      Lo.or.first(D.Value.tpl(Fc.Info.args(D.Info.of(ds, k)), k, u), D.Spec.find(H.Tpls(n, ds, hs), Nt.Fn.value(k, u)), t, G, e,
        x => K.none.some(Dr.Tpl, G, t, (%g : {D.Value.tpl(Fc.Info.args(D.Info.made(_, ds)), k, u) == Some{t} : Maybe<&2, Dr.Tpl>}; x)), y => Kn.unknown(G, n, ds, hs, Nt.Side.value{}, k, u, t, g, f, y))
    case Nt.Side.tree{}:
      Lo.or.first(D.Tree.tpl(Fc.Info.args(D.Info.of(ds, k)), k, u), D.Spec.find(H.Tpls(n, ds, hs), Nt.Fn.def{Nt.Side.tree{}, k, u}), t, G, e,
        x => K.none.some(Dr.Tpl, G, t, (%g : {D.Tree.tpl(Fc.Info.args(D.Info.made(_, ds)), k, u) == Some{t} : Maybe<&2, Dr.Tpl>}; x)), y => Kn.unknown(G, n, ds, hs, Nt.Side.tree{}, k, u, t, g, f, y))

def has.of(f: Nt.Fn, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(n, ds, hs), +t: Dr.Tpl, +h: R.True(Bp.Homes.within([Bp.Fn.home(f)], Bd.Defs.of(ds), W.Parts.of(hs, n, ds))),
  +e: {D.Spec.at(B.Book.env(n, ds, hs), f) == Some{t} : Maybe<&2, Dr.Tpl>}) -> Fi.There(Blocks(n, ds, hs), f, t):
  match f:
    case Nt.Fn.def{+s, +k, +u}:
      +w = {K.and.l(Ph.Fn.in(Nt.Fn.def{s, k, u}, Bd.Defs.of(ds), W.Parts.of(hs, n, ds)), True{}, h) : R.True(Ph.Fn.in(Nt.Fn.def{s, k, u}, Bd.Defs.of(ds), W.Parts.of(hs, n, ds)))}
      Kn.book.case(ds, k, Fi.There(Blocks(n, ds, hs), Nt.Fn.def{s, k, u}, t), g => f0 => none.case(Fi.There(Blocks(n, ds, hs), Nt.Fn.def{s, k, u}, t), s, u, n, ds, hs, k, t, g, f0, e),
        d => at => def.case(s, u, n, ds, hs, k, d, (ok, (at, W.known.has(Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds))), Fs.Parts.has(W.Parts.of(hs, n, ds), Nt.Home.def{s, k}),
          Equal.cong(Maybe<&2, Bk.Def>, Bool, z => Maybe.is_some(&2, Bk.Def, z), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{d}, at), w))), t, w, e))
    case Nt.Fn.rt{+u}:
      rt.case(n, ds, hs, u, t, e)

def B.book.has(n, ds, hs, ok):
  f => t => h => e => has.of(f, n, ds, hs, ok, t, h, e)
