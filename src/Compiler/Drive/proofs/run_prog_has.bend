# Drive: book.has, each template of a program has its block
# =========================================================

import Base
import ../../shared.bend as Cfg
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

def Blocks(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> List<&2, Fl.Block>:
  Fs.Prog.blocks(Bp.Book.prog(~limits, n, ds, hs))

# the blocks that start it
def Start(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>) -> List<&2, Fl.Block>:
  W.Start.of(Nm.Trie.get(Nv.Sig, W.Main(), Nv.Sigs.of(ds)), W.Start.infos(~limits, ds))

def start.named(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>) -> R.True(Fs.Blocks.are_of(Start(~limits, ds), Nt.Home.rt{}, Fs.Prog.start())):
  W.start.names(Nm.Trie.get(Nv.Sig, W.Main(), Nv.Sigs.of(ds)), W.Start.infos(~limits, ds))

def parts.named(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, ok: Bp.Homes.are_ok(~limits, n, ds, hs)) -> R.True(Fs.Parts.are_named(W.Parts.of(~limits, hs, n, ds))):
  W.parts.named(~limits, hs, n, ds, K.and.l(Bp.Homes.are_once(hs), Bp.Prog.is_closed(Bp.Book.prog(~limits, n, ds, hs), Bd.Defs.of(ds)), ok))

# a home that has a part is one of hs
def part.if(~limits: Cfg.Limits, b: Bool, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +h: Nt.Home, +e: {Bp.Homes.has(hs, h) == b : Bool}, p: R.True(Fs.Parts.has(W.Parts.of(~limits, hs, n, ds), h))) -> R.True(b):
  match b:
    case True{}:
      {==}
    case False{}:
      %W.parts.none(~limits, hs, n, ds, h, e) : R.True(_)
      p

def part.home(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +h: Nt.Home, p: R.True(Fs.Parts.has(W.Parts.of(~limits, hs, n, ds), h))) -> R.True(Bp.Homes.has(hs, h)):
  part.if(~limits, Bp.Homes.has(hs, h), n, ds, hs, h, {==}, p)

# the block of a def is the one of its home
def home.block(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, ok: Bp.Homes.are_ok(~limits, n, ds, hs), +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, p: R.True(Fs.Parts.has(W.Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k}))) ->
  {Fl.Block.find(Blocks(~limits, n, ds, hs), Nt.Fn.def{s, k, u}) == Fl.Block.find(W.Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), Nt.Fn.def{s, k, u}) : Maybe<&2, Fl.Block>}:
  W.all.find(~limits, Start(~limits, ds), hs, n, ds, s, k, u, start.named(~limits, ds), p, parts.named(~limits, n, ds, hs, ok))

def home.there(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, ok: Bp.Homes.are_ok(~limits, n, ds, hs), +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +t: Dr.Tpl, p: R.True(Fs.Parts.has(W.Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k})),
  h: Fi.There(W.Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), Nt.Fn.def{s, k, u}, t)) -> Fi.There(Blocks(~limits, n, ds, hs), Nt.Fn.def{s, k, u}, t):
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Blocks(~limits, n, ds, hs), Nt.Fn.def{s, k, u}), Fl.Block.find(W.Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), Nt.Fn.def{s, k, u}), home.block(~limits, n, ds, hs, ok, s, k, u, p)) :
    Sigma<&2, &2, Fl.Code, c => {_ == Some{Dr.Tpl.block(t, Nt.Fn.def{s, k, u}, c)} : Maybe<&2, Fl.Block>}>
  h

# Names of defs
# -------------

# what each case has: the def d of the book, and its home in the program
def Asks(~limits: Cfg.Limits, -n: Nat, +ds: List<&2, Bk.Def>, -hs: List<&2, Nt.Home>, -s: Nt.Side, -k: List<&2, Word(8n)>, -d: Bk.Def) -> Data:
  R.P3(Bp.Homes.are_ok(~limits, n, ds, hs), S.Def.at(ds, k, d), R.True(Fs.Parts.has(W.Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k})))

def asks.at(~limits: Cfg.Limits, -n: Nat, -ds: List<&2, Bk.Def>, -hs: List<&2, Nt.Home>, -s: Nt.Side, -k: List<&2, Word(8n)>, -d: Bk.Def, a: Asks(~limits, n, ds, hs, s, k, d)) -> S.Def.at(ds, k, d):
  (_, (at, _)) = a
  at

# a template of the list, from a number that no other home has
def list.has(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +s: Nt.Side, +k: List<&2, Word(8n)>, -d: Bk.Def, a: Asks(~limits, n, ds, hs, s, k, d), +u: Nat, +t: Dr.Tpl, l: T.Le(Px.Side.first(s), u), e: Lo.Found(H.Tpls(~limits, n, ds, hs), Nt.Fn.def{s, k, u}, t)) ->
  Fi.There(Blocks(~limits, n, ds, hs), Nt.Fn.def{s, k, u}, t):
  (ok, (_, p)) = a
  home.there(~limits, n, ds, hs, ok, s, k, u, t, p, Ha.home.has(~limits, s, k, n, ds, u, t, Lo.def.find(~limits, n, ds, hs, s, k, u, t, l, e)))

def own.is(-E: D.Env, -f: Nt.Fn, -t: Dr.Tpl, o: S.Own(E, f, t)) -> {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}:
  (a, _) = o
  a

# the block that a call jumps to
def call.zero(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +d: Bk.Def, a: Asks(~limits, n, ds, hs, Nt.Side.call{}, k, d), +t: Dr.Tpl, w: R.True(Ph.Fn.in(Nt.Fn.call(k), Bd.Defs.of(ds), W.Parts.of(~limits, hs, n, ds))),
  e: {D.Spec.at(B.Book.env(~limits, n, ds, hs), Nt.Fn.call(k)) == Some{t} : Maybe<&2, Dr.Tpl>}) -> Fi.There(Blocks(~limits, n, ds, hs), Nt.Fn.call(k), t):
  (+ok, (+at, _)) = a
  +E = B.Book.env(~limits, n, ds, hs)
  +xs = Dr.Info.ds(S.Def.info(~limits, ds, d))
  +c = Dr.Def.code(S.Def.code(ds, d))
  %K.some.inj(Dr.Tpl, S.Call.entry(~limits, ds, d), t, Equal.trans(Maybe<&2, Dr.Tpl>, Some{S.Call.entry(~limits, ds, d)}, D.Spec.at(E, Nt.Fn.call(k)), Some{t}, Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(E, Nt.Fn.call(k)), Some{S.Call.entry(~limits, ds, d)},
    own.is(E, Nt.Fn.call(k), S.Call.entry(~limits, ds, d), Ow.first.call(~limits, ds, H.Tpls(~limits, n, ds, hs), k, d, at, B.book.entries(~limits, n, ds, hs)))), e)) : Fi.There(Blocks(~limits, n, ds, hs), Nt.Fn.call(k), _)
  Fi.takes.there(Fl.Block.find(Blocks(~limits, n, ds, hs), Nt.Fn.call(k)), Blocks(~limits, n, ds, hs), Nt.Fn.call(k), xs, c, {==},
    W.call.jump(~limits, Gh.bod(El.Book.get(ds, k)), Start(~limits, ds), hs, n, ds, k, List.length(&2, Bool, xs), (start.named(~limits, ds), parts.named(~limits, n, ds, hs, ok)), {==}, Cf.get(ds, k), Fi.info.calls(~limits, ds, k, S.Def.info(~limits, ds, d), Kn.info(~limits, ds, k, d, at)), w))

# the templates of a home are in the list of the program
def side.all(~limits: Cfg.Limits, m: Maybe<&2, Bk.Def>, -s: Nt.Side, -n: Nat, -ds: List<&2, Bk.Def>, -ts: List<&2, D.Spec>, -d: Bk.Def, q: {m == Some{d} : Maybe<&2, Bk.Def>}, a: Li.All(B.Home.specs.of(~limits, m, s, n, ds), ts)) -> Li.All(B.Def.specs(~limits, s, n, ds, d), ts):
  match m:
    case Some{+d2}:
      %K.some.inj(Bk.Def, d2, d, q) : Li.All(B.Def.specs(~limits, s, n, ds, _), ts)
      a
    case None{}:
      K.none.some(Bk.Def, Li.All(B.Def.specs(~limits, s, n, ds, d), ts), d, q)

def def.all(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +s: Nt.Side, +k: List<&2, Word(8n)>, -d: Bk.Def, a: Asks(~limits, n, ds, hs, s, k, d)) -> Li.All(B.Def.specs(~limits, s, n, ds, d), H.Tpls(~limits, n, ds, hs)):
  (_, (at, p)) = a
  side.all(~limits, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), s, n, ds, H.Tpls(~limits, n, ds, hs), d, at, H.home.all(~limits, n, ds, hs, s, k, part.home(~limits, n, ds, hs, Nt.Home.def{s, k}, p)))

# Arguments
# ---------

def value.at(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +d: Bk.Def, a: Asks(~limits, n, ds, hs, Nt.Side.value{}, Ow.Name(ds, d), d), +u: Nat, +t: Dr.Tpl, +e: {D.Value.tpl(Dr.Info.ds(S.Def.info(~limits, ds, d)), Ow.Name(ds, d), u) == Some{t} : Maybe<&2, Dr.Tpl>},
  s: {D.Spec.at(B.Book.env(~limits, n, ds, hs), Nt.Fn.value(Ow.Name(ds, d), u)) == Some{t} : Maybe<&2, Dr.Tpl>}) -> Fi.There(Blocks(~limits, n, ds, hs), Nt.Fn.value(Ow.Name(ds, d), u), t):
  (+ok, (+at, p0)) = a
  +k = Ow.Name(ds, d)
  +p = {p0 : R.True(Fs.Parts.has(W.Parts.of(~limits, hs, n, ds), Nt.Home.def{Nt.Side.value{}, k}))}
  home.there(~limits, n, ds, hs, ok, Nt.Side.value{}, k, u, t, p,
    (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{d}, at) : Fi.There(W.Side.blocks(~limits, _, Nt.Side.value{}, Bd.Known.of(~limits, n, ds)), Nt.Fn.value(k, u), t);
      Fi.value.part(~limits, n, n, {==}, ds, hs, d, at, u, t, def.all(~limits, n, ds, hs, Nt.Side.value{}, k, d, (ok, (at, p))), e, s)))

def value.zero(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +d: Bk.Def, a: Asks(~limits, n, ds, hs, Nt.Side.value{}, k, d), +u: Nat, +t: Dr.Tpl, +e: {D.Value.tpl(Fc.Info.args(D.Info.of(~limits, ds, k)), k, u) == Some{t} : Maybe<&2, Dr.Tpl>}) ->
  Fi.There(Blocks(~limits, n, ds, hs), Nt.Fn.value(k, u), t):
  (ok, (+at, p)) = a
  +g = {Kn.name(~limits, ds, k, d, at) : {k == Ow.Name(ds, d) : List<&2, Word(8n)>}}
  +s = {own.is(B.Book.env(~limits, n, ds, hs), Nt.Fn.value(k, u), t, Ow.own.part(~limits, ds, H.Tpls(~limits, n, ds, hs), k, u, t, e)) : {D.Spec.at(B.Book.env(~limits, n, ds, hs), Nt.Fn.value(k, u)) == Some{t} : Maybe<&2, Dr.Tpl>}}
  %Equal.sym(List<&2, Word(8n)>, k, Ow.Name(ds, d), g) : Fi.There(Blocks(~limits, n, ds, hs), Nt.Fn.value(_, u), t)
  value.at(~limits, n, ds, hs, d, (%g : Asks(~limits, n, ds, hs, Nt.Side.value{}, _, d); (ok, (at, p))), u, t,
    (%g : {D.Value.tpl(Dr.Info.ds(S.Def.info(~limits, ds, d)), _, u) == Some{t} : Maybe<&2, Dr.Tpl>}; (%Kn.args(~limits, ds, k, d, at) : {D.Value.tpl(_, k, u) == Some{t} : Maybe<&2, Dr.Tpl>}; e)),
    (%g : {D.Spec.at(B.Book.env(~limits, n, ds, hs), Nt.Fn.value(_, u)) == Some{t} : Maybe<&2, Dr.Tpl>}; s))

# Lists of arguments
# ------------------

def tree.zero(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +d: Bk.Def, +a: Asks(~limits, n, ds, hs, Nt.Side.tree{}, k, d), +u: Nat, +t: Dr.Tpl, e: {D.Tree.tpl(Fc.Info.args(D.Info.of(~limits, ds, k)), k, u) == Some{t} : Maybe<&2, Dr.Tpl>}) ->
  Fi.There(Blocks(~limits, n, ds, hs), Nt.Fn.def{Nt.Side.tree{}, k, u}, t):
  +at = {asks.at(~limits, n, ds, hs, Nt.Side.tree{}, k, d, a) : S.Def.at(ds, k, d)}
  list.has(~limits, n, ds, hs, Nt.Side.tree{}, k, d, a, u, t, T.le.zero(u),
    Fi.tree.of(~limits, S.Def.code(ds, d), ds, k, u, B.Def.scope(~limits, ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), H.Tpls(~limits, n, ds, hs), t, Kn.code(~limits, ds, k, d, at), Kn.name(~limits, ds, k, d, at), e, def.all(~limits, n, ds, hs, Nt.Side.tree{}, k, d, a)))

# The runtime and the start
# -------------------------

def rt.there(-bs: List<&2, Fl.Block>, -p: Fs.Prog, -E: D.Env, +u: Nat, -t: Dr.Tpl, h: &c: Fl.Code -> &_: {Fl.Block.find(bs, Nt.Fn.rt{u}) == Some{Dr.Tpl.block(t, Nt.Fn.rt{u}, c)} : Maybe<&2, Fl.Block>} -> N.Block.right(p, E, Nt.Fn.rt{u}, t, c)) -> Fi.There(bs, Nt.Fn.rt{u}, t):
  (+c, (e, _)) = h
  (c, e)

def start.there(-bs: List<&2, Fl.Block>, +u: Nat, -t: Dr.Tpl, h: &c: Fl.Code -> {Fl.Block.find(bs, Nt.Fn.rt{u}) == Some{Dr.Tpl.block(t, Nt.Fn.rt{u}, c)} : Maybe<&2, Fl.Block>}) -> Fi.There(bs, Nt.Fn.rt{u}, t):
  (+c, e) = h
  (c, e)

# the runtime has the numbers below the start
def start.prog(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +i: Nat, -t: Dr.Tpl, h: Fi.There(Start(~limits, ds), Nt.Fn.rt{Nat.add(Fs.Prog.start(), i)}, t)) -> Fi.There(Blocks(~limits, n, ds, hs), Nt.Fn.rt{Nat.add(Fs.Prog.start(), i)}, t):
  (+c, e) = h
  +f = {Nt.Fn.rt{Nat.add(Fs.Prog.start(), i)} : Nt.Fn}
  +ps = Fs.Parts.blocks(W.Parts.of(~limits, hs, n, ds))
  (c, (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(List.append(&2, Fl.Block, Start(~limits, ds), ps), f), P.Find.or(Fl.Block.find(Start(~limits, ds), f), Fl.Block.find(ps, f)), P.find.append(Start(~limits, ds), ps, f)) : {_ == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>};
    (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Start(~limits, ds), f), Some{Dr.Tpl.block(t, f, c)}, e) : {P.Find.or(_, Fl.Block.find(ps, f)) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}; {==})))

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

def start.at(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +u: Nat, +t: Dr.Tpl, e: Lo.Found(B.Start.specs(~limits, ds), Nt.Fn.rt{u}, t), s: Sigma<&2, &2, Nat, i => {Nat.add(Fs.Prog.start(), i) == u : Nat}>) -> Fi.There(Blocks(~limits, n, ds, hs), Nt.Fn.rt{u}, t):
  (+i, g0) = s
  +g = {g0 : {Nat.add(Fs.Prog.start(), i) == u : Nat}}
  %g : Fi.There(Blocks(~limits, n, ds, hs), Nt.Fn.rt{_}, t)
  start.prog(~limits, n, ds, hs, i, t, start.there(Start(~limits, ds), Nat.add(Fs.Prog.start(), i), t, Pr.start.has(ds, Pg.Program.name.main(), W.Start.infos(~limits, ds), Nt.Fn.rt{Nat.add(Fs.Prog.start(), i)}, t, (%Equal.sym(Nat, Nat.add(Fs.Prog.start(), i), u, g) : Lo.Found(B.Start.specs(~limits, ds), Nt.Fn.rt{_}, t); e))))

def start.case(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +u: Nat, +t: Dr.Tpl, +e: Lo.Found(B.Start.specs(~limits, ds), Nt.Fn.rt{u}, t)) -> Fi.There(Blocks(~limits, n, ds, hs), Nt.Fn.rt{u}, t):
  start.at(~limits, n, ds, hs, u, t, e, le.split(Fs.Prog.start(), u, found.from(B.Start.specs(~limits, ds), Nt.Home.rt{}, Fs.Prog.start(), u, t, H.fine.named(B.Start.specs(~limits, ds), Nt.Home.rt{}, Fs.Prog.start(), H.start.fine(~limits, ds)), e)))

# Each template
# -------------

def rt.case(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +u: Nat, +t: Dr.Tpl, e: {D.Spec.at(B.Book.env(~limits, n, ds, hs), Nt.Fn.rt{u}) == Some{t} : Maybe<&2, Dr.Tpl>}) -> Fi.There(Blocks(~limits, n, ds, hs), Nt.Fn.rt{u}, t):
  Lo.or.first(D.Rt.tpl(u), D.Spec.find(H.Tpls(~limits, n, ds, hs), Nt.Fn.rt{u}), t, Fi.There(Blocks(~limits, n, ds, hs), Nt.Fn.rt{u}, t), e,
    a => rt.there(Blocks(~limits, n, ds, hs), Bp.Book.prog(~limits, n, ds, hs), B.Book.env(~limits, n, ds, hs), u, t, S.rt.ok(Bp.Book.prog(~limits, n, ds, hs), B.Book.env(~limits, n, ds, hs), u, t, a)),
    b => start.case(~limits, n, ds, hs, u, t, Lo.rt.find(~limits, n, ds, hs, u, t, b)))

# s: the side of the block; k has the def d
def def.case(~limits: Cfg.Limits, s: Nt.Side, u: Nat, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +d: Bk.Def, +a: Asks(~limits, n, ds, hs, s, k, d), +t: Dr.Tpl, w: R.True(Ph.Fn.in(Nt.Fn.def{s, k, u}, Bd.Defs.of(ds), W.Parts.of(~limits, hs, n, ds))),
  e: {D.Spec.at(B.Book.env(~limits, n, ds, hs), Nt.Fn.def{s, k, u}) == Some{t} : Maybe<&2, Dr.Tpl>}) -> Fi.There(Blocks(~limits, n, ds, hs), Nt.Fn.def{s, k, u}, t):
  match s u:
    case Nt.Side.call{} 0n:
      call.zero(~limits, n, ds, hs, k, d, a, t, w, e)
    case Nt.Side.call{} 1n+(+v):
      list.has(~limits, n, ds, hs, Nt.Side.call{}, k, d, a, 1n+v, t, T.le.zero(v), e)
    case Nt.Side.value{} +v:
      Lo.or.first(D.Value.tpl(Fc.Info.args(D.Info.of(~limits, ds, k)), k, v), D.Spec.find(H.Tpls(~limits, n, ds, hs), Nt.Fn.value(k, v)), t, Fi.There(Blocks(~limits, n, ds, hs), Nt.Fn.value(k, v), t), e,
        x => value.zero(~limits, n, ds, hs, k, d, a, v, t, x), y => list.has(~limits, n, ds, hs, Nt.Side.value{}, k, d, a, v, t, T.le.zero(v), y))
    case Nt.Side.tree{} +v:
      Lo.or.first(D.Tree.tpl(Fc.Info.args(D.Info.of(~limits, ds, k)), k, v), D.Spec.find(H.Tpls(~limits, n, ds, hs), Nt.Fn.def{Nt.Side.tree{}, k, v}), t, Fi.There(Blocks(~limits, n, ds, hs), Nt.Fn.def{Nt.Side.tree{}, k, v}, t), e,
        x => tree.zero(~limits, n, ds, hs, k, d, a, v, t, x), y => list.has(~limits, n, ds, hs, Nt.Side.tree{}, k, d, a, v, t, T.le.zero(v), y))

# a name without a def has no template
def none.case(~limits: Cfg.Limits, -G: Type, s: Nt.Side, +u: Nat, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +t: Dr.Tpl, +g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>}, +f: {Cd.Def.find(Bw.Book.made(ds), k) == None{} : Maybe<&2, Cd.Def>},
  e: {D.Spec.at(B.Book.env(~limits, n, ds, hs), Nt.Fn.def{s, k, u}) == Some{t} : Maybe<&2, Dr.Tpl>}) -> G:
  match s:
    case Nt.Side.call{}:
      Kn.unknown(~limits, G, n, ds, hs, Nt.Side.call{}, k, u, t, g, f, e)
    case Nt.Side.value{}:
      Lo.or.first(D.Value.tpl(Fc.Info.args(D.Info.of(~limits, ds, k)), k, u), D.Spec.find(H.Tpls(~limits, n, ds, hs), Nt.Fn.value(k, u)), t, G, e,
        x => K.none.some(Dr.Tpl, G, t, (%g : {D.Value.tpl(Fc.Info.args(D.Info.made(~limits, _, ds)), k, u) == Some{t} : Maybe<&2, Dr.Tpl>}; x)), y => Kn.unknown(~limits, G, n, ds, hs, Nt.Side.value{}, k, u, t, g, f, y))
    case Nt.Side.tree{}:
      Lo.or.first(D.Tree.tpl(Fc.Info.args(D.Info.of(~limits, ds, k)), k, u), D.Spec.find(H.Tpls(~limits, n, ds, hs), Nt.Fn.def{Nt.Side.tree{}, k, u}), t, G, e,
        x => K.none.some(Dr.Tpl, G, t, (%g : {D.Tree.tpl(Fc.Info.args(D.Info.made(~limits, _, ds)), k, u) == Some{t} : Maybe<&2, Dr.Tpl>}; x)), y => Kn.unknown(~limits, G, n, ds, hs, Nt.Side.tree{}, k, u, t, g, f, y))

def has.of(~limits: Cfg.Limits, f: Nt.Fn, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~limits, n, ds, hs), +t: Dr.Tpl, +h: R.True(Bp.Homes.within([Bp.Fn.home(f)], Bd.Defs.of(ds), W.Parts.of(~limits, hs, n, ds))),
  +e: {D.Spec.at(B.Book.env(~limits, n, ds, hs), f) == Some{t} : Maybe<&2, Dr.Tpl>}) -> Fi.There(Blocks(~limits, n, ds, hs), f, t):
  match f:
    case Nt.Fn.def{+s, +k, +u}:
      +w = {K.and.l(Ph.Fn.in(Nt.Fn.def{s, k, u}, Bd.Defs.of(ds), W.Parts.of(~limits, hs, n, ds)), True{}, h) : R.True(Ph.Fn.in(Nt.Fn.def{s, k, u}, Bd.Defs.of(ds), W.Parts.of(~limits, hs, n, ds)))}
      Kn.book.case(ds, k, Fi.There(Blocks(~limits, n, ds, hs), Nt.Fn.def{s, k, u}, t), g => f0 => none.case(~limits, Fi.There(Blocks(~limits, n, ds, hs), Nt.Fn.def{s, k, u}, t), s, u, n, ds, hs, k, t, g, f0, e),
        d => at => def.case(~limits, s, u, n, ds, hs, k, d, (ok, (at, W.known.has(Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds))), Fs.Parts.has(W.Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k}),
          Equal.cong(Maybe<&2, Bk.Def>, Bool, z => Maybe.is_some(&2, Bk.Def, z), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{d}, at), w))), t, w, e))
    case Nt.Fn.rt{+u}:
      rt.case(~limits, n, ds, hs, u, t, e)

def B.book.has(limits, n, ds, hs, ok):
  f => t => h => e => has.of(~limits, f, n, ds, hs, ok, t, h, e)
