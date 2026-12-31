# Drive: the first frame of each block of a program
# =================================================
#
# A frame that the optimizer makes waits for a term. In a plain block, ../../Flat/proofs/offer_plain.bend says it. The
# frames of the runtime wait for terms. FACT prog.off: so it is in the whole program of a book.

import Base
import ../../shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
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
import ../../Flat/proofs/run_kind.bend as Kk
# this file fills the laws of run_kind.bend
import ../../Flat/proofs/run_defs.bend as Rd
import ../../Flat/proofs/run_flags.bend as Pf
import ../../Flat/proofs/first_push.bend as Fp
import ../../Flat/proofs/offer_plain.bend as Of
import ../../Runtime/impl.bend as Rt
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../../Build/proofs/whole.bend as Bw
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./run.bend as N
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_lists.bend as Li
import ./run_sides.bend as Sx
import ./run_ctx.bend as Cx
import ./run_plain.bend as Px
import ./run_homes.bend as H
import ./run_known.bend as Kn
import ./prog_run.bend as J
import ./prog_opt.bend as O
import ./prog_whole.bend as W
import ./val_num.bend as Nu
import ../../../Targets/Spirv/tuning.bend as Tus
import ../../../Targets/Wasm/tuning.bend as Tune

# Lists of blocks
# ---------------

def app.off(-E: D.Env, as: List<&2, Fl.Block>, -bs: List<&2, Fl.Block>, a: Of.Blocks.off(E, as), b: Of.Blocks.off(E, bs)) -> Of.Blocks.off(E, List.append(&2, Fl.Block, as, bs)):
  match as:
    case Nil{}:
      b
    case Con{x, rest}:
      (h, r) = a
      (h, app.off(E, rest, bs, r, b))

def rev.off(-E: D.Env, as: List<&2, Fl.Block>, -bs: List<&2, Fl.Block>, a: Of.Blocks.off(E, as), b: Of.Blocks.off(E, bs)) -> Of.Blocks.off(E, Fa.Blocks.rev(as, bs)):
  match as:
    case Nil{}:
      b
    case Con{+x, +rest}:
      (h, r) = a
      rev.off(E, rest, Con{x, bs}, r, (h, b))

def find.if(hit: Bool, -E: D.Env, -x: Fl.Block, -b: Fl.Block, -r: Maybe<&2, Fl.Block>, h: Of.Block.off(E, x), q: {Fl.Block.find.if(hit, x, u => r) == Some{b} : Maybe<&2, Fl.Block>}, k: {r == Some{b} : Maybe<&2, Fl.Block>} -> Of.Block.off(E, b)) -> Of.Block.off(E, b):
  match hit:
    case True{}:
      %K.some.inj(Fl.Block, x, b, q) : Of.Block.off(E, _)
      h
    case False{}:
      k(q)

def find.off(-E: D.Env, bs: List<&2, Fl.Block>, +f: Nt.Fn, -b: Fl.Block, a: Of.Blocks.off(E, bs), q: {Fl.Block.find(bs, f) == Some{b} : Maybe<&2, Fl.Block>}) -> Of.Block.off(E, b):
  match bs:
    case Nil{}:
      K.none.some(Fl.Block, Of.Block.off(E, b), b, q)
    case Con{+x, +rest}:
      (h, r) = a
      find.if(Fl.Block.is_at(x, f), E, x, b, Fl.Block.find(rest, f), h, q, z => find.off(E, rest, f, b, r, z))

# The runtime
# -----------

# its frames wait for terms
def one.off(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>) -> Of.Blocks.off(D.Env{ds, ts}, Fl.Rt.blocks()):
  (({==}, {==}), (Unit{}, (({==}, {==}), (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))))))

# What the optimizer made
# -----------------------

# what E says of the templates td of the side s
def Given(s: Nt.Side, td: List<&2, Dr.Todo>, -cx: Dr.Ctx, -E: D.Env) -> Data:
  match s:
    case Nt.Side.value{}:
      Unit
    case _:
      S.Todos.own(td, cx, E)

def todo.if(hit: Bool, -E: D.Env, +cx: Dr.Ctx, +v: Nat, +u: Nat, -t1: Dr.Tpl, -t: Dr.Tpl, -r: Maybe<&2, Dr.Tpl>, +q: {Nat.is_eq(v, u) == hit : Bool}, o: S.Own(E, Dr.Ctx.fn(cx, v), t1), e: {S.Todos.find.if(hit, t1, z => r) == Some{t} : Maybe<&2, Dr.Tpl>}, k: {r == Some{t} : Maybe<&2, Dr.Tpl>} -> Of.No(N.Fn.waits(E, Dr.Ctx.fn(cx, u)))) ->
  Of.No(N.Fn.waits(E, Dr.Ctx.fn(cx, u))):
  match hit:
    case True{}:
      (_, (_, (w, _))) = o
      %Nu.eq.nat(v, u, q) : Of.No(N.Fn.waits(E, Dr.Ctx.fn(cx, _)))
      w
    case False{}:
      k(e)

def todo.waits(td: List<&2, Dr.Todo>, -E: D.Env, +cx: Dr.Ctx, +u: Nat, -t: Dr.Tpl, o: S.Todos.own(td, cx, E), e: {S.Todos.find(td, u) == Some{t} : Maybe<&2, Dr.Tpl>}) -> Of.No(N.Fn.waits(E, Dr.Ctx.fn(cx, u))):
  match td:
    case Nil{}:
      K.none.some(Dr.Tpl, Of.No(N.Fn.waits(E, Dr.Ctx.fn(cx, u))), t, e)
    case Con{Dr.Todo{+v, +t1}, +rest}:
      (a, r) = o
      todo.if(Nat.is_eq(v, u), E, cx, v, u, t1, t, S.Todos.find(rest, u), {==}, a, e, z => todo.waits(rest, E, cx, u, t, r, z))

def given.waits(s: Nt.Side, +td: List<&2, Dr.Todo>, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +d: Cd.Def, +ns: Dr.Infos, +u: Nat, -t: Dr.Tpl, g: Given(s, td, Dr.Ctx{Nt.Home.def{s, k}, d, ns}, D.Env{ds, ts}), e: {S.Todos.find(td, u) == Some{t} : Maybe<&2, Dr.Tpl>}) ->
  Of.No(N.Fn.waits(D.Env{ds, ts}, Nt.Home.fn(Nt.Home.def{s, k}, u))):
  match s:
    case Nt.Side.value{}:
      {==}
    case Nt.Side.call{}:
      todo.waits(td, D.Env{ds, ts}, Dr.Ctx{Nt.Home.def{Nt.Side.call{}, k}, d, ns}, u, t, g, e)
    case Nt.Side.tree{}:
      todo.waits(td, D.Env{ds, ts}, Dr.Ctx{Nt.Home.def{Nt.Side.tree{}, k}, d, ns}, u, t, g, e)

# d: the code after the push
def frame.off(+s: Nt.Side, +td: List<&2, Dr.Todo>, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +d: Cd.Def, +ns: Dr.Infos, +l: Of.Lists(D.Env{ds, ts}, Nt.Home.def{s, k}), g: Given(s, td, Dr.Ctx{Nt.Home.def{s, k}, d, ns}, D.Env{ds, ts}), -f: Nt.Fn, -as: List<&2, Fl.Atom>,
  h: J.Push.to(f, as, Dr.Ctx{Nt.Home.def{s, k}, d, ns}, td)) -> Of.Fine(D.Env{ds, ts}, f):
  (+u, (+t, (a, (b, _)))) = h
  %Equal.sym(Nt.Fn, f, Nt.Home.fn(Nt.Home.def{s, k}, u), a) : Of.Fine(D.Env{ds, ts}, _)
  Of.fine.of(D.Env{ds, ts}, Nt.Home.def{s, k}, u, l, given.waits(s, td, ds, ts, k, d, ns, u, t, g, b))

def code.off(c: Fl.Code, +s: Nt.Side, +td: List<&2, Dr.Todo>, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +d: Cd.Def, +ns: Dr.Infos, +l: Of.Lists(D.Env{ds, ts}, Nt.Home.def{s, k}), +g: Given(s, td, Dr.Ctx{Nt.Home.def{s, k}, d, ns}, D.Env{ds, ts}), h: J.Code.to(c, Dr.Ctx{Nt.Home.def{s, k}, d, ns}, td)) -> Of.Off(D.Env{ds, ts}, c):
  match c:
    case Fl.Code.push{+f, +as, +e}:
      (a, _) = h
      Of.unless.if(Of.Dbl(e), Of.Fine(D.Env{ds, ts}, f), frame.off(s, td, ds, ts, k, d, ns, l, g, f, as, a))
    case Fl.Code.op{_, +e}:
      code.off(e, s, td, ds, ts, k, d, ns, l, g, h)
    case Fl.Code.open{_, +e}:
      code.off(e, s, td, ds, ts, k, d, ns, l, g, h)
    case Fl.Code.split{_, _, +e}:
      code.off(e, s, td, ds, ts, k, d, ns, l, g, h)
    case Fl.Code.unpair{_, +e}:
      code.off(e, s, td, ds, ts, k, d, ns, l, g, h)
    case Fl.Code.pair{_, _, +e}:
      code.off(e, s, td, ds, ts, k, d, ns, l, g, h)
    case Fl.Code.data{_, +e}:
      code.off(e, s, td, ds, ts, k, d, ns, l, g, h)
    case Fl.Code.rfl{_, +e}:
      code.off(e, s, td, ds, ts, k, d, ns, l, g, h)
    case Fl.Code.norm{_, +e}:
      code.off(e, s, td, ds, ts, k, d, ns, l, g, h)
    case Fl.Code.mat{_, _, _, _}:
      Unit{}
    case Fl.Code.arm{_, _, _, _, _, _}:
      Unit{}
    case Fl.Code.more{_, _, _}:
      Unit{}
    case Fl.Code.num{_, _, _, _}:
      Unit{}
    case Fl.Code.test{_, _, _, _, _}:
      Unit{}
    case Fl.Code.len{_, _, _}:
      Unit{}
    case Fl.Code.at{_, _, _, _, _}:
      Unit{}
    case Fl.Code.put{_, _, _, _, _, _}:
      Unit{}
    case Fl.Code.ret{_}:
      Unit{}
    case Fl.Code.eval{_}:
      Unit{}
    case Fl.Code.app{_, _, _}:
      Unit{}
    case Fl.Code.apply{_, _, _}:
      Unit{}
    case Fl.Code.jump{_, _}:
      Unit{}
    case Fl.Code.min{_, _}:
      Unit{}
    case Fl.Code.stuck{}:
      Unit{}

def blocks.off(bs: List<&2, Fl.Block>, +s: Nt.Side, +td: List<&2, Dr.Todo>, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +d: Cd.Def, +ns: Dr.Infos, +l: Of.Lists(D.Env{ds, ts}, Nt.Home.def{s, k}), +g: Given(s, td, Dr.Ctx{Nt.Home.def{s, k}, d, ns}, D.Env{ds, ts}), h: O.Blocks.to(bs, Dr.Ctx{Nt.Home.def{s, k}, d, ns}, td)) ->
  Of.Blocks.off(D.Env{ds, ts}, bs):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{_, Fl.Way.frame{}, _, +c}, +rest}:
      (a, b) = h
      (code.off(c, s, td, ds, ts, k, d, ns, l, g, a), blocks.off(rest, s, td, ds, ts, k, d, ns, l, g, b))
    case Con{Fl.Block{_, Fl.Way.run{}, _, _}, +rest}:
      (_, b) = h
      (Unit{}, blocks.off(rest, s, td, ds, ts, k, d, ns, l, g, b))
    case Con{Fl.Block{_, Fl.Way.exp{}, _, _}, +rest}:
      (_, b) = h
      (Unit{}, blocks.off(rest, s, td, ds, ts, k, d, ns, l, g, b))
    case Con{Fl.Block{_, Fl.Way.fun{_}, _, _}, +rest}:
      (_, b) = h
      (Unit{}, blocks.off(rest, s, td, ds, ts, k, d, ns, l, g, b))

# only the names of a cx count
def given.call(td: List<&2, Dr.Todo>, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +d: Cd.Def, +ns: Dr.Infos, +ns2: Dr.Infos, a: Li.All(B.Todos.specs(td, Dr.Ctx{Nt.Home.def{Nt.Side.call{}, k}, d, ns}), ts)) ->
  S.Todos.own(td, Dr.Ctx{Nt.Home.def{Nt.Side.call{}, k}, d, ns2}, D.Env{ds, ts}):
  match td:
    case Nil{}:
      Unit{}
    case Con{Dr.Todo{+u, +t}, +rest}:
      (h, a2) = a
      (Sx.own.call(ds, ts, k, u, t, h), given.call(rest, ds, ts, k, d, ns, ns2, a2))

# the optimizer writes the calls and the values
def Side.opt(s: Nt.Side) -> Bool:
  match s:
    case Nt.Side.tree{}:
      False{}
    case _:
      True{}

def given.of(s: Nt.Side, +td: List<&2, Dr.Todo>, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +d: Cd.Def, +ns: Dr.Infos, +ns2: Dr.Infos, c: Of.Yes(Side.opt(s)), a: Li.All(B.Todos.specs(td, Dr.Ctx{Nt.Home.def{s, k}, d, ns}), ts)) ->
  Given(s, td, Dr.Ctx{Nt.Home.def{s, k}, d, ns2}, D.Env{ds, ts}):
  match s:
    case Nt.Side.value{}:
      Unit{}
    case Nt.Side.call{}:
      given.call(td, ds, ts, k, d, ns, ns2, a)
    case Nt.Side.tree{}:
      K.ff(Given(Nt.Side.tree{}, td, Dr.Ctx{Nt.Home.def{Nt.Side.tree{}, k}, d, ns2}, D.Env{ds, ts}), c)

def lists.opt(s: Nt.Side, -E: D.Env, -k: List<&2, Word(8n)>, c: Of.Yes(Side.opt(s))) -> Of.Lists(E, Nt.Home.def{s, k}):
  match s:
    case Nt.Side.value{}:
      Unit{}
    case Nt.Side.call{}:
      Unit{}
    case Nt.Side.tree{}:
      K.ff(Of.Lists(E, Nt.Home.def{Nt.Side.tree{}, k}), c)

# fit: it keeps these blocks
def made.if(fit: Bool, +bs: List<&2, Fl.Block>, -lg: List<&2, Dr.Choice>, -flat: Unit -> List<&2, Fl.Block>, -plain: Unit -> List<&2, D.Spec>, +w: Dr.World, +s: Nt.Side, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +d: Cd.Def, +ns: Dr.Infos, +ns2: Dr.Infos, +c: Of.Yes(Side.opt(s)),
  h: O.Blocks.to(bs, Dr.Ctx{Nt.Home.def{s, k}, d, ns2}, S.World.todos(w)), a: Li.All(B.Blocks.specs.if(fit, w, Dr.Ctx{Nt.Home.def{s, k}, d, ns}, plain), ts), q: Li.All(plain(Unit{}), ts) -> Of.Blocks.off(D.Env{ds, ts}, flat(Unit{}))) -> Of.Blocks.off(D.Env{ds, ts}, Bp.Opt.blocks(Dr.Opt.if(fit, bs, lg, flat))):
  match fit:
    case True{}:
      rev.off(D.Env{ds, ts}, bs, Nil{}, blocks.off(bs, s, S.World.todos(w), ds, ts, k, d, ns2, lists.opt(s, D.Env{ds, ts}, k, c), given.of(s, S.World.todos(w), ds, ts, k, d, ns, ns2, c, a), h), Unit{})
    case False{}:
      q(a)

def made.off(~limits: Cfg.Limits, r: Dr.Blocks, -flat: Unit -> List<&2, Fl.Block>, -plain: Unit -> List<&2, D.Spec>, +s: Nt.Side, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +d: Cd.Def, +ns: Dr.Infos, +t: Nm.Trie<Fc.Info>, -lo: Nat, +c: Of.Yes(Side.opt(s)),
  kn: Sx.Kept(~limits, r, Nt.Home.def{s, k}, d, t, lo), a: Li.All(B.Blocks.specs(r, Dr.Ctx{Nt.Home.def{s, k}, d, ns}, plain), ts), q: Li.All(plain(Unit{}), ts) -> Of.Blocks.off(D.Env{ds, ts}, flat(Unit{}))) -> Of.Blocks.off(D.Env{ds, ts}, Bp.Opt.blocks(Dr.Blocks.opt(r, flat))):
  match r:
    case Dr.Blocks{Some{+bs}, +w, Dr.Chooser{_, +lg}}:
      (_, (+l, (_, (_, h)))) = kn
      made.if(Dr.Blocks.fit(bs), bs, lg, flat, plain, w, s, ds, ts, k, d, ns, Dr.Infos{t, l}, c, h, a, q)
    case Dr.Blocks{None{}, _, _}:
      q(a)

# The blocks of a side
# --------------------

def def.kinds(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, +at: S.Def.at(ds, k, d)) -> Kk.Df(S.Def.code(ds, d), Bw.Book.made(ds)):
  +cd = S.Def.code(ds, d)
  Kk.def.kinds(ds, d, (%Kn.name(~limits, ds, k, d, at) : {Cd.Def.find(Bw.Book.made(ds), _) == Some{cd} : Maybe<&2, Cd.Def>}; Kn.code(~limits, ds, k, d, at)))

def plain.off(~limits: Cfg.Limits, +s: Nt.Side, +ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +d: Bk.Def, +at: S.Def.at(ds, k, d), a: Li.All(Ps.Side.specs(s, ns, Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d)), ts)) ->
  Of.Blocks.off(D.Env{ds, ts}, Pl.Side.blocks(s, ns, Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))):
  Of.side.off(s, S.Def.code(ds, d), Dr.Info.ds(S.Def.info(~limits, ds, d)), ns, D.Env{ds, ts}, def.kinds(~limits, ds, k, d, at), Fp.def.ok(Bw.Book.found(ds), Nv.Sigs.of(ds), d), Px.side.has(~limits, s, ns, Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d), ds, ts, a))

def call.off(~limits: Cfg.Limits, +p: Nat, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +d: Bk.Def, +at: S.Def.at(ds, k, d), a: Li.All(B.Def.specs(~limits, Nt.Side.call{}, 1n+p, ds, d), ts)) ->
  Of.Blocks.off(D.Env{ds, ts}, Bp.Opt.blocks(Dr.Call.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d)))):
  +c = S.Def.code(ds, d)
  +z = Fc.Def.size(c)
  +i = S.Def.info(~limits, ds, d)
  +ns = B.Def.own(~limits, ds, d)
  %Equal.sym(Dr.Opt, Dr.Call.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d)), Dr.Blocks.opt(Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.call{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), x => Fa.Def.call(Dr.Infos.defs(B.Def.infos(~limits, ds, d)), Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))), Cx.call.opt(~limits, p, ds, d)) :
    Of.Blocks.off(D.Env{ds, ts}, Bp.Opt.blocks(_))
  made.off(~limits, Dr.Def.calls(~limits, c, i, S.Def.ctx(~limits, ds, Nt.Side.call{}, d), Dr.Oracle.of(~limits, 1n+p, z), Dr.Acts.of(~limits, z)), x => Fa.Def.call(Dr.Infos.defs(B.Def.infos(~limits, ds, d)), Dr.Info.ds(i), c), x => Ps.Side.specs(Nt.Side.call{}, ns, Dr.Info.ds(i), c),
    Nt.Side.call{}, ds, ts, Cd.Def.name(c), c, B.Def.infos(~limits, ds, d), ns, 1n, {==}, Cx.call.kept(~limits, p, ds, d), (%Cx.call.open(~limits, p, ds, d) : Li.All(_, ts); a), a2 => plain.off(~limits, Nt.Side.call{}, ns, ds, ts, k, d, at, a2))

def value.off(~limits: Cfg.Limits, +p: Nat, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +d: Bk.Def, +at: S.Def.at(ds, k, d), a: Li.All(B.Def.specs(~limits, Nt.Side.value{}, 1n+p, ds, d), ts)) ->
  Of.Blocks.off(D.Env{ds, ts}, Bp.Opt.blocks(Dr.Value.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d)))):
  +c = S.Def.code(ds, d)
  +z = Fc.Def.size(c)
  +i = S.Def.info(~limits, ds, d)
  +ns = B.Def.own(~limits, ds, d)
  %Equal.sym(Dr.Opt, Dr.Value.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d)), Dr.Blocks.opt(Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(S.Def.code(ds, d))), Dr.Acts.of(~limits, Fc.Def.size(S.Def.code(ds, d)))), x => Fa.Def.value(Dr.Info.ds(S.Def.info(~limits, ds, d)), S.Def.code(ds, d))), Cx.value.opt(~limits, p, ds, d)) :
    Of.Blocks.off(D.Env{ds, ts}, Bp.Opt.blocks(_))
  made.off(~limits, Dr.Def.values(~limits, c, i, S.Def.ctx(~limits, ds, Nt.Side.value{}, d), Dr.Oracle.of(~limits, 1n+p, z), Dr.Acts.of(~limits, z)), x => Fa.Def.value(Dr.Info.ds(i), c), x => Ps.Side.specs(Nt.Side.value{}, ns, Dr.Info.ds(i), c),
    Nt.Side.value{}, ds, ts, Cd.Def.name(c), c, B.Def.infos(~limits, ds, d), ns, List.length(&2, Bool, Dr.Info.ds(i)), {==}, Cx.value.kept(~limits, p, ds, d, H.own.info(~limits, ds, d)), (%Cx.value.open(~limits, p, ds, d) : Li.All(_, ts); a), a2 => plain.off(~limits, Nt.Side.value{}, ns, ds, ts, k, d, at, a2))

def def.off(~limits: Cfg.Limits, s: Nt.Side, n: Nat, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +d: Bk.Def, +at: S.Def.at(ds, k, d), a: Li.All(B.Def.specs(~limits, s, n, ds, d), ts)) -> Of.Blocks.off(D.Env{ds, ts}, Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), s, d)):
  match s n:
    case Nt.Side.call{} 0n:
      plain.off(~limits, Nt.Side.call{}, B.Def.own(~limits, ds, d), ds, ts, k, d, at, a)
    case Nt.Side.call{} 1n+(+p):
      %Equal.sym(List<&2, Fl.Block>, Bp.Def.blocks(~limits, Bd.Known.of(~limits, 1n+p, ds), Nt.Side.call{}, d), Bp.Opt.blocks(Dr.Call.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d))), Cx.blocks.call(~limits, 1n+p, ds, d)) : Of.Blocks.off(D.Env{ds, ts}, _)
      call.off(~limits, p, ds, ts, k, d, at, a)
    case Nt.Side.value{} 0n:
      plain.off(~limits, Nt.Side.value{}, B.Def.own(~limits, ds, d), ds, ts, k, d, at, a)
    case Nt.Side.value{} 1n+(+p):
      %Equal.sym(List<&2, Fl.Block>, Bp.Def.blocks(~limits, Bd.Known.of(~limits, 1n+p, ds), Nt.Side.value{}, d), Bp.Opt.blocks(Dr.Value.opt(~limits, 1n+p, B.Def.infos(~limits, ds, d), S.Def.info(~limits, ds, d), S.Def.code(ds, d))), Cx.blocks.value(~limits, 1n+p, ds, d)) : Of.Blocks.off(D.Env{ds, ts}, _)
      value.off(~limits, p, ds, ts, k, d, at, a)
    case Nt.Side.tree{} 0n:
      plain.off(~limits, Nt.Side.tree{}, B.Def.scope(~limits, ds, d), ds, ts, k, d, at, a)
    case Nt.Side.tree{} 1n+_:
      plain.off(~limits, Nt.Side.tree{}, B.Def.scope(~limits, ds, d), ds, ts, k, d, at, a)

# The program
# -----------

def part.off(~limits: Cfg.Limits, m: Maybe<&2, Bk.Def>, +n: Nat, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +s: Nt.Side, +k: List<&2, Word(8n)>, +ps: List<&2, Fs.Part>, +e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}, a: Li.All(B.Home.specs.of(~limits, m, s, n, ds), ts), r: Of.Blocks.off(D.Env{ds, ts}, Fs.Parts.blocks(ps))) ->
  Of.Blocks.off(D.Env{ds, ts}, Fs.Parts.blocks(Bp.Part.con(~limits, m, Nt.Home.def{s, k}, s, Bd.Known.of(~limits, n, ds), ps))):
  match m:
    case None{}:
      r
    case Some{+d}:
      app.off(D.Env{ds, ts}, Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), s, d), Fs.Parts.blocks(ps), def.off(~limits, s, n, ds, ts, k, d, e, a), r)

# js: some of the homes of the program
def parts.off(~limits: Cfg.Limits, js: List<&2, Nt.Home>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +h: R.True(W.Homes.sub(js, hs))) -> Of.Blocks.off(D.Env{ds, H.Tpls(~limits, n, ds, hs)}, Fs.Parts.blocks(W.Parts.of(~limits, js, n, ds))):
  match js:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.rt{}, +rest}:
      parts.off(~limits, rest, hs, n, ds, K.and.r(Bp.Homes.has(hs, Nt.Home.rt{}), W.Homes.sub(rest, hs), h))
    case Con{Nt.Home.def{+s, +k}, +rest}:
      part.off(~limits, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), n, ds, H.Tpls(~limits, n, ds, hs), s, k, W.Parts.of(~limits, rest, n, ds), {==}, H.home.all(~limits, n, ds, hs, s, k, K.and.l(Bp.Homes.has(hs, Nt.Home.def{s, k}), W.Homes.sub(rest, hs), h)),
        parts.off(~limits, rest, hs, n, ds, K.and.r(Bp.Homes.has(hs, Nt.Home.def{s, k}), W.Homes.sub(rest, hs), h)))

def Start(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>) -> List<&2, Fl.Block>:
  Fa.Start.flat(Rt.Rt.start(), W.Start.infos(~limits, ds), Nv.Book.start(Nv.Sigs.of(ds), Pg.Program.name.main()))

def start.off(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> Of.Blocks.off(D.Env{ds, H.Tpls(~limits, n, ds, hs)}, Start(~limits, ds)):
  +c = Nv.Book.start(Nv.Sigs.of(ds), Pg.Program.name.main())
  +ns = W.Start.infos(~limits, ds)
  Of.start.off(c, Rt.Rt.start(), ns, D.Env{ds, H.Tpls(~limits, n, ds, hs)}, Kk.start.kinds(ds, Pg.Program.name.main()), Fp.start.ok(Nv.Sigs.of(ds), Pg.Program.name.main()),
    Px.has.start(B.Start.specs(~limits, ds), ds, H.Tpls(~limits, n, ds, hs), 0n, H.start.all(~limits, n, ds, hs), Px.start.up(Fs.Prog.start(), ns, c), Pf.start.flags(Fs.Prog.start(), ns, c)))

# FACT
def prog.off(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> Of.Blocks.off(B.Book.env(~limits, n, ds, hs), Fs.Prog.blocks(Bp.Book.prog(~limits, n, ds, hs))):
  +E = {D.Env{ds, H.Tpls(~limits, n, ds, hs)} : D.Env}
  +ps = Fs.Parts.blocks(W.Parts.of(~limits, hs, n, ds))
  app.off(E, Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), List.append(&2, Fl.Block, Start(~limits, ds), ps)}), one.off(ds, H.Tpls(~limits, n, ds, hs)),
    app.off(E, Fl.Rt.lists(), Con{Fl.Rt.thunk(), List.append(&2, Fl.Block, Start(~limits, ds), ps)}, (Unit{}, (Unit{}, Unit{})),
      (Unit{}, app.off(E, Start(~limits, ds), ps, start.off(~limits, n, ds, hs), parts.off(~limits, hs, hs, n, ds, W.sub.refl(hs))))))

# with the limits of the targets, so that the solver sees them
def wasm.off(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> Of.Blocks.off(B.Book.env(~Tune.limits(), n, ds, hs), Fs.Prog.blocks(Bp.Book.prog(~Tune.limits(), n, ds, hs))):
  prog.off(~Tune.limits(), n, ds, hs)

def spirv.off(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> Of.Blocks.off(B.Book.env(~Tus.limits(), n, ds, hs), Fs.Prog.blocks(Bp.Book.prog(~Tus.limits(), n, ds, hs))):
  prog.off(~Tus.limits(), n, ds, hs)
