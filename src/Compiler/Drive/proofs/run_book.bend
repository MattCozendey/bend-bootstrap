# Drive: the program of a book beside its plain code
# ==================================================
#
# All blocks of the program of a book (../../Build/program.bend) have templates, the
# optimizer's own and those of the plain code, and each block is right. So a turn of the
# program gives what a turn of the plain code gives.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Naive/turns.bend as Nu
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Flat/proofs/specs.bend as Fx
import ../../Runtime/impl.bend as Rt
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../impl.bend as Dr
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D
import ./rel.bend as R
import ./run.bend as N
import ./run_spec.bend as S
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te

# Templates
# ---------

# the blocks that the optimizer made with cx
def Todos.specs(td: List<&2, Dr.Todo>, +cx: Dr.Ctx) -> List<&2, D.Spec>:
  match td:
    case Nil{}:
      td
    case Con{Dr.Todo{u, t}, rest}:
      Con{D.Spec{Dr.Ctx.fn(cx, u), t, D.Fit.terms{}, False{}}, Todos.specs(rest, cx)}

def Blocks.specs.if(fit: Bool, w: Dr.World, cx: Dr.Ctx, plain: Unit -> List<&2, D.Spec>) -> List<&2, D.Spec>:
  match fit:
    case True{}:
      Todos.specs(S.World.todos(w), cx)
    case False{}:
      plain(Unit{})

# those of b, or the plain ones when the optimizer gave up (Dr.Blocks.opt)
def Blocks.specs(b: Dr.Blocks, cx: Dr.Ctx, plain: Unit -> List<&2, D.Spec>) -> List<&2, D.Spec>:
  match b:
    case Dr.Blocks{Some{bs}, w, _}:
      Blocks.specs.if(Dr.Blocks.fit(bs), w, cx, plain)
    case Dr.Blocks{None{}, _, _}:
      plain(Unit{})

# what the names in the scope of d are
def Def.scope(+ds: List<&2, Bk.Def>, d: Bk.Def) -> Nm.Trie<Fc.Info>:
  Bd.Scope.infos(Bd.Scope.of(Bd.Def.names(d), S.Defs.ifaces(ds)))

# and that of d itself; for the optimizer, and for the plain code
def Def.infos(+ds: List<&2, Bk.Def>, +d: Bk.Def) -> Dr.Infos:
  Dr.Info.own(Def.scope(ds, d), S.Def.info(ds, d), S.Def.code(ds, d))

def opt.infos(p: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> Dr.Opt:
  Dr.Value.opt(1n+p, Def.infos(ds, d), S.Def.info(ds, d), S.Def.code(ds, d))


def Def.own(+ds: List<&2, Bk.Def>, +d: Bk.Def) -> Nm.Trie<Fc.Info>:
  Dr.Infos.defs(Def.infos(ds, d))

def specs.own(s: Nt.Side, ds: List<&2, Bk.Def>, d: Bk.Def) -> List<&2, D.Spec>:
  Fx.Side.specs(s, Def.own(ds, d), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))


# what the optimizer knows of d as a loop, before it looks at its code
def Def.loop(+ds: List<&2, Bk.Def>, +d: Bk.Def) -> Dr.Loop:
  Dr.Loop.of(Nm.Trie.get(Fc.Info, S.name.code(ds, d), Def.scope(ds, d)))

# the templates of the side s of the def d, but for the blocks call(k,0) and value(k,i),
# where the optimizer may put n defs in place of calls
def Def.specs(s: Nt.Side, n: Nat, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> List<&2, D.Spec>:
  match s n:
    case Nt.Side.call{} 0n:
      specs.own(s, ds, d)
    case Nt.Side.call{} 1n+p:
      +cx = S.Def.ctx(ds, s, d)
      +z = S.size.code(ds, d)
      Blocks.specs(Dr.Def.calls(S.Def.code(ds, d), S.Def.info(ds, d), cx, Dr.Oracle.of(1n+p, z), Dr.Acts.of(z)), cx,
        u => specs.own(s, ds, d))
    case Nt.Side.value{} 0n:
      specs.own(s, ds, d)
    case Nt.Side.value{} 1n+p:
      +cx = S.Def.ctx(ds, s, d)
      +z = S.size.code(ds, d)
      Blocks.specs(Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), cx, Dr.Oracle.of(1n+p, z), Dr.Acts.of(z)), cx,
        u => specs.own(s, ds, d))
    case Nt.Side.tree{} _:
      Fx.Side.specs(s, Def.scope(ds, d), Dr.Info.ds(S.Def.info(ds, d)), S.Def.code(ds, d))

def Home.specs.of(d: Maybe<&2, Bk.Def>, s: Nt.Side, n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, D.Spec>:
  match d:
    case Some{d0}:
      Def.specs(s, n, ds, d0)
    case None{}:
      Nil{}

def Home.specs(h: Nt.Home, n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, D.Spec>:
  match h:
    case Nt.Home.def{s, k}:
      Home.specs.of(Te.get.of(k, ds), s, n, ds)
    case Nt.Home.rt{}:
      Nil{}

def Homes.specs(hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, D.Spec>:
  match hs:
    case Nil{}:
      hs
    case Con{h, rest}:
      List.append(&2, D.Spec, Home.specs(h, n, ds), Homes.specs(rest, n, ds))

# the block where the calls of each def of kd go
def Entries.specs(kd: List<&2, Cd.Def>, +ds: List<&2, Bk.Def>) -> List<&2, D.Spec>:
  match kd:
    case Nil{}:
      kd
    case Con{+d, rest}:
      +k = Cd.Def.name(d)
      Con{D.Spec{Nt.Fn.call(k), R.Call.tpl(d, D.Env{ds, Nil{}}, k), D.Fit.terms{}, False{}}, Entries.specs(rest, ds)}

# the blocks that start the program
def Start.specs(+ds: List<&2, Bk.Def>) -> List<&2, D.Spec>:
  Fx.Start.specs(Rt.Rt.start(), Bd.Scope.infos(Bd.Scope.of([Pg.Program.name.main()], S.Defs.ifaces(ds))),
    Nv.Book.start(Nv.Sigs.of(ds), Pg.Program.name.main()))

def append.specs(+ds: List<&2, Bk.Def>, hs: List<&2, Nt.Home>, n: Nat) -> List<&2,  D.Spec>:
  List.append(&2, D.Spec, Start.specs(ds), Homes.specs(hs, n, ds))


# the templates of the program Bp.Book.prog(n, ds, hs)
def Book.env(n: Nat, +ds: List<&2, Bk.Def>, hs: List<&2, Nt.Home>) -> D.Env:
  D.Env{ds, List.append(&2, D.Spec, Entries.specs(Bw.Book.made(ds), ds), append.specs(ds, hs, n))}

# LAW: a call of each def has its block
law book.entries:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  for +hs: List<&2, Nt.Home>
  S.Entries(Book.env(n, ds, hs))

# LAW: the program has the block of each template, when it has its home
law book.has:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  for +hs: List<&2, Nt.Home>
  for ok: Bp.Homes.are_ok(n, ds, hs)
  S.Has(Bp.Book.prog(n, ds, hs), Book.env(n, ds, hs))

# LAW: each block of the program does what K does
law book.block:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  for +hs: List<&2, Nt.Home>
  for ok: Bp.Homes.are_ok(n, ds, hs)
  for +f: Nt.Fn
  for +t: Dr.Tpl
  for +c: Fl.Code
  for has: {Fl.Block.find(Fs.Prog.blocks(Bp.Book.prog(n, ds, hs)), f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}
  for e: {D.Spec.at(Book.env(n, ds, hs), f) == Some{t} : Maybe<&2, Dr.Tpl>}
  N.Block.right(Bp.Book.prog(n, ds, hs), Book.env(n, ds, hs), f, t, c)

# LAW: where a value runs by itself, the program holds at most 8 words more than K did
law evals.words:
  for +x: R.Cx
  for +s: Fl.State
  for +m: Nat
  for r: S.Evals.at(s, x, m)
  R.Ever(x, Fs.State.words(s))

# Turns
# -----

# the function k of the program and the function u of K wait for the same input; None{}:
# the first turn comes
def Waiting.raw(k: Maybe<&2, Fl.Val>, u: Maybe<&2, Cd.Val>, -E: D.Env, -p: Fs.Prog) -> Data:
  match k u:
    case Some{f} Some{g}:
      K1.P3(R.Is(D.Val.den(E, f), g), K1.Yes(Ks.Val.is_term(g)), K1.Yes(Bp.Homes.within(Bp.Val.homes(f, Nil{}), S.Env.names(E), S.Prog.parts(p))))
    case None{} None{}:
      Unit
    case _ _:
      Empty

def Waiting(k: Maybe<&2, Fl.Val>, u: Maybe<&2, Cd.Val>, -E: D.Env, -p: Fs.Prog) -> Data:
  match k u:
    case Some{f} Some{g}:
      K1.P3(R.Is(D.Val.den(E, f), N.Val.with(Bw.Book.found(D.Env.book(E)), g)), K1.Yes(Ks.Val.is_term(N.Val.with(Bw.Book.found(D.Env.book(E)), g))), K1.Yes(Bp.Homes.within(Bp.Val.homes(f, Nil{}), S.Env.names(E), S.Prog.parts(p))))
    case None{} None{}:
      Unit
    case _ _:
      Empty

# two turns end in the same way (directly on K's value)
def Turn.same.raw(a: Fs.Turn, b: Nu.Turn, -E: D.Env, -p: Fs.Prog) -> Data:
  match a b:
    case Fs.Turn.halt{o} Nu.Turn.halt{o2}:
      {o == o2 : List<&2, Word(8n)>}
    case Fs.Turn.ask{r, k} Nu.Turn.ask{r2, u}:
      K1.P2({r == r2 : List<&2, Word(8n)>}, Waiting.raw(Some{k}, Some{u}, E, p))
    case Fs.Turn.none{} Nu.Turn.none{}:
      Unit
    case _ _:
      Empty

# two turns end in the same way
def Turn.same(a: Fs.Turn, b: Nu.Turn, -E: D.Env, -p: Fs.Prog) -> Data:
  match a b:
    case Fs.Turn.halt{o} Nu.Turn.halt{o2}:
      {o == o2 : List<&2, Word(8n)>}
    case Fs.Turn.ask{r, k} Nu.Turn.ask{r2, u}:
      K1.P2({r == r2 : List<&2, Word(8n)>}, Waiting(Some{k}, Some{u}, E, p))
    case Fs.Turn.none{} Nu.Turn.none{}:
      Unit
    case _ _:
      Empty

# LAW: the last values of two turns say the same when one stands for the other
law last.same:
  for +E: D.Env
  for +p: Fs.Prog
  for +v: Fl.Val
  for +u: Cd.Val
  for den: R.Is(D.Val.den(E, v), u)
  for term: K1.Yes(Ks.Val.is_term(u))
  for homes: K1.Yes(Bp.Homes.within(Bp.Val.homes(v, Nil{}), S.Env.names(E), S.Prog.parts(p)))
  Turn.same.raw(Fs.Val.turn(v), Nu.Val.turn(u), E, p)

# LAW: the input of a turn stands for the one of the plain code
law input.same:
  for +E: D.Env
  for +i: List<&2, Word(8n)>
  R.Is(D.Val.den(E, Fs.Bytes.val(i)), Sp.Val.of(Pg.Program.bytes(i)))

# the run of the plain code in a turn
def Turn.cx(E: D.Env, u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>) -> R.Cx:
  match E u:
    case D.Env{+ds, _} +u0:
      R.Cx{E, N.Turn.start(u0, ds, i), Nu.Start.words(u0, i), 0n, Nil{}, False{}}

# LAW: the first step of a turn is right. Each rank is less than 8
law turn.begins:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  for +hs: List<&2, Nt.Home>
  for ok: Bp.Homes.are_ok(n, ds, hs)
  for +js: List<&2, List<&2, Word(8n)>>
  for +k: Maybe<&2, Fl.Val>
  for +u: Maybe<&2, Cd.Val>
  for w: Nu.Waits(js, u, ds)
  for h: Waiting(k, u, Book.env(n, ds, hs), Bp.Book.prog(n, ds, hs))
  for +i: List<&2, Word(8n)>
  S.Step.right(Fl.State.step(Fs.Prog.blocks(Bp.Book.prog(n, ds, hs)), Fs.Turn.start(k, i)), Bp.Book.prog(n, ds, hs), Turn.cx(Book.env(n, ds, hs), u, i), 0n, 8n)

def Turn.is_over(t: Fs.Turn) -> Bool:
  match t:
    case Fs.Turn.more{}:
      False{}
    case _:
      True{}

def Turn.is_past(t: Nu.Turn) -> Bool:
  match t:
    case Nu.Turn.more{}:
      False{}
    case _:
      True{}

# LAW: how a turn of the program ends, a turn of the plain code ends too
law turn.sound:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  for +hs: List<&2, Nt.Home>
  for ok: Bp.Homes.are_ok(n, ds, hs)
  for +js: List<&2, List<&2, Word(8n)>>
  for +k: Maybe<&2, Fl.Val>
  for +u: Maybe<&2, Cd.Val>
  for w: Nu.Waits(js, u, ds)
  for h: Waiting(k, u, Book.env(n, ds, hs), Bp.Book.prog(n, ds, hs))
  for +i: List<&2, Word(8n)>
  for +m: Nat
  for over: K1.Yes(Turn.is_over(Fs.Flow.turn(m, Fs.Prog.blocks(Bp.Book.prog(n, ds, hs)), k, i)))
  exs j: Nat
  Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(Bp.Book.prog(n, ds, hs)), k, i), Nu.Book.turn(j, ds, u, i), Book.env(n, ds, hs), Bp.Book.prog(n, ds, hs))

# LAW: the other way round
law turn.complete:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  for +hs: List<&2, Nt.Home>
  for ok: Bp.Homes.are_ok(n, ds, hs)
  for +js: List<&2, List<&2, Word(8n)>>
  for +k: Maybe<&2, Fl.Val>
  for +u: Maybe<&2, Cd.Val>
  for w: Nu.Waits(js, u, ds)
  for h: Waiting(k, u, Book.env(n, ds, hs), Bp.Book.prog(n, ds, hs))
  for +i: List<&2, Word(8n)>
  for +j: Nat
  for over: K1.Yes(Turn.is_past(Nu.Book.turn(j, ds, u, i)))
  exs m: Nat
  Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(Bp.Book.prog(n, ds, hs)), k, i), Nu.Book.turn(j, ds, u, i), Book.env(n, ds, hs), Bp.Book.prog(n, ds, hs))

# LAW: a turn holds at most 8 words more than one of the plain code
law turn.words:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  for +hs: List<&2, Nt.Home>
  for ok: Bp.Homes.are_ok(n, ds, hs)
  for +js: List<&2, List<&2, Word(8n)>>
  for +k: Maybe<&2, Fl.Val>
  for +u: Maybe<&2, Cd.Val>
  for w: Nu.Waits(js, u, ds)
  for h: Waiting(k, u, Book.env(n, ds, hs), Bp.Book.prog(n, ds, hs))
  for +i: List<&2, Word(8n)>
  for +m: Nat
  exs j: Nat
  K1.Yes(Nat.is_le(Fs.Turn.words(m, Fs.Prog.blocks(Bp.Book.prog(n, ds, hs)), k, i), 8n+Nu.Turn.words(j, ds, u, i)))
