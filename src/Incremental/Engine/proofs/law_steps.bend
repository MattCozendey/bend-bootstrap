# The engine: a session
# =====================
#
# After any steps the session is one of some operations and turns (steps.good). So its last
# compile gives the host the module of a fresh compile (law_compile.bend).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../impl.bend as Inc
import ../impl.bend as En
import ../spec.bend as Sp
import ../steps.bend as St
import ./moves.bend as Mv
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./session.bend as Se
import ./law_compile.bend as Lc
# the proofs of the laws that are used here
import ./turn_move.bend as Mo
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/Wasm/Object/impl.bend as Ob2
import ../../../Targets/Wasm/tuning.bend as Tune

def Steps() -> Data:
  List<&2, Sp.Step>

# the module after the steps xs and a compile, when the engine and its host were st and ps
def Module(+xs: Steps(), +st: En.Engine, +ps: Se.Pieces()) -> Se.Bytes():
  Sp.Session.module(Sp.Session.steps(xs, Sp.Session{st, ps}))

# one step more is one operation more
def module.load(+es: List<&2, Bk.Def>, +rest: Steps(), +h: Op.Ops(Ob2.Obj, Lk.Linked), +n: Op.Seed<Ob2.Obj>, +ps: Se.Pieces()) -> {Module(rest, Op.run(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk.Linked, ~Ob2.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Con{Op.Op.move{Mv.Move.load{es}}, h}, n), ps) == Module(Con{St.Step.load{es}, rest}, Op.run(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk.Linked, ~Ob2.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), ps) : Se.Bytes()}:
  {==}

def module.edit(+es: List<&2, Inc.DefDelta>, +rest: Steps(), +h: Op.Ops(Ob2.Obj, Lk.Linked), +n: Op.Seed<Ob2.Obj>, +ps: Se.Pieces()) -> {Module(rest, Op.run(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk.Linked, ~Ob2.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Con{Op.Op.move{Mv.Move.edit{es}}, h}, n), ps) == Module(Con{St.Step.edit{es}, rest}, Op.run(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk.Linked, ~Ob2.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), ps) : Se.Bytes()}:
  {==}

def After(+rest: Steps(), c: En.Compiled, +ps: Se.Pieces()) -> Se.Bytes():
  match c:
    case En.Compiled{qs, +st, _}:
      Module(rest, st, Sp.Host.patches(qs, ps))

def after.is(c: En.Compiled, +rest: Steps(), +ps: Se.Pieces()) -> {After(rest, c, ps) == Sp.Session.module(Sp.Session.steps(rest, Sp.Session.compiled(c, ps))) : Se.Bytes()}:
  match c:
    case En.Compiled{+qs, +st, _}:
      {==}

def module.compile(+rest: Steps(), +st: En.Engine, +ps: Se.Pieces()) -> {Sp.Session.module(Sp.Session.steps(rest, Sp.Session.compiled(En.Engine.compile(st), ps))) == Module(Con{St.Step.compile{}, rest}, st, ps) : Se.Bytes()}:
  {==}

def Join(c: En.Compiled, +ps: Se.Pieces()) -> Se.Bytes():
  match c:
    case En.Compiled{qs, _, _}:
      Sp.Host.join(Sp.Host.patches(qs, ps))

def join.is(c: En.Compiled, +ps: Se.Pieces()) -> {Join(c, ps) == Sp.Host.join(Sp.Session.pieces(Sp.Session.compiled(c, ps))) : Se.Bytes()}:
  match c:
    case En.Compiled{_, _, _}:
      {==}

def module.end(+st: En.Engine, +ps: Se.Pieces()) -> {Sp.Host.join(Sp.Session.pieces(Sp.Session.compiled(En.Engine.compile(st), ps))) == Module(Nil{}, st, ps) : Se.Bytes()}:
  {==}

def join.con(+qs: List<&2, Lk.Patch>, -st: En.Engine, -ok: Bool, +ps: Se.Pieces()) -> {Sp.Host.join(Sp.Host.patches(qs, ps)) == Join(En.Compiled{qs, st, ok}, ps) : Se.Bytes()}:
  {==}

def after.con(+rest: Steps(), +qs: List<&2, Lk.Patch>, +st: En.Engine, -ok: Bool, +ps: Se.Pieces()) -> {Module(rest, st, Sp.Host.patches(qs, ps)) == After(rest, En.Compiled{qs, st, ok}, ps) : Se.Bytes()}:
  {==}

def good.join(c: En.Compiled, +n: Op.Seed<Ob2.Obj>, +h: Op.Ops(Ob2.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ps: Se.Pieces(), g: Lc.Good(c, n, h, ds, ps)) -> {Join(c, ps) == Bui.Book.build(Op.Seed.runtime(Ob2.Obj, n), Op.Seed.fuel(Ob2.Obj, n), ds) : Se.Bytes()}:
  match c:
    case En.Compiled{+qs, +st, +ok}:
      (e, _) = g
      %join.con(qs, st, ok, ps) : {_ == Bui.Book.build(Op.Seed.runtime(Ob2.Obj, n), Op.Seed.fuel(Ob2.Obj, n), ds) : Se.Bytes()}
      e

def agree.refl(ks: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>) -> Sp.Books.agree(ks, ds, ds):
  match ks:
    case Nil{}:
      Unit{}
    case Con{_, rest}:
      ({==}, agree.refl(rest, ds))

def same.refl(+ds: List<&2, Bk.Def>) -> Sp.Books.same(ds, ds):
  agree.refl(Sp.Book.names(ds, Sp.Book.names(ds, Nil{})), ds)

# ds is the book after the steps xs, when it was that of the operations h before
def Ends(+xs: Steps(), +h: Op.Ops(Ob2.Obj, Lk.Linked), +ds: List<&2, Bk.Def>) -> Data:
  Sp.Books.same(ds, Sp.Book.steps(xs, Op.book(Ob2.Obj, Lk.Linked, h)))

def ends.other(+rest: Steps(), +g: Op.Ops(Ob2.Obj, Lk.Linked), +h: Op.Ops(Ob2.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, e: {Op.book(Ob2.Obj, Lk.Linked, g) == Op.book(Ob2.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, s: Ends(rest, h, ds)) -> Ends(rest, g, ds):
  %Equal.sym(List<&2, Bk.Def>, Op.book(Ob2.Obj, Lk.Linked, g), Op.book(Ob2.Obj, Lk.Linked, h), e) : Sp.Books.same(ds, Sp.Book.steps(rest, _))
  s

# the steps rest after the compile c
def after.good(c: En.Compiled, +rest: Steps(), +n: Op.Seed<Ob2.Obj>, +h: Op.Ops(Ob2.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ps: Se.Pieces(), g: Lc.Good(c, n, h, Op.book(Ob2.Obj, Lk.Linked, h), ps), s: Ends(rest, h, ds),
  ih: @+g: Op.Ops(Ob2.Obj, Lk.Linked) -> @+us: Tn.Turns(Ob2.Obj, Ob2.Obj) -> @+bs: Se.Pieces() -> @s: Ends(rest, g, ds) -> @k: La.Kept(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob2.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, g, us) -> {Module(rest, Op.run(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk.Linked, ~Ob2.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), Tn.Turns.pieces(us, bs)) == Bui.Book.build(Op.Seed.runtime(Ob2.Obj, n), Op.Seed.fuel(Ob2.Obj, n), ds) : Se.Bytes()}) ->
  {After(rest, c, ps) == Bui.Book.build(Op.Seed.runtime(Ob2.Obj, n), Op.Seed.fuel(Ob2.Obj, n), ds) : Se.Bytes()}:
  match c:
    case En.Compiled{+qs, +st, +ok}:
      (_, x0) = g
      (+g2, x1) = x0
      (+us, x2) = x1
      (+bs, x3) = x2
      (+e1, x4) = x3
      (+ek, x5) = x4
      (+ep, k) = x5
      %after.con(rest, qs, st, ok, ps) : {_ == Bui.Book.build(Op.Seed.runtime(Ob2.Obj, n), Op.Seed.fuel(Ob2.Obj, n), ds) : Se.Bytes()}
      %Equal.sym(En.Engine, st, Op.run(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk.Linked, ~Ob2.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g2, n), e1) : {Module(rest, _, Sp.Host.patches(qs, ps)) == Bui.Book.build(Op.Seed.runtime(Ob2.Obj, n), Op.Seed.fuel(Ob2.Obj, n), ds) : Se.Bytes()}
      %Equal.sym(Se.Pieces(), Sp.Host.patches(qs, ps), Tn.Turns.pieces(us, bs), ep) : {Module(rest, Op.run(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk.Linked, ~Ob2.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g2, n), _) == Bui.Book.build(Op.Seed.runtime(Ob2.Obj, n), Op.Seed.fuel(Ob2.Obj, n), ds) : Se.Bytes()}
      ih(g2, us, bs, ends.other(rest, g2, h, ds, ek, s), k)

# FACT: after the steps xs and a compile the host has the module of a fresh compile
def steps.good(xs: Steps(), +n: Op.Seed<Ob2.Obj>, +h: Op.Ops(Ob2.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(Ob2.Obj, Ob2.Obj), +bs: Se.Pieces(), +room: Lc.Room(n), +s: Ends(xs, h, ds), +kept: La.Kept(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob2.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, ts)) ->
  {Module(xs, Op.run(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk.Linked, ~Ob2.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), Tn.Turns.pieces(ts, bs)) == Bui.Book.build(Op.Seed.runtime(Ob2.Obj, n), Op.Seed.fuel(Ob2.Obj, n), ds) : Se.Bytes()}:
  match xs:
    case Nil{}:
      %module.end(Op.run(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk.Linked, ~Ob2.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), Tn.Turns.pieces(ts, bs)) : {_ == Bui.Book.build(Op.Seed.runtime(Ob2.Obj, n), Op.Seed.fuel(Ob2.Obj, n), ds) : Se.Bytes()}
      %join.is(En.Engine.compile(Op.run(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk.Linked, ~Ob2.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), Tn.Turns.pieces(ts, bs)) : {_ == Bui.Book.build(Op.Seed.runtime(Ob2.Obj, n), Op.Seed.fuel(Ob2.Obj, n), ds) : Se.Bytes()}
      good.join(En.Engine.compile(Op.run(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk.Linked, ~Ob2.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), n, h, ds, Tn.Turns.pieces(ts, bs), Lc.compile.good(n, h, ds, ts, bs, room, s, kept))
    case Con{St.Step.load{+es}, +rest}:
      %module.load(es, rest, h, n, Tn.Turns.pieces(ts, bs)) : {_ == Bui.Book.build(Op.Seed.runtime(Ob2.Obj, n), Op.Seed.fuel(Ob2.Obj, n), ds) : Se.Bytes()}
      steps.good(rest, n, Con{Op.Op.move{Mv.Move.load{es}}, h}, ds, ts, bs, room, s, La.a_move_keeps_the_turns(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob2.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, Mv.Move.load{es}, ts, kept))
    case Con{St.Step.edit{+es}, +rest}:
      %module.edit(es, rest, h, n, Tn.Turns.pieces(ts, bs)) : {_ == Bui.Book.build(Op.Seed.runtime(Ob2.Obj, n), Op.Seed.fuel(Ob2.Obj, n), ds) : Se.Bytes()}
      steps.good(rest, n, Con{Op.Op.move{Mv.Move.edit{es}}, h}, ds, ts, bs, room, s, La.a_move_keeps_the_turns(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob2.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, Mv.Move.edit{es}, ts, kept))
    case Con{St.Step.compile{}, +rest}:
      %module.compile(rest, Op.run(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk.Linked, ~Ob2.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), Tn.Turns.pieces(ts, bs)) : {_ == Bui.Book.build(Op.Seed.runtime(Ob2.Obj, n), Op.Seed.fuel(Ob2.Obj, n), ds) : Se.Bytes()}
      %after.is(En.Engine.compile(Op.run(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk.Linked, ~Ob2.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), rest, Tn.Turns.pieces(ts, bs)) : {_ == Bui.Book.build(Op.Seed.runtime(Ob2.Obj, n), Op.Seed.fuel(Ob2.Obj, n), ds) : Se.Bytes()}
      after.good(En.Engine.compile(Op.run(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk.Linked, ~Ob2.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), rest, n, h, ds, Tn.Turns.pieces(ts, bs), Lc.compile.good(n, h, Op.book(Ob2.Obj, Lk.Linked, h), ts, bs, room, same.refl(Op.book(Ob2.Obj, Lk.Linked, h)), kept), s, g => us => cs => q => k => steps.good(rest, n, g, ds, us, cs, room, q, k))
