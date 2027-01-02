# The engine: a session
# =====================
#
# After any steps the session is one of some operations and turns (steps.good). So its last
# compile gives the host the module of a fresh compile (law_compile.bend).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../impl.bend as Inc
import ../impl.bend as En
import ../spec.bend as Sp
import ./moves.bend as Mv
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./session.bend as Se
import ./law_compile.bend as Lc
# the proofs of the laws that are used here
import ./turn_move.bend as Mo
import ../../../Compiler/Wasm/Build/impl.bend as Bui

def Steps() -> Data:
  List<&2, Sp.Step>

# the module after the steps xs and a compile, when the engine and its host were st and ps
def Module(+xs: Steps(), +st: En.Engine, +ps: Se.Pieces()) -> Se.Bytes():
  Sp.Session.module(Sp.Session.steps(xs, Sp.Session{st, ps}))

def After(+rest: Steps(), c: En.Compiled, +ps: Se.Pieces()) -> Se.Bytes():
  match c:
    case En.Compiled{qs, +st, _}:
      Module(rest, st, Sp.Host.patches(qs, ps))

def Join(c: En.Compiled, +ps: Se.Pieces()) -> Se.Bytes():
  match c:
    case En.Compiled{qs, _, _}:
      Sp.Host.join(Sp.Host.patches(qs, ps))

def agree.refl(ks: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>) -> Sp.Books.agree(ks, ds, ds):
  match ks:
    case Nil{}:
      Unit{}
    case Con{_, rest}:
      ({==}, agree.refl(rest, ds))

def same.refl(+ds: List<&2, Bk.Def>) -> Sp.Books.same(ds, ds):
  agree.refl(Sp.Book.names(ds, Sp.Book.names(ds, Nil{})), ds)

# ds is the book after the steps xs, when it was that of the operations h before
def Ends(+xs: Steps(), +h: Op.Ops(), +ds: List<&2, Bk.Def>) -> Data:
  Sp.Books.same(ds, Sp.Book.steps(xs, Op.book(h)))

# FACT: after the steps xs and a compile the host has the module of a fresh compile
def steps.good(xs: Steps(), +n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(), +bs: Se.Pieces(), +room: Lc.Room(n), +s: Ends(xs, h, ds), +kept: La.Kept(n, h, ts)) ->
  {Module(xs, Op.run(h, n), Tn.Turns.pieces(ts, bs)) == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Se.Bytes()}:
  match xs:
    case Nil{}:
      %{{==} : {Sp.Host.join(Sp.Session.pieces(Sp.Session.compiled(En.Engine.compile(Op.run(h, n)), Tn.Turns.pieces(ts, bs)))) == Module(Nil{}, Op.run(h, n), Tn.Turns.pieces(ts, bs)) : Se.Bytes()}} : {_ == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Se.Bytes()}
      %{\{En.Compiled: _ => _ => _ => {==}; \{}} : @c3: En.Compiled -> {Join(c3, Tn.Turns.pieces(ts, bs)) == Sp.Host.join(Sp.Session.pieces(Sp.Session.compiled(c3, Tn.Turns.pieces(ts, bs)))) : Se.Bytes()}}(En.Engine.compile(Op.run(h, n))) : {_ == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Se.Bytes()}
      {\{En.Compiled: +qs => +st => +ok => \{Tuple: e => _ => (%{{==} : {Sp.Host.join(Sp.Host.patches(qs, Tn.Turns.pieces(ts, bs))) == Join(En.Compiled{qs, st, ok}, Tn.Turns.pieces(ts, bs)) : Se.Bytes()}} : {_ == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Se.Bytes()}; e); \{}}; \{}} : @c4: En.Compiled -> @g2: Lc.Good(c4, n, h, ds, Tn.Turns.pieces(ts, bs)) -> {Join(c4, Tn.Turns.pieces(ts, bs)) == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Se.Bytes()}}(En.Engine.compile(Op.run(h, n)), Lc.compile.good(n, h, ds, ts, bs, room, s, kept))
    case Con{Sp.Step.load{+es}, +rest}:
      %{{==} : {Module(rest, Op.run(Con{Op.Op.move{Mv.Move.load{es}}, h}, n), Tn.Turns.pieces(ts, bs)) == Module(Con{Sp.Step.load{es}, rest}, Op.run(h, n), Tn.Turns.pieces(ts, bs)) : Se.Bytes()}} : {_ == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Se.Bytes()}
      steps.good(rest, n, Con{Op.Op.move{Mv.Move.load{es}}, h}, ds, ts, bs, room, s, La.a_move_keeps_the_turns(n, h, Mv.Move.load{es}, ts, kept))
    case Con{Sp.Step.edit{+es}, +rest}:
      %{{==} : {Module(rest, Op.run(Con{Op.Op.move{Mv.Move.edit{es}}, h}, n), Tn.Turns.pieces(ts, bs)) == Module(Con{Sp.Step.edit{es}, rest}, Op.run(h, n), Tn.Turns.pieces(ts, bs)) : Se.Bytes()}} : {_ == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Se.Bytes()}
      steps.good(rest, n, Con{Op.Op.move{Mv.Move.edit{es}}, h}, ds, ts, bs, room, s, La.a_move_keeps_the_turns(n, h, Mv.Move.edit{es}, ts, kept))
    case Con{Sp.Step.compile{}, +rest}:
      %{{==} : {Sp.Session.module(Sp.Session.steps(rest, Sp.Session.compiled(En.Engine.compile(Op.run(h, n)), Tn.Turns.pieces(ts, bs)))) == Module(Con{Sp.Step.compile{}, rest}, Op.run(h, n), Tn.Turns.pieces(ts, bs)) : Se.Bytes()}} : {_ == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Se.Bytes()}
      %{\{En.Compiled: _ => _ => _ => {==}; \{}} : @c2: En.Compiled -> {After(rest, c2, Tn.Turns.pieces(ts, bs)) == Sp.Session.module(Sp.Session.steps(rest, Sp.Session.compiled(c2, Tn.Turns.pieces(ts, bs)))) : Se.Bytes()}}(En.Engine.compile(Op.run(h, n))) : {_ == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Se.Bytes()}
      {\{En.Compiled: +qs2 => +st2 => +ok2 => \{Tuple: _ => \{Tuple: +g22 => \{Tuple: +us2 => \{Tuple: +bs2 => \{Tuple: +e1 => \{Tuple: +ek => \{Tuple: +ep => k2 => ih2 => (%{{==} : {Module(rest, st2, Sp.Host.patches(qs2, Tn.Turns.pieces(ts, bs))) == After(rest, En.Compiled{qs2, st2, ok2}, Tn.Turns.pieces(ts, bs)) : Se.Bytes()}} : {_ == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Se.Bytes()}; %Equal.sym(En.Engine, st2, Op.run(g22, n), e1) : {Module(rest, _, Sp.Host.patches(qs2, Tn.Turns.pieces(ts, bs))) == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Se.Bytes()}; %Equal.sym(Se.Pieces(), Sp.Host.patches(qs2, Tn.Turns.pieces(ts, bs)), Tn.Turns.pieces(us2, bs2), ep) : {Module(rest, Op.run(g22, n), _) == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Se.Bytes()}; ih2(g22, us2, bs2, (%Equal.sym(List<&2, Bk.Def>, Op.book(g22), Op.book(h), ek) : Sp.Books.same(ds, Sp.Book.steps(rest, _)); s), k2)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @c5: En.Compiled -> @g3: Lc.Good(c5, n, h, Op.book(h), Tn.Turns.pieces(ts, bs)) -> @ih2: (@+g3: Op.Ops() -> @+us3: Tn.Turns() -> @+bs3: Se.Pieces() -> @s2: Ends(rest, g3, ds) -> @k3: La.Kept(n, g3, us3) -> {Module(rest, Op.run(g3, n), Tn.Turns.pieces(us3, bs3)) == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Se.Bytes()}) -> {After(rest, c5, Tn.Turns.pieces(ts, bs)) == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Se.Bytes()}}(En.Engine.compile(Op.run(h, n)), Lc.compile.good(n, h, Op.book(h), ts, bs, room, same.refl(Op.book(h)), kept), g => us => cs => q => k => steps.good(rest, n, g, ds, us, cs, room, q, k))
