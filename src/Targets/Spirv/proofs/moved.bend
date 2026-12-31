# compiler: a program that an edit has moved is right
# ===================================================
#
# relocation.bend says when a program is the fresh one of a book, or that one moved. The laws of
# laws.bend are about both (Bu.Progs), so such a program is right for the bytes of the book.

import Base
import ../tuning.bend as Tune
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Runtime/program.bend as Rup
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../Compiler/Select/proofs/source.bend as So
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Pr
import ../../shared/proofs/build.bend as Sbu
import ../../shared/proofs/walk_prog.bend as P
import ../Build/impl.bend as Sb
import ../Build/program.bend as Spb
import ../Build/proofs/walk_prog.bend as Wp
import ../Code/impl.bend as Cd
import ../Link/impl.bend as Lk
import ../Link/relocation.bend as Rl
import ../Link/spec.bend as Ls
import ../Link/proofs/coded.bend as Cdd
import ../Link/proofs/prog_ok.bend as Po
import ../spec.bend as Sp
import ./build.bend as Bu
import ./laws.bend as La
import ./modules.bend as Mo

def Bytes() -> Data: List<&2, Word(8n)>

# The functions and the source of the program are written out in each place: under a name of their own, a checker builds them to compare.

# a program w of the book ds: v is the fresh one
def Program(+n: Nat, +ds: List<&2, Bk.Def>, +most: U32, +v: Bytes(), +w: Bytes()) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, hs => Sigma<&2, &2, Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), _ =>
    K.P2({Ls.Source.bytes(Ss.Prog.source(~Tune.layout(), ~Tune.limits(), Pr.Book.prog(~Tune.limits(), n, ds, hs)), most) == Some{v} : Maybe<&2, Bytes()>}, Cdd.Coded<Ss.Prog.source(~Tune.layout(), ~Tune.limits(), Pr.Book.prog(~Tune.limits(), n, ds, hs)), w>)>>

def program.of(+n: Nat, +ds: List<&2, Bk.Def>, +most: U32, +v: Bytes(), +w: Bytes(),
  h: Wp.WalkFrom(Rt.Runtime.funs(~Tune.layout()), n, ds),
  +e: {Sb.Bodies.bytes.of(Lk.Box{}, Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), most) == Some{v} : Maybe<&2, Bytes()>},
  +m: Cdd.Placed(U32.from_nat(Lk.Bodies.top(Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), 8n)), Con{Cdd.Turn(), Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds))}, w)) -> Program(n, ds, most, v, w):
  (+hs, (+ok, +eb)) = h
  +c : Rup.Source = Rup.Source{Rt.Runtime.funs(~Tune.layout()), Sl.Home.funs(~Tune.limits(), Pr.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds))), Ss.Parts.native(~Tune.limits(), Pr.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)))}
  +made : {Ls.Source.bytes(c, most) == Some{v} : Maybe<&2, Bytes()>} =
    (%Equal.sym(Maybe<&2, Bytes()>, Ls.Source.bytes(c, most), Ls.Bodies.bytes.of(Lk.Box{}, Ls.Source.bodies(c), most), Po.source.bytes.def(c, most)) : {_ == Some{v} : Maybe<&2, Bytes()>};
     Wp.from.law.of(Lk.Box{}, Rt.Runtime.funs(~Tune.layout()), n, ds, hs, ok, most, v, eb, e))
  +placed : Cdd.Placed(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(c), 8n)), Con{Cdd.Turn(), Ls.Source.bodies(c)}, w) =
    (%eb : Cdd.Placed(U32.from_nat(Lk.Bodies.top(_, 8n)), Con{Cdd.Turn(), _}, w); m)
  (hs, (ok,
    (%P.prog.source(~Tune.layout(), ~Tune.limits(), n, ds, hs) : K.P2({Ls.Source.bytes(_, most) == Some{v} : Maybe<&2, Bytes()>}, Cdd.Coded<_, w>);
      (made, Cdd.Coded.moved{most, v, made, placed}))))

def walk(+n: Nat, +ds: List<&2, Bk.Def>) -> Wp.WalkFrom(Rt.Runtime.funs(~Tune.layout()), n, ds):
  Wp.walk.from.subst(Rt.Runtime.funs(~Tune.layout()), Rt.Runtime.funs.of(Tune.layout()), n, ds, So.runtime.eq.at(~Tune.layout(), Tune.layout(), {==}), Wp.walk.from(Rt.Runtime.funs.of(Tune.layout()), n, ds))

def from.placed(+bs: List<&2, Cd.Body>, +most: U32, +v: Bytes(), +w: Bytes(), f: Rl.From(bs, most, w, v)) ->
  K.P2({Sb.Bodies.bytes.of(Lk.Box{}, bs, most) == Some{v} : Maybe<&2, Bytes()>}, Cdd.Placed(U32.from_nat(Lk.Bodies.top(bs, 8n)), Con{Cdd.Turn(), bs}, w)):
  (e, m) = f
  (e, Cdd.placed.of(U32.from_nat(Lk.Bodies.top(bs, 8n)), Con{Cdd.Turn(), bs}, w, m))

def program.with(+n: Nat, +ds: List<&2, Bk.Def>, +most: U32, +v: Bytes(), +w: Bytes(),
  h: K.P2({Sb.Bodies.bytes.of(Lk.Box{}, Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), most) == Some{v} : Maybe<&2, Bytes()>}, Cdd.Placed(U32.from_nat(Lk.Bodies.top(Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), 8n)), Con{Cdd.Turn(), Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds))}, w))) -> Program(n, ds, most, v, w):
  (e, m) = h
  program.of(n, ds, most, v, w, walk(n, ds), e, m)

def program(+n: Nat, +ds: List<&2, Bk.Def>, +most: U32, +v: Bytes(), +w: Bytes(), f: Rl.From(Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), most, w, v)) -> Program(n, ds, most, v, w):
  program.with(n, ds, most, v, w, from.placed(Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), most, v, w, f))

def with(+ds: List<&2, Bk.Def>, -P: Bytes() -> Type, +n: Nat, +most: U32, +v: Bytes(), +w: Bytes(),
  lim: {most == Sb.Locals.few() : U32} | {n == 0n : Nat}, h: Program(n, ds, most, v, w), progs: Bu.Progs(ds, P)) -> P(w):
  (+hs, (+ok, (+made, +coded))) = h
  progs(n, hs, ok, most, v, made, w, coded, lim)

# which one of the two programs of the book ds was moved
def Which(+n: Nat, +ds: List<&2, Bk.Def>, +w: Bytes(), +v: Bytes()) -> Data:
  Either<&2, &2, Program(n, ds, Sb.Locals.few(), v, w), Program(0n, ds, Sb.Locals.most(), v, w)>

def each(+ds: List<&2, Bk.Def>, -P: Bytes() -> Type, +n: Nat, +v: Bytes(), +w: Bytes(), h: Which(n, ds, w, v), progs: Bu.Progs(ds, P)) -> P(w):
  match h:
    case Inl{+a}:
      with(ds, P, n, Sb.Locals.few(), v, w, Inl{{==}}, a, progs)
    case Inr{+a}:
      with(ds, P, 0n, Sb.Locals.most(), v, w, Inr{{==}}, a, progs)

def which(+n: Nat, +ds: List<&2, Bk.Def>, +w: Bytes(), +v: Bytes(), h: Rl.Chosen(Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), w, v)) -> Which(n, ds, w, v):
  match h:
    case Inl{f}:
      Inl{program(n, ds, Sb.Locals.few(), v, w, f)}
    case Inr{Tuple{_, f}}:
      Inr{program(0n, ds, Sb.Locals.most(), v, w, (%Bu.locals.most.def() : Rl.From(Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), _, w, v); f))}

# the words of Rl.Same for these functions
def chosen(+n: Nat, +ds: List<&2, Bk.Def>, +w: Bytes(), +v: Bytes(), o: Bd.Own,
  h: Rl.Chosen(Sb.Book.bodies.of(Bd.Own.funs(~Tune.layout(), o), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)),
    Sb.Book.bodies.of(Bd.Own.funs(~Tune.layout(), o), Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(~Tune.limits(), n, ds))), w, v)) -> Rl.Chosen(Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), w, v):
  match o:
    case Bd.Own{}:
      %Sbu.form.plain(~Tune.limits(), n, ds) : Rl.Chosen(Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), _), w, v)
      %Equal.sym(List<&2, Nt.Fun>, Rt.Runtime.funs(~Tune.layout()), Bd.Own.funs(~Tune.layout(), Bd.Own{}), Sbu.own.is(~Tune.layout())) :
        Rl.Chosen(Sb.Book.bodies.of(_, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), Sb.Book.bodies.of(_, Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(~Tune.limits(), n, ds))), w, v)
      h

def right.read(+p: Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool},
  +n: Nat, +w: Bytes(), +v: Bytes(), +h: Which(n, ds, w, v)) -> Sp.Right(w, p):
  La.all(w, p,
    (%Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds}, read) : Mo.Right(w, _); each(ds, u => Mo.Right(u, Some{ds}), n, v, w, h, La.right.progs(ds, p, read, few))),
    (%Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds}, read) : Mo.Fine(w, _); each(ds, u => Mo.Fine(u, Some{ds}), n, v, w, h, La.fine.progs(ds, p, read, few))),
    (%Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds}, read) : Mo.Holds(w, _); each(ds, u => Mo.Holds(u, Some{ds}), n, v, w, h, La.holds.progs(ds, p, read, few))),
    each(ds, u => Mo.Inside(u), n, v, w, h, La.inside.progs(ds, p, read, few)))

# the program that Build gives for the bytes p
# for any box and runtime, so that a checker does not build the program
def build.some(+b: Lk.Box, +o: Bd.Own, +n: Nat, +ds: List<&2, Bk.Def>) -> {Sb.Book.build(b, o, n, ds) == Sb.Bytes.build.of(b, o, True{}, n, Some{ds}) : Bytes()}:
  {==}

def build.read(+n: Nat, +p: Bytes(), +ds: List<&2, Bk.Def>, read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}) ->
  {Sb.Book.build(Lk.Box{}, Bd.Own{}, n, ds) == Sb.Bytes.build(n, p) : Bytes()}:
  %Bu.form.build(n, p) : {Sb.Book.build(Lk.Box{}, Bd.Own{}, n, ds) == _ : Bytes()}
  %Equal.sym(Bool, Bd.Bytes.are_few(p, 0), True{}, few) : {Sb.Book.build(Lk.Box{}, Bd.Own{}, n, ds) == Sb.Bytes.build.of(Lk.Box{}, Bd.Own{}, _, n, Bk.Book.read(p)) : Bytes()}
  %Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds}, read) : {Sb.Book.build(Lk.Box{}, Bd.Own{}, n, ds) == Sb.Bytes.build.of(Lk.Box{}, Bd.Own{}, True{}, n, _) : Bytes()}
  build.some(Lk.Box{}, Bd.Own{}, n, ds)

def right.fresh(+n: Nat, +p: Bytes(), +ds: List<&2, Bk.Def>, read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, few: {Bd.Bytes.are_few(p, 0) == True{} : Bool},
  o: Bd.Own, +w: Bytes(), e: {w == Sb.Book.build(Lk.Box{}, o, n, ds) : Bytes()}) -> Sp.Right(w, p):
  match o:
    case Bd.Own{}:
      %Equal.sym(Bytes(), w, Sb.Bytes.build(n, p), Equal.trans(Bytes(), w, Sb.Book.build(Lk.Box{}, Bd.Own{}, n, ds), Sb.Bytes.build(n, p), e, build.read(n, p, ds, read, few))) : Sp.Right(_, p)
      Sp.right(n, p)

# FACT: a program that an edit has made is right for the bytes p of the book ds. v: the fresh one
def right.same(+o: Bd.Own, +n: Nat, +p: Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool},
  +w: Bytes(), +v: Bytes(), h: Rl.Same(o, n, ds, w, v)) -> Sp.Right(w, p):
  match h:
    case Tuple{+e, Inl{a}}:
      right.fresh(n, p, ds, read, few, o, w, Equal.trans(Bytes(), w, v, Sb.Book.build(Lk.Box{}, o, n, ds), a, e))
    case Tuple{_, Inr{c}}:
      right.read(p, ds, read, few, n, w, v, which(n, ds, w, v, chosen(n, ds, w, v, o, c)))
