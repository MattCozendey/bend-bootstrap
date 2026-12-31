# compiler: the SPIR-V program that a compile gives
# =================================================
#
# Build gives the SPIR-V program of the book with fuel n and Locals.few(), or that of its
# plain code (fuel 0) with Locals.most(), or one that ends at once with a status.

import Base
import ../tuning.bend as Tune
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Pr
import ../Link/impl.bend as Lk
import ../Link/spec.bend as Ls
import ../Link/proofs/coded.bend as Cdd
import ../Build/impl.bend as Sb
import ../Build/program.bend as Spb
import ../Build/proofs/walk_prog.bend as Wp
import ../../shared/proofs/build.bend as Sbu

# Cases
# -----

# P holds of any program w that is the compiled program v of the book ds, or v moved by an edit (either fuel n with Locals.few, or fuel 0 with Locals.most)
def Progs(+ds: List<&2, Bk.Def>, -P: Sbu.Bytes() -> Type) -> Type:
  @+n: Nat -> @+hs: List<&2, Nt.Home> -> @+hs.ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs) -> @+most: U32 -> @+v: Sbu.Bytes() ->
    @+made: {Ls.Source.bytes(Ss.Prog.source(~Tune.layout(), ~Tune.limits(), Pr.Book.prog(~Tune.limits(), n, ds, hs)), most) == Some{v} : Maybe<&2, List<&2, Word(8n)>>} ->
    @+w: Sbu.Bytes() -> @+coded: Cdd.Coded<Ss.Prog.source(~Tune.layout(), ~Tune.limits(), Pr.Book.prog(~Tune.limits(), n, ds, hs)), w> ->
    @lim: ({most == Sb.Locals.few() : U32} | {n == 0n : Nat}) ->
    P(w)

def with.homes(+ds: List<&2, Bk.Def>, -P: Sbu.Bytes() -> Type, +n: Nat, +most: U32, +w: Sbu.Bytes(),
  lim: {most == Sb.Locals.few() : U32} | {n == 0n : Nat}, h: Spb.Program.of(n, ds, most, w), progs: Progs(ds, P)) -> P(w):
  (+hs, (+a, +b)) = h
  progs(n, hs, a, most, w, b, w, Cdd.fresh(Ss.Prog.source(~Tune.layout(), ~Tune.limits(), Pr.Book.prog(~Tune.limits(), n, ds, hs)), most, w, b), lim)

def book.all(+ds: List<&2, Bk.Def>, -P: Sbu.Bytes() -> Type, +n: Nat, -q: Sbu.Bytes(), progs: Progs(ds, P),
  quick: @no: {Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), Sb.Locals.most()) == None{} : Maybe<&2, List<&2, Word(8n)>>} -> P(q)) ->
  P(Bd.Module.first(Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), Sb.Locals.few()),
    u => Bd.Module.first(Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), Sb.Locals.most()), v => q))):
  Sbu.ladder(P, Progs(ds, P), progs,
    Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), Sb.Locals.few()),
    Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), Sb.Locals.most()),
    q,
    +w => e => ps => with.homes(ds, P, n, Sb.Locals.few(), w, Inl{{==}}, Spb.program.prog(n, ds, Sb.Locals.few(), w, e), ps),
    +w => e => ps => with.homes(ds, P, 0n, Sb.Locals.most(), w, Inr{{==}}, Spb.program.prog(0n, ds, Sb.Locals.most(), w, e), ps),
    quick)

# The forms of a compile
# ----------------------

def form.build(+n: Nat, +p: Sbu.Bytes()) -> {Sb.Bytes.build.of(Lk.Box{}, Bd.Own{}, Bd.Bytes.are_few(p, 0), n, Bk.Book.read(p)) == Sb.Bytes.build(n, p) : List<&2, Word(8n)>}:
  Sbu.form.read(~Tune.limits(), ~Sb.BoxOwn, ~Sb.BoxFuns, ~Sb.BoxOwn.funs, ~Sb.BoxFuns.fast, ~Sb.BoxFuns.plain, ~Sb.BoxFuns.status,
    Sb.BoxOwn{Lk.Box{}, Bd.Own{}}, Bd.Bytes.are_few(p, 0), n, p)

def form.big(+b: Lk.Box, +o: Bd.Own, +n: Nat, -r: Maybe<List<&2, Bk.Def>>) -> {Sb.Status.bytes.of(b, Bd.Own.funs(~Tune.layout(), o), Nt.Status.memory()) == Sb.Bytes.build.of(b, o, False{}, n, r) : List<&2, Word(8n)>}:
  {==}

def form.none(+b: Lk.Box, +o: Bd.Own, +n: Nat) -> {Sb.Status.bytes.of(b, Bd.Own.funs(~Tune.layout(), o), Nt.Status.none()) == Sb.Bytes.build.of(b, o, True{}, n, None{}) : List<&2, Word(8n)>}:
  {==}

def form.book(+b: Lk.Box, +o: Bd.Own, +n: Nat, +ds: List<&2, Bk.Def>) ->
  {Bd.Module.first(Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(Bd.Own.funs(~Tune.layout(), o), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), Sb.Locals.few()),
    u => Bd.Module.first(Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(Bd.Own.funs(~Tune.layout(), o), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), Sb.Locals.most.of(b)), v => Sb.Status.bytes.of(b, Bd.Own.funs(~Tune.layout(), o), Nt.Status.memory()))) ==
   Sb.Bytes.build.of(b, o, True{}, n, Some{ds}) : List<&2, Word(8n)>}:
  %Sbu.form.plain(~Tune.limits(), n, ds) :
    {Bd.Module.first(Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(Bd.Own.funs(~Tune.layout(), o), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), Sb.Locals.few()),
      u => Bd.Module.first(Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(Bd.Own.funs(~Tune.layout(), o), Bd.Defs.of(ds), _), Sb.Locals.most.of(b)), v => Sb.Status.bytes.of(b, Bd.Own.funs(~Tune.layout(), o), Nt.Status.memory()))) ==
     Sb.Bytes.build.of(b, o, True{}, n, Some{ds}) : List<&2, Word(8n)>}
  %Sbu.form.known(~Tune.limits(), n, ds) :
    {Bd.Module.first(Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(Bd.Own.funs(~Tune.layout(), o), Bd.Defs.of(ds), _), Sb.Locals.few()),
      u => Bd.Module.first(Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(Bd.Own.funs(~Tune.layout(), o), Bd.Defs.of(ds), Bd.Known.plain(_)), Sb.Locals.most.of(b)), v => Sb.Status.bytes.of(b, Bd.Own.funs(~Tune.layout(), o), Nt.Status.memory()))) ==
     Sb.Bytes.build.of(b, o, True{}, n, Some{ds}) : List<&2, Word(8n)>}
  {==}

def locals.most.def() -> {Sb.Locals.most.of(Lk.Box{}) == Sb.Locals.most() : U32}:
  {==}

# Compiles
# --------

def case.big(-P: Sbu.Bytes() -> Type, +n: Nat, -r: Maybe<List<&2, Bk.Def>>, h: P(Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(~Tune.layout()), Ss.Status.word(False{})))) ->
  P(Sb.Bytes.build.of(Lk.Box{}, Bd.Own{}, False{}, n, r)):
  %form.big(Lk.Box{}, Bd.Own{}, n, r) : P(_)
  %Sbu.own.is(~Tune.layout()) : P(Sb.Status.bytes.of(Lk.Box{}, _, Nt.Status.memory()))
  %Sbu.status.big() : P(Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(~Tune.layout()), _))
  h

def case.none(-P: Sbu.Bytes() -> Type, +n: Nat, h: P(Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(~Tune.layout()), Ss.Status.word(True{})))) ->
  P(Sb.Bytes.build.of(Lk.Box{}, Bd.Own{}, True{}, n, None{})):
  %form.none(Lk.Box{}, Bd.Own{}, n) : P(_)
  %Sbu.own.is(~Tune.layout()) : P(Sb.Status.bytes.of(Lk.Box{}, _, Nt.Status.none()))
  %Sbu.status.none() : P(Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(~Tune.layout()), _))
  h

def case.book(-P: Sbu.Bytes() -> Type, +n: Nat, +ds: List<&2, Bk.Def>, progs: Progs(ds, P),
  quick: @no: {Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), Sb.Locals.most()) == None{} : Maybe<&2, List<&2, Word(8n)>>} -> P(Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(~Tune.layout()), Ss.Status.word(False{})))) ->
  P(Sb.Bytes.build.of(Lk.Box{}, Bd.Own{}, True{}, n, Some{ds})):
  +bsn = Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds))
  +bs0 = Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds))
  %form.book(Lk.Box{}, Bd.Own{}, n, ds) : P(_)
  %Sbu.own.is(~Tune.layout()) : P(Bd.Module.first(Sb.Bodies.bytes.of(Lk.Box{}, Sb.Book.bodies.of(_, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), Sb.Locals.few()),
    u => Bd.Module.first(Sb.Bodies.bytes.of(Lk.Box{}, Sb.Book.bodies.of(_, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), Sb.Locals.most.of(Lk.Box{})), v => Sb.Status.bytes.of(Lk.Box{}, _, Nt.Status.memory()))))
  %Equal.sym(U32, Sb.Locals.most.of(Lk.Box{}), Sb.Locals.most(), locals.most.def()) : P(Bd.Module.first(Sb.Bodies.bytes.of(Lk.Box{}, bsn, Sb.Locals.few()),
    u => Bd.Module.first(Sb.Bodies.bytes.of(Lk.Box{}, bs0, _), v => Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(~Tune.layout()), Nt.Status.memory()))))
  %Sbu.status.big() : P(Bd.Module.first(Sb.Bodies.bytes.of(Lk.Box{}, bsn, Sb.Locals.few()),
    u => Bd.Module.first(Sb.Bodies.bytes.of(Lk.Box{}, bs0, Sb.Locals.most()), v => Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(~Tune.layout()), _))))
  %Wp.bodies.bytes.def(bsn, Sb.Locals.few()) : P(Bd.Module.first(_,
    u => Bd.Module.first(Sb.Bodies.bytes.of(Lk.Box{}, bs0, Sb.Locals.most()), v => Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(~Tune.layout()), Ss.Status.word(False{})))))
  %Wp.bodies.bytes.def(bs0, Sb.Locals.most()) : P(Bd.Module.first(Sb.Bodies.bytes(bsn, Sb.Locals.few()),
    u => Bd.Module.first(_, v => Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(~Tune.layout()), Ss.Status.word(False{})))))
  book.all(ds, P, n, Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(~Tune.layout()), Ss.Status.word(False{})), progs, no => quick(no))
