# compiler: the SPIR-V program that a compile gives
# =================================================
#
# Build gives the SPIR-V program of the book with fuel n and Locals.few(), or that of its
# plain code (fuel 0) with Locals.most(), or one that ends at once with a status.

import Base
import ../../../Book/impl.bend as Bk
import ../../Native/impl.bend as Nt
import ../../Runtime/impl.bend as Rt
import ../../Select/proofs/spec.bend as Ss
import ../../Select/proofs/source.bend as So
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Pr
import ../Link/impl.bend as Lk
import ../Link/spec.bend as Ls
import ../Build/impl.bend as Sb
import ../Build/program.bend as Spb
import ../Build/proofs/walk_prog.bend as Wp
import ./terms.bend as Te

def Bytes() -> Data:
  List<&2, Word(8n)>

# Cases
# -----

# P holds of any compiled program of the book ds (either fuel n with Locals.few, or fuel 0 with Locals.most)
def Progs(+ds: List<&2, Bk.Def>, -P: Bytes() -> Type) -> Type:
  @+n: Nat -> @+hs: List<&2, Nt.Home> -> @+hs.ok: Pr.Homes.are_ok(n, ds, hs) -> @+most: U32 -> @+w: Bytes() ->
    @+made: {Ls.Source.bytes(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>} ->
    @lim: ({most == Sb.Locals.few() : U32} | {n == 0n : Nat}) ->
    P(w)

def with.homes(+ds: List<&2, Bk.Def>, -P: Bytes() -> Type, +n: Nat, +most: U32, +w: Bytes(),
  lim: {most == Sb.Locals.few() : U32} | {n == 0n : Nat}, h: Spb.Program.of(n, ds, most, w), progs: Progs(ds, P)) -> P(w):
  (+hs, (+a, +b)) = h
  progs(n, hs, a, most, w, b, lim)

def first.none(-P: Bytes() -> Type, -q: Bytes(), h: P(q)) -> P(Bd.Module.first(None{}, v => q)):
  h

def book.plain(+ds: List<&2, Bk.Def>, -P: Bytes() -> Type, m: Maybe<&2, Bytes()>, -q: Bytes(),
  e: {Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), Sb.Locals.most()) == m : Maybe<&2, List<&2, Word(8n)>>},
  progs: Progs(ds, P),
  quick: @no: {Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), Sb.Locals.most()) == None{} : Maybe<&2, List<&2, Word(8n)>>} -> P(q)) ->
  P(Bd.Module.first(m, v => q)):
  match m:
    case Some{+w}:
      with.homes(ds, P, 0n, Sb.Locals.most(), w, Inr{{==}}, Spb.program.prog(0n, ds, Sb.Locals.most(), w, e), progs)
    case None{}:
      first.none(P, q, quick(e))

def book.build(+ds: List<&2, Bk.Def>, -P: Bytes() -> Type, +n: Nat, m: Maybe<&2, Bytes()>, -r: Bytes(),
  e: {Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(n, ds)), Sb.Locals.few()) == m : Maybe<&2, List<&2, Word(8n)>>},
  progs: Progs(ds, P), rest: @progs: Progs(ds, P) -> P(r)) ->
  P(Bd.Module.first(m, u => r)):
  match m:
    case Some{+w}:
      with.homes(ds, P, n, Sb.Locals.few(), w, Inl{{==}}, Spb.program.prog(n, ds, Sb.Locals.few(), w, e), progs)
    case None{}:
      first.none(P, r, rest(progs))

def book.all(+ds: List<&2, Bk.Def>, -P: Bytes() -> Type, +n: Nat, -q: Bytes(), progs: Progs(ds, P),
  quick: @no: {Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), Sb.Locals.most()) == None{} : Maybe<&2, List<&2, Word(8n)>>} -> P(q)) ->
  P(Bd.Module.first(Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(n, ds)), Sb.Locals.few()),
    u => Bd.Module.first(Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), Sb.Locals.most()), v => q))):
  book.build(ds, P, n, Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(n, ds)), Sb.Locals.few()),
    Bd.Module.first(Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), Sb.Locals.most()), v => q),
    {==}, progs,
    ps => book.plain(ds, P, Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), Sb.Locals.most()), q, {==}, ps, quick))

# The forms of a compile
# ----------------------

def form.build(+n: Nat, +p: Bytes()) -> {Sb.Bytes.build.of(Lk.Box{}, Bd.Own{}, Bd.Bytes.are_few(p, 0), n, Bk.Book.read(p)) == Sb.Bytes.build(n, p) : List<&2, Word(8n)>}:
  {==}

def form.known(+n: Nat, +ds: List<&2, Bk.Def>) -> {Bd.Known.of.in(n, ds, Bd.Defs.of(ds)) == Bd.Known.of(n, ds) : Bd.Known}:
  {==}

def form.plain(+n: Nat, +ds: List<&2, Bk.Def>) -> {Bd.Known.plain(Bd.Known.of(n, ds)) == Bd.Known.of(0n, ds) : Bd.Known}:
  {==}

def form.book(+b: Lk.Box, +o: Bd.Own, +n: Nat, +ds: List<&2, Bk.Def>) ->
  {Bd.Module.first(Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(Bd.Own.funs(o), Bd.Defs.of(ds), Bd.Known.of(n, ds)), Sb.Locals.few()),
    u => Bd.Module.first(Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(Bd.Own.funs(o), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), Sb.Locals.most.of(b)), v => Sb.Status.bytes.of(b, Bd.Own.funs(o), Nt.Status.memory()))) ==
   Sb.Bytes.build.of(b, o, True{}, n, Some{ds}) : List<&2, Word(8n)>}:
  %form.plain(n, ds) :
    {Bd.Module.first(Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(Bd.Own.funs(o), Bd.Defs.of(ds), Bd.Known.of(n, ds)), Sb.Locals.few()),
      u => Bd.Module.first(Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(Bd.Own.funs(o), Bd.Defs.of(ds), _), Sb.Locals.most.of(b)), v => Sb.Status.bytes.of(b, Bd.Own.funs(o), Nt.Status.memory()))) ==
     Sb.Bytes.build.of(b, o, True{}, n, Some{ds}) : List<&2, Word(8n)>}
  %form.known(n, ds) :
    {Bd.Module.first(Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(Bd.Own.funs(o), Bd.Defs.of(ds), _), Sb.Locals.few()),
      u => Bd.Module.first(Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(Bd.Own.funs(o), Bd.Defs.of(ds), Bd.Known.plain(_)), Sb.Locals.most.of(b)), v => Sb.Status.bytes.of(b, Bd.Own.funs(o), Nt.Status.memory()))) ==
     Sb.Bytes.build.of(b, o, True{}, n, Some{ds}) : List<&2, Word(8n)>}
  {==}

def own.same() -> So.Same(Rt.Runtime.funs(), Bd.Own.funs(Bd.Own{})):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def own.is() -> {Rt.Runtime.funs() == Bd.Own.funs(Bd.Own{}) : List<&2, Nt.Fun>}:
  So.same.eq(Rt.Runtime.funs(), Bd.Own.funs(Bd.Own{}), own.same())

def status.big() -> {Ss.Status.word(False{}) == Nt.Status.memory() : Nt.Wd}:
  {==}

def form.big(+b: Lk.Box, +o: Bd.Own, +n: Nat, -r: Maybe<List<&2, Bk.Def>>) -> {Sb.Status.bytes.of(b, Bd.Own.funs(o), Nt.Status.memory()) == Sb.Bytes.build.of(b, o, False{}, n, r) : List<&2, Word(8n)>}:
  {==}

# Compiles
# --------

def case.big(+b: Lk.Box, -P: Bytes() -> Type, +n: Nat, -r: Maybe<List<&2, Bk.Def>>, h: P(Sb.Status.bytes.of(b, Rt.Runtime.funs(), Ss.Status.word(False{})))) ->
  P(Sb.Bytes.build.of(b, Bd.Own{}, False{}, n, r)):
  %form.big(b, Bd.Own{}, n, r) : P(_)
  %own.is() : P(Sb.Status.bytes.of(b, _, Nt.Status.memory()))
  %status.big() : P(Sb.Status.bytes.of(b, Rt.Runtime.funs(), _))
  h

def status.none() -> {Ss.Status.word(True{}) == Nt.Status.none() : Nt.Wd}:
  {==}

def form.none(+b: Lk.Box, +o: Bd.Own, +n: Nat) -> {Sb.Status.bytes.of(b, Bd.Own.funs(o), Nt.Status.none()) == Sb.Bytes.build.of(b, o, True{}, n, None{}) : List<&2, Word(8n)>}:
  {==}


def case.none(+b: Lk.Box, -P: Bytes() -> Type, +n: Nat, h: P(Sb.Status.bytes.of(b, Rt.Runtime.funs(), Ss.Status.word(True{})))) ->
  P(Sb.Bytes.build.of(b, Bd.Own{}, True{}, n, None{})):
  %form.none(b, Bd.Own{}, n) : P(_)
  %own.is() : P(Sb.Status.bytes.of(b, _, Nt.Status.none()))
  %status.none() : P(Sb.Status.bytes.of(b, Rt.Runtime.funs(), _))
  h

def locals.most.def() -> {Sb.Locals.most.of(Lk.Box{}) == Sb.Locals.most() : U32}:
  {==}


def case.book(+b: Lk.Box, -P: Bytes() -> Type, +n: Nat, +ds: List<&2, Bk.Def>, progs: Progs(ds, P),
  quick: @no: {Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), Sb.Locals.most()) == None{} : Maybe<&2, List<&2, Word(8n)>>} -> P(Sb.Status.bytes.of(b, Rt.Runtime.funs(), Ss.Status.word(False{})))) ->
  P(Sb.Bytes.build.of(b, Bd.Own{}, True{}, n, Some{ds})):
  match b progs quick:
    case Lk.Box{} progs quick:
      +bsn = Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(n, ds))
      +bs0 = Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(0n, ds))
      %form.book(Lk.Box{}, Bd.Own{}, n, ds) : P(_)
      %own.is() : P(Bd.Module.first(Sb.Bodies.bytes.of(Lk.Box{}, Sb.Book.bodies.of(_, Bd.Defs.of(ds), Bd.Known.of(n, ds)), Sb.Locals.few()),
        u => Bd.Module.first(Sb.Bodies.bytes.of(Lk.Box{}, Sb.Book.bodies.of(_, Bd.Defs.of(ds), Bd.Known.of(0n, ds)), Sb.Locals.most.of(Lk.Box{})), v => Sb.Status.bytes.of(Lk.Box{}, _, Nt.Status.memory()))))
      %Equal.sym(U32, Sb.Locals.most.of(Lk.Box{}), Sb.Locals.most(), locals.most.def()) : P(Bd.Module.first(Sb.Bodies.bytes.of(Lk.Box{}, bsn, Sb.Locals.few()),
        u => Bd.Module.first(Sb.Bodies.bytes.of(Lk.Box{}, bs0, _), v => Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Nt.Status.memory()))))
      %status.big() : P(Bd.Module.first(Sb.Bodies.bytes.of(Lk.Box{}, bsn, Sb.Locals.few()),
        u => Bd.Module.first(Sb.Bodies.bytes.of(Lk.Box{}, bs0, Sb.Locals.most()), v => Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), _))))
      %Wp.bodies.bytes.def(bsn, Sb.Locals.few()) : P(Bd.Module.first(_,
        u => Bd.Module.first(Sb.Bodies.bytes.of(Lk.Box{}, bs0, Sb.Locals.most()), v => Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(False{})))))
      %Wp.bodies.bytes.def(bs0, Sb.Locals.most()) : P(Bd.Module.first(Sb.Bodies.bytes(bsn, Sb.Locals.few()),
        u => Bd.Module.first(_, v => Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(False{})))))
      book.all(ds, P, n, Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(False{})), progs, no => quick(no))

