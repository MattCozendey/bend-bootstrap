# Origins of the functions of a SPIR-V program.
# =============================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bup
import ../../../Compiler/Runtime/program.bend as Rup
import ../../../Compiler/Select/proofs/spec.bend as Ss
import ../../shared/target.bend as T
import ../../shared/origin.bend as Or
import ../tuning.bend as Tune
import ../Link/impl.bend as Lk
import ../Link/spec.bend as Ls
import ./impl.bend as C

def Origin.build(n: Nat, ds: List<&2, Bk.Def>) -> T.Bytes():
  C.Book.build(Lk.Box{}, Bd.Own{}, n, ds)

def Origin.source(c: Or.Tried, n: Nat, ds: List<&2, Bk.Def>, hs: List<&2, Nt.Home>) -> Rup.Source:
  match c:
    case Or.Tried.book{}:
      Ss.Prog.source(~Tune.layout(), ~Tune.limits(), Bup.Book.prog(~Tune.limits(), n, ds, hs))
    case Or.Tried.plain{}:
      Ss.Prog.source(~Tune.layout(), ~Tune.limits(), Bup.Book.prog(~Tune.limits(), 0n, ds, hs))
    case Or.Tried.none{}:
      Ss.Status.source(~Tune.layout(), False{})

def Origin.made(c: Or.Tried, n: Nat, +ds: List<&2, Bk.Def>, hs: List<&2, Nt.Home>) -> Type:
  match c:
    case Or.Tried.book{}:
      {Bup.Prog.is_closed(Bup.Book.prog(~Tune.limits(), n, ds, hs), Bd.Defs.of(ds)) == True{} : Bool}
    case Or.Tried.plain{}:
      {Bup.Prog.is_closed(Bup.Book.prog(~Tune.limits(), 0n, ds, hs), Bd.Defs.of(ds)) == True{} : Bool}
    case Or.Tried.none{}:
      {hs == Nil{} : List<&2, Nt.Home>}

def Origin.unique(_c: Or.Tried, _n: Nat, _ds: List<&2, Bk.Def>, hs: List<&2, Nt.Home>) -> Type:
  {Bup.Homes.are_once(hs) == True{} : Bool}

def Origin.named(src: Rup.Source) -> Bool:
  match src:
    case Rup.Source{rs, ss, ps}:
      Nt.Parts.are_named(Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}, ps})

def Origin.placed(c: Or.Tried, n: Nat, ds: List<&2, Bk.Def>, hs: List<&2, Nt.Home>) -> Type:
  {Origin.named(Origin.source(c, n, ds, hs)) == True{} : Bool}

def Origin.fast_failed(n: Nat, +ds: List<&2, Bk.Def>) -> Type:
  {C.BoxFuns.fast(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)) ==
    None{} : Maybe<&2, T.Bytes()>}

def Origin.matches(c: Or.Tried, +n: Nat, +ds: List<&2, Bk.Def>, hs: List<&2, Nt.Home>, +w: T.Bytes()) -> Type:
  match c:
    case Or.Tried.book{}:
      {C.BoxFuns.fast(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)) ==
        Some{w} : Maybe<&2, T.Bytes()>} &
        {Ls.Source.bytes(Origin.source(Or.Tried.book{}, n, ds, hs), C.Locals.few()) == Some{w} : Maybe<&2, T.Bytes()>}
    case Or.Tried.plain{}:
      Origin.fast_failed(n, ds) &
        {C.BoxFuns.plain(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(~Tune.limits(), n, ds))) ==
          Some{w} : Maybe<&2, T.Bytes()>} &
        {Ls.Source.bytes(Origin.source(Or.Tried.plain{}, n, ds, hs), C.Locals.most()) == Some{w} : Maybe<&2, T.Bytes()>}
    case Or.Tried.none{}:
      Origin.fast_failed(n, ds) &
        {C.BoxFuns.plain(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, Bd.Own{}}), Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(~Tune.limits(), n, ds))) ==
          None{} : Maybe<&2, T.Bytes()>} &
        {Ls.Source.bytes(Origin.source(Or.Tried.none{}, n, ds, hs), C.Locals.few()) == Some{w} : Maybe<&2, T.Bytes()>}

# The selected source explains all the bytes, including on either fallback.
law every_function_has_the_right_origin:
  Or.Origin(~Nt.Home, ~Origin.build, ~(c => n => ds => hs => Origin.made(c, n, ds, hs)), ~Origin.unique, ~Origin.placed,
    ~(c => n => ds => hs => w => Origin.matches(c, n, ds, hs, w)))
