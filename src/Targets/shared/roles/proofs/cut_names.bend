# The two homes that a role gets meet no name of its program
# ==========================================================

import Base
import ../cut.bend as Cu
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt

def Apart(+g: Nt.Home, +h: Nt.Home) -> Data:
  {Nt.Home.is_eq(g, h) == False{} : Bool}

# no part has the name h
def All.apart(ps: List<&2, Fs.Part>, +h: Nt.Home) -> Type:
  match ps:
    case Nil{}:
      Unit
    case Con{Fs.Part{+g, _}, rest}:
      Apart(g, h) & All.apart(rest, h)

def not.l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def not.r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

def not.is(a: Bool, h: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def all.apart(ps: List<&2, Fs.Part>, +h: Nt.Home, +n: {Fs.Parts.has(ps, h) == False{} : Bool}) -> All.apart(ps, h):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Fs.Part{+g, _}, +rest}:
      (not.l(Nt.Home.is_eq(g, h), Fs.Parts.has(rest, h), n), all.apart(rest, h, not.r(Nt.Home.is_eq(g, h), Fs.Parts.has(rest, h), n)))

def homes.apart() -> Apart(Cu.Home.cuts(), Cu.Home.hook()):
  {==}

# a role is made only for parts like these
def parts.apart(+ps: List<&2, Fs.Part>, +h: {Cu.Parts.are_apart(ps) == True{} : Bool}) -> All.apart(ps, Cu.Home.cuts()) & All.apart(ps, Cu.Home.hook()):
  (all.apart(ps, Cu.Home.cuts(), not.is(Fs.Parts.has(ps, Cu.Home.cuts()), K.and.l(Bool.not(Fs.Parts.has(ps, Cu.Home.cuts())), Bool.not(Fs.Parts.has(ps, Cu.Home.hook())), h))),
    all.apart(ps, Cu.Home.hook(), not.is(Fs.Parts.has(ps, Cu.Home.hook()), K.and.r(Bool.not(Fs.Parts.has(ps, Cu.Home.cuts())), Bool.not(Fs.Parts.has(ps, Cu.Home.hook())), h))))
