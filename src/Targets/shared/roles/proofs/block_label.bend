# roles: the number that Native code finds for a label
# ====================================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../codec.bend as Cd
import ../names.bend as Nm
import ../block.bend as Bl
import ./block_spec.bend as S

def Keys() -> Data:
  List<&2, Nm.Name()>

def Len(ks: Keys()) -> Nat:
  List.length(&2, Nm.Name(), ks)

def Empty.is(ks: Keys()) -> Bool:
  List.is_empty(&2, Nm.Name(), ks)

# the word that the functions give for the label k: its number, or none when it is not one of ks
def Named(ks: Keys(), +ns: Nm.Names, +k: Nm.Name()) -> Nt.Wd:
  match ks:
    case Nil{}:
      Nt.Wd.none{}
    case Con{+j, rest}:
      Bool.pick(Nt.Wd, Sd.Name.is_eq(k, j), S.Wd.u32(Nm.Names.label(ns, j)), Named(rest, ns, k))

def drop.le(n: Nat, ks: Keys()) -> Gc.Le(Len(Bl.Names.drop(n, ks)), Len(ks)):
  match n ks:
    case 0n Nil{}:
      {==}
    case 0n Con{_, +rest}:
      K.le.refl(1n+Len(rest))
    case 1n+_ Nil{}:
      {==}
    case 1n+(+p) Con{_, +rest}:
      K.le.trans(Len(Bl.Names.drop(p, rest)), Len(rest), 1n+Len(rest), drop.le(p, rest), L.le.up(1n, Len(rest)))

def u32.exp(x: U32, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng) -> {Nt.State.exp(Hp.State.of(m, r, g), Cd.Exp.u32(x), ls) == Some{S.Wd.u32(x)} : Maybe<&2, Nt.Wd>}:
  match x:
    case U32{_}:
      {==}

def Run(+q: Nat, +u: Nat, +fs: List<&2, Nt.Fun>, +ks: Keys(), +ns: Nm.Names, +k: Nm.Name(), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng) -> Data:
  {Gc.Fn.run(q, Nt.Fn.rt{u}, [Nt.Wd.lab{k}], Hp.State.of(m, r, g), fs) == Nt.Res.ret{Named(ks, ns, k), Hp.State.of(m, r, g)} : Nt.Res}

def Code(+n: Nat, +q: Nat, +u: Nat, +fs: List<&2, Nt.Fun>, +ks: Keys(), +ns: Nm.Names, +k: Nm.Name(), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng) -> Data:
  Do.Does(Bl.Label.tests(n, ks, ns, u), q, [Nt.Wd.lab{k}], Hp.State.of(m, r, g), fs, Nt.Res.ret{Named(ks, ns, k), Hp.State.of(m, r, g)})

def one(b: Bool, +n: Nat, +q: Nat, +u: Nat, +fs: List<&2, Nt.Fun>, +j: Nm.Name(), +ks: Keys(), +ns: Nm.Names, +k: Nm.Name(), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +e: {Sd.Name.is_eq(k, j) == b : Bool}, h: Code(n, q, u, fs, ks, ns, k, m, r, g)) ->
  Do.Does(Bl.Label.tests(1n+n, Con{j, ks}, ns, u), q, [Nt.Wd.lab{k}], Hp.State.of(m, r, g), fs, Nt.Res.ret{Bool.pick(Nt.Wd, b, S.Wd.u32(Nm.Names.label(ns, j)), Named(ks, ns, k)), Hp.State.of(m, r, g)}):
  match b:
    case True{}:
      Inl{(Equal.cong(Bool, Maybe<&2, Bool>, x => Some{x}, Sd.Name.is_eq(k, j), True{}, e), (S.Wd.u32(Nm.Names.label(ns, j)), (u32.exp(Nm.Names.label(ns, j), [Nt.Wd.lab{k}], m, r, g), {==})))}
    case False{}:
      Inr{(Equal.cong(Bool, Maybe<&2, Bool>, x => Some{x}, Sd.Name.is_eq(k, j), False{}, e), h)}

def tests(n: Nat, +q: Nat, +u: Nat, +fs: List<&2, Nt.Fun>, ks: Keys(), +ns: Nm.Names, +k: Nm.Name(), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng,
  go: {Empty.is(Bl.Names.drop(n, ks)) == False{} : Bool} -> Run(q, u, fs, Bl.Names.drop(n, ks), ns, k, m, r, g)) -> Code(n, q, u, fs, ks, ns, k, m, r, g):
  match n ks:
    case 0n Nil{}:
      (Nt.Wd.none{}, ({==}, {==}))
    case 1n+_ Nil{}:
      (Nt.Wd.none{}, ({==}, {==}))
    case 0n Con{+j, +rest}:
      ([Nt.Wd.lab{k}], ({==}, go({==})))
    case 1n+(+p) Con{+j, +rest}:
      one(Sd.Name.is_eq(k, j), p, q, u, fs, j, rest, ns, k, m, r, g, {==}, tests(p, q, u, fs, rest, ns, k, m, r, g, go))

# FACT: the first of the functions gives the number of a label of ks, and none for another one
def found(left: Keys(), q: Nat, +u: Nat, +fs: List<&2, Nt.Fun>, ks: Keys(), +ns: Nm.Names, +k: Nm.Name(), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng,
  linked: Gc.Funs.in(Bl.Label.funs(left, ks, ns, u), fs), +some: {Empty.is(ks) == False{} : Bool}, +all: Gc.Le(Len(ks), Len(left)), +steps: Gc.Le(Len(left), q)) -> Run(q, u, fs, ks, ns, k, m, r, g):
  match left q ks linked:
    case _ +p Nil{} _:
      K.ft(Run(p, u, fs, Nil{}, ns, k, m, r, g), some)
    case Nil{} +p Con{+j, +more} _:
      K.ff(Run(p, u, fs, Con{j, more}, ns, k, m, r, g), all)
    case Con{_, _} 0n Con{+j, +more} _:
      K.ff(Run(0n, u, fs, Con{j, more}, ns, k, m, r, g), steps)
    case Con{_, +rest} 1n+(+p) Con{+j, +more} Tuple{+here, +others}:
      +ks1 = {Con{j, more} : Keys()}
      Do.fun.run(Rt.Def(u, 1n, Bl.Label.tests(Bl.Label.most(), ks1, ns, 1n+u)), p, [Nt.Wd.lab{k}], Hp.State.of(m, r, g), fs, Nt.Res.ret{Named(ks1, ns, k), Hp.State.of(m, r, g)}, here, {==},
        tests(Bl.Label.most(), p, 1n+u, fs, ks1, ns, k, m, r, g, some2 => found(rest, p, 1n+u, fs, Bl.Names.drop(Bl.Label.most(), ks1), ns, k, m, r, g, others, some2,
          K.le.trans(Len(Bl.Names.drop(31n, more)), Len(more), Len(rest), drop.le(31n, more), all), steps)))
