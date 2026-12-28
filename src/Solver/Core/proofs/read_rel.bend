import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
import ../store.bend as S
import ../check.bend as Ch
import ../live.bend as L
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check.bend as Cl
import ./live.bend as Ll
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ../../../Theory/proofs/free.bend as Fr
import ./store_keep.bend as Sk

import ./impl.bend as I
import ../laws.bend as La
import ../../spec.bend as D

import ./top_data.bend as Da
import ./top_over.bend as Ov


import ./known_terms.bend as Kt

# The state while the book is read
# ================================
#
# What the store has of the names N, the defs ds and the rows w, before the stack and the names of the reader.

# the context while the book is read
def Cx(+N: Mg.Names, ds: List<&2, Bk.Def>, d: Nat) -> St.Ctx:
  St.Ctx{False{}, N, ds, Nil{}, d}

# and when its defs are checked
def Cy(+N: Mg.Names, ds: List<&2, Bk.Def>, w: Mg.Rows, d: Nat) -> St.Ctx:
  St.Ctx{True{}, N, ds, w, d}

# the names that each book has: the number 0, and those of Kt.names
def N0() -> Mg.Names:
  Con{Nil{}, Kt.Kt.names()}

def Def.rule(x: S.Def) -> U32:
  match x:
    case S.Def{_, _, _, f}:
      U32.shr(f)

# no def has a fast rule yet
def Plain(-m: St.M) -> Data:
  Ar.All<S.Def, x => {Def.rule(x) == 0 : U32}, St.World.defs(St.M.w(m))>

# the terms that each book has first
type Firsts<-N: Mg.Names, -w: Mg.Rows> is Data:
  Firsts{
    t1: Mg.Is<N, w, S.T1(), Bk.Term.Typ{Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q1{})}}>,
    t2: Mg.Is<N, w, S.T2(), Bk.Term.Typ{Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q2{})}}>,
    qs: Mg.Is<N, w, S.QS(), Bk.Term.Enu{Th.Names.quans()}>,
    ze: Mg.Is<N, w, S.ZERO(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mg.Names.get(N, 6)}, Bk.Term.Lab{Mg.Names.get(N, 4)}}>}

# the numbers of the bodies with a fast rule
type KnownOk<-N: Mg.Names, -w: Mg.Rows, -k: Kn.Known> is Data:
  KnownOk{
    add: U32, double: U32, cmp: U32, sub: U32, mul: U32, nat: U32, inc: U32, word: U32, zero: U32, wzero: U32, wnat: U32, go: U32, dm: U32,
    e: {k == Kn.Known{add, double, cmp, sub, mul, nat, inc, word, zero, wzero, wnat, go, dm} : Kn.Known},
    p1: Mg.Is<N, w, add, Kt.Kt.add()>, p2: Mg.Is<N, w, double, Kt.Kt.double()>, p3: Mg.Is<N, w, cmp, Kt.Kt.cmp()>,
    p4: Mg.Is<N, w, sub, Kt.Kt.sub()>, p5: Mg.Is<N, w, mul, Kt.Kt.mul()>,
    p6: Mg.Is<N, w, nat, Kt.Kt.nat()>, p7: Mg.Is<N, w, inc, Kt.Kt.inc()>, p8: Mg.Is<N, w, word, Kt.Kt.step()>, p9: Mg.Is<N, w, zero, Kt.Kt.u32(0n)>,
    p10: Mg.Is<N, w, wzero, Kt.Kt.wzero()>, p11: Mg.Is<N, w, wnat, Kt.Kt.wnat()>, p12: Mg.Is<N, w, go, Kt.Kt.divgo()>, p13: Mg.Is<N, w, dm, Kt.Kt.divmod()>}

# What the store does with it
# ---------------------------

# the store s is ready for the check of the defs
type Frozen<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -d: Nat, -s: S.St> is Data:
  Frozen{m2: St.M, e: {s == St.st(m2) : S.St}, fx: I.Fixed<Cy(N, ds, w, d)>, ok: St.Ok<Cy(N, ds, w, d), w, m2>, eo: {St.World.open(St.M.w(m2)) == True{} : Bool}}

# a new store, with the terms that each book has first
type Begun<-d: Nat, -dn: Nat, -r: S.St & U32> is Data:
  Begun{
    -w: Mg.Rows, m: St.M, t: U32, e: {r == (St.st(m), t) : S.St & U32}, ok: St.Ok<Cx(N0(), Nil{}, d), w, m>,
    fi: St.May<m, Firsts<N0(), w>>, pl: Plain(m), fd: P.Full(S.Def, dn, St.World.defs(St.M.w(m)))}
