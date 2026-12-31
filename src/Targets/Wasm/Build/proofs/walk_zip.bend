# Build: each code gets the name of its number
# ============================================
#
# A free number has no name, so the names are fewer than the codes; the number before each
# name says which code it is for (Sp.Functions.zip). The names can be any that lead to the
# homes of the functions (Right).

import Base
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../../Shared/proofs/num.bend as Nw
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../spec.bend as Sp
import ../../../../Compiler/Build/proofs/kit.bend as K
import ./walk_codes.bend as Cd
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nms

def Fs() -> Data:
  Maybe<&2, List<&2, Sp.Function>>

# Numbers
# -------

def ne.if(b: Bool, +n: Nat, +m: Nat, +fn: {Nw.fits(Nms.n32(), n) == True{} : Bool}, +fm: {Nw.fits(Nms.n32(), m) == True{} : Bool}, h: {Nat.is_eq(m, n) == False{} : Bool}, e: {U32.is_eq(U32.from_nat(n), U32.from_nat(m)) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      +s = {Q.eq.of(U32.from_nat(n), U32.from_nat(m), e) : {U32.from_nat(n) == U32.from_nat(m) : U32}}
      +q = {Equal.trans(Nat, n, U32.to_nat(U32.from_nat(n)), m, Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, U321.to.from(n, fn)),
        (%Equal.sym(U32, U32.from_nat(n), U32.from_nat(m), s) : {U32.to_nat(_) == m : Nat}; U321.to.from(m, fm))) : {n == m : Nat}}
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_eq(m, n), False{}, Equal.sym(Bool, Nat.is_eq(m, n), True{}, (%Equal.sym(Nat, n, m, q) : {Nat.is_eq(m, _) == True{} : Bool}; Kt.eq.refl(m))), h))
    case False{}:
      {==}

# two numbers of a module differ in 32 bits too
def later.ne(+m: Nat, +n: Nat, lt: {Nat.is_lt(m, n) == True{} : Bool}, +fn: {Nw.fits(Nms.n32(), n) == True{} : Bool}, +fm: {Nw.fits(Nms.n32(), m) == True{} : Bool}) -> {U32.is_eq(U32.from_nat(n), U32.from_nat(m)) == False{} : Bool}:
  ne.if(U32.is_eq(U32.from_nat(n), U32.from_nat(m)), n, m, fn, fm, Kt.lt.ne(m, n, lt), {==})

# Names of later numbers
# ----------------------

# the first of the names ns is not for the number i
def Later(ns: List<&2, Sp.Named>, -i: U32) -> Data:
  match ns:
    case Nil{}:
      Unit
    case Con{Sp.Named{j, _}, _}:
      {U32.is_eq(j, i) == False{} : Bool}

# ns has a name for each function of ss, from the number i on, which leads to its home
def Right(ss: List<&2, Nu.Slot>, ns: List<&2, Sp.Named>, +i: U32) -> Data:
  match ss:
    case Nil{}:
      {ns == Nil{} : List<&2, Sp.Named>}
    case Con{Nu.Slot.fn{h, _, _}, rest}:
      Sigma<&2, &2, List<&2, Word(8n)>, k => Sigma<&2, &2, List<&2, Sp.Named>, ms =>
        K.P2({ns == Con{Sp.Named{i, k}, ms} : List<&2, Sp.Named>}, K.P2({Sp.Name.home(k) == h : Nt.Home}, Right(rest, ms, U32.inc(i))))>>
    case Con{Nu.Slot.empty{}, rest}:
      Right(rest, ns, U32.inc(i))

def fits.next(+m: Nat, +n: Nat, h: {Nw.fits(Nms.n32(), Nat.add(m, 1n+n)) == True{} : Bool}) -> {Nw.fits(Nms.n32(), Nat.add(1n+m, n)) == True{} : Bool}:
  %Kt.add.succ(m, n) : {Nw.fits(Nms.n32(), _) == True{} : Bool}
  h

# m: a number before the number n of the first function of ss
def later.of(ss: List<&2, Nu.Slot>, +ns: List<&2, Sp.Named>, +n: Nat, +m: Nat, +lt: {Nat.is_lt(m, n) == True{} : Bool}, +fm: {Nw.fits(Nms.n32(), m) == True{} : Bool}, +h: {Nw.fits(Nms.n32(), Nat.add(n, List.length(&2, Nu.Slot, ss))) == True{} : Bool},
  r: Right(ss, ns, U32.from_nat(n))) -> Later(ns, U32.from_nat(m)):
  match ss:
    case Nil{}:
      %Equal.sym(List<&2, Sp.Named>, ns, Nil{}, r) : Later(_, U32.from_nat(m))
      Unit{}
    case Con{Nu.Slot.fn{+g, +u, +b}, +rest}:
      (+k, (+ms, (e, _))) = r
      %Equal.sym(List<&2, Sp.Named>, ns, Con{Sp.Named{U32.from_nat(n), k}, ms}, e) : Later(_, U32.from_nat(m))
      later.ne(m, n, lt, Nw.fits.add(Nms.n32(), n, 1n+List.length(&2, Nu.Slot, rest), h), fm)
    case Con{Nu.Slot.empty{}, +rest}:
      later.of(rest, ns, 1n+n, m, Kt.lt.succ(m, n, lt), fm, fits.next(n, List.length(&2, Nu.Slot, rest), h), r)

# a code whose number has no name is the compiler's own
def zip.skip(ns: List<&2, Sp.Named>, +c: Cd.Bs(), +cs: List<&2, Cd.Bs()>, +i: U32, -fs: List<&2, Sp.Function>, l: Later(ns, i), e: {Sp.Functions.zip(cs, ns, U32.inc(i)) == Some{fs} : Fs()}) -> {Sp.Functions.zip(Con{c, cs}, ns, i) == Some{Con{Sp.Function{Nt.Home.rt{}, c}, fs}} : Fs()}:
  match ns:
    case Nil{}:
      Equal.cong(Fs(), Fs(), m => Sp.Functions.con(Nt.Home.rt{}, c, m), Sp.Functions.zip(cs, Nil{}, U32.inc(i)), Some{fs}, e)
    case Con{Sp.Named{+j, +k}, +rest}:
      %Equal.sym(Bool, U32.is_eq(j, i), False{}, l) : {Sp.Functions.con(Sp.Named.home(_, k), c, Sp.Functions.zip(cs, Sp.Names.next(_, Sp.Named{j, k}, rest), U32.inc(i))) == Some{Con{Sp.Function{Nt.Home.rt{}, c}, fs}} : Fs()}
      Equal.cong(Fs(), Fs(), m => Sp.Functions.con(Nt.Home.rt{}, c, m), Sp.Functions.zip(cs, Con{Sp.Named{j, k}, rest}, U32.inc(i)), Some{fs}, e)

# Functions
# ---------

# FACT: the codes and the names of the functions ss, from the number m on, are these functions
def zip.ok(ss: List<&2, Nu.Slot>, +ns: List<&2, Sp.Named>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked, +m: Nat, +h: {Nw.fits(Nms.n32(), Nat.add(m, List.length(&2, Nu.Slot, ss))) == True{} : Bool}, +r: Right(ss, ns, U32.from_nat(m))) ->
  {Sp.Functions.zip(Cd.Codes(ss, rt, ps, l), ns, U32.from_nat(m)) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Fs()}:
  match ss:
    case Nil{}:
      %Equal.sym(List<&2, Sp.Named>, ns, Nil{}, r) : {Sp.Functions.zip(Nil{}, _, U32.from_nat(m)) == Some{Nil{}} : Fs()}
      {==}
    case Con{Nu.Slot.fn{+g, +u, +b}, +rest}:
      (+k, (+ms, (e, (eh, r2)))) = r
      +i = U32.from_nat(m)
      +s = {Nu.Slot.fn{g, u, b} : Nu.Slot}
      +c = Sp.Body.code(b, Nu.Slot.rows(s, rt, ps, l))
      +cs = Cd.Codes(rest, rt, ps, l)
      +fs = Sp.Slots.functions(rest, rt, ps, l)
      %Equal.sym(List<&2, Sp.Named>, ns, Con{Sp.Named{i, k}, ms}, e) : {Sp.Functions.zip(Con{c, cs}, _, i) == Some{Con{Sp.Function{g, c}, fs}} : Fs()}
      %Equal.sym(Bool, U32.is_eq(i, i), True{}, Q.eq.same(i)) : {Sp.Functions.con(Sp.Named.home(_, k), c, Sp.Functions.zip(cs, Sp.Names.next(_, Sp.Named{i, k}, ms), U32.inc(i))) == Some{Con{Sp.Function{g, c}, fs}} : Fs()}
      %Equal.sym(Nt.Home, Sp.Name.home(k), g, eh) : {Sp.Functions.con(_, c, Sp.Functions.zip(cs, ms, U32.inc(i))) == Some{Con{Sp.Function{g, c}, fs}} : Fs()}
      Equal.cong(Fs(), Fs(), x => Sp.Functions.con(g, c, x), Sp.Functions.zip(cs, ms, U32.inc(i)), Some{fs}, zip.ok(rest, ms, rt, ps, l, 1n+m, fits.next(m, List.length(&2, Nu.Slot, rest), h), r2))
    case Con{Nu.Slot.empty{}, +rest}:
      +i = U32.from_nat(m)
      +c = Sp.Body.code(Ob.Body.filler(), Nu.Slot.rows(Nu.Slot.empty{}, rt, ps, l))
      zip.skip(ns, c, Cd.Codes(rest, rt, ps, l), i, Sp.Slots.functions(rest, rt, ps, l),
        later.of(rest, ns, 1n+m, m, Kt.le.lt(m, 1n+m, Kt.le.refl(1n+m)), Nw.fits.add(Nms.n32(), m, 1n+List.length(&2, Nu.Slot, rest), h), fits.next(m, List.length(&2, Nu.Slot, rest), h), r),
        zip.ok(rest, ns, rt, ps, l, 1n+m, fits.next(m, List.length(&2, Nu.Slot, rest), h), r))
