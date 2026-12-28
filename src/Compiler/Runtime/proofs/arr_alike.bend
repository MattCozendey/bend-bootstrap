# When two arrays have elements of the same shape
# ===============================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/shared.bend as Sd
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ../../Prims/proofs/kit.bend as Pk
import ./gc_spec.bend as Sp
import ./gc_does.bend as D
import ./arr_spec.bend as A
import ./gc_ops.bend as O
import ./arr_els.bend as Ae
import ./arr_ops.bend as Ao
import ./arr_get.bend as Ag

# the code c goes on as the code h
def Goes(+h: Nt.Ins, +c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Type:
  @+o: Nt.Res -> D.Does(h, q, ls, s, fs, o) -> D.Does(c, q, ls, s, fs, o)

def Has(+ls: List<&2, Nt.Wd>, +i: Nat, +t: A.Sh, +b: Nat, +o: Bool) -> Data:
  {Nt.Wds.get(ls, i) == Some{A.Sh.word(t, b, o)} : Maybe<&2, Nt.Wd>}

def has.ptr(-ls: List<&2, Nt.Wd>, -i: Nat, -k: List<&2, Word(8n)>, -r: Nat, -d: Bool, -b: Nat, o: Bool, h: Has(ls, i, A.Sh{k, r, d}, b, o)) -> {Nt.Wds.get(ls, i) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k, r}, d, b, o}} : Maybe<&2, Nt.Wd>}:
  match o:
    case True{}:
      h
    case False{}:
      h

def sh.size(t: A.Sh, +b: Nat, +o: Bool, h: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, A.Sh.word(t, b, o)) == Some{Nt.Wd.num{A.Sh.r(t)}} : Maybe<&2, Nt.Wd>}:
  match t o:
    case A.Sh{_, +r, _} True{}:
      O.fit.yes(Nt.Wd.num{r}, Nt.Nat.fits(r), h)
    case A.Sh{_, +r, _} False{}:
      O.fit.yes(Nt.Wd.num{r}, Nt.Nat.fits(r), h)

def Label(i: Nat) -> Nt.Exp:
  Rt.Op1(Nt.Op.label{}, Rt.L(i))

def Width(i: Nat) -> Nt.Exp:
  Rt.Shape.width(Rt.L(i))

def Flag(i: Nat) -> Nt.Exp:
  Rt.Exp.flag(Rt.L(i))

def label.test(s: Nt.State, +i: Nat, +j: Nat, +k: List<&2, Word(8n)>, +r: Nat, +d: Bool, +b: Nat, +o: Bool, +k2: List<&2, Word(8n)>, +r2: Nat, +d2: Bool, +b2: Nat, +o2: Bool, +ls: List<&2, Nt.Wd>, +x: Bool, +e: {Sd.Name.is_eq(k, k2) == x : Bool},
  +hi: Has(ls, i, A.Sh{k, r, d}, b, o), +hj: Has(ls, j, A.Sh{k2, r2, d2}, b2, o2)) -> {Nt.State.test(s, Nt.Test.same{}, Label(i), Label(j), ls) == Some{x} : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      +n = {Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}
      %e : {Nt.Exp.test.run(Nt.Test.same{}, Nt.Exp.op.run(Nt.Op.label{}, Nt.Wds.get(ls, i), n), Nt.Exp.op.run(Nt.Op.label{}, Nt.Wds.get(ls, j), n)) == Some{_} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, i), Some{Nt.Wd.ptr{Nt.Cell.ctor{k, r}, d, b, o}}, has.ptr(ls, i, k, r, d, b, o, hi)) : {Nt.Exp.test.run(Nt.Test.same{}, Nt.Exp.op.run(Nt.Op.label{}, _, n), Nt.Exp.op.run(Nt.Op.label{}, Nt.Wds.get(ls, j), n)) == Some{Sd.Name.is_eq(k, k2)} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, j), Some{Nt.Wd.ptr{Nt.Cell.ctor{k2, r2}, d2, b2, o2}}, has.ptr(ls, j, k2, r2, d2, b2, o2, hj)) : {Nt.Exp.test.run(Nt.Test.same{}, Some{Nt.Wd.lab{k}}, Nt.Exp.op.run(Nt.Op.label{}, _, n)) == Some{Sd.Name.is_eq(k, k2)} : Maybe<&2, Bool>}
      {==}

def width.test(s: Nt.State, +i: Nat, +j: Nat, +t: A.Sh, +b: Nat, +o: Bool, +u: A.Sh, +c: Nat, +o2: Bool, +ls: List<&2, Nt.Wd>, +x: Bool, +e: {Nat.is_eq(A.Sh.r(t), A.Sh.r(u)) == x : Bool}, +ft: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +fu: {Nt.Nat.fits(A.Sh.r(u)) == True{} : Bool},
  +hi: Has(ls, i, t, b, o), +hj: Has(ls, j, u, c, o2)) -> {Nt.State.test(s, Nt.Test.eq{}, Width(i), Width(j), ls) == Some{x} : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      +n = {Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}
      %e : {Nt.Exp.test.run(Nt.Test.eq{}, Nt.Exp.op.run(Nt.Op.size{}, n, Nt.Wds.get(ls, i)), Nt.Exp.op.run(Nt.Op.size{}, n, Nt.Wds.get(ls, j))) == Some{_} : Maybe<&2, Bool>}
      Ao.test.at(Nt.Test.eq{}, Nt.Exp.op.run(Nt.Op.size{}, n, Nt.Wds.get(ls, i)), Nt.Exp.op.run(Nt.Op.size{}, n, Nt.Wds.get(ls, j)), Nt.Wd.num{A.Sh.r(t)}, Nt.Wd.num{A.Sh.r(u)}, Some{Nat.is_eq(A.Sh.r(t), A.Sh.r(u))},
        Ao.op.at(Nt.Op.size{}, n, Nt.Wds.get(ls, i), Nt.Wd.none{}, A.Sh.word(t, b, o), Some{Nt.Wd.num{A.Sh.r(t)}}, {==}, hi, sh.size(t, b, o, ft)), Ao.op.at(Nt.Op.size{}, n, Nt.Wds.get(ls, j), Nt.Wd.none{}, A.Sh.word(u, c, o2), Some{Nt.Wd.num{A.Sh.r(u)}}, {==}, hj, sh.size(u, c, o2, fu)), {==})

def Bit(d: Bool) -> Nat:
  match d:
    case True{}:
      1n
    case False{}:
      0n

def bits(d: Bool, d2: Bool) -> {Nt.Exp.test.run(Nt.Test.eq{}, Nt.Exp.if.run(Some{d}, Some{Nt.Wd.num{1n}}, Some{Nt.Wd.num{0n}}), Nt.Exp.if.run(Some{d2}, Some{Nt.Wd.num{1n}}, Some{Nt.Wd.num{0n}})) == Some{Nat.is_eq(Bit(d), Bit(d2))} : Maybe<&2, Bool>}:
  match d d2:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def bit.inj(d: Bool, d2: Bool, h: {Nat.is_eq(Bit(d), Bit(d2)) == True{} : Bool}) -> {d == d2 : Bool}:
  match d d2:
    case True{} True{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, h)
    case False{} False{}:
      {==}

def flag.test(s: Nt.State, +i: Nat, +j: Nat, +k: List<&2, Word(8n)>, +r: Nat, +d: Bool, +b: Nat, +o: Bool, +k2: List<&2, Word(8n)>, +r2: Nat, +d2: Bool, +b2: Nat, +o2: Bool, +ls: List<&2, Nt.Wd>, +x: Bool, +e: {Nat.is_eq(Bit(d), Bit(d2)) == x : Bool},
  +hi: Has(ls, i, A.Sh{k, r, d}, b, o), +hj: Has(ls, j, A.Sh{k2, r2, d2}, b2, o2)) -> {Nt.State.test(s, Nt.Test.eq{}, Flag(i), Flag(j), ls) == Some{x} : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      +n = {Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}
      +y = {Some{Nt.Wd.num{1n}} : Maybe<&2, Nt.Wd>}
      +z = {Some{Nt.Wd.num{0n}} : Maybe<&2, Nt.Wd>}
      %e : {Nt.Exp.test.run(Nt.Test.eq{}, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.data{}, Nt.Wds.get(ls, i), n), y, z), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.data{}, Nt.Wds.get(ls, j), n), y, z)) == Some{_} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, i), Some{Nt.Wd.ptr{Nt.Cell.ctor{k, r}, d, b, o}}, has.ptr(ls, i, k, r, d, b, o, hi)) :
        {Nt.Exp.test.run(Nt.Test.eq{}, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.data{}, _, n), y, z), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.data{}, Nt.Wds.get(ls, j), n), y, z)) == Some{Nat.is_eq(Bit(d), Bit(d2))} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, j), Some{Nt.Wd.ptr{Nt.Cell.ctor{k2, r2}, d2, b2, o2}}, has.ptr(ls, j, k2, r2, d2, b2, o2, hj)) :
        {Nt.Exp.test.run(Nt.Test.eq{}, Nt.Exp.if.run(Some{d}, y, z), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.data{}, _, n), y, z)) == Some{Nat.is_eq(Bit(d), Bit(d2))} : Maybe<&2, Bool>}
      bits(d, d2)

def If(+i: Nat, +j: Nat, +h: Nt.Ins, +m: Nt.Ins) -> Nt.Ins:
  Rt.If.alike(Rt.L(i), Rt.L(j), h, m)

def sh.eq(+k: List<&2, Word(8n)>, +r: Nat, +d: Bool, +k2: List<&2, Word(8n)>, +r2: Nat, +d2: Bool, +a: {k == k2 : List<&2, Word(8n)>}, +b: {r == r2 : Nat}, +c: {d == d2 : Bool}) -> {A.Sh{k, r, d} == A.Sh{k2, r2, d2} : A.Sh}:
  %a : {A.Sh{k, r, d} == A.Sh{_, r2, d2} : A.Sh}
  %b : {A.Sh{k, r, d} == A.Sh{k, _, d2} : A.Sh}
  %c : {A.Sh{k, r, d} == A.Sh{k, r, _} : A.Sh}
  {==}

def alike.go(-G: Type, +i: Nat, +j: Nat, +k: List<&2, Word(8n)>, +r: Nat, +d: Bool, +b: Nat, +o: Bool, +k2: List<&2, Word(8n)>, +r2: Nat, +d2: Bool, +b2: Nat, +o2: Bool, +h: Nt.Ins, +m: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +hi: Has(ls, i, A.Sh{k, r, d}, b, o), +hj: Has(ls, j, A.Sh{k2, r2, d2}, b2, o2),
  +ft: {Nt.Nat.fits(r) == True{} : Bool}, +fu: {Nt.Nat.fits(r2) == True{} : Bool}, x: Ae.Known(Sd.Name.is_eq(k, k2)), y: Ae.Known(Nat.is_eq(r, r2)), z: Ae.Known(Nat.is_eq(Bit(d), Bit(d2))),
  yes: {A.Sh{k, r, d} == A.Sh{k2, r2, d2} : A.Sh} -> Goes(h, If(i, j, h, m), q, ls, s, fs) -> G, no: Goes(m, If(i, j, h, m), q, ls, s, fs) -> G) -> G:
  match x y z:
    case Inr{+e} _ _:
      no(+x0 => g => Inr{(label.test(s, i, j, k, r, d, b, o, k2, r2, d2, b2, o2, ls, False{}, e, hi, hj), g)})
    case Inl{+e} Inr{+f} _:
      no(+x0 => g => Inl{(label.test(s, i, j, k, r, d, b, o, k2, r2, d2, b2, o2, ls, True{}, e, hi, hj), Inr{(width.test(s, i, j, A.Sh{k, r, d}, b, o, A.Sh{k2, r2, d2}, b2, o2, ls, False{}, f, ft, fu, hi, hj), g)})})
    case Inl{+e} Inl{+f} Inr{+c}:
      no(+x0 => g => Inl{(label.test(s, i, j, k, r, d, b, o, k2, r2, d2, b2, o2, ls, True{}, e, hi, hj), Inl{(width.test(s, i, j, A.Sh{k, r, d}, b, o, A.Sh{k2, r2, d2}, b2, o2, ls, True{}, f, ft, fu, hi, hj),
        Inr{(flag.test(s, i, j, k, r, d, b, o, k2, r2, d2, b2, o2, ls, False{}, c, hi, hj), g)})})})
    case Inl{+e} Inl{+f} Inl{+c}:
      yes(sh.eq(k, r, d, k2, r2, d2, Pk.name.eq(k, k2, e), K.eq.nat(r, r2, f), bit.inj(d, d2, c)), +x0 => g => Inl{(label.test(s, i, j, k, r, d, b, o, k2, r2, d2, b2, o2, ls, True{}, e, hi, hj),
        Inl{(width.test(s, i, j, A.Sh{k, r, d}, b, o, A.Sh{k2, r2, d2}, b2, o2, ls, True{}, f, ft, fu, hi, hj), Inl{(flag.test(s, i, j, k, r, d, b, o, k2, r2, d2, b2, o2, ls, True{}, c, hi, hj), g)})})})

# LAW: the test goes on as h when the shapes are the same, and else as m
def alike.run(-G: Type, +i: Nat, +j: Nat, t: A.Sh, +b: Nat, +o: Bool, u: A.Sh, +c: Nat, +o2: Bool, +h: Nt.Ins, +m: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +hi: Has(ls, i, t, b, o), +hj: Has(ls, j, u, c, o2),
  +ft: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +fu: {Nt.Nat.fits(A.Sh.r(u)) == True{} : Bool}, yes: {t == u : A.Sh} -> Goes(h, If(i, j, h, m), q, ls, s, fs) -> G, no: Goes(m, If(i, j, h, m), q, ls, s, fs) -> G) -> G:
  match t u:
    case A.Sh{+k, +r, +d} A.Sh{+k2, +r2, +d2}:
      alike.go(G, i, j, k, r, d, b, o, k2, r2, d2, c, o2, h, m, q, ls, s, fs, hi, hj, ft, fu, Ae.known(Sd.Name.is_eq(k, k2)), Ae.known(Nat.is_eq(r, r2)), Ae.known(Nat.is_eq(Bit(d), Bit(d2))), yes, no)
