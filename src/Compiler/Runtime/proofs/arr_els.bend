# arrays: elements and versions
# =============================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_mem.bend as M
import ./arr_spec.bend as A
import ./arr_mem.bend as Am

# Elements
# --------

def len.set(es: List<&2, A.Row()>, j: Nat, +e: A.Row()) -> {A.Els.len(A.Els.set(es, j, e)) == A.Els.len(es) : Nat}:
  match es j:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, +rest} 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, A.Els.len(A.Els.set(rest, p, e)), A.Els.len(rest), len.set(rest, p, e))

def get.same(es: List<&2, A.Row()>, j: Nat, +e: A.Row(), -x: A.Row(), h: {A.Els.get(es, j) == Some{x} : Maybe<&2, A.Row()>}) -> {A.Els.get(A.Els.set(es, j, e), j) == Some{e} : Maybe<&2, A.Row()>}:
  match es j:
    case Nil{} +j0:
      K.none.some(A.Row(), {A.Els.get(Nil{}, j0) == Some{e} : Maybe<&2, A.Row()>}, x, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      get.same(rest, p, e, x, h)

def get.other(es: List<&2, A.Row()>, j: Nat, i: Nat, +e: A.Row(), h: {Nat.is_eq(j, i) == False{} : Bool}) -> {A.Els.get(A.Els.set(es, j, e), i) == A.Els.get(es, i) : Maybe<&2, A.Row()>}:
  match es j i:
    case Nil{} _ _:
      {==}
    case Con{+x, _} 0n 0n:
      K.ft({Some{e} == Some{x} : Maybe<&2, A.Row()>}, h)
    case Con{_, _} 0n 1n+_:
      {==}
    case Con{_, _} 1n+_ 0n:
      {==}
    case Con{_, rest} 1n+p 1n+q:
      get.other(rest, p, q, e, h)

def set.back(es: List<&2, A.Row()>, j: Nat, +e: A.Row(), +x: A.Row(), h: {A.Els.get(es, j) == Some{x} : Maybe<&2, A.Row()>}) -> {A.Els.set(A.Els.set(es, j, e), j, x) == es : List<&2, A.Row()>}:
  match es j:
    case Nil{} _:
      {==}
    case Con{+y, +rest} 0n:
      Equal.cong(A.Row(), List<&2, A.Row()>, z => Con{z, rest}, x, y, Equal.sym(A.Row(), y, x, K.some.inj(A.Row(), y, x, h)))
    case Con{+y, +rest} 1n+(+p):
      Equal.cong(List<&2, A.Row()>, List<&2, A.Row()>, z => Con{y, z}, A.Els.set(A.Els.set(rest, p, e), p, x), rest, set.back(rest, p, e, x, h))

# there is an element
def get.some(es: List<&2, A.Row()>, j: Nat, h: Sp.Le(1n+j, A.Els.len(es))) -> Hp.Ex(A.Row(), x => {A.Els.get(es, j) == Some{x} : Maybe<&2, A.Row()>}):
  match es j:
    case Nil{} +j0:
      K.ff(Hp.Ex(A.Row(), x => {A.Els.get(Nil{}, j0) == Some{x} : Maybe<&2, A.Row()>}), h)
    case Con{+x, _} 0n:
      (x, {==})
    case Con{_, rest} 1n+p:
      get.some(rest, p, h)

def get.lt(es: List<&2, A.Row()>, j: Nat, +x: A.Row(), h: {A.Els.get(es, j) == Some{x} : Maybe<&2, A.Row()>}) -> Sp.Le(1n+j, A.Els.len(es)):
  match es j:
    case Nil{} +j0:
      K.none.some(A.Row(), Sp.Le(1n+j0, 0n), x, h)
    case Con{_, +rest} 0n:
      K.le.of_zero(A.Els.len(rest))
    case Con{_, rest} 1n+p:
      get.lt(rest, p, x, h)

# an element in the memory
def els.at(+r: Nat, es: List<&2, A.Row()>, +ws: List<&2, Nt.Wd>, +a: Nat, j: Nat, +w: A.Row(), in: A.Els.in(r, es, ws, a), +get: {A.Els.get(es, j) == Some{w} : Maybe<&2, A.Row()>}) -> A.Row.in(w, ws, Nat.add(Nat.mul(j, r), a)):
  match es j in:
    case Nil{} +j0 _:
      K.none.some(A.Row(), A.Row.in(w, ws, Nat.add(Nat.mul(j0, r), a)), w, get)
    case Con{+v, _} 0n Tuple{k, _}:
      (%K.some.inj(A.Row(), v, w, get) : A.Row.in(_, ws, a); k)
    case Con{_, +rest} 1n+(+p) Tuple{_, more}:
      %L.eq([Nat.mul(p, r), a, r], [], L.P{L.V{0n}, L.P{L.V{2n}, L.V{1n}}}, L.P{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}, {==}) : A.Row.in(w, ws, _)
      els.at(r, rest, ws, Nat.add(r, a), p, w, more, get)

# Versions
# --------

def pick.yes(-b: Bool, +es: List<&2, A.Row()>, +rest: Maybe<&2, List<&2, A.Row()>>, +ea: List<&2, A.Row()>, h: {b == True{} : Bool}, g: {A.Pick(b, es, rest) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> {es == ea : List<&2, A.Row()>}:
  K.some.inj(List<&2, A.Row()>, es, ea, (%h : {A.Pick(_, es, rest) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}; g))

def pick.no(-b: Bool, +es: List<&2, A.Row()>, +rest: Maybe<&2, List<&2, A.Row()>>, +ea: List<&2, A.Row()>, h: {b == False{} : Bool}, g: {A.Pick(b, es, rest) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> {rest == Some{ea} : Maybe<&2, List<&2, A.Row()>>}:
  (%h : {A.Pick(_, es, rest) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}; g)

# a test and its result
def Known(+b: Bool) -> Data:
  Sp.Alt({b == True{} : Bool}, {b == False{} : Bool})

def known(b: Bool) -> Known(b):
  match b:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{{==}}

# the first version
def vers.first(+p: Nat, +a: Nat, +es: List<&2, A.Row()>, +ea: List<&2, A.Row()>, +h: {A.Vers.at(Nil{}, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, k: Known(Nat.is_eq(p, a))) -> Sp.And({p == a : Nat}, {es == ea : List<&2, A.Row()>}):
  match k:
    case Inl{+e}:
      (K.eq.nat(p, a, e), pick.yes(Nat.is_eq(p, a), es, None{}, ea, e, h))
    case Inr{+e}:
      K.none.some(List<&2, A.Row()>, Sp.And({p == a : Nat}, {es == ea : List<&2, A.Row()>}), ea, pick.no(Nat.is_eq(p, a), es, None{}, ea, e, h))

def Vers.next(+u: A.Old, +rest: List<&2, A.Old>, +es: List<&2, A.Row()>, +p: Nat, +a: Nat, +ea: List<&2, A.Row()>) -> Data:
  Sp.Alt(Sp.And({A.Old.adr(u) == a : Nat}, {es == ea : List<&2, A.Row()>}), {A.Vers.at(rest, A.Els.undo(es, u), p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>})

def vers.next(+u: A.Old, +rest: List<&2, A.Old>, +es: List<&2, A.Row()>, +p: Nat, +a: Nat, +ea: List<&2, A.Row()>, +h: {A.Vers.at(Con{u, rest}, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, k: Known(Nat.is_eq(A.Old.adr(u), a))) ->
  Vers.next(u, rest, es, p, a, ea):
  match k:
    case Inl{+e}:
      Inl{(K.eq.nat(A.Old.adr(u), a, e), pick.yes(Nat.is_eq(A.Old.adr(u), a), es, A.Vers.at(rest, A.Els.undo(es, u), p, a), ea, e, h))}
    case Inr{+e}:
      Inr{pick.no(Nat.is_eq(A.Old.adr(u), a), es, A.Vers.at(rest, A.Els.undo(es, u), p, a), ea, e, h)}

# an address that no version has is not that of a version
def vers.fresh.go(+u: A.Old, +rest: List<&2, A.Old>, +es: List<&2, A.Row()>, +p: Nat, +a: Nat, +ea: List<&2, A.Row()>, +q: Nat, ne: {Nat.is_eq(q, A.Old.adr(u)) == False{} : Bool}, n: Vers.next(u, rest, es, p, a, ea),
  ih: {A.Vers.at(rest, A.Els.undo(es, u), p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>} -> {Nat.is_eq(q, a) == False{} : Bool}) -> {Nat.is_eq(q, a) == False{} : Bool}:
  match n:
    case Inl{Tuple{e, _}}:
      %e : {Nat.is_eq(q, _) == False{} : Bool}
      ne
    case Inr{h}:
      ih(h)

def vers.fresh(us: List<&2, A.Old>, +es: List<&2, A.Row()>, +p: Nat, +a: Nat, +ea: List<&2, A.Row()>, +q: Nat, f: A.Olds.fresh(q, us, p), +h: {A.Vers.at(us, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> {Nat.is_eq(q, a) == False{} : Bool}:
  match us f:
    case Nil{} ne:
      %K.p2.fst({p == a : Nat}, {es == ea : List<&2, A.Row()>}, vers.first(p, a, es, ea, h, known(Nat.is_eq(p, a)))) : {Nat.is_eq(q, _) == False{} : Bool}
      ne
    case Con{+u, +rest} Tuple{ne, +more}:
      vers.fresh.go(u, rest, es, p, a, ea, q, ne, vers.next(u, rest, es, p, a, ea, h, known(Nat.is_eq(A.Old.adr(u), a))), g => vers.fresh(rest, A.Els.undo(es, u), p, a, ea, q, more, g))

# all versions have as many elements, and only scalars
def len.undo(+es: List<&2, A.Row()>, u: A.Old) -> {A.Els.len(A.Els.undo(es, u)) == A.Els.len(es) : Nat}:
  match u:
    case A.Old{_, +j, +w}:
      len.set(es, j, w)

def vers.len.go(+u: A.Old, +rest: List<&2, A.Old>, +es: List<&2, A.Row()>, +p: Nat, +a: Nat, +ea: List<&2, A.Row()>, n: Vers.next(u, rest, es, p, a, ea),
  ih: {A.Vers.at(rest, A.Els.undo(es, u), p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>} -> {A.Els.len(ea) == A.Els.len(A.Els.undo(es, u)) : Nat}) -> {A.Els.len(ea) == A.Els.len(es) : Nat}:
  match n:
    case Inl{Tuple{_, e}}:
      %e : {A.Els.len(_) == A.Els.len(es) : Nat}
      {==}
    case Inr{h}:
      Equal.trans(Nat, A.Els.len(ea), A.Els.len(A.Els.undo(es, u)), A.Els.len(es), ih(h), len.undo(es, u))

def vers.len(us: List<&2, A.Old>, +es: List<&2, A.Row()>, +p: Nat, +a: Nat, +ea: List<&2, A.Row()>, +h: {A.Vers.at(us, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> {A.Els.len(ea) == A.Els.len(es) : Nat}:
  match us:
    case Nil{}:
      %K.p2.snd({p == a : Nat}, {es == ea : List<&2, A.Row()>}, vers.first(p, a, es, ea, h, known(Nat.is_eq(p, a)))) : {A.Els.len(_) == A.Els.len(es) : Nat}
      {==}
    case Con{+u, +rest}:
      vers.len.go(u, rest, es, p, a, ea, vers.next(u, rest, es, p, a, ea, h, known(Nat.is_eq(A.Old.adr(u), a))), g => vers.len(rest, A.Els.undo(es, u), p, a, ea, g))

def fine.set(+r: Nat, es: List<&2, A.Row()>, j: Nat, +w: A.Row(), +sc: A.Row.is(r, w), h: A.Els.fine(r, es)) -> A.Els.fine(r, A.Els.set(es, j, w)):
  match es j h:
    case Nil{} _ _:
      Unit{}
    case Con{_, _} 0n Tuple{_, more}:
      (sc, more)
    case Con{_, rest} 1n+p Tuple{e, more}:
      (e, fine.set(r, rest, p, w, sc, more))

def fine.get(+r: Nat, es: List<&2, A.Row()>, j: Nat, +w: A.Row(), h: A.Els.fine(r, es), g: {A.Els.get(es, j) == Some{w} : Maybe<&2, A.Row()>}) -> A.Row.is(r, w):
  match es j h:
    case Nil{} _ _:
      K.none.some(A.Row(), A.Row.is(r, w), w, g)
    case Con{+v, _} 0n Tuple{e, _}:
      %K.some.inj(A.Row(), v, w, g) : A.Row.is(r, _)
      e
    case Con{_, rest} 1n+p Tuple{_, more}:
      fine.get(r, rest, p, w, more, g)

def vers.fine.go(+r: Nat, +u: A.Old, +rest: List<&2, A.Old>, +es: List<&2, A.Row()>, +p: Nat, +a: Nat, +ea: List<&2, A.Row()>, n: Vers.next(u, rest, es, p, a, ea), f: A.Els.fine(r, es),
  ih: {A.Vers.at(rest, A.Els.undo(es, u), p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>} -> A.Els.fine(r, ea)) -> A.Els.fine(r, ea):
  match n:
    case Inl{Tuple{_, e}}:
      %e : A.Els.fine(r, _)
      f
    case Inr{h}:
      ih(h)

def vers.fine(+r: Nat, us: List<&2, A.Old>, +es: List<&2, A.Row()>, +p: Nat, +a: Nat, +ea: List<&2, A.Row()>, +f: A.Els.fine(r, es), g: A.Olds.fine(r, us), +h: {A.Vers.at(us, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> A.Els.fine(r, ea):
  match us g:
    case Nil{} _:
      %K.p2.snd({p == a : Nat}, {es == ea : List<&2, A.Row()>}, vers.first(p, a, es, ea, h, known(Nat.is_eq(p, a)))) : A.Els.fine(r, _)
      f
    case Con{A.Old{+q, +j, +w}, +rest} Tuple{+sc, +g2}:
      +u = {A.Old{q, j, w} : A.Old}
      vers.fine.go(r, u, rest, es, p, a, ea, vers.next(u, rest, es, p, a, ea, h, known(Nat.is_eq(q, a))), f, g => vers.fine(r, rest, A.Els.set(es, j, w), p, a, ea, fine.set(r, es, j, w, sc, f), g2, g))
