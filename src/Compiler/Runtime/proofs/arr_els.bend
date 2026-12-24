# arrays: elements and versions
# =============================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./arr_spec.bend as A
import ./arr_mem.bend as Am

# Elements
# --------

def El(w: List<&2, Nt.Wd>, m: Nat) -> A.El:
  A.El{w, m}

def len.set(es: List<&2, A.El>, j: Nat, +e: A.El) -> {A.Els.len(A.Els.set(es, j, e)) == A.Els.len(es) : Nat}:
  match es j:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, +rest} 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, A.Els.len(A.Els.set(rest, p, e)), A.Els.len(rest), len.set(rest, p, e))

def get.same(es: List<&2, A.El>, j: Nat, +e: A.El, -x: A.El, h: {A.Els.get(es, j) == Some{x} : Maybe<&2, A.El>}) -> {A.Els.get(A.Els.set(es, j, e), j) == Some{e} : Maybe<&2, A.El>}:
  match es j:
    case Nil{} +j0:
      K.none.some(A.El, {A.Els.get(Nil{}, j0) == Some{e} : Maybe<&2, A.El>}, x, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      get.same(rest, p, e, x, h)

def get.other(es: List<&2, A.El>, j: Nat, i: Nat, +e: A.El, h: {Nat.is_eq(j, i) == False{} : Bool}) -> {A.Els.get(A.Els.set(es, j, e), i) == A.Els.get(es, i) : Maybe<&2, A.El>}:
  match es j i:
    case Nil{} _ _:
      {==}
    case Con{+x, _} 0n 0n:
      K.ft({Some{e} == Some{x} : Maybe<&2, A.El>}, h)
    case Con{_, _} 0n 1n+_:
      {==}
    case Con{_, _} 1n+_ 0n:
      {==}
    case Con{_, rest} 1n+p 1n+q:
      get.other(rest, p, q, e, h)

def set.back(es: List<&2, A.El>, j: Nat, +e: A.El, +x: A.El, h: {A.Els.get(es, j) == Some{x} : Maybe<&2, A.El>}) -> {A.Els.set(A.Els.set(es, j, e), j, x) == es : List<&2, A.El>}:
  match es j:
    case Nil{} _:
      {==}
    case Con{+y, +rest} 0n:
      Equal.cong(A.El, List<&2, A.El>, z => Con{z, rest}, x, y, Equal.sym(A.El, y, x, K.some.inj(A.El, y, x, h)))
    case Con{+y, +rest} 1n+(+p):
      Equal.cong(List<&2, A.El>, List<&2, A.El>, z => Con{y, z}, A.Els.set(A.Els.set(rest, p, e), p, x), rest, set.back(rest, p, e, x, h))

# there is an element
def get.some(es: List<&2, A.El>, j: Nat, h: Sp.Le(1n+j, A.Els.len(es))) -> Hp.Ex(A.El, x => {A.Els.get(es, j) == Some{x} : Maybe<&2, A.El>}):
  match es j:
    case Nil{} +j0:
      K.ff(Hp.Ex(A.El, x => {A.Els.get(Nil{}, j0) == Some{x} : Maybe<&2, A.El>}), h)
    case Con{+x, _} 0n:
      (x, {==})
    case Con{_, rest} 1n+p:
      get.some(rest, p, h)

def get.lt(es: List<&2, A.El>, j: Nat, +x: A.El, h: {A.Els.get(es, j) == Some{x} : Maybe<&2, A.El>}) -> Sp.Le(1n+j, A.Els.len(es)):
  match es j:
    case Nil{} +j0:
      K.none.some(A.El, Sp.Le(1n+j0, 0n), x, h)
    case Con{_, +rest} 0n:
      K.le.of_zero(A.Els.len(rest))
    case Con{_, rest} 1n+p:
      get.lt(rest, p, x, h)

def wd.inj(+w: List<&2, Nt.Wd>, +m: Nat, +v: List<&2, Nt.Wd>, +q: Nat, h: {Some{A.El{w, m}} == Some{A.El{v, q}} : Maybe<&2, A.El>}) -> {w == v : List<&2, Nt.Wd>}:
  Equal.cong(Maybe<&2, A.El>, List<&2, Nt.Wd>, e => A.El.wd(e), Some{A.El{w, m}}, Some{A.El{v, q}}, h)

def El.mark(e: Maybe<&2, A.El>) -> Nat:
  match e:
    case Some{A.El{_, m}}:
      m
    case None{}:
      0n

def mark.inj(+w: List<&2, Nt.Wd>, +m: Nat, +v: List<&2, Nt.Wd>, +q: Nat, h: {Some{A.El{w, m}} == Some{A.El{v, q}} : Maybe<&2, A.El>}) -> {m == q : Nat}:
  Equal.cong(Maybe<&2, A.El>, Nat, e => El.mark(e), Some{A.El{w, m}}, Some{A.El{v, q}}, h)

# an element and its mark in the memory
def els.at(+r: Nat, es: List<&2, A.El>, +ws: List<&2, Nt.Wd>, +a: Nat, j: Nat, +w: List<&2, Nt.Wd>, +m: Nat, in: A.Els.in(r, es, ws, a), +get: {A.Els.get(es, j) == Some{A.El{w, m}} : Maybe<&2, A.El>}) ->
  Sp.And(A.Is(ws, Nat.add(Nat.mul(j, 1n+r), a), Nt.Wd.num{m}), A.Row.in(w, ws, 1n+Nat.add(Nat.mul(j, 1n+r), a))):
  match es j in:
    case Nil{} +j0 _:
      K.none.some(A.El, Sp.And(A.Is(ws, Nat.add(Nat.mul(j0, 1n+r), a), Nt.Wd.num{m}), A.Row.in(w, ws, 1n+Nat.add(Nat.mul(j0, 1n+r), a))), A.El{w, m}, get)
    case Con{A.El{+v, +q}, _} 0n Tuple{i, Tuple{k, _}}:
      ((%mark.inj(v, q, w, m, get) : A.Is(ws, a, Nt.Wd.num{_}); i), (%wd.inj(v, q, w, m, get) : A.Row.in(_, ws, 1n+a); k))
    case Con{A.El{_, _}, +rest} 1n+(+p) Tuple{_, Tuple{_, more}}:
      +x = Nat.mul(p, 1n+r)
      %L.ring([x, a, r], L.P{L.V{0n}, L.P{L.C{1n}, L.P{L.V{2n}, L.V{1n}}}}, L.P{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}, L.V{1n}}, {==}, {==}) : Sp.And(A.Is(ws, _, Nt.Wd.num{m}), A.Row.in(w, ws, 1n+_))
      els.at(r, rest, ws, 1n+Nat.add(r, a), p, w, m, more, get)

# Versions
# --------

def pick.yes(-b: Bool, +es: List<&2, A.El>, +rest: Maybe<&2, List<&2, A.El>>, +ea: List<&2, A.El>, h: {b == True{} : Bool}, g: {A.Pick(b, es, rest) == Some{ea} : Maybe<&2, List<&2, A.El>>}) -> {es == ea : List<&2, A.El>}:
  K.some.inj(List<&2, A.El>, es, ea, (%h : {A.Pick(_, es, rest) == Some{ea} : Maybe<&2, List<&2, A.El>>}; g))

def pick.no(-b: Bool, +es: List<&2, A.El>, +rest: Maybe<&2, List<&2, A.El>>, +ea: List<&2, A.El>, h: {b == False{} : Bool}, g: {A.Pick(b, es, rest) == Some{ea} : Maybe<&2, List<&2, A.El>>}) -> {rest == Some{ea} : Maybe<&2, List<&2, A.El>>}:
  (%h : {A.Pick(_, es, rest) == Some{ea} : Maybe<&2, List<&2, A.El>>}; g)

# a test and its result
def Known(+b: Bool) -> Data:
  Sp.Alt({b == True{} : Bool}, {b == False{} : Bool})

def known(b: Bool) -> Known(b):
  match b:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{{==}}

# a version is from the first one to the newest one
def vers.first(+r: Nat, +p: Nat, +a: Nat, +es: List<&2, A.El>, +ea: List<&2, A.El>, +h: {A.Vers.at(r, Nil{}, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}, k: Known(Nat.is_eq(p, a))) -> Sp.And({p == a : Nat}, {es == ea : List<&2, A.El>}):
  match k:
    case Inl{+e}:
      (K.eq.nat(p, a, e), pick.yes(Nat.is_eq(p, a), es, None{}, ea, e, h))
    case Inr{+e}:
      K.none.some(List<&2, A.El>, Sp.And({p == a : Nat}, {es == ea : List<&2, A.El>}), ea, pick.no(Nat.is_eq(p, a), es, None{}, ea, e, h))

def Vers.next(+r: Nat, +u: A.Old, +rest: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +a: Nat, +ea: List<&2, A.El>) -> Data:
  Sp.Alt(Sp.And({2n+Nat.add(r, A.Olds.top(r, rest, p)) == a : Nat}, {es == ea : List<&2, A.El>}), {A.Vers.at(r, rest, A.Els.undo(es, u), p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>})

def top.low(+r: Nat, us: List<&2, A.Old>, +p: Nat) -> Sp.Le(p, A.Olds.top(r, us, p)):
  match us:
    case Nil{}:
      K.le.refl(p)
    case Con{_, +rest}:
      K.le.trans(p, A.Olds.top(r, rest, p), 2n+Nat.add(r, A.Olds.top(r, rest, p)), top.low(r, rest, p), L.lin([A.Olds.top(r, rest, p), r], L.V{0n}, L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, [], Unit{}, {==}))

def vers.next(+r: Nat, +u: A.Old, +rest: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +a: Nat, +ea: List<&2, A.El>, +h: {A.Vers.at(r, Con{u, rest}, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}, k: Known(Nat.is_eq(2n+Nat.add(r, A.Olds.top(r, rest, p)), a))) ->
  Vers.next(r, u, rest, es, p, a, ea):
  match k:
    case Inl{+e}:
      +t = {2n+Nat.add(r, A.Olds.top(r, rest, p)) : Nat}
      +r = A.Vers.at(r, rest, A.Els.undo(es, u), p, a)
      Inl{(K.eq.nat(t, a, e), pick.yes(Nat.is_eq(t, a), es, r, ea, e, h))}
    case Inr{+e}:
      +t = {2n+Nat.add(r, A.Olds.top(r, rest, p)) : Nat}
      +r = A.Vers.at(r, rest, A.Els.undo(es, u), p, a)
      Inr{pick.no(Nat.is_eq(t, a), es, r, ea, e, h)}

def Vers.le(+p: Nat, +a: Nat, +t: Nat) -> Data:
  Sp.And(Sp.Le(p, a), Sp.Le(a, t))

def vers.le.go(+r: Nat, +u: A.Old, +rest: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +a: Nat, +ea: List<&2, A.El>, n: Vers.next(r, u, rest, es, p, a, ea),
  ih: {A.Vers.at(r, rest, A.Els.undo(es, u), p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>} -> Vers.le(p, a, A.Olds.top(r, rest, p))) -> Vers.le(p, a, 2n+Nat.add(r, A.Olds.top(r, rest, p))):
  match n:
    case Inl{Tuple{+e, _}}:
      +t = A.Olds.top(r, rest, p)
      %e : Vers.le(p, _, 2n+Nat.add(r, t))
      (L.lin([p, t, r], L.V{0n}, L.P{L.C{2n}, L.P{L.V{2n}, L.V{1n}}}, [L.F{L.V{0n}, L.V{1n}}], (Am.top.le(r, rest, p), Unit{}), {==}), K.le.refl(2n+Nat.add(r, t)))
    case Inr{h}:
      +t = A.Olds.top(r, rest, p)
      +i = ih(h)
      (L.fst(Sp.Le(p, a), Sp.Le(a, t), i), L.lin([a, t, r], L.V{0n}, L.P{L.C{2n}, L.P{L.V{2n}, L.V{1n}}}, [L.F{L.V{0n}, L.V{1n}}], (L.snd(Sp.Le(p, a), Sp.Le(a, t), i), Unit{}), {==}))

def vers.le(+r: Nat, us: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +a: Nat, +ea: List<&2, A.El>, +h: {A.Vers.at(r, us, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}) -> Vers.le(p, a, A.Olds.top(r, us, p)):
  match us:
    case Nil{}:
      +e = L.fst({p == a : Nat}, {es == ea : List<&2, A.El>}, vers.first(r, p, a, es, ea, h, known(Nat.is_eq(p, a))))
      (L.le.eq(p, a, e), L.eq.le(a, p, e))
    case Con{+u, +rest}:
      vers.le.go(r, u, rest, es, p, a, ea, vers.next(r, u, rest, es, p, a, ea, h, known(Nat.is_eq(2n+Nat.add(r, A.Olds.top(r, rest, p)), a))), g => vers.le(r, rest, A.Els.undo(es, u), p, a, ea, g))

# all versions have as many elements, and only scalars
def len.undo(+es: List<&2, A.El>, u: A.Old) -> {A.Els.len(A.Els.undo(es, u)) == A.Els.len(es) : Nat}:
  match u:
    case A.Old{+j, +m, +w}:
      len.set(es, j, A.El{w, m})

def vers.len.go(+r: Nat, +u: A.Old, +rest: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +a: Nat, +ea: List<&2, A.El>, n: Vers.next(r, u, rest, es, p, a, ea),
  ih: {A.Vers.at(r, rest, A.Els.undo(es, u), p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>} -> {A.Els.len(ea) == A.Els.len(A.Els.undo(es, u)) : Nat}) -> {A.Els.len(ea) == A.Els.len(es) : Nat}:
  match n:
    case Inl{Tuple{_, e}}:
      %e : {A.Els.len(_) == A.Els.len(es) : Nat}
      {==}
    case Inr{h}:
      Equal.trans(Nat, A.Els.len(ea), A.Els.len(A.Els.undo(es, u)), A.Els.len(es), ih(h), len.undo(es, u))

def vers.len(+r: Nat, us: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +a: Nat, +ea: List<&2, A.El>, +h: {A.Vers.at(r, us, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}) -> {A.Els.len(ea) == A.Els.len(es) : Nat}:
  match us:
    case Nil{}:
      +e = L.snd({p == a : Nat}, {es == ea : List<&2, A.El>}, vers.first(r, p, a, es, ea, h, known(Nat.is_eq(p, a))))
      %e : {A.Els.len(_) == A.Els.len(es) : Nat}
      {==}
    case Con{+u, +rest}:
      vers.len.go(r, u, rest, es, p, a, ea, vers.next(r, u, rest, es, p, a, ea, h, known(Nat.is_eq(2n+Nat.add(r, A.Olds.top(r, rest, p)), a))), g => vers.len(r, rest, A.Els.undo(es, u), p, a, ea, g))

def fine.set(+r: Nat, es: List<&2, A.El>, j: Nat, +w: List<&2, Nt.Wd>, +m: Nat, +sc: A.Row.is(r, w), h: A.Els.fine(r, es)) -> A.Els.fine(r, A.Els.set(es, j, A.El{w, m})):
  match es j h:
    case Nil{} _ _:
      Unit{}
    case Con{A.El{_, _}, _} 0n Tuple{_, more}:
      (sc, more)
    case Con{A.El{_, _}, rest} 1n+p Tuple{e, more}:
      (e, fine.set(r, rest, p, w, m, sc, more))

def fine.get(+r: Nat, es: List<&2, A.El>, j: Nat, +w: List<&2, Nt.Wd>, +m: Nat, h: A.Els.fine(r, es), g: {A.Els.get(es, j) == Some{A.El{w, m}} : Maybe<&2, A.El>}) -> A.Row.is(r, w):
  match es j h:
    case Nil{} _ _:
      K.none.some(A.El, A.Row.is(r, w), A.El{w, m}, g)
    case Con{A.El{+v, +q}, _} 0n Tuple{e, _}:
      %wd.inj(v, q, w, m, g) : A.Row.is(r, _)
      e
    case Con{A.El{_, _}, rest} 1n+p Tuple{_, more}:
      fine.get(r, rest, p, w, m, more, g)

def vers.fine.go(+r: Nat, +u: A.Old, +rest: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +a: Nat, +ea: List<&2, A.El>, n: Vers.next(r, u, rest, es, p, a, ea), f: A.Els.fine(r, es),
  ih: {A.Vers.at(r, rest, A.Els.undo(es, u), p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>} -> A.Els.fine(r, ea)) -> A.Els.fine(r, ea):
  match n:
    case Inl{Tuple{_, e}}:
      %e : A.Els.fine(r, _)
      f
    case Inr{h}:
      ih(h)

def vers.fine(+r: Nat, us: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +a: Nat, +ea: List<&2, A.El>, +f: A.Els.fine(r, es), g: A.Olds.fine(r, us), +h: {A.Vers.at(r, us, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}) -> A.Els.fine(r, ea):
  match us g:
    case Nil{} _:
      +e = L.snd({p == a : Nat}, {es == ea : List<&2, A.El>}, vers.first(r, p, a, es, ea, h, known(Nat.is_eq(p, a))))
      %e : A.Els.fine(r, _)
      f
    case Con{A.Old{+j, +m, +w}, +rest} Tuple{+sc, +g2}:
      +u = {A.Old{j, m, w} : A.Old}
      vers.fine.go(r, u, rest, es, p, a, ea, vers.next(r, u, rest, es, p, a, ea, h, known(Nat.is_eq(2n+Nat.add(r, A.Olds.top(r, rest, p)), a))), f,
        g => vers.fine(r, rest, A.Els.set(es, j, A.El{w, m}), p, a, ea, fine.set(r, es, j, w, m, sc, f), g2, g))
