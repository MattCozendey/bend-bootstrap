# Drive: what a frame waits for
# =============================
#
# The optimizer reads from the code of a frame whether it waits for a list (List.waits). The kinds of K
# (../../Code/proofs/kinds.bend) say what each value is. Here the two agree: a code never waits for a list
# where it has the value of a term.

import Base
import ../../../Shared/proofs/kit.bend as Kt
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Code/proofs/kinds.bend as Ki
import ../impl.bend as Dr
import ./rel.bend as R
import ./tab_kit.bend as K

def MS() -> Data:
  Maybe<&2, Ki.Sort>

def Tm(-ks: List<&2, Ki.Sort>, -l: Nat) -> Data:
  {Ki.Sorts.at(ks, l) == Some{Ki.Sort.term{}} : MS()}

def No(-b: Bool) -> Data:
  {b == False{} : Bool}

def is_list(m: MS()) -> Bool:
  match m:
    case Some{Ki.Sort.list{}}:
      True{}
    case _:
      False{}

def is_some(m: MS()) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def two.no(-G: Type, -m: MS(), a: {m == Some{Ki.Sort.list{}} : MS()}, b: {m == Some{Ki.Sort.term{}} : MS()}) -> G:
  K.ff(G, (%b : {is_list(_) == True{} : Bool}; (%Equal.sym(MS(), m, Some{Ki.Sort.list{}}, a) : {is_list(_) == True{} : Bool}; {==})))

def none.no(-G: Type, -k: Ki.Sort, a: {None{} == Some{k} : MS()}) -> G:
  K.ff(G, (%a : {False{} == is_some(_) : Bool}; {==}))

# Levels
# ------

def at.snoc(ks: List<&2, Ki.Sort>, l: Nat, -j: Ki.Sort, -k: Ki.Sort, h: {Ki.Sorts.at(ks, l) == Some{k} : MS()}) -> {Ki.Sorts.at(Ki.Sorts.snoc(ks, j), l) == Some{k} : MS()}:
  match ks l:
    case Nil{} _:
      none.no({Ki.Sorts.at(Ki.Sorts.snoc(Nil{}, j), l) == Some{k} : MS()}, k, h)
    case Con{_, _} 0n:
      h
    case Con{_, +rest} 1n+(+p):
      at.snoc(rest, p, j, k, h)

def at.last(ks: List<&2, Ki.Sort>, -k: Ki.Sort) -> {Ki.Sorts.at(Ki.Sorts.snoc(ks, k), List.length(&2, Ki.Sort, ks)) == Some{k} : MS()}:
  match ks:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      at.last(rest, k)

def eq.no(ks: List<&2, Ki.Sort>, i: Nat, l: Nat, a: {Ki.Sorts.at(ks, i) == Some{Ki.Sort.list{}} : MS()}, b: Tm(ks, l)) -> No(Nat.is_eq(i, l)):
  match ks i l:
    case Nil{} _ _:
      none.no(No(Nat.is_eq(i, l)), Ki.Sort.list{}, a)
    case Con{+k, _} 0n 0n:
      two.no(No(True{}), Some{k}, a, b)
    case Con{_, _} 0n 1n+_:
      {==}
    case Con{_, _} 1n+_ 0n:
      {==}
    case Con{_, +rest} 1n+(+p) 1n+(+q):
      eq.no(rest, p, q, a, b)

def eq.same(-ks: List<&2, Ki.Sort>, +i: Nat, +l: Nat, -k: Ki.Sort, e: {Nat.is_eq(i, l) == True{} : Bool}, b: {Ki.Sorts.at(ks, l) == Some{k} : MS()}) -> {Ki.Sorts.at(ks, i) == Some{k} : MS()}:
  %Equal.sym(Nat, i, l, Kt.eq.nat(i, l, e)) : {Ki.Sorts.at(ks, _) == Some{k} : MS()}
  b

# an atom that is a list is not at the level l of a term
def loc.no(a: Cd.Atom, -kd: List<&2, Cd.Def>, +ks: List<&2, Ki.Sort>, +l: Nat, h: Ki.As(a, kd, ks, Ki.Sort.list{}), b: Tm(ks, l)) -> No(Dr.Atom.is_loc(a, l)):
  match a:
    case Cd.Atom.loc{+i}:
      eq.no(ks, i, l, h, b)
    case Cd.Atom.lab{_}:
      {==}
    case Cd.Atom.rfl{}:
      {==}
    case Cd.Atom.opq{}:
      {==}
    case Cd.Atom.nil{}:
      {==}
    case Cd.Atom.glo{_}:
      {==}
    case Cd.Atom.bad{}:
      {==}

def loc.sort(a: Cd.Atom, -kd: List<&2, Cd.Def>, -ks: List<&2, Ki.Sort>, +l: Nat, -k: Ki.Sort, e: {Dr.Atom.is_loc(a, l) == True{} : Bool}, b: {Ki.Sorts.at(ks, l) == Some{k} : MS()}) -> {Ki.Atom.sort(a, kd, ks) == Some{k} : MS()}:
  match a:
    case Cd.Atom.loc{+i}:
      eq.same(ks, i, l, k, e, b)
    case Cd.Atom.nil{}:
      K.ff({Ki.Atom.sort(Cd.Atom.nil{}, kd, ks) == Some{k} : MS()}, e)
    case Cd.Atom.glo{+g}:
      K.ff({Ki.Atom.sort(Cd.Atom.glo{g}, kd, ks) == Some{k} : MS()}, e)
    case Cd.Atom.lab{+g}:
      K.ff({Ki.Atom.sort(Cd.Atom.lab{g}, kd, ks) == Some{k} : MS()}, e)
    case Cd.Atom.bad{}:
      K.ff({Ki.Atom.sort(Cd.Atom.bad{}, kd, ks) == Some{k} : MS()}, e)
    case Cd.Atom.rfl{}:
      K.ff({Ki.Atom.sort(Cd.Atom.rfl{}, kd, ks) == Some{k} : MS()}, e)
    case Cd.Atom.opq{}:
      K.ff({Ki.Atom.sort(Cd.Atom.opq{}, kd, ks) == Some{k} : MS()}, e)

# The levels of a frame, and of what a cut keeps
# ----------------------------------------------

def ML() -> Data:
  Maybe<&2, List<&2, Ki.Sort>>

def is_all(m: ML()) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def all.no(-G: Type, -vs: List<&2, Ki.Sort>, e: {None{} == Some{vs} : ML()}) -> G:
  K.ff(G, (%e : {False{} == is_all(_) : Bool}; {==}))

def map.cut(r: Maybe<&2, Nat>, -f: Nat -> Bool) -> {Dr.List.waits.cut(Maybe.map(&2, Nat, Nat, n => 1n+n, r), f) == Dr.List.waits.cut(r, i => f(1n+i)) : Bool}:
  match r:
    case Some{_}:
      {==}
    case None{}:
      {==}

def cut.con(hit: Bool, m: MS(), n: ML(), +a: Cd.Atom, -kd: List<&2, Cd.Def>, -ks: List<&2, Ki.Sort>, +l: Nat, +r: Maybe<&2, Nat>, -vs: List<&2, Ki.Sort>, -f: Nat -> Bool, eh: {Dr.Atom.is_loc(a, l) == hit : Bool}, em: {Ki.Atom.sort(a, kd, ks) == m : MS()},
  e: {Ki.Atoms.sorts.con(m, n) == Some{vs} : ML()}, b: Tm(ks, l), h: @+i: Nat -> @a: Tm(vs, i) -> No(f(i)), ih: @+us: List<&2, Ki.Sort> -> @q: {n == Some{us} : ML()} -> @g: (@+i: Nat -> @a: Tm(us, i) -> No(f(1n+i))) -> No(Dr.List.waits.cut(r, i => f(1n+i)))) ->
  No(Dr.List.waits.cut(Dr.Atoms.find.if(hit, u => r), f)):
  match hit m n:
    case True{} Some{+x} Some{+us}:
      h(0n)((%K.some.inj(List<&2, Ki.Sort>, Con{x, us}, vs, e) : Tm(_, 0n); (%em : {_ == Some{Ki.Sort.term{}} : MS()}; loc.sort(a, kd, ks, l, Ki.Sort.term{}, eh, b))))
    case False{} Some{+x} Some{+us}:
      %Equal.sym(Bool, Dr.List.waits.cut(Maybe.map(&2, Nat, Nat, n => 1n+n, r), f), Dr.List.waits.cut(r, i => f(1n+i)), map.cut(r, f)) : No(_)
      ih(us)({==})(+i => t => h(1n+i)((%K.some.inj(List<&2, Ki.Sort>, Con{x, us}, vs, e) : Tm(_, 1n+i); t)))
    case _ Some{_} None{}:
      all.no(No(Dr.List.waits.cut(Dr.Atoms.find.if(hit, u => r), f)), vs, e)
    case _ None{} _:
      all.no(No(Dr.List.waits.cut(Dr.Atoms.find.if(hit, u => r), f)), vs, e)

# f: a test at the levels of the values vs, which are those of the atoms as; it fails at each level of a term
def cut.no(as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +ks: List<&2, Ki.Sort>, +l: Nat, -vs: List<&2, Ki.Sort>, -f: Nat -> Bool, e: {Ki.Atoms.sorts(as, kd, ks) == Some{vs} : ML()}, +b: Tm(ks, l), h: @+i: Nat -> @a: Tm(vs, i) -> No(f(i))) ->
  No(Dr.List.waits.cut(Dr.Atoms.find(as, l), f)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      cut.con(Dr.Atom.is_loc(a, l), Ki.Atom.sort(a, kd, ks), Ki.Atoms.sorts(rest, kd, ks), a, kd, ks, l, Dr.Atoms.find(rest, l), vs, f, {==}, {==}, e, b, h, +us => q => g => cut.no(rest, kd, ks, l, us, i => f(1n+i), q, b, g))

def with.use(m: ML(), -f: List<&2, Ki.Sort> -> Data, -G: Type, h: Ki.With(m, f), k: @+vs: List<&2, Ki.Sort> -> @e: {m == Some{vs} : ML()} -> @a: f(vs) -> G) -> G:
  match m:
    case Some{+vs}:
      k(vs)({==})(h)
    case None{}:
      Empty.absurd(G, h)

def any.no(a: Bool, -b: Bool, h: No(a), g: No(b)) -> No(Dr.Bool.any(a, u => b)):
  match a:
    case True{}:
      K.ft(No(True{}), h)
    case False{}:
      g

def push.two(-G: Type, -A: Data, -B: Data, p: Ki.P2(A, B), k: @a: A -> @b: B -> G) -> G:
  (a, b) = p
  k(a)(b)

def sort.use(-P: Ki.Sort -> Data, -G: Type, s: Sigma<&2, &2, Ki.Sort, k => P(k)>, k: @+x: Ki.Sort -> @p: P(x) -> G) -> G:
  (+x, p) = s
  k(x)(p)

# The code
# --------

# FACT: a code that is right with a term at the level l does not wait for a list there
def term.waits(c: Cd.Code, +kd: List<&2, Cd.Def>, +ks: List<&2, Ki.Sort>, -r: Ki.Sort, +l: Nat, h: Ki.Kd(c, kd, ks, r), +b: Tm(ks, l)) -> No(Dr.List.waits(c, l)):
  match c:
    case Cd.Code.apply{_, +f, +p}:
      (_, (q, _)) = h
      loc.no(p, kd, ks, l, q, b)
    case Cd.Code.open{+a, +d}:
      (q, k) = h
      any.no(Dr.Atom.is_loc(a, l), Dr.List.waits(d, l), loc.no(a, kd, ks, l, q, b), term.waits(d, kd, Ki.Sorts.snoc(Ki.Sorts.snoc(ks, Ki.Sort.term{}), Ki.Sort.list{}), r, l, k,
        at.snoc(Ki.Sorts.snoc(ks, Ki.Sort.term{}), l, Ki.Sort.list{}, Ki.Sort.term{}, at.snoc(ks, l, Ki.Sort.term{}, Ki.Sort.term{}, b))))
    case Cd.Code.con{+a, +a2, +d}:
      (_, (q, k)) = h
      any.no(Dr.Atom.is_loc(a2, l), Dr.List.waits(d, l), loc.no(a2, kd, ks, l, q, b), term.waits(d, kd, Ki.Sorts.snoc(ks, Ki.Sort.list{}), r, l, k, at.snoc(ks, l, Ki.Sort.list{}, Ki.Sort.term{}, b)))
    case Cd.Code.push{+f, +as, +d}:
      with.use(Ki.Atoms.sorts(as, kd, ks), vs => Sigma<&2, &2, Ki.Sort, k => Ki.P2(Ki.Kd(d, kd, ks, k), Ki.Kd(f, kd, Ki.Sorts.snoc(vs, k), r))>, No(Dr.List.waits(Cd.Code.push{f, as, d}, l)), h,
        +vs => e => g => sort.use(k => Ki.P2(Ki.Kd(d, kd, ks, k), Ki.Kd(f, kd, Ki.Sorts.snoc(vs, k), r)), No(Dr.List.waits(Cd.Code.push{f, as, d}, l)), g,
          +k => p => push.two(No(Dr.List.waits(Cd.Code.push{f, as, d}, l)), Ki.Kd(d, kd, ks, k), Ki.Kd(f, kd, Ki.Sorts.snoc(vs, k), r), p,
            p1 => p2 => any.no(Dr.List.waits.cut(Dr.Atoms.find(as, l), i => Dr.List.waits(f, i)), Dr.List.waits(d, l),
              cut.no(as, kd, ks, l, vs, i => Dr.List.waits(f, i), e, b, +i => t => term.waits(f, kd, Ki.Sorts.snoc(vs, k), r, i, p2, at.snoc(vs, i, k, Ki.Sort.term{}, t))), term.waits(d, kd, ks, k, l, p1, b)))))
    case Cd.Code.cut{+as, +d}:
      with.use(Ki.Atoms.sorts(as, kd, ks), vs => Ki.Kd(d, kd, vs, r), No(Dr.List.waits(Cd.Code.cut{as, d}, l)), h,
        +vs => e => g => cut.no(as, kd, ks, l, vs, i => Dr.List.waits(d, i), e, b, +i => t => term.waits(d, kd, vs, r, i, g, t)))
    case Cd.Code.tup{_, _, _, +d}:
      (_, (_, k)) = h
      term.waits(d, kd, Ki.Sorts.snoc(ks, Ki.Sort.term{}), r, l, k, at.snoc(ks, l, Ki.Sort.term{}, Ki.Sort.term{}, b))
    case Cd.Code.clo{_, _, _, +d}:
      (_, k) = h
      term.waits(d, kd, Ki.Sorts.snoc(ks, Ki.Sort.term{}), r, l, k, at.snoc(ks, l, Ki.Sort.term{}, Ki.Sort.term{}, b))
    case Cd.Code.exp{_, _, +d}:
      (_, k) = h
      term.waits(d, kd, Ki.Sorts.snoc(ks, Ki.Sort.term{}), r, l, k, at.snoc(ks, l, Ki.Sort.term{}, Ki.Sort.term{}, b))
    case Cd.Code.split{_, _, +d}:
      (_, k) = h
      term.waits(d, kd, Ki.Sorts.snoc(Ki.Sorts.snoc(ks, Ki.Sort.term{}), Ki.Sort.term{}), r, l, k, at.snoc(Ki.Sorts.snoc(ks, Ki.Sort.term{}), l, Ki.Sort.term{}, Ki.Sort.term{}, at.snoc(ks, l, Ki.Sort.term{}, Ki.Sort.term{}, b)))
    case Cd.Code.unpair{_, +d}:
      (_, k) = h
      term.waits(d, kd, Ki.Sorts.snoc(Ki.Sorts.snoc(Ki.Sorts.snoc(ks, Ki.Sort.term{}), Ki.Sort.term{}), Ki.Sort.term{}), r, l, k,
        at.snoc(Ki.Sorts.snoc(Ki.Sorts.snoc(ks, Ki.Sort.term{}), Ki.Sort.term{}), l, Ki.Sort.term{}, Ki.Sort.term{}, at.snoc(Ki.Sorts.snoc(ks, Ki.Sort.term{}), l, Ki.Sort.term{}, Ki.Sort.term{}, at.snoc(ks, l, Ki.Sort.term{}, Ki.Sort.term{}, b))))
    case Cd.Code.data{_, +d}:
      (_, k) = h
      term.waits(d, kd, ks, r, l, k, b)
    case Cd.Code.rfl{_, +d}:
      (_, k) = h
      term.waits(d, kd, ks, r, l, k, b)
    case Cd.Code.pap{_, _, +a, +d}:
      (q, k) = h
      any.no(Dr.Atom.is_loc(a, l), Dr.List.waits(d, l), loc.no(a, kd, ks, l, q, b), term.waits(d, kd, Ki.Sorts.snoc(ks, Ki.Sort.term{}), r, l, k, at.snoc(ks, l, Ki.Sort.term{}, Ki.Sort.term{}, b)))
    case Cd.Code.more{+a, +d, _}:
      (q, (k, _)) = h
      any.no(Dr.Atom.is_loc(a, l), Dr.List.waits(d, l), loc.no(a, kd, ks, l, q, b), term.waits(d, kd, ks, r, l, k, b))
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.lit{_}:
      {==}
    case Cd.Code.eval{_}:
      {==}
    case Cd.Code.app{_, _, _}:
      {==}
    case Cd.Code.call{_, _}:
      {==}
    case Cd.Code.jump{_}:
      {==}
    case Cd.Code.mat{_, _, _, _}:
      {==}
    case Cd.Code.case{_, _, _, _, _}:
      {==}
    case Cd.Code.min{_, _}:
      {==}
    case Cd.Code.stuck{}:
      {==}
