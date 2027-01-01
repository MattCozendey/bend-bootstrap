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
import ../../Flow/impl.bend as Fl
import ../../Code/proofs/kinds.bend as Ki
import ../impl.bend as Dr
import ./den.bend as D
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

def fst(-A: Data, -B: Data, h: R.P2(A, B)) -> A:
  (a, _) = h
  a

def snd(-A: Data, -B: Data, h: R.P2(A, B)) -> B:
  (_, b) = h
  b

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

# States
# ------

# the code c is one instruction, which gives the value of a term
def Code.is_end(c: Cd.Code) -> Bool:
  match c:
    case Cd.Code.lit{_}:
      True{}
    case Cd.Code.eval{_}:
      True{}
    case Cd.Code.app{_, _, _}:
      True{}
    case Cd.Code.apply{_, _, _}:
      True{}
    case Cd.Code.call{_, _}:
      True{}
    case Cd.Code.jump{_}:
      True{}
    case Cd.Code.min{_, _}:
      True{}
    case _:
      False{}

def Tops(c: Cd.Code, fs: List<&2, Cd.Frame>) -> Bool:
  Bool.or(Bool.not(Code.is_end(c)), Bool.not(D.Top.waits(fs)))

# no value of the environment e, from the level l on, is a term where the code c waits for a list
def Fits(+c: Cd.Code, e: Cd.Val, +l: Nat) -> Bool:
  match e:
    case Cd.Val.con{v, rest}:
      Bool.and(Bool.or(Bool.not(Dr.List.waits(c, l)), Bool.not(Ks.Val.is_term(v))), Fits(c, rest, 1n+l))
    case _:
      True{}

def State.takes(s: Cd.State) -> Bool:
  match s:
    case Cd.State{+c, e, fs}:
      Bool.and(Tops(c, fs), Fits(c, e, 0n))

def end.term(c: Cd.Code, -kd: List<&2, Cd.Def>, -ks: List<&2, Ki.Sort>, -r: Ki.Sort, h: Ki.Kd(c, kd, ks, r), e: {Code.is_end(c) == True{} : Bool}) -> Ki.Term(r):
  match c:
    case Cd.Code.lit{_}:
      (_, t) = h
      t
    case Cd.Code.eval{_}:
      (_, t) = h
      t
    case Cd.Code.app{_, _, _}:
      (_, (_, t)) = h
      t
    case Cd.Code.apply{_, _, _}:
      (_, (_, t)) = h
      t
    case Cd.Code.call{_, _}:
      (_, t) = h
      t
    case Cd.Code.jump{_}:
      h
    case Cd.Code.min{_, _}:
      (_, (_, t)) = h
      t
    case Cd.Code.ret{_}:
      K.ff(Ki.Term(r), e)
    case Cd.Code.push{_, _, _}:
      K.ff(Ki.Term(r), e)
    case Cd.Code.tup{_, _, _, _}:
      K.ff(Ki.Term(r), e)
    case Cd.Code.con{_, _, _}:
      K.ff(Ki.Term(r), e)
    case Cd.Code.clo{_, _, _, _}:
      K.ff(Ki.Term(r), e)
    case Cd.Code.exp{_, _, _}:
      K.ff(Ki.Term(r), e)
    case Cd.Code.pap{_, _, _, _}:
      K.ff(Ki.Term(r), e)
    case Cd.Code.open{_, _}:
      K.ff(Ki.Term(r), e)
    case Cd.Code.split{_, _, _}:
      K.ff(Ki.Term(r), e)
    case Cd.Code.unpair{_, _}:
      K.ff(Ki.Term(r), e)
    case Cd.Code.data{_, _}:
      K.ff(Ki.Term(r), e)
    case Cd.Code.mat{_, _, _, _}:
      K.ff(Ki.Term(r), e)
    case Cd.Code.case{_, _, _, _, _}:
      K.ff(Ki.Term(r), e)
    case Cd.Code.rfl{_, _}:
      K.ff(Ki.Term(r), e)
    case Cd.Code.cut{_, _}:
      K.ff(Ki.Term(r), e)
    case Cd.Code.more{_, _, _}:
      K.ff(Ki.Term(r), e)
    case Cd.Code.stuck{}:
      K.ff(Ki.Term(r), e)

def env.count(v: Cd.Val, ks: List<&2, Ki.Sort>, -kd: List<&2, Cd.Def>, w: Ki.Wf(v, kd, Ki.Shape.env{ks})) -> {D.Val.count(v) == List.length(&2, Ki.Sort, ks) : Nat}:
  match v ks:
    case Cd.Val.nil{} Nil{}:
      {==}
    case Cd.Val.con{_, +b} Con{_, +rest}:
      (_, k) = w
      Equal.cong(Nat, Nat, z => 1n+z, D.Val.count(b), List.length(&2, Ki.Sort, rest), env.count(b, rest, kd, k))
    case Cd.Val.nil{} Con{_, _}:
      Empty.absurd({0n == List.length(&2, Ki.Sort, ks) : Nat}, w)
    case Cd.Val.con{_, +b} Nil{}:
      Empty.absurd({1n+D.Val.count(b) == 0n : Nat}, w)
    case Cd.Val.lab{_} _:
      Empty.absurd({0n == List.length(&2, Ki.Sort, ks) : Nat}, w)
    case Cd.Val.rfl{} _:
      Empty.absurd({0n == List.length(&2, Ki.Sort, ks) : Nat}, w)
    case Cd.Val.opq{} _:
      Empty.absurd({0n == List.length(&2, Ki.Sort, ks) : Nat}, w)
    case Cd.Val.tup{_, _, _} _:
      Empty.absurd({0n == List.length(&2, Ki.Sort, ks) : Nat}, w)
    case Cd.Val.fun{_, _, _} _:
      Empty.absurd({0n == List.length(&2, Ki.Sort, ks) : Nat}, w)
    case Cd.Val.exp{_, _} _:
      Empty.absurd({0n == List.length(&2, Ki.Sort, ks) : Nat}, w)
    case Cd.Val.pap{_, _, _} _:
      Empty.absurd({0n == List.length(&2, Ki.Sort, ks) : Nat}, w)

# a frame that waits for a term, as the kinds say, does not wait for a list
def top.term(fs: List<&2, Cd.Frame>, +kd: List<&2, Cd.Def>, h: Ki.Fr(fs, kd, Ki.Sort.term{})) -> No(D.Top.waits(fs)):
  match fs:
    case Nil{}:
      {==}
    case Con{Cd.Frame{+f, +vs}, _}:
      (+ks, (+k, (w, (g, _)))) = h
      %Equal.sym(Nat, D.Val.count(vs), List.length(&2, Ki.Sort, ks), env.count(vs, ks, kd, w)) : No(Dr.List.waits(f, _))
      term.waits(f, kd, Ki.Sorts.snoc(ks, Ki.Sort.term{}), k, List.length(&2, Ki.Sort, ks), g, at.last(ks, Ki.Sort.term{}))

def tops.of(b: Bool, +c: Cd.Code, +fs: List<&2, Cd.Frame>, +kd: List<&2, Cd.Def>, -ks: List<&2, Ki.Sort>, -r: Ki.Sort, e: {Code.is_end(c) == b : Bool}, h: Ki.Kd(c, kd, ks, r), g: Ki.Fr(fs, kd, r)) -> R.True(Bool.or(Bool.not(b), Bool.not(D.Top.waits(fs)))):
  match b:
    case True{}:
      %Equal.sym(Bool, D.Top.waits(fs), False{}, top.term(fs, kd, (%Equal.sym(Ki.Sort, Ki.Sort.term{}, r, end.term(c, kd, ks, r, h, e)) : Ki.Fr(fs, kd, _); g))) : R.True(Bool.or(False{}, Bool.not(_)))
      {==}
    case False{}:
      {==}

def val.list(v: Cd.Val, -kd: List<&2, Cd.Def>, w: Ki.Wf(v, kd, Ki.Shape.one{Ki.Sort.list{}})) -> No(Ks.Val.is_term(v)):
  match v:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}
    case Cd.Val.lab{_}:
      Empty.absurd(No(True{}), w)
    case Cd.Val.rfl{}:
      Empty.absurd(No(True{}), w)
    case Cd.Val.opq{}:
      Empty.absurd(No(True{}), w)
    case Cd.Val.tup{_, _, _}:
      Empty.absurd(No(True{}), w)
    case Cd.Val.fun{_, _, _}:
      Empty.absurd(No(True{}), w)
    case Cd.Val.exp{_, _}:
      Empty.absurd(No(True{}), w)
    case Cd.Val.pap{_, _, _}:
      Empty.absurd(No(True{}), w)

def or.t(a: Bool) -> R.True(Bool.or(a, True{})):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def one.fits(k: Ki.Sort, +c: Cd.Code, +v: Cd.Val, +l: Nat, +kd: List<&2, Cd.Def>, +ks: List<&2, Ki.Sort>, -r: Ki.Sort, h: Ki.Kd(c, kd, ks, r), w: Ki.Wf(v, kd, Ki.Shape.one{k}), a: {Ki.Sorts.at(ks, l) == Some{k} : MS()}) ->
  R.True(Bool.or(Bool.not(Dr.List.waits(c, l)), Bool.not(Ks.Val.is_term(v)))):
  match k:
    case Ki.Sort.term{}:
      %Equal.sym(Bool, Dr.List.waits(c, l), False{}, term.waits(c, kd, ks, r, l, h, a)) : R.True(Bool.or(Bool.not(_), Bool.not(Ks.Val.is_term(v))))
      {==}
    case Ki.Sort.list{}:
      %Equal.sym(Bool, Ks.Val.is_term(v), False{}, val.list(v, kd, w)) : R.True(Bool.or(Bool.not(Dr.List.waits(c, l)), Bool.not(_)))
      or.t(Bool.not(Dr.List.waits(c, l)))

# js are the sorts ks from the level l on
def Levels(-js: List<&2, Ki.Sort>, l: Nat, ks: List<&2, Ki.Sort>) -> Data:
  match l ks:
    case 0n ks0:
      {ks0 == js : List<&2, Ki.Sort>}
    case 1n+p Con{_, rest}:
      Levels(js, p, rest)
    case 1n+_ Nil{}:
      Empty

def levels.head(-k: Ki.Sort, -more: List<&2, Ki.Sort>, ks: List<&2, Ki.Sort>, l: Nat, h: Levels(Con{k, more}, l, ks)) -> {Ki.Sorts.at(ks, l) == Some{k} : MS()}:
  match ks l:
    case +ks0 0n:
      %Equal.sym(List<&2, Ki.Sort>, ks0, Con{k, more}, h) : {Ki.Sorts.at(_, 0n) == Some{k} : MS()}
      {==}
    case Con{_, +rest} 1n+(+p):
      levels.head(k, more, rest, p, h)
    case Nil{} 1n+(+p):
      Empty.absurd({Ki.Sorts.at(Nil{}, 1n+p) == Some{k} : MS()}, h)

def levels.tail(-k: Ki.Sort, +more: List<&2, Ki.Sort>, ks: List<&2, Ki.Sort>, l: Nat, h: Levels(Con{k, more}, l, ks)) -> Levels(more, 1n+l, ks):
  match ks l:
    case +ks0 0n:
      %Equal.sym(List<&2, Ki.Sort>, ks0, Con{k, more}, h) : Levels(more, 1n, _)
      {==}
    case Con{_, +rest} 1n+(+p):
      levels.tail(k, more, rest, p, h)
    case Nil{} 1n+(+p):
      Empty.absurd(Levels(more, 2n+p, Nil{}), h)

# js: the sorts of the values of e, which are those from the level l on
def fits.of(e: Cd.Val, js: List<&2, Ki.Sort>, +c: Cd.Code, +l: Nat, +kd: List<&2, Cd.Def>, +ks: List<&2, Ki.Sort>, -r: Ki.Sort, +h: Ki.Kd(c, kd, ks, r), w: Ki.Wf(e, kd, Ki.Shape.env{js}),
  +at: Levels(js, l, ks)) -> R.True(Fits(c, e, l)):
  match e js:
    case Cd.Val.con{+v, +rest} Con{+k, +more}:
      (w1, w2) = w
      K.and.i(Bool.or(Bool.not(Dr.List.waits(c, l)), Bool.not(Ks.Val.is_term(v))), Fits(c, rest, 1n+l), one.fits(k, c, v, l, kd, ks, r, h, w1, levels.head(k, more, ks, l, at)), fits.of(rest, more, c, 1n+l, kd, ks, r, h, w2, levels.tail(k, more, ks, l, at)))
    case Cd.Val.con{+v, +rest} Nil{}:
      Empty.absurd(R.True(Fits(c, Cd.Val.con{v, rest}, l)), w)
    case Cd.Val.nil{} _:
      {==}
    case Cd.Val.lab{_} _:
      {==}
    case Cd.Val.rfl{} _:
      {==}
    case Cd.Val.opq{} _:
      {==}
    case Cd.Val.tup{_, _, _} _:
      {==}
    case Cd.Val.fun{_, _, _} _:
      {==}
    case Cd.Val.exp{_, _} _:
      {==}
    case Cd.Val.pap{_, _, _} _:
      {==}

def takes.of(s: Cd.State, +kd: List<&2, Cd.Def>, w: Ki.Ws(s, kd)) -> R.True(State.takes(s)):
  match s:
    case Cd.State{+c, +e, +fs}:
      (+ks, (+r, (a, (+b, d)))) = w
      K.and.i(Tops(c, fs), Fits(c, e, 0n), tops.of(Code.is_end(c), c, fs, kd, ks, r, {==}, b, d),
        fits.of(e, ks, c, 0n, kd, ks, r, b, a, {==}))

# The frames of a block
# ---------------------

def Lw(f: Cd.Code, vs: List<&2, Dr.Sym>) -> Bool:
  Dr.List.waits(f, List.length(&2, Dr.Sym, vs))

def is_none(fs: List<&2, Dr.Fr>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def not.yes(b: Bool, h: R.True(Bool.not(b))) -> No(b):
  match b:
    case True{}:
      K.ff(No(True{}), h)
    case False{}:
      {==}

# the first of the frames fs of a block waits for no list
def First.fine(fs: List<&2, Dr.Fr>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Dr.Fr{f, vs, _}, _}:
      Bool.not(Lw(f, vs))

def vals.count(m: Maybe<&2, Cd.Val>, k: Maybe<&2, Cd.Val>, -n: Nat, -ws: Cd.Val, h: {Cd.Atom.vals.con(m, k) == Some{ws} : Maybe<&2, Cd.Val>}, ih: @+us: Cd.Val -> @e: {k == Some{us} : Maybe<&2, Cd.Val>} -> {D.Val.count(us) == n : Nat}) -> {D.Val.count(ws) == 1n+n : Nat}:
  match m k:
    case Some{+u} Some{+us}:
      %K.some.inj(Cd.Val, Cd.Val.con{u, us}, ws, h) : {D.Val.count(_) == 1n+n : Nat}
      Equal.cong(Nat, Nat, z => 1n+z, D.Val.count(us), n, ih(us)({==}))
    case Some{_} None{}:
      K.none.some(Cd.Val, {D.Val.count(ws) == 1n+n : Nat}, ws, h)
    case None{} _:
      K.none.some(Cd.Val, {D.Val.count(ws) == 1n+n : Nat}, ws, h)

def syms.count(vs: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +r: D.Rho(), -ws: Cd.Val, h: {D.Syms.den(kd, r, vs) == Some{ws} : Maybe<&2, Cd.Val>}) -> {D.Val.count(ws) == List.length(&2, Dr.Sym, vs) : Nat}:
  match vs:
    case Nil{}:
      %K.some.inj(Cd.Val, Cd.Val.nil{}, ws, h) : {D.Val.count(_) == 0n : Nat}
      {==}
    case Con{+s, +rest}:
      vals.count(D.Sym.den(kd, r, s), D.Syms.den(kd, r, rest), List.length(&2, Dr.Sym, rest), ws, h, +us => e => syms.count(rest, kd, r, us, e))

def cons.waits(m: Maybe<&2, Cd.Val>, k: Maybe<&2, List<&2, Cd.Frame>>, +f: Cd.Code, -n: Nat, -hs: List<&2, Cd.Frame>, h: {D.Frame.cons(f, m, k) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}, c: @+ws: Cd.Val -> @e: {m == Some{ws} : Maybe<&2, Cd.Val>} -> {D.Val.count(ws) == n : Nat}) ->
  {D.Top.waits(hs) == Dr.List.waits(f, n) : Bool}:
  match m k:
    case Some{+ws} Some{+gs}:
      %K.some.inj(List<&2, Cd.Frame>, Con{Cd.Frame{f, ws}, gs}, hs, h) : {D.Top.waits(_) == Dr.List.waits(f, n) : Bool}
      Equal.cong(Nat, Bool, z => Dr.List.waits(f, z), D.Val.count(ws), n, c(ws)({==}))
    case Some{_} None{}:
      K.none.some(List<&2, Cd.Frame>, {D.Top.waits(hs) == Dr.List.waits(f, n) : Bool}, hs, h)
    case None{} _:
      K.none.some(List<&2, Cd.Frame>, {D.Top.waits(hs) == Dr.List.waits(f, n) : Bool}, hs, h)

# the first frame of K is the first one of the block
def frs.waits(+f: Cd.Code, +vs: List<&2, Dr.Sym>, -mk: Dr.Mark, +rest: List<&2, Dr.Fr>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +kf: List<&2, Cd.Frame>, -hs: List<&2, Cd.Frame>, h: {D.Frs.den(kd, r, Con{Dr.Fr{f, vs, mk}, rest}, kf) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}) ->
  {D.Top.waits(hs) == Lw(f, vs) : Bool}:
  cons.waits(D.Syms.den(kd, r, vs), D.Frs.den(kd, r, rest, kf), f, List.length(&2, Dr.Sym, vs), hs, h, +ws => e => syms.count(vs, kd, r, ws, e))

# the frames that do not go into a block begin with one that waits for no list
def drop.if(a: Bool, b: Bool, w: Bool, -n: Unit -> Nat, +f: Dr.Fr, +rest: List<&2, Dr.Fr>, e: {First.fine(Con{f, rest}) == Bool.not(w) : Bool}, ih: R.True(First.fine(List.drop(&2, Dr.Fr, rest, n(Unit{}))))) ->
  R.True(First.fine(List.drop(&2, Dr.Fr, Con{f, rest}, Dr.Frs.count.if(Dr.Bool.any(Dr.Bool.any(a, u => b), u => w), n)))):
  match a b w:
    case True{} _ _:
      ih
    case False{} True{} _:
      ih
    case False{} False{} True{}:
      ih
    case False{} False{} False{}:
      e

def drop.fine(fs: List<&2, Dr.Fr>, +first: Bool, +room: Nat) -> R.True(First.fine(List.drop(&2, Dr.Fr, fs, Dr.Frs.count(fs, first, room)))):
  match fs:
    case Nil{}:
      {==}
    case Con{Dr.Fr{+f, +vs, +mk}, +rest}:
      +n = Nat.max(1n, Dr.Syms.weight(vs))
      drop.if(first, Nat.is_le(n, room), Lw(f, vs), u => Dr.Frs.count(rest, False{}, Nat.sub(room, n)), Dr.Fr{f, vs, mk}, rest, {==}, drop.fine(rest, False{}, Nat.sub(room, n)))

# in K, these frames wait for no list
def fine.den(fs: List<&2, Dr.Fr>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +kf: List<&2, Cd.Frame>, -hs: List<&2, Cd.Frame>, h: {D.Frs.den(kd, r, fs, kf) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}, e: R.True(First.fine(fs)), c: {is_none(fs) == False{} : Bool}) -> No(D.Top.waits(hs)):
  match fs:
    case Con{Dr.Fr{+f, +vs, +mk}, +rest}:
      Equal.trans(Bool, D.Top.waits(hs), Lw(f, vs), False{}, frs.waits(f, vs, mk, rest, kd, r, kf, hs, h), not.yes(Lw(f, vs), e))
    case Nil{}:
      K.ft(No(D.Top.waits(hs)), c)

# What an end needs of the frames
# -------------------------------

def tops.no(b: Bool, +w: Bool, h: R.True(Bool.or(Bool.not(b), Bool.not(w))), e: {b == True{} : Bool}) -> No(w):
  match b:
    case True{}:
      not.yes(w, h)
    case False{}:
      K.ff(No(w), e)

# where K does one of these instructions, no list goes to its frames
def plain.of(+c: Cd.Code, +e: Cd.Val, +gs: List<&2, Cd.Frame>, h: R.True(State.takes(Cd.State{c, e, gs})), i: {Code.is_end(c) == True{} : Bool}) -> R.Plain(gs):
  tops.no(Code.is_end(c), D.Top.waits(gs), K.and.l(Tops(c, gs), Fits(c, e, 0n), h), i)

def end.any(e: Dr.End, -gs: List<&2, Cd.Frame>, h: R.Plain(gs)) -> R.End.plain(e, gs):
  match e:
    case Dr.End.ret{_}:
      Unit{}
    case Dr.End.eval{_}:
      h
    case Dr.End.app{_, _, _}:
      h
    case Dr.End.min{_, _}:
      h
    case Dr.End.call{_, _}:
      h
    case Dr.End.goto{_, _}:
      h
    case Dr.End.box{_, _}:
      h
    case Dr.End.stuck{}:
      Unit{}
    case Dr.End.none{}:
      Unit{}

# the end e gives no list to the first of the frames fs, which are gs in K
def Need(fs: List<&2, Dr.Fr>, e: Dr.End, -gs: List<&2, Cd.Frame>) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{_, _}:
      R.End.plain(e, gs)

def need.any(fs: List<&2, Dr.Fr>, +e: Dr.End, -gs: List<&2, Cd.Frame>, h: R.End.plain(e, gs)) -> Need(fs, e, gs):
  match fs:
    case Nil{}:
      Unit{}
    case Con{_, _}:
      h

def need.fine(fs: List<&2, Dr.Fr>, +e: Dr.End, +kd: List<&2, Cd.Def>, +r: D.Rho(), +kf: List<&2, Cd.Frame>, -gs: List<&2, Cd.Frame>, h: {D.Frs.den(kd, r, fs, kf) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}, f: R.True(First.fine(fs))) -> Need(fs, e, gs):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+g, +rest}:
      end.any(e, gs, fine.den(Con{g, rest}, kd, r, kf, gs, h, f, {==}))

# the same for the end that f makes
def Fin.plain(f: Dr.Fin, -gs: List<&2, Cd.Frame>) -> Data:
  match f:
    case Dr.Fin.ret{}:
      Unit
    case _:
      R.Plain(gs)

def fin.any(f: Dr.Fin, as: List<&2, Fl.Atom>, -gs: List<&2, Cd.Frame>, h: Fin.plain(f, gs)) -> R.End.plain(Dr.Fin.end(f, as), gs):
  match f as:
    case Dr.Fin.ret{} Nil{}:
      Unit{}
    case Dr.Fin.ret{} Con{_, _}:
      Unit{}
    case Dr.Fin.eval{} +bs:
      end.any(Dr.Fin.end(Dr.Fin.eval{}, bs), gs, h)
    case Dr.Fin.app{+d} +bs:
      end.any(Dr.Fin.end(Dr.Fin.app{d}, bs), gs, h)
    case Dr.Fin.min{} +bs:
      end.any(Dr.Fin.end(Dr.Fin.min{}, bs), gs, h)
    case Dr.Fin.call{+k} +bs:
      end.any(Dr.Fin.end(Dr.Fin.call{k}, bs), gs, h)
    case Dr.Fin.goto{+t} +bs:
      end.any(Dr.Fin.end(Dr.Fin.goto{t}, bs), gs, h)

# A value that goes to a frame
# ----------------------------

def or.no(a: Bool, +b: Bool, h: R.True(Bool.or(Bool.not(a), Bool.not(b))), t: R.True(b)) -> No(a):
  match a:
    case True{}:
      K.ft(No(True{}), Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, t), not.yes(b, h)))
    case False{}:
      {==}

def last.one(+c: Cd.Code, +v: Cd.Val, +l: Nat, h: R.True(Fits(c, Cd.Val.con{v, Cd.Val.nil{}}, l)), t: R.True(Ks.Val.is_term(v))) -> No(Dr.List.waits(c, l)):
  or.no(Dr.List.waits(c, l), Ks.Val.is_term(v), K.and.l(Bool.or(Bool.not(Dr.List.waits(c, l)), Bool.not(Ks.Val.is_term(v))), True{}, h), t)

def last.fits(vs: Cd.Val, +c: Cd.Code, +v: Cd.Val, +l: Nat, h: R.True(Fits(c, Cd.Val.snoc(vs, v), l)), t: R.True(Ks.Val.is_term(v))) -> No(Dr.List.waits(c, Nat.add(D.Val.count(vs), l))):
  match vs:
    case Cd.Val.con{+a, +b}:
      %Kt.add.succ(D.Val.count(b), l) : No(Dr.List.waits(c, _))
      last.fits(b, c, v, 1n+l, K.and.r(Bool.or(Bool.not(Dr.List.waits(c, l)), Bool.not(Ks.Val.is_term(a))), Fits(c, Cd.Val.snoc(b, v), 1n+l), h), t)
    case Cd.Val.tup{_, _, _}:
      last.one(c, v, l, h, t)
    case Cd.Val.lab{_}:
      last.one(c, v, l, h, t)
    case Cd.Val.rfl{}:
      last.one(c, v, l, h, t)
    case Cd.Val.opq{}:
      last.one(c, v, l, h, t)
    case Cd.Val.fun{_, _, _}:
      last.one(c, v, l, h, t)
    case Cd.Val.exp{_, _}:
      last.one(c, v, l, h, t)
    case Cd.Val.pap{_, _, _}:
      last.one(c, v, l, h, t)
    case Cd.Val.nil{}:
      last.one(c, v, l, h, t)

# at the step s, each frame gets what it waits for
def Gets(s: Cd.Step) -> Data:
  match s:
    case Cd.Step.next{t}:
      R.True(State.takes(t))
    case _:
      Unit

# FACT: when K gives the value of a term to the frames gs, no list goes to them
def ret.plain(+v: Cd.Val, gs: List<&2, Cd.Frame>, t: R.True(Ks.Val.is_term(v)), h: Gets(Cd.Step.ret(v, gs))) -> R.Plain(gs):
  match gs:
    case Nil{}:
      {==}
    case Con{Cd.Frame{+f, +vs}, +rest}:
      %Kt.add.zero(D.Val.count(vs)) : No(Dr.List.waits(f, _))
      last.fits(vs, f, v, 0n, K.and.r(Tops(f, rest), Fits(f, Cd.Val.snoc(vs, v), 0n), h), t)
