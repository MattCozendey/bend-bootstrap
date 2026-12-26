import Base
import ../Term/impl.bend as T
import ../Term/lit.bend as L
import ../Eval/heap.bend as H
import ./state.bend as S

# Conversion
# ==========
#
# term_compare of bend/bend2/bend.ts: whether the type a fits the type b (le), or two terms are equal. A kind
# fits a smaller one, a datatype without some constructors fits one that has them, and all else is equal.

type Job is Data:
  Job.pair{le: Bool, a: T.Term, b: T.Term}
  # the same for terms with their first node in sight, which are not the same cell
  Job.diff{le: Bool, a: T.Term, b: T.Term}
  # the same for normal forms
  Job.whole{le: Bool, a: T.Term, b: T.Term}
  Job.part{le: Bool, a: T.Term, b: T.Term}
  Job.list{xs: T.Term, ys: T.Term}
  # the kind of the quantity a fits the one of b
  Job.kind{a: T.Term, b: T.Term}

# the last cell that the cell a was found equal to
def Class.go(n: Nat, a: U32, m: Maybe<&2, U32>, +ln: T.Tab<U32>) -> U32:
  match n m:
    case 1n+p Some{+b}:
      Class.go(p, b, T.Tab.get(U32, ln, b), ln)
    case _ _:
      a

def Class.of(+a: U32, +ln: T.Tab<U32>) -> U32:
  Class.go(H.Fuel, a, T.Tab.get(U32, ln, a), ln)

def Heap.links(h: H.Heap) -> T.Tab<U32>:
  match h:
    case H.Heap{_, _, ln, _}:
      ln

def Heap.same(+h: H.Heap, a: U32, b: U32) -> Bool:
  U32.is_eq(Class.of(a, Heap.links(h)), Class.of(b, Heap.links(h)))

def Heap.link.if(same: Bool, h: H.Heap, a: U32, b: U32) -> H.Heap:
  match same h:
    case True{} h:
      h
    case False{} H.Heap{cs, n, ln, mk}:
      H.Heap{cs, n, T.Tab.put(U32, ln, b, a), mk}

# the cells a and b are equal
def Heap.link(+h: H.Heap, a: U32, b: U32) -> H.Heap:
  +i = Class.of(a, Heap.links(h))
  +j = Class.of(b, Heap.links(h))
  Heap.link.if(U32.is_eq(i, j), h, i, j)

def C.link(a: U32, b: U32) -> S.C(Unit):
  do S.C<Unit>:
    h : H.Heap <- S.C.heap
    S.C.set_heap(Heap.link(h, a, b))

# whether a and b are one term at a look: the same cell, or the same def, which need not unfold for it
def Term.same(a: T.Term, b: T.Term, h: H.Heap) -> Bool:
  match a b:
    case T.Ref{j} T.Ref{k}:
      U32.is_eq(j, k)
    case T.Adr{a} T.Adr{b}:
      Heap.same(h, a, b)
    case _ _:
      False{}

def say(b: Bool) -> S.C(Bool):
  S.C.pure(Bool, b)

def U32s.has(ks: List<&2, U32>, +k: U32) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{j, r}:
      Bool.or(U32.is_eq(j, k), U32s.has(r, k))

def U32s.all_in(ks: List<&2, U32>, +js: List<&2, U32>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, r}:
      Bool.and(U32s.has(js, k), U32s.all_in(r, js))

def U32s.same_size(ks: List<&2, U32>, js: List<&2, U32>) -> Bool:
  Nat.is_eq(List.length(&2, U32, ks), List.length(&2, U32, js))

def U32s.is_eq(ks: List<&2, U32>, js: List<&2, U32>) -> Bool:
  match ks js:
    case Nil{} Nil{}:
      True{}
    case Con{k, r} Con{j, s}:
      Bool.and(U32.is_eq(k, j), U32s.is_eq(r, s))
    case _ _:
      False{}

def Tld.arity(t: Maybe<&2, T.Tld>) -> Nat:
  match t:
    case Some{T.Def{n, _, _, _, _, _, _, _, _, _}}:
      n
    case Some{T.Dat{n, _, _, _, _, _}}:
      n
    case None{}:
      0n

def Arity.of(rigid: Bool, k: U32) -> S.C(Nat):
  match rigid:
    case True{}:
      S.C.pure(Nat, 0n)
    case False{}:
      S.C.bind(Maybe<&2, T.Tld>, Nat, S.C.tld(k), t => S.C.pure(Nat, Tld.arity(t)))

# f applied to n free variables, the first one at the level d
def Term.saturate(n: Nat, f: T.Term, +d: U32) -> T.Term:
  match n:
    case 0n:
      f
    case 1n+p:
      Term.saturate(p, T.Ap{f, T.Var{d}}, U32.add(d, 1))

# rigid: no def unfolds; d: the first level that is free
def Cmp.go(n: Nat, j: Job, +rigid: Bool, +d: U32) -> S.C(Bool):
  match n j:
    case 0n _:
      say(False{})
    case 1n+p Job.pair{le, a, b}:
      do S.C<Bool>:
        +x : T.Term <- S.C.seen(a)
        +y : T.Term <- S.C.seen(b)
        h : H.Heap <- S.C.heap
        S.C.if(Bool, Term.same(x, y, h), u => say(True{}), u => Cmp.go(p, Job.diff{le, x, y}, rigid, d))
    # two equal cells are equal from now on
    case 1n+p Job.diff{False{}, T.Adr{+a}, T.Adr{+b}}:
      do S.C<Bool>:
        x : T.Term <- S.C.wnf_as(rigid, T.Adr{a})
        y : T.Term <- S.C.wnf_as(rigid, T.Adr{b})
        same : Bool <- Cmp.go(p, Job.whole{False{}, x, y}, rigid, d)
        S.C.if(Bool, same, u => S.C.bind(Unit, Bool, C.link(a, b), u => say(True{})), u => say(False{}))
    case 1n+p Job.diff{le, a, b}:
      do S.C<Bool>:
        x : T.Term <- S.C.wnf_as(rigid, a)
        y : T.Term <- S.C.wnf_as(rigid, b)
        Cmp.go(p, Job.whole{le, x, y}, rigid, d)

    # Functions agree on a new variable, and a literal shows its constructor
    case 1n+p Job.whole{le, T.Lam{q, i, e, f}, b}:
      do S.C<Bool>:
        y : T.Term <- S.C.apply(b, T.Var{d})
        Cmp.go(p, Job.pair{le, T.Term.at(i, T.Var{d}, e, f), y}, rigid, U32.add(d, 1))
    case 1n+p Job.whole{le, a, T.Lam{q, i, e, f}}:
      do S.C<Bool>:
        x : T.Term <- S.C.apply(a, T.Var{d})
        Cmp.go(p, Job.pair{le, x, T.Term.at(i, T.Var{d}, e, f)}, rigid, U32.add(d, 1))
    case 1n+p Job.whole{le, T.Ctr{k, xs}, b}:
      Cmp.go(p, Job.part{le, T.Ctr{k, xs}, L.Lit.step(b)}, rigid, d)
    case 1n+p Job.whole{le, a, T.Ctr{k, xs}}:
      Cmp.go(p, Job.part{le, L.Lit.step(a), T.Ctr{k, xs}}, rigid, d)
    case 1n+p Job.whole{le, a, b}:
      Cmp.go(p, Job.part{le, a, b}, rigid, d)

    # Parts
    # -----
    case 1n+_ Job.part{_, T.Var{i}, T.Var{j}}:
      say(U32.is_eq(i, j))
    case 1n+p Job.part{le, T.Ref{+j}, T.Ref{+k}}:
      S.C.if(Bool, U32.is_eq(j, k), u => say(True{}), u => do S.C<Bool>:
        m : Nat <- Arity.of(rigid, j)
        l : Nat <- Arity.of(rigid, k)
        +n : Nat = Nat.max(m, l)
        S.C.if(Bool, Nat.is_eq(n, 0n), u => say(False{}), u =>
          Cmp.go(p, Job.pair{le, Term.saturate(n, T.Ref{j}, d), Term.saturate(n, T.Ref{k}, d)}, rigid, U32.add(d, U32.from_nat(n)))))
    case 1n+p Job.part{False{}, T.Typ{g}, T.Typ{h}}:
      Cmp.go(p, Job.pair{False{}, g, h}, rigid, d)
    case 1n+p Job.part{True{}, T.Typ{g}, T.Typ{h}}:
      do S.C<Bool>:
        x : T.Term <- S.C.wnf_as(rigid, g)
        y : T.Term <- S.C.wnf_as(rigid, h)
        Cmp.go(p, Job.kind{x, y}, rigid, d)
    case 1n+_ Job.part{_, T.Qnt{}, T.Qnt{}}:
      say(True{})
    case 1n+_ Job.part{_, T.Efq{}, T.Efq{}}:
      say(True{})
    case 1n+_ Job.part{_, T.Rfl{}, T.Rfl{}}:
      say(True{})
    case 1n+_ Job.part{_, T.Hol{}, T.Hol{}}:
      say(True{})
    case 1n+_ Job.part{_, T.Qan{q}, T.Qan{r}}:
      say(T.Quan.is_eq(q, r))
    case 1n+p Job.part{_, T.Min{a, b}, T.Min{x, y}}:
      Cmp.go(p, Job.list{T.Term.args2(a, b), T.Term.args2(x, y)}, rigid, d)
    case 1n++p Job.part{+le, T.All{q, i, A, e, B}, T.All{r, j, X, f, Y}}:
      S.C.if(Bool, T.Quan.is_eq(q, r), u =>
        S.C.and(Cmp.go(p, Job.pair{le, X, A}, rigid, d), u =>
          Cmp.go(p, Job.pair{le, T.Term.at(i, T.Var{d}, e, B), T.Term.at(j, T.Var{d}, f, Y)}, rigid, U32.add(d, 1))), u => say(False{}))
    # a def at the head of a stuck call is the same by its name alone
    case 1n+p Job.part{_, T.Ap{T.Ref{j}, x}, T.Ap{T.Ref{k}, y}}:
      S.C.if(Bool, U32.is_eq(j, k), u => Cmp.go(p, Job.pair{False{}, x, y}, rigid, d), u => say(False{}))
    case 1n+p Job.part{_, T.Ap{f, x}, T.Ap{g, y}}:
      Cmp.go(p, Job.list{T.Term.args2(f, x), T.Term.args2(g, y)}, rigid, d)
    case 1n+p Job.part{le, T.Adt{j, xs, +r}, T.Adt{k, ys, +s}}:
      S.C.if(Bool, Bool.and(U32.is_eq(j, k), Bool.and(Bool.or(le, U32s.same_size(r, s)), U32s.all_in(s, r))),
        u => Cmp.go(p, Job.list{xs, ys}, rigid, d), u => say(False{}))
    case 1n+p Job.part{_, T.Ctr{j, xs}, T.Ctr{k, ys}}:
      S.C.if(Bool, U32.is_eq(j, k), u => Cmp.go(p, Job.list{xs, ys}, rigid, d), u => say(False{}))
    case 1n+_ Job.part{_, T.Num{v}, T.Num{w}}:
      say(U32.is_eq(v, w))
    case 1n+_ Job.part{_, T.Wrd{j, v}, T.Wrd{k, w}}:
      say(Bool.and(U32.is_eq(j, k), U32.is_eq(v, w)))
    case 1n+_ Job.part{_, T.Str{+v}, T.Str{+w}}:
      say(U32s.is_eq(v, w))
    case 1n+p Job.part{_, T.Mat{j, h, m}, T.Mat{k, g, l}}:
      S.C.if(Bool, U32.is_eq(j, k), u => Cmp.go(p, Job.list{T.Term.args2(h, m), T.Term.args2(g, l)}, rigid, d), u => say(False{}))
    case 1n+p Job.part{_, T.Eql{a, b, X}, T.Eql{x, y, Y}}:
      Cmp.go(p, Job.list{T.Arg{a, T.Term.args2(b, X)}, T.Arg{x, T.Term.args2(y, Y)}}, rigid, d)
    case 1n+p Job.part{_, T.Rwt{a, b, X}, T.Rwt{x, y, Y}}:
      Cmp.go(p, Job.list{T.Arg{a, T.Term.args2(b, X)}, T.Arg{x, T.Term.args2(y, Y)}}, rigid, d)
    case 1n+_ Job.part{_, _, _}:
      say(False{})
    case 1n++p Job.list{T.Arg{x, r}, T.Arg{y, s}}:
      S.C.and(Cmp.go(p, Job.pair{False{}, x, y}, rigid, d), u => Cmp.go(p, Job.list{r, s}, rigid, d))
    case 1n+_ Job.list{T.End{}, T.End{}}:
      say(True{})
    case 1n+_ Job.list{_, _}:
      say(False{})

    # Kinds
    # -----
    case 1n+_ Job.kind{T.Qan{T.Q2{}}, _}:
      say(True{})
    case 1n+_ Job.kind{_, T.Qan{T.Q0{}}}:
      say(True{})
    case 1n+_ Job.kind{_, T.Qan{T.Q1{}}}:
      say(True{})
    case 1n++p Job.kind{T.Min{a, b}, +h}:
      S.C.and(Cmp.go(p, Job.part{True{}, T.Typ{a}, T.Typ{h}}, rigid, d), u => Cmp.go(p, Job.part{True{}, T.Typ{b}, T.Typ{h}}, rigid, d))
    case 1n++p Job.kind{+g, T.Min{a, b}}:
      S.C.or(Cmp.go(p, Job.part{True{}, T.Typ{g}, T.Typ{a}}, rigid, d), u => Cmp.go(p, Job.part{True{}, T.Typ{g}, T.Typ{b}}, rigid, d))
    case 1n+p Job.kind{g, h}:
      Cmp.go(p, Job.pair{True{}, g, h}, rigid, d)

# whether a fits b (le), or equals it: two copies of one term do with no def unfolded
def Term.compare(+le: Bool, +a: T.Term, +b: T.Term, +d: U32) -> S.C(Bool):
  S.C.or(Cmp.go(H.Fuel, Job.pair{le, a, b}, True{}, d), u => Cmp.go(H.Fuel, Job.pair{le, a, b}, False{}, d))
