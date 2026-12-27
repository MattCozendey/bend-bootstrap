import Base
import ../../Shared/shared.bend as Sd
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ../Eval/heap.bend as H
import ./state.bend as S
import ./kernel.bend as Kr
import ./scope.bend as Sc
import ./solve.bend as Q
import ./kept.bend as Kp
import ../../Compiler/Names/impl.bend as Nm

# Types of the source
# ===================
#
# The type that the solver found (solve.bend), as a term of the source.

# Names
# -----

# the code that the digits of an escape _hex_ say
def Hex.value(+c: U32, +n: U32) -> U32:
  U32.add(U32.shln(n, 4n), U32.sub(c, Bool.pick(U32, U32.is_lt(c, 97), 48, 87)))

# the name of the source for the name k of the kernel (items.bend, Bytes.tt). at: in an escape, its digits so far
def Bytes.of_tt(k: X.Bytes, at: Maybe<&2, U32>) -> X.Bytes:
  match k at:
    case Nil{} _:
      Nil{}
    case Con{+b, +r} None{}:
      Bool.pick(Unit -> X.Bytes, U32.is_eq(Sd.Byte.to_u32(b), 95), u => Bytes.of_tt(r, Some{0}), u => Con{b, Bytes.of_tt(r, None{})})(Unit{})
    case Con{b, +r} Some{+n}:
      +c = Sd.Byte.to_u32(b)
      Bool.pick(Unit -> X.Bytes, U32.is_eq(c, 95), u => Con{Sd.Byte.from_u32(Bool.pick(U32, U32.is_zero(n), 95, n)), Bytes.of_tt(r, None{})},
        u => Bytes.of_tt(r, Some{Hex.value(c, n)}))(Unit{})

def Name.of_tt(k: U32) -> S.C(U32):
  S.C.bind(X.Bytes, U32, S.C.text(k), t => S.C.name(Bytes.of_tt(t, None{})))

def Bytes.drop3(k: X.Bytes) -> X.Bytes:
  match k:
    case Con{_, Con{_, Con{_, r}}}:
      r
    case _:
      Nil{}

# what comes after the last _3a_ of the kernel's name k (a : of the source), or best when there is none
def Bytes.local(k: X.Bytes, best: X.Bytes) -> X.Bytes:
  match k:
    case Nil{}:
      best
    case Con{b, +r}:
      Bool.pick(Unit -> X.Bytes, Bool.and(U32.is_eq(Sd.Byte.to_u32(b), 95), X.Bytes.starts("3a_", r)),
        u => Bytes.local(r, Bytes.drop3(r)), u => Bytes.local(r, best))(Unit{})

# whether the def of the kernel's name t keeps its long Nat literals as bend -o writes them (../kept.ts)
def Lits.kept(+t: X.Bytes) -> Bool:
  List.contains(~U32, ~U32.is_eq, Kp.Kept.hashes, Nm.Name.hash(Bytes.local(t, t)))

# whether the long Nat literal that runs, when ask says it is one, in the def of the kernel's name k may be arithmetic on
# short ones (Nat.split of impl.bend)
def Lits.free(ask: Bool, +k: U32) -> S.C(Bool):
  match ask:
    case True{}:
      S.C.bind(X.Bytes, Bool, S.C.text(k), t => S.C.pure(Bool, Bool.and(U32.is_ne(k, X.K.none), Bool.not(Lits.kept(t)))))
    case False{}:
      S.C.pure(Bool, False{})

# Variables
# ---------

def Level.of(m: Maybe<&2, Sc.Known>) -> Maybe<&2, U32>:
  match m:
    case Some{Sc.Known{o, _, _, _}}:
      Kr.Ker.level(o)
    case None{}:
      None{}

def Level.is(m: Maybe<&2, U32>, l: U32) -> Bool:
  match m:
    case Some{k}:
      U32.is_eq(k, l)
    case None{}:
      False{}

# the last one of the first n variables of s that the kernel has at the level l
def Scope.var(n: Nat, +l: U32, +s: Sc.Scope) -> Maybe<&2, U32>:
  match n:
    case 0n:
      None{}
    case 1n++p:
      +i = U32.from_nat(p)
      Bool.pick(Unit -> Maybe<&2, U32>, Level.is(Level.of(Sc.Scope.known(s, i)), l), u => Some{i}, u => Scope.var(p, l, s))(Unit{})

# the variable at the level l: one that vs has, or one of s
def Level.var(m: Maybe<&2, U32>, l: U32, +s: Sc.Scope) -> Maybe<&2, U32>:
  match m:
    case Some{i}:
      Some{i}
    case None{}:
      Scope.var(U32.to_nat(Sc.Scope.d(s)), l, s)

# Terms
# -----

def Var.apply(m: Maybe<&2, U32>, xs: T.Term) -> S.C(T.Term):
  match m:
    case Some{i}:
      S.C.pure(T.Term, T.Term.apps(xs, T.Var{i}))
    case None{}:
      S.C.out(T.Term, "a type that the source has")

def out() -> S.C(T.Term):
  S.C.out(T.Term, "a type that the source has")

# the columns cols of a template, with the arguments xs at its other parameters
def Cols.fill(cols: T.Term, xs: T.Term) -> T.Term:
  match cols xs:
    case T.Arg{T.Nul{}, cs} T.Arg{x, xs}:
      T.Arg{x, Cols.fill(cs, xs)}
    case T.Arg{T.Ann{c, _}, cs} xs:
      T.Arg{c, Cols.fill(cs, xs)}
    case T.Arg{c, cs} xs:
      T.Arg{c, Cols.fill(cs, xs)}
    case _ xs:
      xs

def Tld.apply(t: Maybe<&2, T.Tld>, k: U32, xs: T.Term) -> T.Term:
  match t:
    case Some{T.Dat{_, _, _, _, _, _}}:
      T.Adt{k, xs, Nil{}}
    case _:
      T.Term.apps(xs, T.Ref{k})

def Own.apply(o: Maybe<&2, Q.Own>, xs: T.Term) -> S.C(T.Term):
  match o:
    case Some{Q.Own.item{+k, False{}, cols}}:
      S.C.bind(Maybe<&2, T.Tld>, T.Term, S.C.tld(k), t => S.C.pure(T.Term, Tld.apply(t, k, Cols.fill(cols, xs))))
    case Some{Q.Own.term{t}}:
      S.C.pure(T.Term, T.Term.apps(xs, t))
    case _:
      out

def Lab.term(+k: U32) -> S.C(T.Term):
  S.C.if(T.Term, U32.is_eq(k, X.K.q0), u => S.C.pure(T.Term, T.Qan{T.Q0{}}), u => S.C.if(T.Term, U32.is_eq(k, X.K.q1), u => S.C.pure(T.Term, T.Qan{T.Q1{}}),
    u => S.C.if(T.Term, U32.is_eq(k, X.K.q2), u => S.C.pure(T.Term, T.Qan{T.Q2{}}), u => out)))

# the term of the source that o is, applied to xs. vs: the variable of the source at each level that is not of s; d: the next one.
# fields: o is the rest of a chain of fields
def Term.of(n: Nat, fields: Bool, o: Kr.Ker, xs: T.Term, +vs: T.Tab<U32>, +d: U32, +s: Sc.Scope) -> S.C(T.Term):
  match n fields o:
    case 0n _ _:
      out
    case 1n+p fields Kr.Ker.use{_, x}:
      Term.of(p, fields, x, xs, vs, d, s)
    case 1n+_ True{} Kr.Ker.lab{_}:
      S.C.pure(T.Term, T.End{})
    case 1n++p True{} Kr.Ker.tup{_, x, y}:
      do S.C<T.Term>:
        a : T.Term <- Term.of(p, False{}, x, T.End{}, vs, d, s)
        r : T.Term <- Term.of(p, True{}, y, T.End{}, vs, d, s)
        return T.Arg{a, r}
    case 1n+p False{} Kr.Ker.tup{_, Kr.Ker.lab{j}, y}:
      do S.C<T.Term>:
        k : U32 <- Name.of_tt(j)
        r : T.Term <- Term.of(p, True{}, y, T.End{}, vs, d, s)
        return T.Ctr{k, r}
    case 1n+_ False{} Kr.Ker.var{+l}:
      Var.apply(Level.var(T.Tab.get(U32, vs, l), l, s), xs)
    case 1n+_ False{} Kr.Ker.ref{k}:
      S.C.bind(Maybe<&2, Q.Own>, T.Term, S.C.owned(k), o => Own.apply(o, xs))
    case 1n++p False{} Kr.Ker.app{_, f, x}:
      do S.C<T.Term>:
        a : T.Term <- Term.of(p, False{}, x, T.End{}, vs, d, s)
        Term.of(p, False{}, f, T.Arg{a, xs}, vs, d, s)
    case 1n++p False{} Kr.Ker.ann{x, A}:
      do S.C<T.Term>:
        a : T.Term <- Term.of(p, False{}, x, T.End{}, vs, d, s)
        b : T.Term <- Term.of(p, False{}, A, T.End{}, vs, d, s)
        return T.Term.apps(xs, T.Ann{a, b})
    case 1n+p False{} Kr.Ker.typ{q}:
      S.C.bind(T.Term, T.Term, Term.of(p, False{}, q, T.End{}, vs, d, s), g => S.C.pure(T.Term, T.Typ{g}))
    case 1n++p False{} Kr.Ker.min{a, b}:
      do S.C<T.Term>:
        x : T.Term <- Term.of(p, False{}, a, T.End{}, vs, d, s)
        y : T.Term <- Term.of(p, False{}, b, T.End{}, vs, d, s)
        return T.Min{x, y}
    case 1n++p False{} Kr.Ker.all{q, +l, A, B}:
      do S.C<T.Term>:
        X : T.Term <- Term.of(p, False{}, A, T.End{}, vs, d, s)
        Y : T.Term <- Term.of(p, False{}, B, T.End{}, T.Tab.put(U32, vs, l, d), U32.add(d, 1), s)
        return T.All{q, d, X, T.Nul{}, Y}
    case 1n+p False{} Kr.Ker.lam{q, l, f}:
      S.C.bind(T.Term, T.Term, Term.of(p, False{}, f, T.End{}, T.Tab.put(U32, vs, l, d), U32.add(d, 1), s), g => S.C.pure(T.Term, T.Term.apps(xs, T.Lam{q, d, T.Nul{}, g})))
    case 1n+_ False{} Kr.Ker.lab{k}:
      Lab.term(k)
    case 1n+_ False{} Kr.Ker.enu{Con{+k, Con{_, Con{_, Nil{}}}}}:
      S.C.if(T.Term, U32.is_eq(k, X.K.q0), u => S.C.pure(T.Term, T.Qnt{}), u => out)
    case 1n++p False{} Kr.Ker.eql{a, b, A}:
      do S.C<T.Term>:
        x : T.Term <- Term.of(p, False{}, a, T.End{}, vs, d, s)
        y : T.Term <- Term.of(p, False{}, b, T.End{}, vs, d, s)
        X : T.Term <- Term.of(p, False{}, A, T.End{}, vs, d, s)
        return T.Eql{x, y, X}
    case 1n+_ False{} Kr.Ker.rfl{}:
      S.C.pure(T.Term, T.Rfl{})
    case 1n+_ _ _:
      out

# Questions
# ---------

def Maybe.need(m: Maybe<&2, Kr.Ker>) -> S.C(Kr.Ker):
  match m:
    case Some{o}:
      S.C.pure(Kr.Ker, o)
    case None{}:
      S.C.out(Kr.Ker, "a call that has a type")

# the type of the call of h on xs, when the solver finds one that the source can say
def C.ask(h: Q.Hd, xs: List<&2, Kr.Ker.Arg>, +s: Sc.Scope) -> S.C(Maybe<&2, T.Term>):
  S.C.catch(Maybe<&2, T.Term>, do S.C<Maybe<&2, T.Term>>:
    m : Maybe<&2, Kr.Ker> <- S.C.ask(h, xs, Sc.Scope.D(s))
    o : Kr.Ker <- Maybe.need(m)
    t : T.Term <- Term.of(H.Fuel, False{}, o, T.End{}, T.Tip{}, Sc.Scope.d(s), s)
    return Some{t}, x => S.C.pure(Maybe<&2, T.Term>, None{}))

# what is known of the variable at the level l: the last one of the first n of s that has a type, or a value
def Known.or(hit: Bool, m: Maybe<&2, Sc.Known>, rest: Unit -> Maybe<&2, Sc.Known>) -> Maybe<&2, Sc.Known>:
  match hit m:
    case True{} Some{Sc.Known{o, Some{A}, v, w}}:
      Some{Sc.Known{o, Some{A}, v, w}}
    case True{} Some{Sc.Known{o, None{}, v, Some{w}}}:
      Some{Sc.Known{o, None{}, v, Some{w}}}
    case _ _:
      rest(Unit{})

def Scope.at(n: Nat, +l: U32, +s: Sc.Scope) -> Maybe<&2, Sc.Known>:
  match n:
    case 0n:
      None{}
    case 1n++p:
      +k = Sc.Scope.known(s, U32.from_nat(p))
      Known.or(Level.is(Level.of(k), l), k, u => Scope.at(p, l, s))
