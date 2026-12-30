import Base
import ../../Book/impl.bend as Bk
import ../Term/impl.bend as T
import ../Term/lit.bend as L
import ../Text/impl.bend as X
import ../Eval/heap.bend as H
import ../Eval/key.bend as Ky
import ./state.bend as S
import ./data.bend as C
import ./kernel.bend as Kr
import ./pack.bend as Pk
import ./scope.bend as Sc
import ./eta.bend as Et
import ./model.bend as M
import ./items.bend as I
import ./parts.bend as P
import ./solve.bend as Q
import ./types.bend as Ty
import ./firsts.bend as F
import ../../Shared/tree.bend as Tr
import ../../Shared/ctrl.bend as Ct
import ../../Shared/queue.bend as Qu

# The kernel's book
# =================
#
# bend/bend2/safe.ts: each def of a checked book as a def of the kernel. Why each step is as it is stands
# there, at the function that a job is named after.

type Job is Data:
  # the term t. live: it runs
  Job.term{t: T.Term, live: Bool}
  Job.term_at{x: T.Term, A: Maybe<&2, T.Term>, t: T.Term, live: Bool}
  Job.known{m: Maybe<&2, Sc.Known>, live: Bool}
  # the case tree t, which splits the chains fs, the inner one first
  Job.tree{t: T.Term, fs: List<&2, P.Chain>}
  Job.node{n: P.Node, x: T.Term, A: Maybe<&2, T.Term>, all: Maybe<&2, S.Fun>, t: T.Term, fs: List<&2, P.Chain>, v: Maybe<&2, T.Term>}
  # the match x, whose arms bind cv again
  Job.mat{x: T.Term, A: Maybe<&2, T.Term>, fs: List<&2, P.Chain>, cv: List<&2, U32>, q: Bk.Quan, wrap: List<&2, P.Chain>}
  # the arms of t, of the type A when it has none
  Job.swi{t: T.Term, A: Maybe<&2, T.Term>, fs: List<&2, P.Chain>, cv: List<&2, U32>}
  Job.arms{x: T.Term, all: Maybe<&2, S.Fun>, t: T.Term, fs: List<&2, P.Chain>, cv: List<&2, U32>}
  # the call t
  Job.spine{t: T.Term, live: Bool}
  # h applied to xs along the telescope A
  Job.args{h: P.Head, A: Maybe<&2, T.Term>, xs: T.Term, live: Bool}
  # the def k applied to xs
  Job.inst{k: U32, xs: T.Term, live: Bool}
  # the term h of the type A applied to xs. v: the ~ argument that h is, or Nul
  Job.head{h: T.Term, A: Maybe<&2, T.Term>, v: T.Term, xs: T.Term, live: Bool}
  # the λ h applied to xs, where nobody wrote its type: it takes them
  Job.beta{h: T.Term, xs: T.Term, live: Bool}
  # the call of k with the arguments ps after qs (the last one first), whose type is A: each ~ λ gets its marks (Kr.Term.marked)
  Job.mark{ps: List<&2, P.Pass>, qs: List<&2, P.Pass>, A: T.Term, k: U32, live: Bool}
  Job.call{k: U32, p: P.Passed, live: Bool}
  # the call of the item r, or the call that r is
  Job.called{r: P.Res, p: P.Passed, live: Bool}
  # a call of the member k of the group g
  Job.gcall{g: S.Group, k: U32, p: P.Passed, live: Bool}
  # the arguments ps, whose quantities are those of qs as far as it goes
  Job.pass{ps: List<&2, P.Pass>, qs: List<&2, Bk.Quan>, live: Bool}
  # the argument x at the type A of its place
  Job.arg{x: T.Term, A: T.Term, live: Bool}
  Job.ctr{k: U32, xs: T.Term, A: Maybe<&2, T.Term>, live: Bool}
  Job.fields{xs: T.Term, A: T.Term, live: Bool}
  Job.pure_fields{xs: T.Term, qs: List<&2, Bk.Quan>, live: Bool}
  # the def of the word v of the type k
  Job.word{k: U32, v: U32}
  # the lets bs around f, which has the type A. Those at the places inl stand where they are used
  Job.let{bs: T.Term, e: T.Term, f: T.Term, A: Maybe<&2, T.Term>, live: Bool, inl: List<&2, U32>}
  Job.lets{bs: T.Term, j: U32, live: Bool, inl: List<&2, U32>, at: Sc.Scope}
  # the let v at the place j, before bs, stands where it is used: x, of the type V, which the source wrote if w
  Job.inline{q: Bk.Quan, w: Bool, x: T.Term, V: Maybe<&2, T.Term>, v: T.Term, bs: T.Term, j: U32, live: Bool, inl: List<&2, U32>, z: Sc.Scope}
  Job.rwt{e: T.Term, p: T.Term, f: T.Term, live: Bool}
  # o, with its type A when the kernel does not find one
  Job.ann{o: Kr.Ker, A: Maybe<&2, T.Term>}
  # the type of o applied to xs, from the solver; and that of a variable, when m is known of it
  Job.ask{o: Kr.Ker, xs: List<&2, Kr.Ker.Arg>}
  Job.asked{m: Maybe<&2, Sc.Known>, xs: List<&2, Kr.Ker.Arg>}
  # the name of the item k, or of its group, at cols. It goes out first when it is live
  Job.item{g: Bool, k: U32, cols: T.Term, live: Bool}
  Job.going{i: S.Item, live: Bool}
  Job.out{g: Bool, k: U32, cols: T.Term, n: U32}
  Job.def{k: U32, cols: T.Term, n: U32, t: T.Tld}
  Job.fams{cs: List<&2, T.Con>, xs: T.Term}
  Job.group{g: S.Group, cols: T.Term, n: U32}
  # the member k of a group past its lead xs: its type, or its body e
  Job.mode{k: U32, xs: T.Term}
  Job.member{k: U32, xs: T.Term, e: T.Term, cv: List<&2, U32>}
  # the arms of a selector for the members ms of the group of k: their types, or their bodies es, which bind cv again
  Job.sel{ms: List<&2, U32>, k: U32, lead: Bool, xs: T.Term, es: T.Term, cv: List<&2, U32>}
  # the terms xs. x: the first ones are specialized, and gone
  Job.values{xs: T.Term, qs: List<&2, Bk.Quan>, x: Nat}
  # up to n parameters of A, at cols; ps and xs: the ones so far, the last one first
  Job.tele{A: T.Term, cols: T.Term, n: Nat, ps: List<&2, Kr.Ker.Bin>, xs: T.Term}
  Job.param{f: Maybe<&2, S.Fun>, A: T.Term, cols: T.Term, n: Nat, ps: List<&2, Kr.Ker.Bin>, xs: T.Term}
  # the tree t applied to vs: its λs take the specialized columns and then vs
  Job.arm{t: T.Term, vs: List<&2, Kr.Ker.Arg>}
  Job.bound{f: S.Fun, v: Maybe<&2, T.Term>, o: Kr.Ker, x: T.Term, vs: List<&2, Kr.Ker.Arg>}
  Job.unbound{t: T.Term, vs: List<&2, Kr.Ker.Arg>}

# Small steps
# -----------

def Bins.rev(ps: List<&2, Kr.Ker.Bin>) -> List<&2, Kr.Ker.Bin>:
  List.reverse(&2, Kr.Ker.Bin, ps)

def Pick.then(k: P.Pick, f: T.Term -> T.Term -> S.C(P.Res)) -> S.C(P.Res):
  match k:
    case P.Pick{h, vs}:
      f(h)(vs)

# the call of a variable, which can stand for a λ
def Known.job(m: Maybe<&2, Sc.Known>, h: T.Term, xs: T.Term, live: Bool) -> Job:
  match m:
    case Some{Sc.Known{_, None{}, Some{T.Lam{q, i, e, f}}, _}}:
      Job.beta{T.Lam{q, i, e, f}, xs, live}
    case Some{Sc.Known{_, A, Some{v}, _}}:
      Job.head{h, A, v, xs, live}
    case m:
      Job.head{h, P.Known.type(m), T.Nul{}, xs, live}

# how the call of the head x of the type A goes on. h: the head as it was
def Call.job(x: T.Term, A: Maybe<&2, T.Term>, h: T.Term, xs: T.Term, live: Bool, s: Sc.Scope) -> Job:
  match x A:
    case T.Ref{k} _:
      Job.inst{k, xs, live}
    case T.Var{i} _:
      Known.job(Sc.Scope.known(s, i), h, xs, live)
    case T.Lam{q, i, e, f} None{}:
      Job.beta{T.Lam{q, i, e, f}, xs, live}
    case T.Lam{q, i, e, f} A:
      Job.head{h, A, T.Lam{q, i, e, f}, xs, live}
    case _ A:
      Job.head{h, A, T.Nul{}, xs, live}

# whether the λ x of a def takes a specialized column (v), one of the arguments vs, or none
def Arm.job(all: Maybe<&2, S.Fun>, v: Maybe<&2, T.Term>, vs: List<&2, Kr.Ker.Arg>, t: T.Term, x: T.Term) -> Job:
  match all v vs:
    case Some{f} Some{v} vs:
      Job.bound{f, Some{v}, Kr.Ker.efq{}, x, vs}
    case Some{f} None{} Con{Kr.Ker.Arg.of{_, o}, vs}:
      Job.bound{f, None{}, o, x, vs}
    case _ _ vs:
      Job.unbound{t, vs}

def Tld.n(t: Maybe<&2, T.Tld>) -> Nat:
  match t:
    case Some{T.Def{n, _, _, _, _, _, _, _, _, _}}:
      n
    case _:
      0n

def Nat.big.if(big: Bool, +v: U32) -> T.Term:
  match big:
    case True{}:
      T.Term.apps(T.Term.args2(T.Term.apps(T.Term.args2(T.Num{U32.div(v, 4096)}, T.Num{4096}), T.Ref{X.K.nat_mul}), T.Num{U32.mod(v, 4096)}), T.Ref{X.K.nat_add})
    case False{}:
      L.Lit.step(T.Num{v})

def Nat.big(t: T.Term, d: Maybe<&2, T.Tld>) -> T.Term:
  match t d:
    case T.Num{+v} Some{T.Dat{_, _, _, _, True{}, _}}:
      Nat.big.if(U32.is_gt(v, 4096), v)
    case t _:
      L.Lit.step(t)

# whether the chain on top of fs is done: its fields are split
def Chains.done(fs: List<&2, P.Chain>) -> Bool:
  match fs:
    case Con{P.Chain{0n, _, _}, _}:
      True{}
    case Con{P.Chain.held{_}, _}:
      True{}
    case _:
      False{}

# the units that the leaves of a match take after its own: one for each chain of fs on top that is done
def Chains.pending(fs: List<&2, P.Chain>) -> Nat:
  match fs:
    case Con{P.Chain{0n, _, _}, r}:
      1n+Chains.pending(r)
    case _:
      0n

# whether the chains of fs on top that are done wait on a held one: a match above took its units at once
def Chains.held(fs: List<&2, P.Chain>) -> Bool:
  match fs:
    case Con{P.Chain{0n, _, _}, r}:
      Chains.held(r)
    case Con{P.Chain.held{_}, _}:
      True{}
    case _:
      False{}

# A match takes the units that wait for its leaves at once only below so many Succs: above, each arm takes them, as in the
# book of bend -o. No def of the repo is that deep (src/Front/tests/deep.ts), so bend -o is the oracle of each of them
# (src/Front/tests/run.ts); for a deeper one there is none
def Succ.deep() -> Nat:
  1023n

# so many units, at most, wait for the leaves below a Succ after that: nested Succs give a term of the size n × this
def Succ.batch() -> Nat:
  7n

# the end of each chain of fs on top that is done, before f: the unit after its fields and the variables that ride after
# it. A held one has none
def Chains.close(fs: List<&2, P.Chain>, +s: Sc.Scope, f: List<&2, P.Chain> -> Sc.Scope -> S.C(Kr.Ker)) -> S.C(Kr.Ker):
  match fs:
    case Con{P.Chain{0n, cv, _}, r}:
      do S.C<Kr.Ker>:
        o : Kr.Ker <- Sc.Convoy.bind(cv, s, z => Chains.close(r, z, f))
        return Kr.Ker.unit(o)
    case Con{P.Chain.held{_}, r}:
      Chains.close(r, s, f)
    case fs:
      f(fs, s)

def Chain.of.succ(is_succ: Bool, +cv: List<&2, U32>, +two: Bool, +fs: List<&2, P.Chain>) -> P.Chain:
  match is_succ:
    case True{}:
      Bool.pick(P.Chain, Nat.is_ge(Chains.pending(fs), Bool.pick(Nat, Chains.held(fs), Succ.batch, Succ.deep)), P.Chain.succ{cv, two}, P.Chain{1n, cv, two})
    case False{}:
      P.Chain{1n, cv, two}

# the chain of the fields of the constructor k, which has n of them, on fs
def Chain.of(k: U32, n: Nat, cv: List<&2, U32>, two: Bool, fs: List<&2, P.Chain>) -> P.Chain:
  match n:
    case 1n:
      Chain.of.succ(U32.is_eq(k, X.K.Succ), cv, two, fs)
    case n:
      P.Chain{n, cv, two}

def Cst.k(c: T.Con) -> U32:
  match c:
    case T.Cst{k, _, _}:
      k

# at the datatype A: the goals of the arm of c, and of the other arms
def Goals.at(A: T.Term, +f: S.Fun, +c: T.Con) -> S.C(Maybe<&2, Sigma<&2, &2, T.Term, _ => T.Term>>):
  match A:
    case T.Adt{k, +xs, r}:
      S.C.pure(Maybe<&2, Sigma<&2, &2, T.Term, _ => T.Term>>, Some{(C.Goal.arm(c, xs, S.Fun.quan(f), f), C.Goal.rest(f, C.At{k, xs, r}, Cst.k(c)))})
    case _:
      S.C.pure(Maybe<&2, Sigma<&2, &2, T.Term, _ => T.Term>>, None{})

# the same at the function type of a match
def Goals.of(all: Maybe<&2, S.Fun>, +c: T.Con) -> S.C(Maybe<&2, Sigma<&2, &2, T.Term, _ => T.Term>>):
  match all:
    case None{}:
      S.C.pure(Maybe<&2, Sigma<&2, &2, T.Term, _ => T.Term>>, None{})
    case Some{+f}:
      S.C.bind(T.Term, Maybe<&2, Sigma<&2, &2, T.Term, _ => T.Term>>, S.C.wnf(S.Fun.dom(f)), A => Goals.at(A, f, c))

def Goals.fst(m: Maybe<&2, Sigma<&2, &2, T.Term, _ => T.Term>>) -> Maybe<&2, T.Term>:
  match m:
    case Some{(a, _)}:
      Some{a}
    case None{}:
      None{}

def Goals.snd(m: Maybe<&2, Sigma<&2, &2, T.Term, _ => T.Term>>) -> Maybe<&2, T.Term>:
  match m:
    case Some{(_, b)}:
      Some{b}
    case None{}:
      None{}

def Fun.gone(m: Maybe<&2, S.Fun>) -> S.C(Bool):
  match m:
    case Some{f}:
      Sc.C.no_ctr_left(S.Fun.dom(f))
    case None{}:
      S.C.pure(Bool, False{})

# whether no arm is left to write: the datatype is empty now, and m is not one more arm
def Rest.dead(A: Maybe<&2, T.Term>, m: T.Term) -> S.C(Bool):
  match A:
    case None{}:
      S.C.pure(Bool, False{})
    case Some{A}:
      do S.C<Bool>:
        v : T.Term <- S.C.look(m)
        f : Maybe<&2, S.Fun> <- S.C.fun(A)
        S.C.if(Bool, C.Term.is_mat(v), u => S.C.pure(Bool, False{}), u => Fun.gone(f))

def Kers.first(os: List<&2, Kr.Ker>) -> Kr.Ker:
  match os:
    case Con{o, _}:
      o
    case Nil{}:
      Kr.Ker.efq{}

# the scope below the tag and the fields of a default arm, at the level l
def Default.scope(+s: Sc.Scope, +q: Bk.Quan, l: U32) -> Sc.Scope:
  Sc.Scope.with_tag(Sc.Scope.hide(Sc.Scope.hide(s, Some{q}), Some{q}), l)

def Default.pair(+l: U32) -> Kr.Ker:
  Kr.Ker.tup{Bk.Quan.Q1{}, Kr.Ker.var{l}, Kr.Ker.var{U32.add(l, 1)}}

def Group.k(g: S.Group) -> U32:
  match g:
    case S.Group{k, _, _}:
      k

def Group.ms(g: S.Group) -> List<&2, U32>:
  match g:
    case S.Group{_, ms, _}:
      ms

def Group.qs(g: S.Group) -> List<&2, Bk.Quan>:
  match g:
    case S.Group{_, _, qs}:
      qs

def Bodies.of(ks: List<&2, U32>) -> S.C(T.Term):
  match ks:
    case Nil{}:
      S.C.pure(T.Term, T.End{})
    case Con{k, r}:
      do S.C<T.Term>:
        t : Maybe<&2, T.Tld> <- S.C.tld(k)
        es : T.Term <- Bodies.of(r)
        return T.Arg{I.Tld.body(t), es}

def Term.rest(xs: T.Term) -> T.Term:
  match xs:
    case T.Arg{_, r}:
      r
    case _:
      T.End{}

def one(x: Kr.Ker) -> Kr.Ker.Arg:
  Kr.Ker.Arg.of{Bk.Quan.Q1{}, x}

# the selector of a member k: that of the group's own def is j
def Sel.of(lead: Bool, k: U32, j: U32) -> Kr.Ker:
  match lead:
    case True{}:
      Kr.Ker.tuple([one(Kr.Ker.lab{k})])
    case False{}:
      Kr.Ker.tuple([one(Kr.Ker.lab{k}), one(Kr.Ker.tuple([one(Kr.Ker.lab{j})]))])

# the arm f of a member, below its tag
def Sel.arm(lead: Bool, j: U32, f: Kr.Ker) -> Kr.Ker:
  match lead:
    case True{}:
      Kr.Ker.unit(f)
    case False{}:
      Kr.Ker.prj{Kr.Ker.prj{Kr.Ker.mat{j, Kr.Ker.unit(Kr.Ker.unit(f)), Kr.Ker.efq{}}}}

# what follows each tag of the selectors' type: help is for all but the first
def Sel.types(ks: List<&2, U32>, first: Kr.Ker, +help: Kr.Ker) -> Kr.Ker:
  match ks:
    case Nil{}:
      Kr.Ker.efq{}
    case Con{k, r}:
      Kr.Ker.mat{k, first, Sel.types(r, help, help)}

def Names.tt(ks: List<&2, U32>) -> S.C(List<&2, U32>):
  match ks:
    case Nil{}:
      S.C.pure(List<&2, U32>, Nil{})
    case Con{k, r}:
      do S.C<List<&2, U32>>:
        j : U32 <- I.Name.tt(k)
        js : List<&2, U32> <- Names.tt(r)
        return Con{j, js}

def Es.rest(es: T.Term) -> T.Term:
  match es:
    case T.Nul{}:
      T.Nul{}
    case es:
      Term.rest(es)

# the arm of the member m: its type when there are no bodies
def Es.job(es: T.Term, m: U32, xs: T.Term, cv: List<&2, U32>) -> Job:
  match es:
    case T.Arg{e, _}:
      Job.member{m, xs, e, cv}
    case _:
      Job.mode{m, xs}

def Tld.quans(t: Maybe<&2, T.Tld>) -> S.C(List<&2, Bk.Quan>):
  C.Tele.quans(1000000n, Maybe.default(&2, T.Term, Sc.Tld.type(t), T.Hol{}), 0)

def Tld.A(t: Maybe<&2, T.Tld>) -> T.Term:
  Maybe.default(&2, T.Term, Sc.Tld.type(t), T.Hol{})

def Job.told(m: S.C(Maybe<&2, T.Term>)) -> S.C(P.Res):
  S.C.bind(Maybe<&2, T.Term>, P.Res, m, A => S.C.pure(P.Res, P.Res.type{A}))

# Pure constructor / Rfl tree check for Job.ctr: avoids unfolding giant expected types (e.g. F.Consts(Ck.Ids()))
# when every field is Rfl or a nested constructor with fixed field quantities (g == 0).

def Cst.quans.drop(n: Nat, t: T.Term) -> Maybe<&2, T.Term>:
  match n t:
    case 0n t:
      Some{t}
    case 1n+p T.All{_, _, _, _, B}:
      Cst.quans.drop(p, B)
    case _ _:
      None{}

def Cst.quans.take(n: Nat, t: T.Term) -> Maybe<&2, List<&2, Bk.Quan>>:
  match n t:
    case 0n _:
      Some{Nil{}}
    case 1n+p T.All{q, _, _, _, B}:
      Maybe.map(&2, List<&2, Bk.Quan>, List<&2, Bk.Quan>, r => Con{q, r}, Cst.quans.take(p, B))
    case _ _:
      None{}

def Cst.fixed_quans(params: Nat, fields: Nat, t: T.Term) -> Maybe<&2, List<&2, Bk.Quan>>:
  Maybe.bind(&2, T.Term, List<&2, Bk.Quan>, Cst.quans.drop(params, t), b => Cst.quans.take(fields, b))

def Tld.fixed_quans.if(eq: Bool, n: Nat, arity: Nat, c: T.Con) -> Maybe<&2, List<&2, Bk.Quan>>:
  match eq:
    case True{}:
      Cst.fixed_quans(n, arity, C.Cst.type(c))
    case False{}:
      None{}

def Tld.fixed_quans.at(m: Maybe<&2, T.Con>, n: Nat, +arity: Nat) -> Maybe<&2, List<&2, Bk.Quan>>:
  match m:
    case Some{+c}:
      Tld.fixed_quans.if(Nat.is_eq(C.Cst.n(c), arity), n, arity, c)
    case None{}:
      None{}

def Tld.fixed_quans(d: Maybe<&2, T.Tld>, k: U32, arity: Nat) -> Maybe<&2, List<&2, Bk.Quan>>:
  match d:
    case Some{T.Dat{n, _, _, cs, _, _}}:
      Tld.fixed_quans.at(C.Cons.find(cs, k), n, arity)
    case _:
      None{}

def Own.fixed_quans(o: Maybe<&2, T.Own>, k: U32, arity: Nat, bk: T.Book) -> Maybe<&2, List<&2, Bk.Quan>>:
  match o:
    case Some{T.Own{_, d}}:
      Tld.fixed_quans(T.Book.tld(bk, d), k, arity)
    case None{}:
      None{}

def Pure.ctr.go(fuel: Nat, ok: Bool, ts: List<&2, T.Term>, +bk: T.Book) -> Bool:
  match fuel ok ts:
    case _ False{} _:
      False{}
    case _ True{} Nil{}:
      True{}
    case 0n True{} Con{_, _}:
      False{}
    case 1n+p True{} Con{T.Rfl{}, more}:
      Pure.ctr.go(p, True{}, more, bk)
    case 1n+p True{} Con{T.End{}, more}:
      Pure.ctr.go(p, True{}, more, bk)
    case 1n+p True{} Con{T.Arg{x, r}, more}:
      Pure.ctr.go(p, True{}, Con{x, Con{r, more}}, bk)
    case 1n+p True{} Con{T.Ctr{+k, +xs}, more}:
      Pure.ctr.go(p, Maybe.is_some(&2, List<&2, Bk.Quan>, Own.fixed_quans(T.Book.own(bk, k), k, T.Term.len(xs), bk)), Con{xs, more}, bk)
    case _ True{} Con{_, _}:
      False{}

def Pure.ctr.quans.if(ok: Bool, +k: U32, +xs: T.Term, +bk: T.Book) -> Maybe<&2, List<&2, Bk.Quan>>:
  match ok:
    case True{}:
      Own.fixed_quans(T.Book.own(bk, k), k, T.Term.len(xs), bk)
    case False{}:
      None{}

def Pure.ctr.quans(+k: U32, +xs: T.Term, +bk: T.Book) -> Maybe<&2, List<&2, Bk.Quan>>:
  Pure.ctr.quans.if(Pure.ctr.go(4096n, True{}, [xs], bk), k, xs, bk)

def Node.for(leaf: Bool, x: T.Term) -> P.Node:
  match leaf:
    case True{}:
      P.Node.leaf{}
    case False{}:
      P.Node.of(x)

def Two.or(two: Bool, fs: List<&2, P.Chain>, q: Bk.Quan) -> Bool:
  match two:
    case True{}:
      True{}
    case False{}:
      P.Chains.two(fs, q)

def Skip.ask(A: Maybe<&2, T.Term>, xs: T.Term) -> Bool:
  match A xs:
    case Some{_} _:
      True{}
    case None{} T.End{}:
      True{}
    case None{} _:
      False{}

def Arg.plain.if(yes: Bool, x: T.Term, A: T.Term) -> T.Term:
  match yes:
    case True{}:
      T.At{x, A}
    case False{}:
      x

def Arg.plain(m: Maybe<&2, T.Term>, bare: Bool, ox: T.Term, x: T.Term, A: T.Term) -> T.Term:
  match m bare:
    case Some{_} _:
      x
    case None{} True{}:
      T.At{x, A}
    case None{} False{}:
      Arg.plain.if(P.Term.has_body(ox), x, A)

def Term.eta.if(long: Bool, plain: T.Term, f: S.Fun) -> T.Term:
  match long:
    case True{}:
      Sc.Term.eta(plain, f)
    case False{}:
      plain

def More.of(live: Bool, bs: List<&2, P.Bound>, o: Kr.Ker, self: U32) -> List<&2, U32>:
  match live:
    case True{}:
      P.Bounds.taken(bs, o, self)
    case False{}:
      Nil{}

def Let.should_inline.has(hit: Bool, said: Bool, t: Sc.Typed) -> Bool:
  match hit said:
    case True{} _:
      True{}
    case False{} True{}:
      P.Typed.is_alias(t)
    case False{} False{}:
      False{}

def Let.should_inline(q: Bk.Quan, inl: List<&2, U32>, j: U32, said: Bool, t: Sc.Typed) -> Bool:
  match q:
    case Bk.Quan.Q0{}:
      False{}
    case _:
      Let.should_inline.has(C.U32s.has(inl, j), said, t)

def Eta.is_finite(+A: T.Term, f: S.Fun, +d: U32) -> S.C(Bool):
  S.C.bind(Bool, Bool, S.C.is_flat_fun(A, f, d), flat =>
    S.C.if(Bool, flat, u => S.C.pure(Bool, True{}), u => Et.C.finite(A, d)))

# Emission
# --------

def Emit.go(n: Nat, j: Job, +s: Sc.Scope) -> S.C(P.Res):
  match n j:
    case 0n _:
      P.out("a smaller term")
    case 1n++p Job.term{+t, +live}:
      do S.C<P.Res>:
        +o : Sc.Typed <- Sc.C.open(t)
        P.Opt.of(T.Term, Sc.Typed.written(o), A => do S.C<P.Res>:
          +A : T.Term = A
          x : Kr.Ker <- P.got(Emit.go(p, Job.term_at{Sc.Typed.x(o), Some{A}, T.At{Sc.Typed.x(o), A}, live}, s))
          +x : Kr.Ker = x
          said : Bool <- S.C.said
          S.C.if(P.Res, said, u => do S.C<P.Res>:
            X : Kr.Ker <- P.got(Emit.go(p, Job.term{A, False{}}, Sc.Scope.with_sub(s, False{})))
            P.ker(Kr.Ker.ann{x, X}), u => P.ker(x)), u => Emit.go(p, Job.term_at{Sc.Typed.x(o), Sc.Typed.A(o), t, live}, s))
    case 1n+p Job.term_at{T.Ann{x, X}, _, _, live}:
      Emit.go(p, Job.term{T.Ann{x, X}, live}, s)
    case 1n+p Job.term_at{T.Ctr{k, xs}, A, _, live}:
      Emit.go(p, Job.ctr{k, xs, A, live}, s)
    case 1n++p Job.term_at{T.Num{+v}, _, _, live}:
      S.C.bind(Maybe<&2, T.Tld>, P.Res, S.C.tld(X.K.Nat), d => Emit.go(p, Job.term{Nat.big(T.Num{v}, d), live}, s))
    case 1n+p Job.term_at{T.Str{cs}, _, _, live}:
      Emit.go(p, Job.term{L.Lit.step(T.Str{cs}), live}, s)
    case 1n+p Job.term_at{T.Wrd{+k, +v}, _, _, live}:
      S.C.if(P.Res, Sc.Scope.sub(s), u => Emit.go(p, Job.term{L.Lit.step(T.Wrd{k, v}), live}, s), u => Emit.go(p, Job.word{k, v}, s))
    case 1n+p Job.term_at{T.Var{i}, _, _, live}:
      Emit.go(p, Job.known{Sc.Scope.known(s, i), live}, s)
    case 1n+_ Job.known{Some{Sc.Known{o, _, None{}, _}}, _}:
      P.ker(o)
    case 1n+p Job.known{Some{Sc.Known{o, A, Some{v}, _}}, live}:
      do S.C<P.Res>:
        u : T.Term <- Sc.C.typed(v, A)
        x : Kr.Ker <- P.got(Emit.go(p, Job.term{u, live}, s))
        P.ker(Kr.Ker.as(o, x))
    case 1n+_ Job.known{None{}, _}:
      P.out("a free variable")
    case 1n+p Job.term_at{T.Ref{_}, _, t, live}:
      Emit.go(p, Job.spine{t, live}, Sc.Scope.with_sub(s, False{}))
    case 1n+p Job.term_at{T.Ap{_, _}, _, t, live}:
      Emit.go(p, Job.spine{t, live}, Sc.Scope.with_sub(s, False{}))
    case 1n+p Job.term_at{T.Adt{+k, xs, _}, _, _, live}:
      do S.C<P.Res>:
        +d : Maybe<&2, T.Tld> <- S.C.tld(k)
        S.C.need(C.Tld.is_data(d), k, "a declared datatype (a def takes its arguments in parentheses)")
        Emit.go(p, Job.args{P.Head.item{k}, Sc.Tld.type(d), xs, live}, Sc.Scope.with_sub(s, False{}))
    case 1n+p Job.term_at{T.Typ{g}, _, _, _}:
      do S.C<P.Res>:
        q : Kr.Ker <- P.got(Emit.go(p, Job.term{g, False{}}, Sc.Scope.with_sub(s, False{})))
        P.ker(Kr.Ker.typ{q})
    case 1n++p Job.term_at{T.All{q, i, +A, e, B}, _, _, _}:
      +z = Sc.Scope.with_sub(s, False{})
      do S.C<P.Res>:
        X : Kr.Ker <- P.got(Emit.go(p, Job.term{A, False{}}, z))
        Y : Kr.Ker <- P.got(Emit.go(p, Job.term{T.Term.at(i, T.Var{Sc.Scope.d(s)}, e, B), False{}}, Sc.Scope.var(z, Some{A}, None{})))
        P.ker(Kr.Ker.all{q, Sc.Scope.D(s), X, Y})
    case 1n+p Job.term_at{T.Lam{_, _, _, _}, _, t, live}:
      Emit.go(p, Job.tree{t, Nil{}}, Sc.Scope.with_dead(Sc.Scope.with_cols(Sc.Scope.with_sub(s, False{}), T.End{}), Bool.not(live)))
    case 1n+p Job.term_at{T.Mat{_, _, _}, _, t, live}:
      Emit.go(p, Job.tree{t, Nil{}}, Sc.Scope.with_dead(Sc.Scope.with_cols(Sc.Scope.with_sub(s, False{}), T.End{}), Bool.not(live)))
    case 1n+p Job.term_at{T.Efq{}, _, t, live}:
      Emit.go(p, Job.tree{t, Nil{}}, Sc.Scope.with_dead(Sc.Scope.with_cols(Sc.Scope.with_sub(s, False{}), T.End{}), Bool.not(live)))
    case 1n+p Job.term_at{T.Let{bs, e, f}, A, _, live}:
      Emit.go(p, Job.let{bs, e, f, A, live, Nil{}}, Sc.Scope.with_sub(s, False{}))
    case 1n++p Job.term_at{T.Eql{a, b, +X}, _, _, _}:
      +z = Sc.Scope.with_sub(s, False{})
      do S.C<P.Res>:
        x : Kr.Ker <- P.got(Emit.go(p, Job.arg{a, X, False{}}, z))
        y : Kr.Ker <- P.got(Emit.go(p, Job.arg{b, X, False{}}, z))
        Y : Kr.Ker <- P.got(Emit.go(p, Job.term{X, False{}}, z))
        P.ker(Kr.Ker.eql{x, y, Y})
    case 1n+_ Job.term_at{T.Rfl{}, _, _, _}:
      P.ker(Kr.Ker.rfl{})
    case 1n+p Job.term_at{T.Rwt{e, P, f}, _, _, live}:
      Emit.go(p, Job.rwt{e, P, f, live}, Sc.Scope.with_sub(s, False{}))
    case 1n+_ Job.term_at{T.Qnt{}, _, _, _}:
      P.ker(Kr.Ker.enu{[X.K.q0, X.K.q1, X.K.q2]})
    case 1n+_ Job.term_at{T.Qan{Bk.Quan.Q0{}}, _, _, _}:
      P.ker(Kr.Ker.lab{X.K.q0})
    case 1n+_ Job.term_at{T.Qan{Bk.Quan.Q1{}}, _, _, _}:
      P.ker(Kr.Ker.lab{X.K.q1})
    case 1n+_ Job.term_at{T.Qan{Bk.Quan.Q2{}}, _, _, _}:
      P.ker(Kr.Ker.lab{X.K.q2})
    case 1n++p Job.term_at{T.Min{a, b}, _, _, +live}:
      +z = Sc.Scope.with_sub(s, False{})
      do S.C<P.Res>:
        x : Kr.Ker <- P.got(Emit.go(p, Job.term{a, live}, z))
        y : Kr.Ker <- P.got(Emit.go(p, Job.term{b, live}, z))
        P.ker(Kr.Ker.min{x, y})
    case 1n+_ Job.term_at{_, _, _, _}:
      P.out("a term that the kernel does not have")

    # Case trees
    # ----------
    case 1n++p Job.tree{+t, +fs}:
      S.C.if(P.Res, Chains.done(fs), u => do S.C<P.Res>:
        o : Kr.Ker <- Chains.close(fs, s, gs => z => P.got(Emit.go(p, Job.tree{t, gs}, z)))
        P.ker(o), u => do S.C<P.Res>:
        +o : Sc.Typed <- Sc.C.open(t)
        all : Maybe<&2, S.Fun> <- Sc.C.all_of(Sc.Typed.A(o))
        said : Bool <- S.C.said
        # a tree whose type goes out is one term
        Emit.go(p, Job.node{Node.for(Bool.and(said, Sc.Typed.w(o)), Sc.Typed.x(o)), Sc.Typed.x(o), Sc.Typed.A(o), all, t, fs, P.Cols.first(Sc.Scope.cols(s), fs)}, s))
    # a specialized column takes its argument
    case 1n++p Job.node{P.Node.lam{_, i, e, f}, _, _, +all, _, +fs, Some{+v}}:
      S.C.bind(T.Term, P.Res, Sc.C.typed(T.Term.at(i, T.Var{Sc.Scope.d(s)}, e, f), P.Fun.result(all, v)), b => Emit.go(p, Job.tree{b, fs},
        Sc.Scope.bind(Sc.Scope.with_cols(s, P.Cols.rest(Sc.Scope.cols(s))), Kr.Ker.efq{}, P.Fun.opt(all), Some{v})))
    case 1n+p Job.node{P.Node.match{}, x, _, _, _, fs, Some{v}}:
      S.C.bind(P.Pick, P.Res, P.Pick.of(x, v), k => Pick.then(k, h => vs => Emit.go(p, Job.tree{h, fs}, Sc.Scope.with_cols(s, T.Term.cat(vs, P.Cols.rest(Sc.Scope.cols(s)))))))
    case 1n++p Job.node{P.Node.leaf{}, _, _, None{}, t, fs, _}:
      S.C.if(P.Res, List.is_empty(&2, P.Chain, fs), u => Emit.go(p, Job.term{t, True{}}, s), u => P.out("a match arm with no known type"))
    case 1n++p Job.node{P.Node.leaf{}, _, +A, Some{+f}, +t, +fs, +v}:
      do S.C<P.Res>:
        long : Bool <- S.C.if(Bool, Bool.or(Bool.not(List.is_empty(&2, P.Chain, fs)), Maybe.is_some(&2, T.Term, v)),
          u => S.C.pure(Bool, True{}), u => S.C.and(Eta.is_finite(Maybe.default(&2, T.Term, A, T.Hol{}), f, Sc.Scope.d(s)),
            u => S.C.bind(Sc.Typed, Bool, Sc.C.open(t), o => P.Has.same(P.Typed.has(o, s), S.Fun.term(f), Sc.Scope.d(s)))))
        S.C.if(P.Res, long, u => Emit.go(p, Job.tree{Sc.Term.eta(t, f), fs}, s), u => Emit.go(p, Job.term{t, True{}}, s))
    case 1n++p Job.node{P.Node.lam{two, +i, +e, +f}, +x, _, +all, _, +fs, None{}}:
      +l = Sc.Scope.D(s)
      +d = Sc.Scope.d(s)
      +q = P.Fun.quan(all)
      do S.C<P.Res>:
        gone : Bool <- P.Fun.empty(all)
        b : T.Term <- Sc.C.typed(T.Term.at(i, T.Var{d}, e, f), P.Fun.result(all, T.Var{d}))
        o : Kr.Ker <- P.got(Emit.go(p, Job.tree{b, P.Chains.next(fs)},
          Sc.Scope.var_as(P.Scope.refuted(gone, True{}, l, P.Chains.scope(fs, s)), Two.or(two, fs, q), P.Fun.opt(all), Some{q})))
        +g : Kr.Ker = Kr.Ker.used(o)
        twice : Bool <- P.Lam.twice(all, Kr.Uses.copies(Kr.Ker.uses(g), l), s)
        S.C.if(P.Res, twice, u => do S.C<P.Res>:
          F : T.Term <- S.C.wnf(Maybe.default(&2, T.Term, P.Fun.opt(all), T.Hol{}))
          h : S.Fun <- P.Fun.need(all)
          y : T.Term <- P.Copy.of(F, x, h, s)
          Emit.go(p, Job.tree{y, fs}, s), u => P.ker(P.Chains.wrap(fs, Kr.Ker.lam(q, l, g))))
    # λ{(,): λl => λ{(): λcv => .. m(l)}}, where the units that wait go first, and m matches l alone: each arm of m would take
    # them too, so nested Succs would be quadratic
    case 1n++p Job.node{P.Node.match{}, +x, +A, +all, +t, Con{P.Chain.succ{+cv, +two}, +fs}, None{}}:
      +q = P.Fun.quan(all)
      +l = Sc.Scope.D(s)
      do S.C<P.Res>:
        o : Kr.Ker <- Sc.Convoy.bind(cv, Sc.Scope.hide(s, Some{q}), z => Chains.close(fs, z, gs => y => do S.C<Kr.Ker>:
          m : Kr.Ker <- P.got(Emit.go(p, Job.node{P.Node.match{}, x, A, all, t, Con{P.Chain.held{two}, gs}, None{}}, y))
          return Kr.Ker.app{q, m, Kr.Ker.var{l}}))
        P.ker(Kr.Ker.prj{Kr.Ker.lam(q, l, Kr.Ker.unit(o))})
    case 1n++p Job.node{P.Node.match{}, +x, +A, all, _, +fs, None{}}:
      +q = P.Fun.quan(all)
      +gs = P.Chains.next(fs)
      +z = P.Chains.scope(fs, s)
      do S.C<P.Res>:
        o : Kr.Ker <- P.got(Emit.go(p, Job.mat{x, A, gs, Nil{}, q, fs}, Sc.Scope.with_run(z, Bool.or(Sc.Scope.dry(s), Sc.Scope.again(s)), Sc.Scope.again(s))))
        +o : Kr.Ker = Kr.Ker.used(o)
        +us : Tr.Tree<Maybe<&2, U32>> = Kr.Ker.uses(o)
        cv : List<&2, U32> <- P.Ride.of(us, s)
        +cv : List<&2, U32> = cv
        S.C.if(P.Res, Sc.Scope.dry(s), u => P.ker(Kr.Ker.apps(P.Dry.args(U32.to_nat(Sc.Scope.D(s)), 0, us), Kr.Ker.efq{})),
          u => S.C.if(P.Res, Bool.and(List.is_empty(&2, U32, cv), Bool.not(Sc.Scope.again(s))), u => P.ker(o),
            u => Emit.go(p, Job.mat{x, A, gs, cv, q, fs}, Sc.Scope.with_run(z, False{}, Sc.Scope.again(s)))))
    case 1n+p Job.mat{x, A, gs, Nil{}, _, fs}:
      do S.C<P.Res>:
        o : Kr.Ker <- P.got(Emit.go(p, Job.swi{x, A, gs, Nil{}}, s))
        P.ker(P.Chains.wrap(fs, Kr.Ker.prj{o}))
    case 1n+p Job.mat{x, A, gs, Con{c, cv}, +q, fs}:
      +l = Sc.Scope.D(s)
      +cw = {Con{c, cv} : List<&2, U32>}
      do S.C<P.Res>:
        o : Kr.Ker <- P.got(Emit.go(p, Job.swi{x, A, gs, cw}, Sc.Scope.with_run(Sc.Scope.hide(s, Some{q}), Sc.Scope.dry(s), True{})))
        P.ker(P.Chains.wrap(fs, Kr.Ker.lam{q, l, Kr.Ker.apps(Con{Kr.Ker.Arg.of{q, Kr.Ker.var{l}}, P.Ride.args(cw, s)}, Kr.Ker.prj{o})}))
    case 1n+p Job.swi{+t, A, fs, cv}:
      do S.C<P.Res>:
        +o : Sc.Typed <- Sc.C.open(t)
        all : Maybe<&2, S.Fun> <- Sc.C.all_of(P.Type.or(Sc.Typed.A(o), A))
        Emit.go(p, Job.arms{Sc.Typed.x(o), all, t, fs, cv}, s)
    case 1n+_ Job.arms{T.Efq{}, +all, _, _, cv}:
      do S.C<P.Res>:
        none : Bool <- S.C.if(Bool, List.is_empty(&2, Kr.Ker, Sc.Scope.empty(s)), u => S.C.pure(Bool, True{}), u => P.Fun.done(all))
        S.C.if(P.Res, none, u => P.ker(Kr.Ker.efq{}), u => do S.C<P.Res>:
          b : Kr.Ker <- Sc.Convoy.bind(cv, Sc.Scope.hide(Sc.Scope.hide(s, None{}), None{}), z => S.C.pure(Kr.Ker, Kers.first(Sc.Scope.empty(z))))
          +q : Bk.Quan = P.Fun.quan(all)
          +l : U32 = Sc.Scope.D(s)
          P.ker(Kr.Ker.lam{q, l, Kr.Ker.lam{q, U32.add(l, 1), b}}))
    case 1n++p Job.arms{T.Mat{+k, h, +m}, +all, _, +fs, +cv}:
      do S.C<P.Res>:
        +c : T.Con <- P.Ctr.find(k)
        +g : Maybe<&2, Sigma<&2, &2, T.Term, _ => T.Term>> <- Goals.of(all, c)
        a : T.Term <- Sc.C.typed(h, Goals.fst(g))
        x : Kr.Ker <- P.got(Emit.go(p, Job.tree{a, Con{Chain.of(k, C.Cst.n(c), cv, P.Chains.two(fs, P.Fun.quan(all)), fs), fs}}, s))
        dead : Bool <- Rest.dead(Goals.snd(g), m)
        y : Kr.Ker <- P.got(Emit.go(p, Job.swi{Bool.pick(T.Term, dead, T.Efq{}, m), Goals.snd(g), fs, cv}, s))
        j : U32 <- I.Name.tt(k)
        P.ker(Kr.Ker.mat{j, x, y})
    case 1n++p Job.arms{+x, Some{+f}, t, +fs, cv}:
      +q = S.Fun.quan(f)
      +l = Sc.Scope.D(s)
      +d = Sc.Scope.d(s)
      do S.C<P.Res>:
        gone : Bool <- P.Fun.empty(Some{f})
        y : T.Term <- S.C.if(T.Term, P.Term.is_lam(x), u => S.C.pure(T.Term, x), u => S.C.strip(Sc.Term.eta(t, f)))
        +y : T.Term = y
        b : T.Term <- Sc.C.typed(P.Lam.at(y, T.Var{d}), Some{S.Fun.at(f, T.Var{d})})
        +b : T.Term = b
        +z : Sc.Scope = Default.scope(P.Scope.refuted(gone, False{}, l, s), q, l)
        o : Kr.Ker <- Sc.Convoy.bind(cv, Sc.Scope.bind(z, P.Ker.free_if(Two.or(P.Term.is_many(y), fs, q), Default.pair(l)), Some{S.Fun.dom(f)}, None{}), z => P.got(Emit.go(p, Job.tree{b, fs}, z)))
        P.ker(P.Ker.lams2(q, l, o))
    case 1n+_ Job.arms{_, None{}, _, _, _}:
      P.out("a default arm with no known type")

    # Calls
    # -----
    case 1n++p Job.spine{t, +live}:
      do S.C<P.Res>:
        +c : T.Spine <- Sc.C.spine(t)
        +o : Sc.Typed <- Sc.C.open(T.Spine.head(c))
        said : Bool <- S.C.said
        S.C.if(P.Res, Bool.and(said, Sc.Typed.w(o)), u => Emit.go(p, Job.head{T.Spine.head(c), Sc.Typed.A(o), T.Nul{}, T.Spine.args(c), live}, s),
          u => Emit.go(p, Call.job(Sc.Typed.x(o), Sc.Typed.A(o), T.Spine.head(c), T.Spine.args(c), live, s), s))
    case 1n+p Job.inst{+k, +xs, +live}:
      do S.C<P.Res>:
        +d : Maybe<&2, T.Tld> <- S.C.tld(k)
        S.C.need(Bool.not(C.Tld.is_family(d)), k, "its arguments in <> (it is a datatype)")
        S.C.if(Unit, Bool.and(live, Bool.not(Sc.Scope.dead(s))), u => I.Going.ready(d), u => S.C.pure(Unit, Unit{}))
        S.C.if(P.Res, Nat.is_lt(T.Term.len(xs), I.Tld.x(d)), u => P.out("a template short of its ~ arguments"),
          u => Emit.go(p, Job.args{P.Head.item{k}, Sc.Tld.type(d), xs, live}, s))
    case 1n++p Job.head{h, +A, v, +xs, +live}:
      do S.C<P.Res>:
        o : Kr.Ker <- P.got(Emit.go(p, Job.term{h, live}, s))
        +a : Kr.Ker <- P.got(Emit.go(p, Job.ann{o, A}, s))
        t : P.Res <- S.C.if(P.Res, Skip.ask(A, xs), u => S.C.pure(P.Res, P.Res.type{A}), u => Emit.go(p, Job.ask{a, Nil{}}, s))
        Emit.go(p, Job.args{P.Head.ker{a, v}, P.Res.T(t), xs, live}, s)
    case 1n+p Job.ask{Kr.Ker.use{_, o}, xs}:
      Emit.go(p, Job.ask{o, xs}, s)
    case 1n+p Job.ask{Kr.Ker.app{q, f, x}, xs}:
      Emit.go(p, Job.ask{f, Con{Kr.Ker.Arg.of{q, x}, xs}}, s)
    case 1n+p Job.ask{Kr.Ker.var{l}, xs}:
      Emit.go(p, Job.asked{Ty.Scope.at(U32.to_nat(Sc.Scope.d(s)), l, s), xs}, s)
    case 1n+_ Job.ask{Kr.Ker.ref{k}, xs}:
      Job.told(Ty.C.ask(Q.Hd.ref{k}, xs, s))
    case 1n+_ Job.ask{Kr.Ker.ann{_, A}, xs}:
      Job.told(Ty.C.ask(Q.Hd.type{A}, xs, s))
    case 1n+_ Job.ask{_, _}:
      S.C.pure(P.Res, P.Res.type{None{}})
    case 1n++p Job.asked{Some{Sc.Known{_, Some{A}, _, _}}, +xs}:
      do S.C<P.Res>:
        X : Kr.Ker <- P.got(Emit.go(p, Job.term{A, False{}}, Sc.Scope.with_sub(s, False{})))
        Job.told(Ty.C.ask(Q.Hd.type{X}, xs, s))
    case 1n+p Job.asked{Some{Sc.Known{_, None{}, _, Some{w}}}, xs}:
      Emit.go(p, Job.ask{w, xs}, s)
    case 1n+_ Job.asked{_, _}:
      S.C.pure(P.Res, P.Res.type{None{}})
    case 1n+p Job.beta{h, xs, live}:
      S.C.bind(T.Term, P.Res, I.Terms.apply(xs, h), t => Emit.go(p, Job.term{t, live}, s))
    case 1n+p Job.args{P.Head.ker{o, v}, A, xs, +live}:
      do S.C<P.Res>:
        +q : P.Passed <- P.Passed.of(A, xs, 0n, X.K.none, s)
        r : P.Res <- Emit.go(p, Job.pass{P.Passed.ps(q), Nil{}, live}, Sc.Scope.with_sub(s, False{}))
        +as : List<&2, Kr.Ker.Arg> = P.Res.as(r)
        P.ker(Kr.Ker.apps(Ct.If(~List<&2, Kr.Ker.Arg>, live, u => Kr.Ker.Args.twice(v, as), u => as), o))
    case 1n+p Job.args{P.Head.item{+k}, A, +xs, +live}:
      do S.C<P.Res>:
        d : Maybe<&2, T.Tld> <- S.C.tld(k)
        +x : Nat = I.Tld.x(d)
        open_ : Bool <- S.C.if(Bool, Bool.and(live, Bool.not(Bool.or(Sc.Scope.dead(s), Nat.is_eq(x, 0n)))), u => Sc.C.has_let(T.Term.take(x, xs), Sc.Scope.d(s)), u => S.C.pure(Bool, False{}))
        I.Going.need(Bool.not(open_), "a bound variable (a ~ argument is closed)")
        +q : P.Passed <- P.Passed.of(A, xs, x, k, s)
        Emit.go(p, Job.mark{P.Passed.ps(q), Nil{}, P.Passed.A(q), k, live}, s)
    case 1n+p Job.mark{Nil{}, qs, A, k, live}:
      Emit.go(p, Job.call{k, P.Passed{List.reverse(&2, P.Pass, qs), A}, live}, s)
    # what the look at a λ of the source emits is dropped
    case 1n++p Job.mark{Con{P.Pass{q, +x, A, Some{+v}}, ps}, qs, B, k, live}:
      do S.C<P.Res>:
        old : S.St <- S.C.get
        +old : S.St = old
        w : P.Res <- S.C.if(P.Res, P.Term.is_lam(v), u => S.C.catch(P.Res, Emit.go(p, Job.term{x, False{}}, Sc.Scope.first), e => S.C.pure(P.Res, P.Res.ker{Kr.Ker.efq{}})),
          u => S.C.pure(P.Res, P.Res.ker{Kr.Ker.efq{}}))
        o : Kr.Ker <- P.got(S.C.pure(P.Res, w))
        S.C.step(new => I.St.undo(old, new))
        Emit.go(p, Job.mark{ps, Con{P.Pass{q, x, A, Some{Kr.Term.marked(v, o)}}, qs}, B, k, live}, s)
    case 1n+p Job.mark{Con{a, ps}, qs, B, k, live}:
      Emit.go(p, Job.mark{ps, Con{a, qs}, B, k, live}, s)
    # a call that closed a circle goes again, through its group
    case 1n++p Job.call{+k, +q, +live}:
      do S.C<P.Res>:
        m : S.Em <- I.Em.get
        P.Opt.of(S.Group, I.Em.group(m, k), g => S.C.catch(P.Res, Emit.go(p, Job.gcall{g, k, q, live}, s), x => P.Exn.again(x, u => Emit.go(p, Job.call{k, q, live}, s))),
          u => do S.C<P.Res>:
            r : P.Res <- S.C.catch(P.Res, Emit.go(p, Job.item{False{}, k, P.Pass.cols(P.Passed.ps(q)), live}, s), x => P.Exn.again(x, u => Emit.go(p, Job.call{k, q, live}, s)))
            Emit.go(p, Job.called{r, q, live}, s))
    case 1n+_ Job.called{P.Res.ker{o}, _, _}:
      P.ker(o)
    case 1n+p Job.called{r, q, +live}:
      +m = P.Res.n(r)
      do S.C<P.Res>:
        r : P.Res <- Emit.go(p, Job.pass{P.Passed.ps(q), Nil{}, live}, Sc.Scope.with_sub(s, Bool.and(live, U32.is_eq(m, Sc.Scope.self(s)))))
        P.ker(Kr.Ker.apps(P.Res.as(r), Kr.Ker.ref{m}))
    case 1n+_ Job.pass{Nil{}, _, _}:
      S.C.pure(P.Res, P.Res.args{Nil{}})
    case 1n+p Job.pass{Con{P.Pass{_, _, _, Some{_}}, ps}, qs, live}:
      Emit.go(p, Job.pass{ps, List.tail(&2, Bk.Quan, qs), live}, s)
    case 1n++p Job.pass{Con{P.Pass{q, x, A, None{}}, ps}, +qs, +live}:
      +r = Maybe.default(&2, Bk.Quan, List.head(&2, Bk.Quan, qs), q)
      do S.C<P.Res>:
        o : Kr.Ker <- P.got(Emit.go(p, Job.arg{x, A, Kr.Quan.runs(live, r)}, s))
        m : P.Res <- Emit.go(p, Job.pass{ps, List.tail(&2, Bk.Quan, qs), live}, s)
        return P.Res.args{Con{Kr.Ker.Arg.of{r, o}, P.Res.as(m)}}
    case 1n++p Job.arg{+x, +A, +live}:
      do S.C<P.Res>:
        +o : Sc.Typed <- Sc.C.open(x)
        +bare : Bool = P.Term.is_bare(Sc.Typed.x(o))
        +all : Maybe<&2, S.Fun> <- S.C.if(Maybe<&2, S.Fun>, bare, u => S.C.pure(Maybe<&2, S.Fun>, None{}), u => S.C.fun(A))
        +plain : T.Term = Arg.plain(Sc.Typed.A(o), bare, Sc.Typed.x(o), x, A)
        P.Opt.of(S.Fun, all, f => do S.C<P.Res>:
          +f : S.Fun = f
          long : Bool <- S.C.and(Eta.is_finite(A, f, Sc.Scope.d(s)), u => S.C.if(Bool, Bool.and(live, Sc.Scope.sub(s)), u => S.C.pure(Bool, False{}),
            u => P.Has.same(P.Typed.has(o, s), A, Sc.Scope.d(s))))
          Emit.go(p, Job.term{Term.eta.if(long, plain, f), live}, s), u => Emit.go(p, Job.term{plain, live}, s))
    # as in a book of `bend -o`, the type has the value of each let, and not its variable
    case 1n+p Job.ann{+o, A}:
      S.C.if(P.Res, Kr.Ker.infers(o), u => P.ker(o), u => P.Opt.of(T.Term, A, A => do S.C<P.Res>:
        A : T.Term <- S.C.lower(A, Sc.Scope.d(s))
        X : Kr.Ker <- P.got(Emit.go(p, Job.term{A, False{}}, s))
        P.ker(Kr.Ker.ann{o, X}), u => P.out("a term with no known type")))

    # Data
    # ----
    case 1n++p Job.ctr{+k, +xs, +A, +live}:
      do S.C<P.Res>:
        h : H.Heap <- S.C.heap
        w : Maybe<&2, U32> <- S.C.if(Maybe<&2, U32>, Sc.Scope.sub(s), u => S.C.pure(Maybe<&2, U32>, None{}), u => S.C.pure(Maybe<&2, U32>, P.Term.word(T.Ctr{k, xs}, h)))
        P.Opt.of(U32, w, v => Emit.go(p, Job.word{k, v}, s), u => do S.C<P.Res>:
          bk : T.Book <- S.C.book
          P.Opt.of(List<&2, Bk.Quan>, Pure.ctr.quans(k, xs, bk), qs => do S.C<P.Res>:
            r : P.Res <- Emit.go(p, Job.pure_fields{xs, qs, live}, s)
            j : U32 <- I.Name.tt(k)
            P.ker(Kr.Ker.tuple(Con{Kr.Ker.Arg.of{Bk.Quan.Q1{}, Kr.Ker.lab{j}}, P.Res.as(r)})), u => do S.C<P.Res>:
            +cf : P.Ctr <- P.Ctr.with(k)
            ps : T.Term <- P.Params.at(A, C.Fam.n(P.Ctr.fam(cf)))
            B : T.Term <- S.C.fill(ps, C.Cst.type(P.Ctr.con(cf)))
            r : P.Res <- Emit.go(p, Job.fields{xs, B, live}, s)
            j : U32 <- I.Name.tt(k)
            P.ker(Kr.Ker.tuple(Con{Kr.Ker.Arg.of{Bk.Quan.Q1{}, Kr.Ker.lab{j}}, P.Res.as(r)}))))
    case 1n++p Job.pure_fields{T.Arg{x, r}, Con{+q, qs}, +live}:
      do S.C<P.Res>:
        o : Kr.Ker <- P.got(Emit.go(p, Job.term{x, Kr.Quan.runs(live, q)}, s))
        t : P.Res <- Emit.go(p, Job.pure_fields{r, qs, live}, s)
        return P.Res.args{Con{Kr.Ker.Arg.of{q, o}, P.Res.as(t)}}
    case 1n+_ Job.pure_fields{_, _, _}:
      S.C.pure(P.Res, P.Res.args{Nil{}})
    case 1n++p Job.fields{T.Arg{+x, r}, A, +live}:
      do S.C<P.Res>:
        m : Maybe<&2, S.Fun> <- S.C.fun(A)
        +f : S.Fun <- P.Fun.need(m)
        +q : Bk.Quan = S.Fun.quan(f)
        o : Kr.Ker <- P.got(Emit.go(p, Job.arg{x, S.Fun.dom(f), Kr.Quan.runs(live, q)}, s))
        t : P.Res <- Emit.go(p, Job.fields{r, S.Fun.at(f, x), live}, s)
        return P.Res.args{Con{Kr.Ker.Arg.of{q, o}, P.Res.as(t)}}
    case 1n+_ Job.fields{_, _, _}:
      S.C.pure(P.Res, P.Res.args{Nil{}})
    case 1n++p Job.word{+k, +v}:
      do S.C<P.Res>:
        +key : U32 <- S.C.key(P.Word.key(k, v))
        +d : U32 <- P.Ctr.data(k)
        fam : C.Data_ <- C.C.fam(d, Nil{}, k)
        S.C.if(Unit, Nat.is_eq(C.Fam.n(fam), 0n), u => S.C.pure(Unit, Unit{}), u => S.C.out(Unit, "a word literal of a datatype with parameters"))
        m : S.Em <- I.Em.get
        P.Opt.of(U32, I.Em.name(m, key), j => P.ker(Kr.Ker.ref{j}), u => do S.C<P.Res>:
          t : X.Bytes <- S.C.text(k)
          +j : U32 <- I.Name.fresh(X.Bytes.cat(t, X.Bytes.cat(X.Bytes.of(".lit"), X.Bytes.num(v))))
          m : S.Em <- I.Em.get
          I.Em.set(I.Em.name_as(m, key, j, None{}))
          S.C.ses(v0 => Q.Ses.own(j, Q.Own.term{T.Wrd{k, v}}, v0))
          o : Kr.Ker <- P.got(Emit.go(p, Job.term{L.Lit.step(T.Wrd{k, v}), True{}}, Sc.Scope.with_sub(Sc.Scope.first, True{})))
          r : P.Res <- Emit.go(p, Job.item{False{}, d, T.End{}, False{}}, s)
          I.Out.def(j, Kr.Ker.ref{P.Res.n(r)}, o, False{})
          P.ker(Kr.Ker.ref{j}))

    # Lets and rewrites
    # -----------------
    case 1n++p Job.let{+bs, +e, +f, +A, +live, +inl}:
      do S.C<P.Res>:
        +r : P.Res <- Emit.go(p, Job.lets{bs, 0, live, inl, s}, s)
        o : Kr.Ker <- P.got(Emit.go(p, Job.term{Sc.Term.typed_as(None{}, T.Term.with(P.Lets.levels(bs, Sc.Scope.d(s), e), f), A), live}, P.Res.s(r)))
        +o : Kr.Ker = o
        +more : List<&2, U32> = More.of(live, P.Res.bs(r), o, Sc.Scope.self(s))
        S.C.if(P.Res, List.is_empty(&2, U32, more), u => P.ker(P.Bounds.wrap(P.Res.bs(r), o)),
          u => Emit.go(p, Job.let{bs, e, f, A, live, List.append(&2, U32, inl, more)}, s))
    case 1n+_ Job.lets{T.End{}, _, _, _, z}:
      S.C.pure(P.Res, P.Res.lets{z, Nil{}})
    case 1n++p Job.lets{T.Bind{+q, _, +v, +bs}, +j, +live, +inl, +z}:
      do S.C<P.Res>:
        +t : Sc.Typed <- Sc.C.open(v)
        +V : Maybe<&2, T.Term> = P.Typed.has(t, s)
        +said : Bool <- S.C.said
        # the variable of a - let is dead in f: it stays one
        S.C.if(P.Res, Let.should_inline(q, inl, j, said, t), u => Emit.go(p, Job.inline{q, Bool.and(said, Sc.Typed.w(t)), Sc.Typed.x(t), V, v, bs, j, live, inl, z}, s),
          u => do S.C<P.Res>:
            +at : Sc.Scope = Sc.Scope.below(s, z)
            o : Kr.Ker <- P.got(Emit.go(p, Job.term{v, Kr.Quan.runs(live, q)}, at))
            +o : Kr.Ker = o
            S.C.if(P.Res, Bool.and(Bool.not(T.Quan.is_none(q)), P.Ker.is_var(o)), u => do S.C<P.Res>:
              +r : P.Res <- Emit.go(p, Job.lets{bs, U32.add(j, 1), live, inl, Sc.Scope.bind(z, P.Ker.free_if(T.Quan.is_many(q), o), V, None{})}, s)
              return P.Res.lets{P.Res.s(r), List.append(&2, P.Bound, P.Bounds.spent(q, o), P.Res.bs(r))},
              u => do S.C<P.Res>:
                +a : Kr.Ker <- P.got(Emit.go(p, Job.ann{o, V}, at))
                +r : P.Res <- Emit.go(p, Job.lets{bs, U32.add(j, 1), live, inl, Sc.Scope.let(z, V, q, a)}, s)
                return P.Res.lets{P.Res.s(r), Con{P.Bound{q, Sc.Scope.D(z), a, j}, P.Res.bs(r)}}))
    case 1n++p Job.inline{+q, False{}, _, V, +v, bs, +j, +live, inl, +z}:
      do S.C<P.Res>:
        o : Kr.Ker <- P.got(Emit.go(p, Job.term{v, live}, Sc.Scope.below(s, z)))
        +r : P.Res <- Emit.go(p, Job.lets{bs, U32.add(j, 1), live, inl, Sc.Scope.bind(z, P.Ker.free_if(T.Quan.is_many(q), Kr.Ker.efq{}), V, Some{v})}, s)
        return P.Res.lets{P.Res.s(r), List.append(&2, P.Bound, P.Bounds.spent(q, o), P.Res.bs(r))}
    # its type goes out once, in a let that does not run
    case 1n++p Job.inline{+q, True{}, x, +V, v, +bs, +j, +live, +inl, +z}:
      do S.C<P.Res>:
        o : Kr.Ker <- P.got(Emit.go(p, Job.term{v, live}, Sc.Scope.below(s, z)))
        +o : Kr.Ker = Kr.Ker.used(o)
        +r : P.Res <- Emit.go(p, Job.lets{bs, U32.add(j, 1), live, inl, Sc.Scope.bind(Sc.Scope.hide(z, Some{Bk.Quan.Q0{}}), P.Ker.free_if(T.Quan.is_many(q), Kr.Ker.efq{}), V, Some{Sc.Term.typed_as(None{}, x, V)})}, s)
        return P.Res.lets{P.Res.s(r), List.append(&2, P.Bound, P.Bounds.spent(q, o), Con{P.Bound{Bk.Quan.Q0{}, Sc.Scope.D(z), o, j}, P.Res.bs(r)})}
    case 1n+_ Job.lets{_, _, _, _, _}:
      P.out("a let")
    case 1n++p Job.rwt{+e, +P, f, +live}:
      do S.C<P.Res>:
        o : Kr.Ker <- P.got(Emit.go(p, Job.term{e, live}, s))
        +o : Kr.Ker = o
        t : Sc.Typed <- Sc.C.open(e)
        +F : Maybe<&2, T.Term> = P.Typed.has(t, s)
        a : P.Res <- S.C.if(P.Res, Maybe.is_some(&2, T.Term, F), u => S.C.pure(P.Res, P.Res.type{F}), u => Emit.go(p, Job.ask{o, Nil{}}, s))
        +E : Maybe<&2, T.Term> = P.Res.T(a)
        ev : Kr.Ker <- P.got(Emit.go(p, Job.ann{o, E}, s))
        +g : T.Term <- S.C.strip(P)
        +d : U32 = Sc.Scope.d(s)
        +q : Maybe<&2, C.Equ> <- P.Equ.of(E)
        S.C.if(Unit, P.Term.is_lam(g), u => S.C.pure(Unit, Unit{}), u => S.C.out(Unit, "a rewrite motive that is not a λ"))
        +h : T.Term <- S.C.strip(P.Lam.at(g, T.Var{d}))
        S.C.if(Unit, P.Term.is_lam(h), u => S.C.pure(Unit, Unit{}), u => S.C.out(Unit, "a rewrite motive that is not a λ over its evidence"))
        +z : Sc.Scope = Sc.Scope.var(s, P.Equ.type(q), None{})
        M : Kr.Ker <- P.got(Emit.go(p, Job.term{P.Lam.at(h, T.Var{U32.add(d, 1)}), False{}}, Sc.Scope.var(z, P.Equ.at(q, T.Var{d}), None{})))
        b : Kr.Ker <- P.got(Emit.go(p, Job.term{Sc.Term.typed_as(None{}, f, P.Equ.body(q, P)), live}, s))
        P.ker(Kr.Ker.rwt{ev, Sc.Scope.D(s), M, b})

    # Items
    # -----
    case 1n+p Job.item{+g, +k, cols, live}:
      do S.C<P.Res>:
        cs : T.Term <- I.Cols.lower(cols)
        i : S.Item <- I.Item.of(g, k, cs)
        Emit.go(p, Job.going{i, live}, s)
    case 1n++p Job.going{S.Item{+key, +k, +g, +cs}, +live}:
      do S.C<P.Res>:
        +old : S.St <- S.C.get
        +new : Bool = Bool.and(live, Bool.not(I.Em.seen(S.St.em(old), key)))
        +i : S.Item = S.Item{key, k, g, cs}
        +m : U32 <- I.Item.name(i)
        S.C.if(Unit, new, u => do S.C<Unit>:
          e : S.Em <- I.Em.get
          +e : S.Em = I.Em.enter(I.Em.around(e, Bool.and(I.Cols.any(cs), Sc.Scope.dead(s))), i)
          I.Going.need(Nat.is_le(I.Items.nested(I.Em.stack(e)), 64n), "a template that stops instantiating itself")
          I.Em.set(e)
          S.C.set_heap(H.Heap.first)
          r : P.Res <- S.C.catch(P.Res, Emit.go(p, Job.out{g, k, cs, m}, Sc.Scope.with_self(Sc.Scope.first, m)), x => I.Item.failed(P.Res, x, key, old))
          e : S.Em <- I.Em.get
          I.Em.set(I.Em.leave(e, S.St.em(old)))
          S.C.set_heap(S.St.heap(old)), u => S.C.if(Unit, Bool.and(live, I.Em.is_around(S.St.em(old), key)),
            u => S.C.bind(U32, Unit, I.Group.close(key), n => S.C.pure(Unit, Unit{})), u => S.C.pure(Unit, Unit{})))
        return P.Res.name{m}
    case 1n+p Job.out{True{}, k, cols, m}:
      do S.C<P.Res>:
        e : S.Em <- I.Em.get
        P.Opt.of(S.Group, I.Em.group(e, k), g => Emit.go(p, Job.group{g, cols, m}, s), u => P.out("a group"))
    case 1n+p Job.out{False{}, +k, cols, m}:
      do S.C<P.Res>:
        d : Maybe<&2, T.Tld> <- S.C.tld(k)
        P.Opt.of(T.Tld, d, t => Emit.go(p, Job.def{k, cols, m, t}, s), u => P.out("an unknown name"))
    case 1n++p Job.def{k, cols, +m, T.Dat{n, _, A, +cs, _, _}}:
      do S.C<P.Res>:
        +r : P.Res <- Emit.go(p, Job.tele{A, cols, n, Nil{}, T.End{}}, Sc.Scope.first)
        +ps : List<&2, Kr.Ker.Bin> = P.Res.ps(r)
        K : T.Term <- S.C.wnf(P.Res.A(r))
        G : Kr.Ker <- P.got(Emit.go(p, Job.term{K, False{}}, P.Res.s(r)))
        +G : Kr.Ker = G
        I.Out.going(m, Kr.Ker.alls(ps, G))
        t : X.Bytes <- S.C.text(m)
        +t : X.Bytes = t
        +am : U32 <- I.Name.fresh(X.Bytes.cat(t, X.Bytes.of(".arms")))
        +l : U32 = Sc.Scope.D(P.Res.s(r))
        ks : List<&2, U32> <- P.Cons.names(cs)
        +E : Kr.Ker = Kr.Ker.enu{ks}
        arms : Kr.Ker <- P.got(Emit.go(p, Job.fams{cs, P.Res.xs(r)}, P.Res.s(r)))
        I.Out.def(am, Kr.Ker.alls(ps, Kr.Ker.all{Bk.Quan.Q1{}, l, E, G}), Kr.Ker.lams(ps, arms), False{})
        +vs : List<&2, Kr.Ker.Arg> = P.Bins.args(ps)
        I.Out.def(m, Kr.Ker.alls(ps, G), Kr.Ker.lams(ps, Kr.Ker.sig{Bk.Quan.Q1{}, l, E, Kr.Ker.app{Bk.Quan.Q1{}, Kr.Ker.apps(vs, Kr.Ker.ref{am}), Kr.Ker.var{l}}}), False{})
        S.C.if(P.Res, List.is_empty(&2, T.Con, cs), u => do S.C<P.Res>:
          ef : U32 <- I.Name.fresh(X.Bytes.cat(t, X.Bytes.of(".efq")))
          I.Out.def(ef, Kr.Ker.alls(ps, Kr.Ker.all{Bk.Quan.Q1{}, l, Kr.Ker.apps(vs, Kr.Ker.ref{m}), Kr.Ker.enu{Nil{}}}), Kr.Ker.lams(ps, Kr.Ker.prj{Kr.Ker.efq{}}), False{})
          P.ker(Kr.Ker.efq{}), u => P.ker(Kr.Ker.efq{}))
    # the arms from the last constructor to the first one: what they name goes out in that order
    case 1n+_ Job.fams{Nil{}, _}:
      P.ker(Kr.Ker.efq{})
    case 1n++p Job.fams{Con{T.Cst{k, _, A}, cs}, +xs}:
      do S.C<P.Res>:
        m : Kr.Ker <- P.got(Emit.go(p, Job.fams{cs, xs}, s))
        U : T.Term <- S.C.fill(xs, A)
        r : P.Res <- Emit.go(p, Job.tele{U, T.End{}, 1000000n, Nil{}, T.End{}}, s)
        j : U32 <- I.Name.tt(k)
        P.ker(Kr.Ker.mat{j, Kr.Ker.sigs(P.Res.ps(r), Kr.Unit.type), m})
    case 1n+_ Job.def{_, _, _, T.Def{_, _, _, _, _, True{}, _, _, _, _}}:
      P.out("an @unsafe def")
    case 1n++p Job.def{k, cols, +m, T.Def{n, +x, ks, +A, Some{v}, u, f, b, at, w}}:
      do S.C<P.Res>:
        +r : P.Res <- Emit.go(p, Job.tele{A, cols, x, Nil{}, T.End{}}, s)
        +X : Kr.Ker <- P.got(Emit.go(p, Job.term{P.Res.A(r), False{}}, P.Res.s(r)))
        I.Out.going(m, X)
        t : T.Term <- I.Terms.apply(T.Term.take(x, P.Res.xs(r)), v)
        o : Kr.Ker <- P.got(Emit.go(p, Job.arm{T.At{t, P.Res.A(r)}, Nil{}}, Sc.Scope.blank(P.Res.s(r), T.Term.drop(x, P.Res.xs(r)))))
        I.Out.def(m, X, o, False{})
        P.ker(Kr.Ker.efq{})
    # a def with no body goes out as a term of its type
    case 1n++p Job.def{+k, cols, +m, T.Def{n, x, ks, A, None{}, u, f, b, at, w}}:
      do S.C<P.Res>:
        +r : P.Res <- Emit.go(p, Job.tele{A, cols, x, Nil{}, T.End{}}, s)
        t : Maybe<&2, T.Term> <- M.Maybe.else(w, u => M.Model.find(P.Res.A(r)))
        P.Opt.of(T.Term, t, t => do S.C<P.Res>:
          X : Kr.Ker <- P.got(Emit.go(p, Job.term{P.Res.A(r), False{}}, P.Res.s(r)))
          o : Kr.Ker <- P.got(Emit.go(p, Job.tree{t, Nil{}}, P.Res.s(r)))
          I.Out.def(m, X, o, True{})
          P.ker(Kr.Ker.efq{}), u => S.C.throw(P.Res, S.Exn.model{k}))
    case 1n+_ Job.tele{A, _, 0n, ps, xs}:
      S.C.pure(P.Res, P.Res.tele{s, Bins.rev(ps), T.Term.rev(xs, T.End{}), A})
    case 1n+p Job.tele{+A, cols, 1n+n, ps, xs}:
      S.C.bind(Maybe<&2, S.Fun>, P.Res, S.C.fun(A), m => Emit.go(p, Job.param{m, A, cols, n, ps, xs}, s))
    case 1n+_ Job.param{None{}, A, _, +_, +ps, +xs}:
      S.C.pure(P.Res, P.Res.tele{s, Bins.rev(ps), T.Term.rev(xs, T.End{}), A})
    case 1n++p Job.param{Some{+f}, _, +cols, n, ps, xs}:
      P.Opt.of(T.Term, P.Cols.head(cols), v => do S.C<P.Res>:
        +v : T.Term = v
        x : T.Term <- Sc.C.typed(v, Some{S.Fun.dom(f)})
        y : T.Term <- P.Col.typed(v, S.Fun.dom(f))
        Emit.go(p, Job.tele{S.Fun.at(f, y), P.Cols.rest(cols), n, ps, T.Arg{x, xs}}, s), u => do S.C<P.Res>:
        X : Kr.Ker <- P.got(Emit.go(p, Job.term{S.Fun.dom(f), False{}}, s))
        +x : T.Term = T.Var{Sc.Scope.d(s)}
        Emit.go(p, Job.tele{S.Fun.at(f, x), P.Cols.rest(cols), n, Con{Kr.Ker.Bin.of{S.Fun.quan(f), Sc.Scope.D(s), X}, ps}, T.Arg{x, xs}},
          Sc.Scope.var(s, Some{S.Fun.dom(f)}, Some{S.Fun.quan(f)})))
    case 1n++p Job.arm{+t, +vs}:
      do S.C<P.Res>:
        o : Sc.Typed <- Sc.C.open(t)
        +o : Sc.Typed = o
        all : Maybe<&2, S.Fun> <- S.C.if(Maybe<&2, S.Fun>, P.Term.is_lam(Sc.Typed.x(o)), u => Sc.C.all_of(Sc.Typed.A(o)), u => S.C.pure(Maybe<&2, S.Fun>, None{}))
        Emit.go(p, Arm.job(all, P.Cols.head(Sc.Scope.cols(s)), vs, t, Sc.Typed.x(o)), s)
    case 1n+p Job.bound{+f, +v, k, +x, vs}:
      +i = {T.Var{Sc.Scope.d(s)} : T.Term}
      S.C.bind(T.Term, P.Res, Sc.C.typed(P.Lam.at(x, i), Some{S.Fun.at(f, Maybe.default(&2, T.Term, v, i))}),
        b => Emit.go(p, Job.arm{b, vs}, Sc.Scope.bind(Sc.Scope.with_cols(s, P.Cols.rest(Sc.Scope.cols(s))), P.Ker.free_if(P.Term.is_many(x), k), Some{S.Fun.dom(f)}, v)))
    case 1n+p Job.unbound{t, vs}:
      do S.C<P.Res>:
        o : Kr.Ker <- P.got(Emit.go(p, Job.tree{t, Nil{}}, s))
        P.ker(Kr.Ker.apps(vs, o))

    # Groups
    # ------
    case 1n++p Job.gcall{+g, +k, +q, +live}:
      +qs = Group.qs(g)
      +m = List.length(&2, Bk.Quan, qs)
      +ps = P.Passed.ps(q)
      +as = List.take(&2, P.Pass, ps, m)
      +bs = List.drop(&2, P.Pass, ps, m)
      do S.C<P.Res>:
        d : Maybe<&2, T.Tld> <- S.C.tld(k)
        S.C.if(Unit, Bool.or(Nat.is_lt(List.length(&2, P.Pass, ps), Nat.max(Tld.n(d), m)), P.Pass.any(bs)),
          u => S.C.out(Unit, "a partial or specialized call of a def in a circle"), u => S.C.pure(Unit, Unit{}))
        r : P.Res <- Emit.go(p, Job.item{True{}, Group.k(g), P.Pass.cols(as), live}, s)
        +o : U32 = P.Res.n(r)
        +z : Sc.Scope = Sc.Scope.with_sub(s, Bool.and(live, U32.is_eq(o, Sc.Scope.self(s))))
        x : P.Res <- Emit.go(p, Job.pass{as, qs, live}, z)
        j : U32 <- I.Name.tt(Group.k(g))
        i : U32 <- I.Name.tt(k)
        y : P.Res <- Emit.go(p, Job.pass{bs, Nil{}, live}, z)
        X : Kr.Ker <- P.got(Emit.go(p, Job.term{P.Passed.A(q), False{}}, s))
        P.ker(Kr.Ker.ann{Kr.Ker.apps(P.Res.as(y), Kr.Ker.app{Bk.Quan.Q1{}, Kr.Ker.apps(P.Res.as(x), Kr.Ker.ref{o}), Sel.of(U32.is_eq(k, Group.k(g)), i, j)}), X})
    case 1n++p Job.group{+g, cols, +m}:
      +k = Group.k(g)
      +ms = Group.ms(g)
      do S.C<P.Res>:
        es : T.Term <- Bodies.of(ms)
        d : Maybe<&2, T.Tld> <- S.C.tld(k)
        +r : P.Res <- Emit.go(p, Job.tele{Tld.A(d), cols, List.length(&2, Bk.Quan, Group.qs(g)), Nil{}, T.End{}}, s)
        +z : Sc.Scope = P.Res.s(r)
        +xs : T.Term = P.Res.xs(r)
        +l : U32 = Sc.Scope.D(z)
        +w : Sc.Scope = Sc.Scope.hide(z, Some{Bk.Quan.Q1{}})
        tags : List<&2, U32> <- Names.tt(ms)
        +tags : List<&2, U32> = tags
        j : U32 <- I.Name.tt(k)
        mode : Kr.Ker <- P.got(Emit.go(p, Job.sel{ms, k, True{}, xs, T.Nul{}, Nil{}}, w))
        +in : U32 = U32.add(l, 1)
        +help : Kr.Ker = Kr.Ker.sig{Bk.Quan.Q1{}, in, Kr.Ker.sig{Bk.Quan.Q1{}, in, Kr.Ker.enu{[j]}, Kr.Unit.type}, Kr.Unit.type}
        +Se : Kr.Ker = Kr.Ker.sig{Bk.Quan.Q1{}, l, Kr.Ker.enu{tags}, Kr.Ker.app{Bk.Quan.Q1{}, Sel.types(tags, Kr.Unit.type, help), Kr.Ker.var{l}}}
        +ps : List<&2, Kr.Ker.Bin> = List.append(&2, Kr.Ker.Bin, P.Res.ps(r), [Kr.Ker.Bin.of{Bk.Quan.Q1{}, l, Se}])
        +ks : List<&2, U32> = P.Bins.ones(P.Res.ps(r))
        body : Kr.Ker <- P.got(Emit.go(p, Job.sel{ms, k, True{}, xs, es, ks}, w))
        I.Out.def(m, Kr.Ker.alls(ps, Kr.Ker.app{Bk.Quan.Q1{}, Kr.Ker.prj{mode}, Kr.Ker.var{l}}),
          Kr.Ker.lams(ps, Kr.Ker.apps(P.Levels.args(Con{l, ks}), Kr.Ker.prj{body})), False{})
        P.ker(Kr.Ker.efq{})
    case 1n+_ Job.sel{Nil{}, _, _, _, _, _}:
      P.ker(Kr.Ker.efq{})
    case 1n++p Job.sel{Con{+m, ms}, +k, +lead, +xs, +es, +cv}:
      do S.C<P.Res>:
        r : Kr.Ker <- P.got(Emit.go(p, Job.sel{ms, k, False{}, xs, Es.rest(es), cv}, s))
        f : Kr.Ker <- P.got(Emit.go(p, Es.job(es, m, xs, cv), s))
        i : U32 <- I.Name.tt(m)
        j : U32 <- I.Name.tt(k)
        P.ker(Kr.Ker.mat{i, Sel.arm(lead, j, f), r})
    case 1n++p Job.mode{k, +xs}:
      do S.C<P.Res>:
        d : Maybe<&2, T.Tld> <- S.C.tld(k)
        +d : Maybe<&2, T.Tld> = d
        +r : P.Res <- Emit.go(p, Job.tele{Tld.A(d), xs, Nat.max(Tld.n(d), T.Term.len(xs)), Nil{}, T.End{}}, s)
        qs : List<&2, Bk.Quan> <- Tld.quans(d)
        vs : P.Res <- Emit.go(p, Job.values{P.Res.xs(r), qs, I.Tld.x(d)}, P.Res.s(r))
        A : Kr.Ker <- P.got(Emit.go(p, Job.term{P.Res.A(r), False{}}, P.Res.s(r)))
        P.ker(Kr.Ker.alls(P.Res.ps(r), A))
    case 1n++p Job.member{+k, +xs, +e, cv}:
      do S.C<P.Res>:
        d : Maybe<&2, T.Tld> <- S.C.tld(k)
        +d : Maybe<&2, T.Tld> = d
        o : Kr.Ker <- Sc.Convoy.bind(cv, s, z => do S.C<Kr.Ker>:
          +r : P.Res <- Emit.go(p, Job.tele{Tld.A(d), xs, Nat.max(Tld.n(d), T.Term.len(xs)), Nil{}, T.End{}}, z)
          qs : List<&2, Bk.Quan> <- Tld.quans(d)
          vs : P.Res <- Emit.go(p, Job.values{P.Res.xs(r), qs, I.Tld.x(d)}, P.Res.s(r))
          +ts : T.Term = T.Term.take(I.Tld.x(d), P.Res.xs(r))
          t : T.Term <- I.Terms.apply(ts, e)
          B : T.Term <- S.C.fill(ts, Tld.A(d))
          o : Kr.Ker <- P.got(Emit.go(p, Job.arm{T.At{t, B}, P.Res.as(vs)}, Sc.Scope.blank(P.Res.s(r), P.Cols.none(T.Term.drop(I.Tld.x(d), P.Res.xs(r))))))
          return Kr.Ker.lams(P.Res.ps(r), o))
        P.ker(o)
    case 1n++p Job.values{T.Arg{x, xs}, +qs, 0n}:
      do S.C<P.Res>:
        o : Kr.Ker <- P.got(Emit.go(p, Job.term{x, False{}}, s))
        r : P.Res <- Emit.go(p, Job.values{xs, List.tail(&2, Bk.Quan, qs), 0n}, s)
        return P.Res.args{Con{Kr.Ker.Arg.of{Maybe.default(&2, Bk.Quan, List.head(&2, Bk.Quan, qs), Bk.Quan.Q1{}), o}, P.Res.as(r)}}
    case 1n+p Job.values{T.Arg{_, xs}, qs, 1n+x}:
      Emit.go(p, Job.values{xs, List.tail(&2, Bk.Quan, qs), x}, s)
    case 1n+_ Job.values{_, _, _}:
      S.C.pure(P.Res, P.Res.args{Nil{}})

def Emit.ker(j: Job, s: Sc.Scope) -> S.C(Kr.Ker):
  P.got(Emit.go(H.Fuel, j, s))

# Roots
# -----
#
# A template goes out at each value of a finite ~ parameter, and at an opaque constant for any other one
# (safe.ts, root_emit).

# the type of a root with a finite parameter: none yet; one that cannot go out; or it, with its binders
type Whole is Data:
  Whole.no{}
  Whole.out{}
  Whole.at{o: Kr.Ker, ps: List<&2, Kr.Ker.Bin>}

type Rj is Data:
  # the parameters from A on, after the columns cs; ks: the names of its ~ parameters; d: the level of the next binder
  Rj.param{A: T.Term, cs: T.Term, ks: List<&2, U32>, d: U32, g: Whole}
  Rj.at{f: Maybe<&2, S.Fun>, cs: T.Term, ks: List<&2, U32>, d: U32, g: Whole}
  # the same at each of the values vs
  Rj.each{vs: T.Term, f: S.Fun, cs: T.Term, ks: List<&2, U32>, d: U32, g: Whole}

type Rr is Data:
  Rr{hs: List<&2, Kr.Ker>, g: Whole}

def Rr.first(r: Rr) -> Kr.Ker:
  match r:
    case Rr{hs, _}:
      Kers.first(hs)

def Rr.hs(r: Rr) -> List<&2, Kr.Ker>:
  match r:
    case Rr{hs, _}:
      hs

def Rr.g(r: Rr) -> Whole:
  match r:
    case Rr{_, g}:
      g

def Cons.bare(cs: List<&2, T.Con>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{T.Cst{_, 0n, _}, r}:
      Cons.bare(r)
    case _:
      False{}

def Cons.values(cs: List<&2, T.Con>) -> T.Term:
  match cs:
    case Nil{}:
      T.End{}
    case Con{T.Cst{k, _, _}, r}:
      T.Arg{T.Ctr{k, T.End{}}, Cons.values(r)}

# a finite type: its values, and the labels that the kernel has for them. data: it is a datatype
type Finite is Data:
  Finite{vs: T.Term, ls: List<&2, U32>, data: Bool}

def Finite.data(t: Maybe<&2, T.Tld>) -> S.C(Maybe<&2, Finite>):
  match t:
    case Some{T.Dat{_, _, _, +cs, _, _}}:
      S.C.if(Maybe<&2, Finite>, Cons.bare(cs), u => S.C.bind(List<&2, U32>, Maybe<&2, Finite>, P.Cons.names(cs), ls => S.C.pure(Maybe<&2, Finite>, Some{Finite{Cons.values(cs), ls, True{}}})),
        u => S.C.pure(Maybe<&2, Finite>, None{}))
    case _:
      S.C.pure(Maybe<&2, Finite>, None{})

def Finite.of(A: T.Term) -> S.C(Maybe<&2, Finite>):
  match A:
    case T.Qnt{}:
      S.C.pure(Maybe<&2, Finite>, Some{Finite{T.Arg{T.Qan{Bk.Quan.Q0{}}, T.Term.args2(T.Qan{Bk.Quan.Q1{}}, T.Qan{Bk.Quan.Q2{}})}, [X.K.q0, X.K.q1, X.K.q2], False{}}})
    case T.Adt{k, T.End{}, _}:
      S.C.bind(Maybe<&2, T.Tld>, Maybe<&2, Finite>, S.C.tld(k), t => Finite.data(t))
    case _:
      S.C.pure(Maybe<&2, Finite>, None{})

def Finite.vs(f: Finite) -> T.Term:
  match f:
    case Finite{vs, _, _}:
      vs

# the match on a finite value whose arms check the terms hs, at the level d
def Finite.arms(ls: List<&2, U32>, hs: List<&2, Kr.Ker>, +data: Bool, +d: U32) -> Kr.Ker:
  match ls hs:
    case Con{l, ls} Con{h, hs}:
      +o = {Kr.Ker.let{Bk.Quan.Q0{}, d, h, Kr.Unit.value} : Kr.Ker}
      Kr.Ker.mat{l, Ct.If(~Kr.Ker, data, u => Kr.Ker.unit(o), u => o), Finite.arms(ls, hs, data, d)}
    case _ _:
      Kr.Ker.efq{}

def Finite.match(f: Finite, hs: List<&2, Kr.Ker>, d: U32) -> Kr.Ker:
  match f:
    case Finite{_, ls, True{}}:
      Kr.Ker.prj{Finite.arms(ls, hs, True{}, d)}
    case Finite{_, ls, False{}}:
      Finite.arms(ls, hs, False{}, d)

# m, or the type that cannot go out when it calls a template at a ~ parameter
def Whole.catch(x: S.Exn, old: S.St) -> S.C(Whole):
  match x:
    case S.Exn.out{True{}, _}:
      S.C.bind(S.St, Whole, S.C.get, new => S.C.bind(Unit, Whole, S.C.set(I.St.undo(old, new)), u => S.C.pure(Whole, Whole.out{})))
    case x:
      S.C.throw(Whole, x)

def Whole.make(A: T.Term, x: Nat) -> S.C(Whole):
  do S.C<Whole>:
    old : S.St <- S.C.get
    S.C.catch(Whole, do S.C<Whole>:
      +r : P.Res <- Emit.go(H.Fuel, Job.tele{A, T.End{}, x, Nil{}, T.End{}}, Sc.Scope.first)
      b : Kr.Ker <- Emit.ker(Job.term{P.Res.A(r), False{}}, P.Res.s(r))
      +ps : List<&2, Kr.Ker.Bin> = P.Res.ps(r)
      return Whole.at{Kr.Ker.ann{Kr.Ker.lams(ps, b), Kr.Ker.alls(ps, Kr.Ker.typ{Kr.Ker.lab{X.K.q1}})}, ps}, x => Whole.catch(x, old))

def Whole.need(g: Whole, A: T.Term, x: Nat) -> S.C(Whole):
  match g:
    case Whole.no{}:
      Whole.make(A, x)
    case g:
      S.C.pure(Whole, g)

# the columns cs as arguments of the type of a root
def Whole.args(ps: List<&2, Kr.Ker.Bin>, cs: T.Term) -> S.C(List<&2, Kr.Ker.Arg>):
  match ps cs:
    case Con{Kr.Ker.Bin.of{q, _, _}, ps} T.Arg{c, cs}:
      do S.C<List<&2, Kr.Ker.Arg>>:
        o : Kr.Ker <- Emit.ker(Job.term{c, False{}}, Sc.Scope.first)
        r : List<&2, Kr.Ker.Arg> <- Whole.args(ps, cs)
        return Con{Kr.Ker.Arg.of{q, o}, r}
    case _ _:
      S.C.pure(List<&2, Kr.Ker.Arg>, Nil{})

# the item n at the columns cs, with the root's type when there is one
def Whole.leaf(g: Whole, n: U32, cs: T.Term) -> S.C(Kr.Ker):
  match g:
    case Whole.at{_, ps}:
      do S.C<Kr.Ker>:
        as : List<&2, Kr.Ker.Arg> <- Whole.args(ps, cs)
        return Kr.Ker.ann{Kr.Ker.ref{n}, Kr.Ker.apps(as, Kr.Ker.var{0})}
    case _:
      S.C.pure(Kr.Ker, Kr.Ker.ref{n})

# the item of j goes out, and goes again when a call in it closed a circle
def Item.go(n: Nat, +j: Job) -> S.C(P.Res):
  match n:
    case 0n:
      P.out("fewer circles")
    case 1n+n:
      S.C.catch(P.Res, Emit.go(H.Fuel, j, Sc.Scope.first), x => P.Exn.again(x, u => Item.go(n, j)))

def Item.try(k: U32, cs: T.Term) -> S.C(P.Res):
  Item.go(1000000n, Job.item{False{}, k, cs, True{}})

def Const.name(n: Nat, +k: X.Bytes) -> S.C(U32):
  match n:
    case 0n:
      S.C.out(U32, "fewer constants of one name")
    case 1n+n:
      do S.C<U32>:
        +j : U32 <- S.C.name(k)
        t : Maybe<&2, T.Tld> <- S.C.tld(j)
        S.C.if(U32, Maybe.is_some(&2, T.Tld, t), u => Const.name(n, X.Bytes.cat(k, X.Bytes.of("~"))), u => S.C.pure(U32, j))

def Em.const(m: S.Em, k: U32) -> Maybe<&2, U32>:
  match m:
    case S.Em{_, _, _, _, _, _, _, _, cs, _}:
      Tr.Tree.get(~U32, cs, k)

def Em.with_const(m: S.Em, k: U32, c: U32) -> S.Em:
  match m:
    case S.Em{out, nm, seen, todo, taken, gs, st, grew, cs, fin}:
      S.Em{out, nm, seen, todo, taken, gs, st, grew, Tr.Tree.add(~U32, cs, k, c), fin}

def Term.lower_opt(m: Maybe<&2, T.Term>) -> S.C(Maybe<&2, T.Term>):
  match m:
    case Some{t}:
      S.C.bind(T.Term, Maybe<&2, T.Term>, S.C.lower(t, 0), u => S.C.pure(Maybe<&2, T.Term>, Some{u}))
    case None{}:
      S.C.pure(Maybe<&2, T.Term>, None{})

def Const.key(+j: U32, A: T.Term, m: Maybe<&2, T.Term>) -> X.Bytes:
  Ky.tag(7, Ky.num(j, Ky.Term.key(A, Ky.Term.key(Maybe.default(&2, T.Term, m, T.Nul{}), Nil{}))))

def Term.typed_opt(m: Maybe<&2, T.Term>, A: T.Term) -> Maybe<&2, T.Term>:
  match m:
    case Some{x}:
      Some{T.At{x, A}}
    case None{}:
      None{}

def Const.or(m: Maybe<&2, U32>, no: Unit -> S.C(U32)) -> S.C(U32):
  match m:
    case Some{c}:
      S.C.pure(U32, c)
    case None{}:
      no(Unit{})

# the opaque constant for the ~ parameter h of k, at the place j and of the type B. a: the argument there of the
# instance that k takes its models from, if it takes them from one
def Const.of(+k: U32, h: U32, j: U32, B: T.Term, a: Maybe<&2, T.Term>) -> S.C(U32):
  do S.C<U32>:
    A : T.Term <- S.C.lower(B, 0)
    +A : T.Term = A
    a : Maybe<&2, T.Term> <- Term.lower_opt(a)
    +a : Maybe<&2, T.Term> = a
    +key : U32 <- S.C.key(Const.key(j, A, a))
    m : S.Em <- I.Em.get
    Const.or(Em.const(m, key), u => do S.C<U32>:
      t : X.Bytes <- S.C.text(k)
      b : X.Bytes <- S.C.text(h)
      +c : U32 <- Const.name(H.Fuel, X.Bytes.cat(t, X.Bytes.cat(X.Bytes.of("~"), b)))
      m : Maybe<&2, T.Term> <- M.Maybe.else(Term.typed_opt(a, A), u => M.Model.find(A))
      v : Maybe<&2, T.Term> <- Term.lower_opt(m)
      S.C.put_tld(c, T.Def{0n, 0n, Nil{}, A, None{}, False{}, False{}, True{}, 4294967295, v})
      m : S.Em <- I.Em.get
      I.Em.set(Em.with_const(m, key, c))
      return c)

def Arg.at(xs: T.Term, j: Nat) -> Maybe<&2, T.Term>:
  match xs j:
    case T.Arg{x, _} 0n:
      Some{x}
    case T.Arg{_, r} 1n+j:
      Arg.at(r, j)
    case _ _:
      None{}

# as: the ~ arguments of the instance that k takes its models from
def Root.go(n: Nat, j: Rj, +k: U32, +d: Maybe<&2, T.Tld>, +as: Maybe<&2, T.Term>) -> S.C(Rr):
  match n j:
    case 0n _:
      S.C.out(Rr, "fewer parameters")
    case 1n+p Rj.param{A, cs, ks, l, g}:
      S.C.bind(Maybe<&2, S.Fun>, Rr, S.C.fun(A), f => Root.go(p, Rj.at{f, cs, ks, l, g}, k, d, as))
    # no ~ parameter is left
    case 1n+_ Rj.at{_, +cs, Nil{}, _, +g}:
      do S.C<Rr>:
        r : P.Res <- Item.try(k, cs)
        o : Kr.Ker <- Whole.leaf(g, P.Res.n(r), cs)
        return Rr{[o], g}
    case 1n++p Rj.at{Some{+f}, +cs, Con{+h, +ks}, +l, +g}:
      do S.C<Rr>:
        A : T.Term <- S.C.wnf(S.Fun.dom(f))
        +A : T.Term = A
        fin : Maybe<&2, Finite> <- Finite.of(A)
        +fin : Maybe<&2, Finite> = fin
        S.C.if(Rr, Maybe.is_some(&2, Finite, fin), u => do S.C<Rr>:
          +t : Finite = Maybe.default(&2, Finite, fin, Finite{T.End{}, Nil{}, False{}})
          +w : Whole <- Whole.need(g, Tld.A(d), I.Tld.x(d))
          r : Rr <- Root.go(p, Rj.each{Finite.vs(t), f, cs, ks, U32.add(l, 1), w}, k, d, as)
          B : Kr.Ker <- Emit.ker(Job.term{A, False{}}, Sc.Scope.first)
          return Rr{[Kr.Ker.ann{Finite.match(t, Rr.hs(r), l), Kr.Ker.all{Bk.Quan.Q1{}, l, B, Kr.Unit.type}}], w}, u => do S.C<Rr>:
          +j : Nat = T.Term.len(cs)
          c : U32 <- Const.of(k, h, U32.from_nat(j), S.Fun.dom(f), Arg.at(Maybe.default(&2, T.Term, as, T.End{}), j))
          +c : U32 = c
          Root.go(p, Rj.param{S.Fun.at(f, T.Ref{c}), T.Term.cat(cs, T.Term.args1(T.Ref{c})), ks, l, g}, k, d, as))
    case 1n+_ Rj.at{_, _, _, _, _}:
      S.C.out(Rr, "a template with fewer parameters")
    case 1n+_ Rj.each{T.End{}, _, _, _, _, g}:
      S.C.pure(Rr, Rr{Nil{}, g})
    case 1n++p Rj.each{T.Arg{+v, vs}, +f, +cs, +ks, +l, +g}:
      do S.C<Rr>:
        r : Rr <- Root.go(p, Rj.param{S.Fun.at(f, v), T.Term.cat(cs, T.Term.args1(v)), ks, l, g}, k, d, as)
        s : Rr <- Root.go(p, Rj.each{vs, f, cs, ks, l, g}, k, d, as)
        return Rr{Con{Rr.first(r), Rr.hs(s)}, g}
    case 1n+_ Rj.each{_, _, _, _, _, _}:
      S.C.out(Rr, "a list of values")

def Whole.out_as(g: Whole, h: Kr.Ker, k: U32) -> S.C(Unit):
  match g:
    case Whole.no{}:
      S.C.pure(Unit, Unit{})
    case Whole.out{}:
      do S.C<Unit>:
        n : U32 <- I.Name.fresh_tt(k, Nil{})
        I.Out.def(n, Kr.Unit.type, Kr.Ker.let{Bk.Quan.Q0{}, 1, h, Kr.Unit.value}, False{})
    case Whole.at{o, _}:
      do S.C<Unit>:
        n : U32 <- I.Name.fresh_tt(k, Nil{})
        I.Out.def(n, Kr.Unit.type, Kr.Ker.let{Bk.Quan.Q0{}, 0, o, Kr.Ker.let{Bk.Quan.Q0{}, 1, h, Kr.Unit.value}}, False{})

def Root.tilde(ks: List<&2, U32>, +k: U32, +d: Maybe<&2, T.Tld>, +as: Maybe<&2, T.Term>) -> S.C(Unit):
  match ks:
    case Nil{}:
      S.C.bind(P.Res, Unit, Item.try(k, T.End{}), r => S.C.pure(Unit, Unit{}))
    case Con{h, r}:
      do S.C<Unit>:
        m : S.Em <- I.Em.get
        +m : S.Em = m
        I.Em.set(I.Em.inside(m, S.Item{X.K.none, k, False{}, T.End{}}))
        o : Rr <- Root.go(H.Fuel, Rj.param{Tld.A(d), T.End{}, Con{h, r}, 2, Whole.no{}}, k, d, as)
        +o : Rr = o
        e : S.Em <- I.Em.get
        I.Em.set(I.Em.leave(e, m))
        Whole.out_as(Rr.g(o), Rr.first(o), k)

def Tld.ks(t: Maybe<&2, T.Tld>) -> List<&2, U32>:
  match t:
    case Some{T.Def{_, _, ks, _, _, _, _, _, _, _}}:
      ks
    case _:
      Nil{}

def Tld.is_base(t: Maybe<&2, T.Tld>) -> Bool:
  match t:
    case Some{T.Dat{_, _, _, _, b, _}}:
      b
    case Some{T.Def{_, _, _, _, _, _, _, b, _, _}}:
      b
    case None{}:
      True{}

# The book
# --------

def Em.todo(m: S.Em) -> Qu.Queue<S.Item>:
  match m:
    case S.Em{_, _, _, todo, _, _, _, _, _, _}:
      todo

def Em.with_todo(m: S.Em, todo: Qu.Queue<S.Item>) -> S.Em:
  match m:
    case S.Em{out, nm, seen, _, taken, gs, st, grew, cs, fin}:
      S.Em{out, nm, seen, todo, taken, gs, st, grew, cs, fin}

# m with nothing left to go out
def Em.idle(m: S.Em) -> S.Em:
  Em.with_todo(m, Qu.Queue.empty(~S.Item))

# the solver's answer to the question h about a term o of the type A. All that the two name goes out first (go), since the
# solver knows no other def
def Arg.asks(o: S.C(Kr.Ker), A: T.Term, h: Kr.Ker -> Kr.Ker -> Q.Hd, go: Unit -> S.C(Unit)) -> S.C(Bool):
  do S.C<Bool>:
    e : S.Em <- I.Em.get
    I.Em.set(Em.idle(e))
    X : Kr.Ker <- Emit.ker(Job.term{A, False{}}, Sc.Scope.first)
    o : Kr.Ker <- o
    go(Unit{})
    m : Maybe<&2, Kr.Ker> <- S.C.ask(h(o)(X), Nil{}, 0)
    return Maybe.is_some(&2, Kr.Ker, m)

# the ~ argument x that the source gives to the template k has the type A, or k is refused. Nothing that the look emits stays
def Arg.judge(+x: T.Term, +A: T.Term, k: U32, go: Unit -> S.C(Unit)) -> S.C(Unit):
  do S.C<Unit>:
    old : S.St <- S.C.get
    +old : S.St = old
    ok : Bool <- Arg.asks(Emit.ker(Job.term{T.At{x, A}, False{}}, Sc.Scope.first), A,
      o => X => Q.Hd.fits{Kr.Ker.let{Bk.Quan.Q0{}, 1, Kr.Ker.ann{o, X}, Kr.Unit.value}, Kr.Unit.type, False{}}, go)
    S.C.need(ok, k, "~ arguments of the types of its parameters")
    new : S.St <- S.C.get
    S.C.set(I.St.undo(old, new))

# go: the items that are named go out
def Item.finish(i: S.Item, go: Unit -> S.C(Unit)) -> S.C(Unit):
  match i:
    case S.Item{_, k, _, T.At{x, A}}:
      Arg.judge(x, A, k, go)
    case S.Item{key, k, False{}, cols}:
      S.C.bind(P.Res, Unit, Item.go(1000000n, Job.going{S.Item{key, k, False{}, cols}, True{}}), r => S.C.pure(Unit, Unit{}))
    case S.Item{_, k, True{}, cols}:
      S.C.bind(P.Res, Unit, Emit.go(H.Fuel, Job.item{True{}, k, cols, True{}}, Sc.Scope.first), r => S.C.pure(Unit, Unit{}))

def Todo.if(p: Qu.Pop<S.Item>, f: S.Item -> Qu.Queue<S.Item> -> S.C(Unit)) -> S.C(Unit):
  match p:
    case Qu.Pop.some{i, q}:
      f(i)(q)
    case Qu.Pop.none{}:
      S.C.pure(Unit, Unit{})

# the items that are named go out, the last one first
def Todo.go(n: Nat) -> S.C(Unit):
  match n:
    case 0n:
      S.C.out(Unit, "fewer items")
    case 1n++n:
      do S.C<Unit>:
        m : S.Em <- I.Em.get
        +m : S.Em = m
        Todo.if(Qu.Queue.pop_front(~S.Item, Em.todo(m)), i => q => do S.C<Unit>:
          I.Em.set(Em.with_todo(m, q))
          Item.finish(i, u => Todo.go(n))
          Todo.go(n))

# whether the ~ argument x of a template has the type A where it runs
def Arg.fits(+x: T.Term, +A: T.Term) -> S.C(Bool):
  Arg.asks(S.C.bind(T.Term, Kr.Ker, Sc.C.typed(x, Some{A}), t => Emit.ker(Job.tree{t, Nil{}}, Sc.Scope.first)), A, o => X => Q.Hd.fits{o, X, True{}}, u => Todo.go(H.Fuel))

# whether each of the ~ arguments xs of the template k fits its place in A, with those before it put in
def Insts.fits(xs: T.Term, A: T.Term, +k: U32) -> S.C(Bool):
  match xs:
    case T.Arg{+x, r}:
      do S.C<Bool>:
        +f : S.Fun <- S.C.head(A)
        +B : T.Term = S.Fun.dom(f)
        plain : Bool <- F.Arg.is_plain(x, B, k)
        ok : Bool <- S.C.if(Bool, plain, u => S.C.pure(Bool, True{}), u => Arg.fits(x, B))
        S.C.if(Bool, ok, u => Insts.fits(r, S.Fun.at(f, T.At{x, B}), k), u => S.C.pure(Bool, False{}))
    case _:
      S.C.pure(Bool, True{})

# the first of the instances ins whose arguments all fit. What the look at one emits is gone after it
def Insts.pick(ins: List<&2, T.Term>, +A: T.Term, +k: U32) -> S.C(Maybe<&2, T.Term>):
  match ins:
    case Nil{}:
      S.C.pure(Maybe<&2, T.Term>, None{})
    case Con{+xs, r}:
      do S.C<Maybe<&2, T.Term>>:
        old : S.St <- S.C.get
        ok : Bool <- S.C.catch(Bool, Insts.fits(xs, A, k), x => S.C.pure(Bool, False{}))
        new : S.St <- S.C.get
        S.C.set(I.St.undo(old, new))
        S.C.if(Maybe<&2, T.Term>, ok, u => S.C.pure(Maybe<&2, T.Term>, Some{xs}), u => Insts.pick(r, A, k))

# the declaration k goes out, with the models of the instance as, and so do the constants of a template
def Root.with(+k: U32, +d: Maybe<&2, T.Tld>, as: Maybe<&2, T.Term>) -> S.C(Unit):
  do S.C<Unit>:
    S.C.set_heap(H.Heap.first)
    Root.tilde(Tld.ks(d), k, d, as)
    S.C.if(Unit, List.is_empty(&2, U32, Tld.ks(d)), u => S.C.pure(Unit, Unit{}), u => Todo.go(H.Fuel))

# the declaration k of the program, whose place is i: it goes out at its last place
def Root.emit(+k: U32, i: U32, fs: F.Firsts) -> S.C(Unit):
  do S.C<Unit>:
    d : Maybe<&2, T.Tld> <- S.C.tld(k)
    +d : Maybe<&2, T.Tld> = d
    S.C.if(Unit, Bool.or(Tld.is_base(d), U32.is_ne(I.Tld.place(d), i)), u => S.C.pure(Unit, Unit{}), u => do S.C<Unit>:
      as : Maybe<&2, T.Term> <- Insts.pick(F.Firsts.of(fs, k), Tld.A(d), k)
      Root.with(k, d, as))

# the declarations ks go out. i: the place of the first one
def Roots.go(ks: List<&2, U32>, +i: U32, +fs: F.Firsts) -> S.C(Unit):
  match ks:
    case Nil{}:
      S.C.pure(Unit, Unit{})
    case Con{k, r}:
      do S.C<Unit>:
        Root.emit(k, i, fs)
        Roots.go(r, U32.add(i, 1), fs)

def Keys.any(ks: List<&2, U32>, +nm: Tr.Tree<Maybe<&2, U32>>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{k, r}:
      Bool.or(Maybe.is_some(&2, U32, Tr.Tree.get(~U32, nm, k)), Keys.any(r, nm))

# whether the groups that were found make this pass stale
def Em.is_stale(m: S.Em, keys: List<&2, U32>) -> Bool:
  match m:
    case S.Em{_, nm, _, _, _, _, _, grew, _, _}:
      Bool.or(grew, Keys.any(keys, nm))

def Em.members(m: S.Em) -> List<&2, U32>:
  match m:
    case S.Em{_, _, _, _, _, gs, _, _, _, _}:
      Tr.Tree.keys(~S.Group, gs)

def Em.again(m: S.Em, old: S.Em) -> S.Em:
  match m old:
    case S.Em{_, _, _, _, _, gs, _, _, _, _} S.Em{out, nm, seen, todo, taken, _, st, grew, cs, fin}:
      S.Em{out, nm, seen, todo, taken, gs, st, grew, cs, fin}

def Em.out(m: S.Em) -> List<&2, Pk.Def>:
  match m:
    case S.Em{out, _, _, _, _, _, _, _, _, _}:
      out

# passes over the book, until no pass finds a new group. old: the state before each of them
def Passes.go(n: Nat, +ks: List<&2, U32>, +fs: F.Firsts, +old: S.St) -> S.C(List<&2, Pk.Def>):
  match n:
    case 0n:
      S.C.out(List<&2, Pk.Def>, "fewer groups")
    case 1n+n:
      do S.C<List<&2, Pk.Def>>:
        +g0 : List<&2, U32> = Em.members(S.St.em(old))
        S.C.set(old)
        M.Models.show(False{})
        Roots.go(ks, 0, fs)
        Todo.go(H.Fuel)
        m : S.Em <- I.Em.get
        +m : S.Em = m
        +g1 : List<&2, U32> = Em.members(m)
        S.C.if(List<&2, Pk.Def>, Em.is_stale(m, Bool.pick(List<&2, U32>, Nat.is_gt(List.length(&2, U32, g1), List.length(&2, U32, g0)), g1, Nil{})),
          u => Passes.go(n, ks, fs, S.St.with_em(old, Em.again(m, S.St.em(old)))), u => S.C.pure(List<&2, Pk.Def>, Em.out(m)))

# the packed defs of the kernel's book for a book of the source, the last one first
def Book.emit_packed() -> S.C(List<&2, Pk.Def>):
  do S.C<List<&2, Pk.Def>>:
    b : T.Book <- S.C.book
    +b : T.Book = b
    fs : F.Firsts <- F.Firsts.of_book(b)
    s : S.St <- S.C.get
    ds : List<&2, Pk.Def> <- Passes.go(1000000n, T.Book.names(b), fs, s)
    said : Bool <- S.C.said
    S.C.if(Unit, said, u => do S.C<Unit>:
      S.C.ses(q => Q.Ses.drop_defs(q))
      S.C.step(s0 => S.St.clean(s0)),
      u => do S.C<Unit>:
        S.C.ses(_ => Q.Ses.first)
        S.C.step(s0 => S.St.only_names(s0)))
    return ds

# the defs of the kernel's book for a book of the source, the last one first
def Book.emit() -> S.C(List<&2, Kr.Def>):
  S.C.bind(List<&2, Pk.Def>, List<&2, Kr.Def>, Book.emit_packed(), ds => S.C.pure(List<&2, Kr.Def>, Pk.Defs.unpack(ds)))
