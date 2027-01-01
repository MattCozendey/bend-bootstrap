import Base
import ../../Book/impl.bend as Bk
import ../Term/impl.bend as T
import ../Term/lit.bend as L
import ./heap.bend as H

# Weak head normal forms
# ======================
#
# term_wnf of bend/bend2/bend.ts, with its stack as data. A call of a def whose match is stuck gives back the
# call, not the body: so the machine keeps the call that it is in (Fold).

# rigid: no def unfolds. now: the event that is checked: a def's body shows only after its own event. model: a
# def with no body has the one of its model
type View is Data:
  View{bk: T.Book, rigid: Bool, now: U32, model: Bool}

def Body.or(v: Maybe<&2, T.Term>, u: Maybe<&2, T.Term>) -> Maybe<&2, T.Term>:
  match v:
    case None{}:
      u
    case Some{t}:
      Some{t}

def Tld.shown(on: Bool, v: Maybe<&2, T.Term>) -> Maybe<&2, T.Term>:
  match on:
    case True{}:
      v
    case False{}:
      None{}

# the body of a def, when it shows
def View.body(w: View, t: T.Tld) -> Maybe<&2, T.Term>:
  match w t:
    case View{_, _, now, model} T.Def{_, _, _, _, v, _, _, _, at, m}:
      Body.or(Tld.shown(U32.is_lt(at, now), v), Tld.shown(model, m))
    case _ _:
      None{}

def View.tld(w: View, k: U32) -> Maybe<&2, T.Tld>:
  match w:
    case View{_, True{}, _, _}:
      None{}
    case View{bk, False{}, _, _}:
      T.Book.tld(bk, k)

# The call that the machine is in
# -------------------------------

# a constructor whose fields the call did not get yet: how many are missing, and those that it has, the last
# one first
type Open is Data:
  Open{k: U32, n: Nat, xs: T.Term}

# t: the def with its arguments; os: open constructors, the inner one first; n: the arguments that are missing
type Fold is Data:
  Fold.no{}
  Fold{t: T.Term, os: List<&2, Open>, n: Nat}

def Fold.push(os: List<&2, Open>, t: T.Term, x: T.Term, n: Nat) -> Fold:
  match os:
    case Nil{}:
      Fold{T.Ap{t, x}, Nil{}, n}
    case Con{Open{k, 1n+1n+m, xs}, r}:
      Fold{t, Con{Open{k, 1n+m, T.Arg{x, xs}}, r}, n}
    case Con{Open{k, _, xs}, r}:
      Fold.push(r, t, T.Ctr{k, T.Term.rev(T.Arg{x, xs}, T.End{})}, n)

# the call with its next argument, or its next field
def Fold.next(l: Fold, x: T.Term) -> Fold:
  match l:
    case Fold{t, os, 1n+n}:
      Fold.push(os, t, x, n)
    case _:
      Fold.no{}

# the same, when nothing else is missing
def Fold.last(l: Fold, x: T.Term) -> Fold:
  match l:
    case Fold{t, os, _}:
      Fold.push(os, t, x, 0n)
    case Fold.no{}:
      Fold.no{}

# what is missing when m fields come in the place of one of n arguments. Past the last argument, a call that
# matches on goes on for good
def Fold.count(n: Nat, m: Nat) -> Nat:
  match n m:
    case 1n+n m:
      Nat.add(m, n)
    case 0n 1n+m:
      m
    case 0n 0n:
      1000000000n

# the next argument is the constructor k with m fields, which come next
def Fold.open(l: Fold, k: U32, m: Nat) -> Fold:
  match l m:
    case Fold{t, os, n} 0n:
      Fold.push(os, t, T.Ctr{k, T.End{}}, Fold.count(n, 0n))
    case Fold{t, os, n} 1n++m:
      Fold{t, Con{Open{k, 1n+m, T.End{}}, os}, Fold.count(n, 1n+m)}
    case Fold.no{} _:
      Fold.no{}

# Cells
# -----

def Hv.heap(r: H.Hv) -> H.Heap:
  match r:
    case H.Hv{h, _}:
      h

def Hv.term(r: H.Hv) -> T.Term:
  match r:
    case H.Hv{_, t}:
      t

def Hv.arg(x: T.Term, r: H.Hv) -> H.Hv:
  match r:
    case H.Hv{h, xs}:
      H.Hv{h, T.Arg{x, xs}}

# the terms xs as cells
def Terms.share(xs: T.Term, +h: H.Heap) -> H.Hv:
  match xs:
    case T.Arg{x, r}:
      +y = H.Heap.share(h, x)
      Hv.arg(Hv.term(y), Terms.share(r, Hv.heap(y)))
    case _:
      H.Hv{h, T.End{}}

# the environment e with the values of the lets bs, as cells
def Lets.share(bs: T.Term, e: T.Term, +h: H.Heap) -> H.Hv:
  match bs:
    case T.Bind{_, i, v, r}:
      +y = H.Heap.share(h, v)
      Lets.share(r, T.Env.bind(i, Hv.term(y), e), Hv.heap(y))
    case _:
      H.Hv{h, e}

def Parts.set(t: T.Term, xs: T.Term) -> T.Term:
  match t xs:
    case T.Ctr{k, _} xs:
      T.Ctr{k, xs}
    case T.Adt{k, _, r} xs:
      T.Adt{k, xs, r}
    case T.All{q, i, _, e, B} T.Arg{A, _}:
      T.All{q, i, A, e, B}
    case T.Mat{k, _, _} T.Arg{h, T.Arg{m, _}}:
      T.Mat{k, h, m}
    case T.Eql{_, _, _} T.Arg{a, T.Arg{b, T.Arg{X, _}}}:
      T.Eql{a, b, X}
    case T.Min{_, _} T.Arg{a, T.Arg{b, _}}:
      T.Min{a, b}
    case T.Typ{_} T.Arg{g, _}:
      T.Typ{g}
    case t _:
      t

def Parts.of(t: T.Term) -> T.Term:
  match t:
    case T.Ctr{_, xs}:
      xs
    case T.Adt{_, xs, _}:
      xs
    case T.All{_, _, A, _, _}:
      T.Term.args1(A)
    case T.Mat{_, h, m}:
      T.Term.args2(h, m)
    case T.Eql{a, b, X}:
      T.Arg{a, T.Term.args2(b, X)}
    case T.Min{a, b}:
      T.Term.args2(a, b)
    case T.Typ{g}:
      T.Term.args1(g)
    case _:
      T.End{}

# the value t with its parts as cells
def Term.shared(+t: T.Term, h: H.Heap) -> H.Hv:
  +r = Terms.share(Parts.of(t), h)
  H.Hv{Hv.heap(r), Parts.set(t, Hv.term(r))}

def Term.type_of(t: T.Term) -> Maybe<&2, T.Term>:
  match t:
    case T.Ann{_, X}:
      Some{X}
    case T.At{_, X}:
      Some{X}
    case _:
      None{}

# the cell a has the value t, whose written type was X
def Cell.fill(+h: H.Heap, a: U32, t: T.Term, X: Maybe<&2, T.Term>) -> H.Heap:
  match X:
    case None{}:
      H.Heap.put(h, a, H.Rdy{t})
    case Some{X}:
      +r = H.Heap.share(h, X)
      H.Heap.put(Hv.heap(r), a, H.Rdy{T.At{t, Hv.term(r)}})

# The machine
# -----------

# what waits for the value of a term, and what waits after it
type Wait is Data:
  Wait.none{}
  # x is its argument
  Wait.app{x: T.Term, r: Wait}
  # it is what the match t looks at, e; l: the call that the match is in
  Wait.mat{t: T.Term, e: T.Term, l: Fold, r: Wait}
  # it goes to the cell a, whose term has the type X
  Wait.var{a: U32, X: Maybe<&2, T.Term>, r: Wait}
  # it is the first, or the second, side of a <&>
  Wait.mna{b: T.Term, r: Wait}
  Wait.mnb{a: T.Term, r: Wait}
  # it is the evidence of the rewrite t of the body f
  Wait.rwt{t: T.Term, f: T.Term, l: Fold, r: Wait}

type Job is Data:
  # find the form of t; l: the call that t is the body of
  Job.go{t: T.Term, l: Fold}
  # t with the values of e. lam: they bring a λ to the head of the call t
  Job.call{lam: Bool, e: T.Term, t: T.Term}
  Job.cell{a: U32, c: Maybe<&2, H.Cell>, frozen: Bool}
  Job.ref{k: U32, d: Maybe<&2, T.Tld>}
  # the def k with n parameters and the body v. ok: as many arguments wait
  Job.def{k: U32, n: Nat, v: Maybe<&2, T.Term>, ok: Bool}
  # t has its form
  Job.back{t: T.Term}
  # the call l is stuck
  Job.fold{l: Fold}
  # the arm of m for the constructor k with the fields xs. t: what stands when there is none
  Job.arm{m: T.Term, k: U32, xs: T.Term, l: Fold, t: T.Term, e: T.Term}
  Job.hit{hit: Bool, a: T.Term, m: T.Term, k: U32, xs: T.Term, l: Fold, t: T.Term, e: T.Term}
  Job.stuck{t: T.Term, e: T.Term, l: Fold}

def Wait.has_apps(n: Nat, r: Wait) -> Bool:
  match n r:
    case 0n _:
      True{}
    case 1n+p Wait.app{_, r}:
      Wait.has_apps(p, r)
    case _ _:
      False{}

def Wait.apps(xs: T.Term, r: Wait) -> Wait:
  match xs:
    case T.Arg{x, xs}:
      Wait.app{x, Wait.apps(xs, r)}
    case _:
      r

def Term.is_lam(t: T.Term) -> Bool:
  match t:
    case T.Lam{_, _, _, _}:
      True{}
    case _:
      False{}

# whether e has a λ for the variable at the head of f
def Head.is_lam(f: T.Term, +e: T.Term, +h: H.Heap) -> Bool:
  match f:
    case T.Ap{f, _}:
      Head.is_lam(f, e, h)
    case T.Var{i}:
      Term.is_lam(H.Term.seen(h, T.Env.look(e, i)))
    case T.Ref{_}:
      False{}
    case f:
      Term.is_lam(H.Term.seen(h, T.Env.sus(e, f)))

def Wnf.go(n: Nat, j: Job, r: Wait, +w: View, +h: H.Heap) -> H.Hv:
  match n j r:
    case 0n _ _:
      H.Hv{h, T.Hol{}}

    # Down
    # ----
    case 1n+p Job.go{T.Ap{f, x}, _} r:
      +y = H.Heap.share(h, x)
      Wnf.go(p, Job.go{f, Fold.no{}}, Wait.app{Hv.term(y), r}, w, Hv.heap(y))
    case 1n+p Job.go{T.Sus{+e, T.Ap{+f, x}}, _} r:
      Wnf.go(p, Job.call{Head.is_lam(f, e, h), e, T.Ap{f, x}}, r, w, h)
    case 1n+p Job.go{T.Sus{+e, T.Var{i}}, l} r:
      Wnf.go(p, Job.go{T.Env.look(e, i), l}, r, w, h)
    case 1n+p Job.go{T.Sus{+e, T.Sus{d, u}}, l} r:
      Wnf.go(p, Job.go{T.Sus{T.Env.over(e, d), u}, l}, r, w, h)
    case 1n+p Job.go{T.Sus{+e, T.Adr{a}}, l} r:
      Wnf.go(p, Job.go{T.Term.with(e, H.Heap.term(h, a)), l}, r, w, h)
    case 1n+p Job.go{T.Sus{e, t}, l} r:
      Wnf.go(p, Job.go{T.Term.push(e, t), l}, r, w, h)
    case 1n+p Job.go{T.Adr{+a}, _} r:
      Wnf.go(p, Job.cell{a, H.Heap.cell(h, a), H.Heap.is_frozen(h, a)}, r, w, h)
    case 1n+p Job.go{T.Lvr{_, v}, _} r:
      Wnf.go(p, Job.go{v, Fold.no{}}, r, w, h)
    case 1n+p Job.go{T.Ann{x, _}, l} r:
      Wnf.go(p, Job.go{x, l}, r, w, h)
    case 1n+p Job.go{T.At{x, _}, l} r:
      Wnf.go(p, Job.go{x, l}, r, w, h)
    case 1n+p Job.go{T.Min{a, b}, _} r:
      Wnf.go(p, Job.go{a, Fold.no{}}, Wait.mna{b, r}, w, h)
    case 1n+p Job.go{T.Let{bs, e, f}, l} r:
      +y = Lets.share(bs, e, h)
      Wnf.go(p, Job.go{T.Term.with(Hv.term(y), f), l}, r, w, Hv.heap(y))
    case 1n+p Job.go{T.Lam{_, i, e, f}, l} Wait.app{+x, r}:
      Wnf.go(p, Job.go{T.Term.at(i, x, e, f), Fold.next(l, x)}, r, w, h)
    case 1n+p Job.go{T.Mat{k, a, m}, l} Wait.app{+x, r}:
      Wnf.go(p, Job.go{x, Fold.no{}}, Wait.mat{T.Mat{k, a, m}, x, l, r}, w, h)
    case 1n+p Job.go{T.Efq{}, Fold{t, os, 1n+m}} Wait.app{x, r}:
      Wnf.go(p, Job.fold{Fold{t, os, 1n+m}}, Wait.app{x, r}, w, h)
    case 1n+p Job.go{T.Rwt{+e, P, +f}, l} r:
      Wnf.go(p, Job.go{e, Fold.no{}}, Wait.rwt{T.Rwt{e, P, f}, f, l, r}, w, h)
    case 1n+p Job.go{T.Ref{+k}, _} r:
      Wnf.go(p, Job.ref{k, View.tld(w, k)}, r, w, h)
    case 1n+p Job.go{t, _} r:
      Wnf.go(p, Job.back{t}, r, w, h)

    case 1n+p Job.call{True{}, e, t} r:
      Wnf.go(p, Job.go{H.Term.seen(h, T.Sus{e, t}), Fold.no{}}, r, w, h)
    case 1n+p Job.call{False{}, +e, T.Ap{f, x}} r:
      +y = H.Heap.share(h, T.Env.sus(e, x))
      Wnf.go(p, Job.call{False{}, e, f}, Wait.app{Hv.term(y), r}, w, Hv.heap(y))
    case 1n+p Job.call{False{}, e, t} r:
      Wnf.go(p, Job.go{T.Env.sus(e, t), Fold.no{}}, r, w, h)
    case 1n+p Job.cell{_, None{}, _} r:
      Wnf.go(p, Job.back{T.Hol{}}, r, w, h)
    case 1n+p Job.cell{_, Some{H.Rdy{t}}, _} r:
      Wnf.go(p, Job.go{t, Fold.no{}}, r, w, h)
    case 1n+p Job.cell{_, Some{H.Raw{t}}, True{}} r:
      Wnf.go(p, Job.go{t, Fold.no{}}, r, w, h)
    case 1n+p Job.cell{a, Some{H.Raw{t}}, False{}} r:
      +u = H.Term.seen(h, t)
      Wnf.go(p, Job.go{u, Fold.no{}}, Wait.var{a, Term.type_of(u), r}, w, h)
    case 1n+p Job.ref{k, Some{T.Dat{0n, _, _, _, _, _}}} r:
      Wnf.go(p, Job.back{T.Adt{k, T.End{}, Nil{}}}, r, w, h)
    case 1n+p Job.ref{k, Some{T.Def{+m, x, ks, X, v, u, f, b, at, d}}} +r:
      Wnf.go(p, Job.def{k, m, View.body(w, T.Def{m, x, ks, X, v, u, f, b, at, d}), Wait.has_apps(m, r)}, r, w, h)
    case 1n+p Job.ref{k, _} r:
      Wnf.go(p, Job.back{T.Ref{k}}, r, w, h)
    case 1n+p Job.def{k, m, Some{v}, True{}} r:
      Wnf.go(p, Job.go{v, Fold{T.Ref{k}, Nil{}, m}}, r, w, h)
    case 1n+p Job.def{k, _, _, _} r:
      Wnf.go(p, Job.back{T.Ref{k}}, r, w, h)

    # Up
    # --
    case 1n+_ Job.back{t} Wait.none{}:
      H.Hv{h, t}
    case 1n+p Job.back{t} Wait.app{x, r}:
      Wnf.go(p, Job.back{H.Term.apply.of(t, x)}, r, w, h)
    case 1n+p Job.back{t} Wait.var{a, X, r}:
      +y = Term.shared(t, h)
      +u = Hv.term(y)
      Wnf.go(p, Job.go{u, Fold.no{}}, r, w, Cell.fill(Hv.heap(y), a, u, X))
    case 1n+p Job.back{T.Qan{Bk.Quan.Q2{}}} Wait.mna{b, r}:
      Wnf.go(p, Job.go{b, Fold.no{}}, r, w, h)
    case 1n+p Job.back{T.Qan{Bk.Quan.Q0{}}} Wait.mna{_, r}:
      Wnf.go(p, Job.back{T.Qan{Bk.Quan.Q0{}}}, r, w, h)
    case 1n+p Job.back{t} Wait.mna{b, r}:
      Wnf.go(p, Job.go{b, Fold.no{}}, Wait.mnb{t, r}, w, h)
    case 1n+p Job.back{T.Qan{Bk.Quan.Q2{}}} Wait.mnb{a, r}:
      Wnf.go(p, Job.back{a}, r, w, h)
    case 1n+p Job.back{T.Qan{Bk.Quan.Q0{}}} Wait.mnb{_, r}:
      Wnf.go(p, Job.back{T.Qan{Bk.Quan.Q0{}}}, r, w, h)
    case 1n+p Job.back{T.Qan{Bk.Quan.Q1{}}} Wait.mnb{T.Qan{_}, r}:
      Wnf.go(p, Job.back{T.Qan{Bk.Quan.Q1{}}}, r, w, h)
    case 1n+p Job.back{t} Wait.mnb{a, r}:
      Wnf.go(p, Job.back{T.Min{a, t}}, r, w, h)
    case 1n+p Job.back{T.Rfl{}} Wait.rwt{_, f, l, r}:
      Wnf.go(p, Job.go{f, l}, r, w, h)
    case 1n+p Job.back{_} Wait.rwt{t, _, _, r}:
      Wnf.go(p, Job.back{t}, r, w, h)
    case 1n+p Job.back{T.Ctr{k, xs}} Wait.mat{+t, e, l, r}:
      Wnf.go(p, Job.arm{t, k, xs, l, t, e}, r, w, h)
    case 1n+p Job.back{T.Num{v}} Wait.mat{t, e, l, r}:
      Wnf.go(p, Job.back{L.Lit.step(T.Num{v})}, Wait.mat{t, e, l, r}, w, h)
    case 1n+p Job.back{T.Wrd{k, v}} Wait.mat{t, e, l, r}:
      Wnf.go(p, Job.back{L.Lit.step(T.Wrd{k, v})}, Wait.mat{t, e, l, r}, w, h)
    case 1n+p Job.back{T.Str{cs}} Wait.mat{t, e, l, r}:
      Wnf.go(p, Job.back{L.Lit.step(T.Str{cs})}, Wait.mat{t, e, l, r}, w, h)
    case 1n+p Job.back{_} Wait.mat{t, e, l, r}:
      Wnf.go(p, Job.stuck{t, e, l}, r, w, h)
    case 1n+p Job.stuck{t, e, Fold.no{}} r:
      Wnf.go(p, Job.back{T.Ap{t, e}}, r, w, h)
    case 1n+p Job.stuck{_, e, l} r:
      Wnf.go(p, Job.fold{Fold.last(l, e)}, r, w, h)
    case 1n+p Job.fold{Fold{t, Nil{}, _}} r:
      Wnf.go(p, Job.back{t}, r, w, h)
    case 1n+p Job.fold{l} Wait.app{x, r}:
      Wnf.go(p, Job.fold{Fold.last(l, x)}, r, w, h)
    case 1n+p Job.fold{_} r:
      Wnf.go(p, Job.back{T.Hol{}}, r, w, h)

    # Arms
    # ----
    case 1n+p Job.arm{T.Ann{m, _}, k, xs, l, t, e} r:
      Wnf.go(p, Job.arm{m, k, xs, l, t, e}, r, w, h)
    case 1n+p Job.arm{T.At{m, _}, k, xs, l, t, e} r:
      Wnf.go(p, Job.arm{m, k, xs, l, t, e}, r, w, h)
    case 1n+p Job.arm{T.Mat{j, a, m}, +k, xs, l, t, e} r:
      Wnf.go(p, Job.hit{U32.is_eq(j, k), a, m, k, xs, l, t, e}, r, w, h)
    case 1n+p Job.arm{T.Efq{}, _, _, l, t, e} r:
      Wnf.go(p, Job.stuck{t, e, l}, r, w, h)
    case 1n+p Job.arm{T.Sus{d, m}, k, xs, l, t, e} r:
      Wnf.go(p, Job.arm{H.Term.seen(h, T.Sus{d, m}), k, xs, l, t, e}, r, w, h)
    case 1n+p Job.arm{m, k, xs, l, _, _} r:
      Wnf.go(p, Job.go{m, l}, Wait.app{T.Ctr{k, xs}, r}, w, h)
    case 1n+p Job.hit{True{}, a, _, k, +xs, l, _, _} r:
      +y = Terms.share(xs, h)
      Wnf.go(p, Job.go{a, Fold.open(l, k, T.Term.len(xs))}, Wait.apps(Hv.term(y), r), w, Hv.heap(y))
    case 1n+p Job.hit{False{}, _, m, k, xs, l, t, e} r:
      Wnf.go(p, Job.arm{m, k, xs, l, t, e}, r, w, h)

# the weak head normal form of t
def Term.wnf(w: View, h: H.Heap, t: T.Term) -> H.Hv:
  Wnf.go(H.Fuel, Job.go{t, Fold.no{}}, Wait.none{}, w, h)
