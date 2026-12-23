import Base
import ../../Book/impl.bend as Bk
import ./impl.bend as T
import ./subst.bend as S
import ./machine.bend as M

# Quote
# =====
#
# The term of a value, under l binders: a variable of the l-th binder from the outside is
# the index that it has there, and a term that nothing has read comes back as it is, with
# the terms of its values put in. Nothing is reduced.

# Types
# -----

# what is left to give: the term of a value, or the terms of some values
type Job is Data:
  Job.val{v: M.Val}
  Job.vals{vs: List<&2, M.Val>}
  Job.args{xs: List<&2, M.Arg>}

type Out is Data:
  Out.tm{t: T.Tm}
  Out.tms{ts: List<&2, T.Tm>}
  # the fuel ended, or a value was where the fuel ended
  Out.stop{}

# Parts
# -----

def Out.cons(head: Out, tail: Out) -> Out:
  match head tail:
    case Out.tm{t} Out.tms{ts}:
      Out.tms{Con{t, ts}}
    case _ _:
      Out.stop{}

# the head on the arguments xs, whose terms are ts
def Tm.spine(xs: List<&2, M.Arg>, ts: List<&2, T.Tm>, head: T.Tm) -> T.Tm:
  match xs ts:
    case Con{M.Arg{q, _}, xt} Con{t, tt}:
      Tm.spine(xt, tt, T.Tm.App{q, head, t})
    case _ _:
      head

def Out.spine(head: Out, xs: List<&2, M.Arg>, ts: Out) -> Out:
  match head ts:
    case Out.tm{h} Out.tms{args}:
      Out.tm{Tm.spine(xs, args, h)}
    case _ _:
      Out.stop{}

# a term t under d binders, with the terms of its values put in
def Out.subst(t: T.Tm, env: Out, d: Nat) -> Out:
  match env:
    case Out.tms{ts}:
      Out.tm{S.Tm.subst(t, ts, d)}
    case _:
      Out.stop{}

def Out.lam(q: Bk.Quan, body: Out) -> Out:
  match body:
    case Out.tm{f}:
      Out.tm{T.Tm.Lam{q, f}}
    case _:
      Out.stop{}

def Out.prj(body: Out) -> Out:
  match body:
    case Out.tm{h}:
      Out.tm{T.Tm.Prj{h}}
    case _:
      Out.stop{}

def Out.mat(k: T.Label, h: Out, m: Out) -> Out:
  match h m:
    case Out.tm{x} Out.tm{y}:
      Out.tm{T.Tm.Mat{k, x, y}}
    case _ _:
      Out.stop{}

def Out.typ(q: Out) -> Out:
  match q:
    case Out.tm{x}:
      Out.tm{T.Tm.Typ{x}}
    case _:
      Out.stop{}

def Out.min(a: Out, b: Out) -> Out:
  match a b:
    case Out.tm{x} Out.tm{y}:
      Out.tm{T.Tm.Min{x, y}}
    case _ _:
      Out.stop{}

def Out.all(q: Bk.Quan, A: Out, B: Out) -> Out:
  match A B:
    case Out.tm{x} Out.tm{y}:
      Out.tm{T.Tm.All{q, x, y}}
    case _ _:
      Out.stop{}

def Out.sig(q: Bk.Quan, A: Out, B: Out) -> Out:
  match A B:
    case Out.tm{x} Out.tm{y}:
      Out.tm{T.Tm.Sig{q, x, y}}
    case _ _:
      Out.stop{}

def Out.tup(q: Bk.Quan, a: Out, b: Out) -> Out:
  match a b:
    case Out.tm{x} Out.tm{y}:
      Out.tm{T.Tm.Tup{q, x, y}}
    case _ _:
      Out.stop{}

def Out.eql(a: Out, b: Out, A: Out) -> Out:
  match a b A:
    case Out.tm{x} Out.tm{y} Out.tm{z}:
      Out.tm{T.Tm.Eql{x, y, z}}
    case _ _ _:
      Out.stop{}

def Out.rwt(e: Out, P: Out, f: Out) -> Out:
  match e P f:
    case Out.tm{x} Out.tm{y} Out.tm{z}:
      Out.tm{T.Tm.Rwt{x, y, z}}
    case _ _ _:
      Out.stop{}

# The walk
# --------

# the term of a value, or the terms of some values, under l binders, at a depth of at most n
def Quote.go(n: Nat, +l: Nat, job: Job) -> Out:
  match n job:
    case 0n _:
      Out.stop{}
    case 1n+_ Job.vals{Nil{}}:
      Out.tms{Nil{}}
    case 1n++p Job.vals{Con{v, rest}}:
      Out.cons(Quote.go(p, l, Job.val{v}), Quote.go(p, l, Job.vals{rest}))
    case 1n+_ Job.args{Nil{}}:
      Out.tms{Nil{}}
    case 1n++p Job.args{Con{M.Arg{_, x}, rest}}:
      Out.cons(Quote.go(p, l, Job.val{x}), Quote.go(p, l, Job.args{rest}))
    case 1n++p Job.val{M.Val.Rigid{M.Head.Var{i}, sp}}:
      +xs = M.Args.of(sp, Nil{})
      Out.spine(Out.tm{T.Tm.Var{Nat.sub(Nat.sub(l, 1n), i)}}, xs, Quote.go(p, l, Job.args{xs}))
    case 1n++p Job.val{M.Val.Rigid{M.Head.Def{d}, sp}}:
      +xs = M.Args.of(sp, Nil{})
      Out.spine(Out.tm{T.Tm.Ref{d}}, xs, Quote.go(p, l, Job.args{xs}))
    case 1n++p Job.val{M.Val.Rigid{M.Head.Out{k}, sp}}:
      +xs = M.Args.of(sp, Nil{})
      Out.spine(Out.tm{T.Tm.Out{k}}, xs, Quote.go(p, l, Job.args{xs}))
    case 1n++p Job.val{M.Val.Rigid{M.Head.Cut{f}, sp}}:
      +xs = M.Args.of(sp, Nil{})
      Out.spine(Quote.go(p, l, Job.val{f}), xs, Quote.go(p, l, Job.args{xs}))
    case 1n++p Job.val{M.Val.Rigid{M.Head.Rwt{e, P, f, +env}, sp}}:
      +xs = M.Args.of(sp, Nil{})
      +ts = Quote.go(p, l, Job.vals{env})
      Out.spine(
        Out.rwt(Quote.go(p, l, Job.val{e}), Out.subst(P, ts, 2n), Out.subst(f, ts, 0n)),
        xs,
        Quote.go(p, l, Job.args{xs})
      )
    case 1n+p Job.val{M.Val.Lam{q, f, env}}:
      Out.lam(q, Out.subst(f, Quote.go(p, l, Job.vals{env}), 1n))
    case 1n+p Job.val{M.Val.Prj{h, env}}:
      Out.prj(Out.subst(h, Quote.go(p, l, Job.vals{env}), 0n))
    case 1n+p Job.val{M.Val.Mat{k, h, m, env}}:
      +ts = Quote.go(p, l, Job.vals{env})
      Out.mat(k, Out.subst(h, ts, 0n), Out.subst(m, ts, 0n))
    case 1n+_ Job.val{M.Val.Efq{}}:
      Out.tm{T.Tm.Efq{}}
    case 1n+p Job.val{M.Val.Typ{q}}:
      Out.typ(Quote.go(p, l, Job.val{q}))
    case 1n++p Job.val{M.Val.Min{a, b}}:
      Out.min(Quote.go(p, l, Job.val{a}), Quote.go(p, l, Job.val{b}))
    case 1n++p Job.val{M.Val.All{q, A, B, env}}:
      Out.all(q, Quote.go(p, l, Job.val{A}), Out.subst(B, Quote.go(p, l, Job.vals{env}), 1n))
    case 1n++p Job.val{M.Val.Sig{q, A, B, env}}:
      Out.sig(q, Quote.go(p, l, Job.val{A}), Out.subst(B, Quote.go(p, l, Job.vals{env}), 1n))
    case 1n++p Job.val{M.Val.Tup{q, a, b}}:
      Out.tup(q, Quote.go(p, l, Job.val{a}), Quote.go(p, l, Job.val{b}))
    case 1n+_ Job.val{M.Val.Enu{ks}}:
      Out.tm{T.Tm.Enu{ks}}
    case 1n+_ Job.val{M.Val.Lab{k}}:
      Out.tm{T.Tm.Lab{k}}
    case 1n++p Job.val{M.Val.Eql{a, b, A}}:
      Out.eql(Quote.go(p, l, Job.val{a}), Quote.go(p, l, Job.val{b}), Quote.go(p, l, Job.val{A}))
    case 1n+_ Job.val{M.Val.Rfl{}}:
      Out.tm{T.Tm.Rfl{}}
    case 1n+p Job.val{M.Val.Lazy{t, env}}:
      Out.subst(t, Quote.go(p, l, Job.vals{env}), 0n)
    case 1n+_ Job.val{M.Val.Stop{}}:
      Out.stop{}

def Out.term(o: Out) -> Maybe<&2, T.Tm>:
  match o:
    case Out.tm{t}:
      Some{t}
    case _:
      None{}

# the term of the value v under l binders, when the walk came to its end
def Val.quote(l: Nat, v: M.Val) -> Maybe<&2, T.Tm>:
  Out.term(Quote.go(4000000000n, l, Job.val{v}))
