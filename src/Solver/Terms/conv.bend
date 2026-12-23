import Base
import ../../Book/impl.bend as Bk
import ../../Theory/impl.bend as Th
import ../../Compiler/Names/impl.bend as Nm
import ./impl.bend as T
import ./machine.bend as M

# Conversion
# ==========
#
# Whether two values convert: their weak heads have one form, and their parts convert, in
# turn. It is one loop over the pairs that are left to compare, so that it needs no stack of
# the host. A body under a binder is compared on a new variable.

# Types
# -----

# what is left to compare
type Todo is Data:
  # the values a and b, under l binders
  Todo.pair{l: Nat, a: M.Val, b: M.Val}
  # two heads differ
  Todo.fail{}
  # the fuel ended in a weak head
  Todo.stop{}

# whether two values convert, or that the fuel ended
type Ans is Data:
  Ans.yes{}
  Ans.no{}
  Ans.stop{}

# an answer, and the log of the defs that were read for it
type Got is Data:
  Got{ans: Ans, log: List<&2, Nat>}

# Parts
# -----

# the pairs, or a failure, in front of rest
def Todo.if(same: Bool, pairs: List<&2, Todo>, rest: List<&2, Todo>) -> List<&2, Todo>:
  match same:
    case True{}:
      pairs
    case False{}:
      Con{Todo.fail{}, rest}

# the variable of the l-th binder
def Val.var(l: Nat) -> M.Val:
  M.Val.Rigid{M.Head.Var{l}, Nil{}}

def Labels.is_eq(ks: List<&2, T.Label>, js: List<&2, T.Label>) -> Bool:
  match ks js:
    case Nil{} Nil{}:
      True{}
    case Con{k, kt} Con{j, jt}:
      T.Label.is_eq(k, j) && Labels.is_eq(kt, jt)
    case _ _:
      False{}

# the arguments of two spines, pair by pair, in front of rest
def Todo.spine(+l: Nat, xs: List<&2, M.Arg>, ys: List<&2, M.Arg>, +rest: List<&2, Todo>) -> List<&2, Todo>:
  match xs ys:
    case Nil{} Nil{}:
      rest
    case Con{M.Arg{q, x}, xt} Con{M.Arg{p, y}, yt}:
      Todo.if(Th.Quan.is_eq(q, p), Con{Todo.pair{l, x, y}, Todo.spine(l, xt, yt, rest)}, rest)
    case _ _:
      Con{Todo.fail{}, rest}

# the heads of two calls that stay
def Todo.heads(+l: Nat, g: M.Head, h: M.Head, +rest: List<&2, Todo>) -> List<&2, Todo>:
  match g h:
    case M.Head.Var{i} M.Head.Var{j}:
      Todo.if(Nat.is_eq(i, j), rest, rest)
    case M.Head.Def{c} M.Head.Def{d}:
      Todo.if(Nat.is_eq(c, d), rest, rest)
    case M.Head.Out{j} M.Head.Out{k}:
      Todo.if(Nm.Name.same(j, k), rest, rest)
    case M.Head.Cut{f} M.Head.Cut{g}:
      Con{Todo.pair{l, f, g}, rest}
    case M.Head.Rwt{e, P, f, +env} M.Head.Rwt{d, Q, g, +enw}:
      Con{
        Todo.pair{l, e, d},
        Con{
          Todo.pair{
            2n+l,
            M.Val.Lazy{P, Con{Val.var(1n+l), Con{Val.var(l), env}}},
            M.Val.Lazy{Q, Con{Val.var(1n+l), Con{Val.var(l), enw}}}
          },
          Con{Todo.pair{l, M.Val.Lazy{f, env}, M.Val.Lazy{g, enw}}, rest}
        }
      }
    case _ _:
      Con{Todo.fail{}, rest}

# the parts that two weak heads must match on, in front of rest; a failure when they differ
def Todo.parts(+l: Nat, a: M.Val, b: M.Val, +rest: List<&2, Todo>) -> List<&2, Todo>:
  match a b:
    case M.Val.Rigid{g, xs} M.Val.Rigid{h, ys}:
      Todo.heads(l, g, h, Todo.spine(l, xs, ys, rest))
    case M.Val.Lam{q, f, env} M.Val.Lam{p, g, enw}:
      Todo.if(
        Th.Quan.is_eq(Th.Quan.lin(q), Th.Quan.lin(p)),
        Con{Todo.pair{1n+l, M.Val.Lazy{f, Con{Val.var(l), env}}, M.Val.Lazy{g, Con{Val.var(l), enw}}}, rest},
        rest
      )
    case M.Val.Prj{h, env} M.Val.Prj{g, enw}:
      Con{Todo.pair{l, M.Val.Lazy{h, env}, M.Val.Lazy{g, enw}}, rest}
    case M.Val.Mat{k, h, m, +env} M.Val.Mat{j, g, n, +enw}:
      Todo.if(
        T.Label.is_eq(k, j),
        Con{
          Todo.pair{l, M.Val.Lazy{h, env}, M.Val.Lazy{g, enw}},
          Con{Todo.pair{l, M.Val.Lazy{m, env}, M.Val.Lazy{n, enw}}, rest}
        },
        rest
      )
    case M.Val.Efq{} M.Val.Efq{}:
      rest
    case M.Val.Typ{q} M.Val.Typ{p}:
      Con{Todo.pair{l, q, p}, rest}
    case M.Val.Min{x, y} M.Val.Min{z, w}:
      Con{Todo.pair{l, x, z}, Con{Todo.pair{l, y, w}, rest}}
    case M.Val.All{q, A, B, env} M.Val.All{p, C, D, enw}:
      Todo.if(
        Th.Quan.is_eq(q, p),
        Con{
          Todo.pair{l, A, C},
          Con{Todo.pair{1n+l, M.Val.Lazy{B, Con{Val.var(l), env}}, M.Val.Lazy{D, Con{Val.var(l), enw}}}, rest}
        },
        rest
      )
    case M.Val.Sig{q, A, B, env} M.Val.Sig{p, C, D, enw}:
      Todo.if(
        Th.Quan.is_eq(q, p),
        Con{
          Todo.pair{l, A, C},
          Con{Todo.pair{1n+l, M.Val.Lazy{B, Con{Val.var(l), env}}, M.Val.Lazy{D, Con{Val.var(l), enw}}}, rest}
        },
        rest
      )
    case M.Val.Tup{q, x, y} M.Val.Tup{p, z, w}:
      Todo.if(Th.Quan.is_eq(q, p), Con{Todo.pair{l, x, z}, Con{Todo.pair{l, y, w}, rest}}, rest)
    case M.Val.Enu{ks} M.Val.Enu{js}:
      Todo.if(Labels.is_eq(ks, js), rest, rest)
    case M.Val.Lab{k} M.Val.Lab{j}:
      Todo.if(T.Label.is_eq(k, j), rest, rest)
    case M.Val.Eql{x, y, A} M.Val.Eql{z, w, B}:
      Con{Todo.pair{l, x, z}, Con{Todo.pair{l, y, w}, Con{Todo.pair{l, A, B}, rest}}}
    case M.Val.Rfl{} M.Val.Rfl{}:
      rest
    case _ _:
      Con{Todo.fail{}, rest}

# a value is where the fuel ended
def Val.is_stop(v: M.Val) -> Bool:
  match v:
    case M.Val.Stop{}:
      True{}
    case _:
      False{}

def Conv.next.if(stop: Bool, l: Nat, a: M.Val, b: M.Val, rest: List<&2, Todo>) -> List<&2, Todo>:
  match stop:
    case True{}:
      Con{Todo.stop{}, rest}
    case False{}:
      Todo.parts(l, a, b, rest)

# what is left to compare after the weak heads a and b
def Conv.next(l: Nat, +a: M.Val, +b: M.Val, rest: List<&2, Todo>) -> List<&2, Todo>:
  Conv.next.if(Val.is_stop(a) || Val.is_stop(b), l, a, b, rest)

# The loop
# --------

# whether each pair of todo converts, in at most n pairs, each weak head in at most m steps
def Conv.all(n: Nat, +m: Nat, +tb: M.Table<T.Tm>, todo: List<&2, Todo>, log: List<&2, Nat>) -> Got:
  match n todo:
    case _ Nil{}:
      Got{Ans.yes{}, log}
    case _ Con{Todo.fail{}, _}:
      Got{Ans.no{}, log}
    case _ Con{Todo.stop{}, _}:
      Got{Ans.stop{}, log}
    case 0n _:
      Got{Ans.stop{}, log}
    case 1n+p Con{Todo.pair{+l, a, b}, +rest}:
      +x = M.Val.force(m, tb, a, log)
      +y = M.Val.force(m, tb, b, M.Ran.log(x))
      Conv.all(p, m, tb, Conv.next(l, M.Ran.val(x), M.Ran.val(y), rest), M.Ran.log(y))

# Fitting
# -------

def Got.and(g: Got, next: List<&2, Nat> -> Got) -> Got:
  match g:
    case Got{Ans.yes{}, log}:
      next(log)
    case r:
      r

def Got.or(g: Got, next: List<&2, Nat> -> Got) -> Got:
  match g:
    case Got{Ans.yes{}, log}:
      Got{Ans.yes{}, log}
    case Got{_, log}:
      next(log)

def Val.qge.leaf(top: Bool, log: List<&2, Nat>, conv: List<&2, Nat> -> Got) -> Got:
  match top:
    case True{}:
      Got{Ans.yes{}, log}
    case False{}:
      conv(log)

# the quantity g is at least h, in the quantity order: Q2 is the top, Q0 and Q1 the bottom, a
# meet on the left needs both sides, on the right either. g and h are weak heads
def Val.qge(n: Nat, +m: Nat, +tb: M.Table<T.Tm>, +l: Nat, g: M.Val, h: M.Val, log: List<&2, Nat>) -> Got:
  match n g h:
    case 0n _ _:
      Got{Ans.stop{}, log}
    case 1n++p M.Val.Min{a, b} +k:
      +x = M.Val.force(m, tb, a, log)
      Got.and(
        Val.qge(p, m, tb, l, M.Ran.val(x), k, M.Ran.log(x)),
        lg => (+y = M.Val.force(m, tb, b, lg); Val.qge(p, m, tb, l, M.Ran.val(y), k, M.Ran.log(y)))
      )
    case 1n++p +k M.Val.Min{a, b}:
      +x = M.Val.force(m, tb, a, log)
      Got.or(
        Val.qge(p, m, tb, l, k, M.Ran.val(x), M.Ran.log(x)),
        lg => (+y = M.Val.force(m, tb, b, lg); Val.qge(p, m, tb, l, k, M.Ran.val(y), M.Ran.log(y)))
      )
    case 1n+_ +j +k:
      Val.qge.leaf(
        M.Val.is_quan(j, Bk.Quan.Q2{}) || M.Val.is_quan(k, Bk.Quan.Q0{}) || M.Val.is_quan(k, Bk.Quan.Q1{}),
        log,
        lg => Conv.all(4000000000n, m, tb, Con{Todo.pair{l, j, k}, Nil{}}, lg)
      )

def Labels.has(ks: List<&2, T.Label>, +k: T.Label) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{j, rest}:
      T.Label.is_eq(j, k) || Labels.has(rest, k)

# each label of ks is in js
def Labels.within(ks: List<&2, T.Label>, +js: List<&2, T.Label>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Labels.has(js, k) && Labels.within(rest, js)

# what is left for a to fit b
type Fit is Data:
  # the value a fits b, under l binders
  Fit.le{l: Nat, a: M.Val, b: M.Val}
  # the values convert
  Fit.eq{todo: List<&2, Todo>}
  # the quantity g is at least h
  Fit.qge{l: Nat, g: M.Val, h: M.Val}
  Fit.fail{}
  Fit.stop{}

def Fit.if(same: Bool, items: List<&2, Fit>, rest: List<&2, Fit>) -> List<&2, Fit>:
  match same:
    case True{}:
      items
    case False{}:
      Con{Fit.fail{}, rest}

# what is left after the weak heads a and b, for a to fit b: kinds by their quantities, enums
# by their labels, ∀s by their parts, the domain reversed; else the two convert
def Fit.parts(+l: Nat, a: M.Val, b: M.Val, +rest: List<&2, Fit>) -> List<&2, Fit>:
  match a b:
    case M.Val.Stop{} _:
      Con{Fit.stop{}, rest}
    case _ M.Val.Stop{}:
      Con{Fit.stop{}, rest}
    case M.Val.Typ{g} M.Val.Typ{h}:
      Con{Fit.qge{l, g, h}, rest}
    case M.Val.Enu{ks} M.Val.Enu{js}:
      Fit.if(Labels.within(ks, js), rest, rest)
    case M.Val.All{q, A, B, env} M.Val.All{p, C, D, enw}:
      Fit.if(
        Th.Quan.is_eq(q, p),
        Con{
          Fit.le{l, C, A},
          Con{Fit.le{1n+l, M.Val.Lazy{B, Con{Val.var(l), env}}, M.Val.Lazy{D, Con{Val.var(l), enw}}}, rest}
        },
        rest
      )
    case x y:
      Con{Fit.eq{Todo.parts(l, x, y, Nil{})}, rest}

# whether each item of todo holds, in at most n items
def Fits.all(n: Nat, +m: Nat, +tb: M.Table<T.Tm>, todo: List<&2, Fit>, log: List<&2, Nat>) -> Got:
  match n todo:
    case _ Nil{}:
      Got{Ans.yes{}, log}
    case _ Con{Fit.fail{}, _}:
      Got{Ans.no{}, log}
    case _ Con{Fit.stop{}, _}:
      Got{Ans.stop{}, log}
    case 0n _:
      Got{Ans.stop{}, log}
    case 1n+p Con{Fit.le{+l, a, b}, +rest}:
      +x = M.Val.force(m, tb, a, log)
      +y = M.Val.force(m, tb, b, M.Ran.log(x))
      Fits.all(p, m, tb, Fit.parts(l, M.Ran.val(x), M.Ran.val(y), rest), M.Ran.log(y))
    case 1n+p Con{Fit.eq{todo}, rest}:
      Got.and(Conv.all(4000000000n, m, tb, todo, log), lg => Fits.all(p, m, tb, rest, lg))
    case 1n+p Con{Fit.qge{l, g, h}, rest}:
      +x = M.Val.force(m, tb, g, log)
      +y = M.Val.force(m, tb, h, M.Ran.log(x))
      Got.and(
        Val.qge(4000000000n, m, tb, l, M.Ran.val(x), M.Ran.val(y), M.Ran.log(y)),
        lg => Fits.all(p, m, tb, rest, lg)
      )

# whether the value a fits the value b, under l binders
def Val.fits(m: Nat, tb: M.Table<T.Tm>, l: Nat, a: M.Val, b: M.Val, log: List<&2, Nat>) -> Got:
  Fits.all(4000000000n, m, tb, Con{Fit.le{l, a, b}, Nil{}}, log)

# whether the values a and b convert, under l binders
def Val.same(m: Nat, tb: M.Table<T.Tm>, l: Nat, a: M.Val, b: M.Val, log: List<&2, Nat>) -> Got:
  Conv.all(4000000000n, m, tb, Con{Todo.pair{l, a, b}, Nil{}}, log)

# Alike
# -----

# the head of a value on the arguments sp, as it stands: a term that nothing has read gives
# its former, a variable its value, a λ takes its argument, and a call stays a call. No def
# unfolds and no λ-match takes a step, so the head converts with the value, but it is not
# always the weak head. n: at most how many steps
def Val.peel(n: Nat, v: M.Val, sp: List<&2, M.Arg>) -> M.Val:
  match n v sp:
    case 0n _ _:
      M.Val.Stop{}
    case 1n+_ M.Val.Stop{} _:
      M.Val.Stop{}
    case 1n+p M.Val.Lazy{T.Tm.Var{i}, env} sp:
      Val.peel(p, M.Env.at(env, i), sp)
    case 1n+p M.Val.Lazy{T.Tm.Ann{x, _}, env} sp:
      Val.peel(p, M.Val.Lazy{x, env}, sp)
    case 1n+p M.Val.Lazy{T.Tm.Let{_, v, f}, +env} sp:
      Val.peel(p, M.Val.Lazy{f, Con{M.Val.Lazy{v, env}, env}}, sp)
    case 1n+p M.Val.Lazy{T.Tm.App{q, f, x}, +env} sp:
      Val.peel(p, M.Val.Lazy{f, env}, Con{M.Arg{q, M.Val.Lazy{x, env}}, sp})
    case 1n+p M.Val.Lazy{T.Tm.Lam{_, f}, env} Con{M.Arg{_, x}, sp}:
      Val.peel(p, M.Val.Lazy{f, Con{x, env}}, sp)
    case 1n+p M.Val.Lam{_, f, env} Con{M.Arg{_, x}, sp}:
      Val.peel(p, M.Val.Lazy{f, Con{x, env}}, sp)
    case 1n+p M.Val.Rigid{h, xs} Con{a, sp}:
      Val.peel(p, M.Val.Rigid{h, Con{a, xs}}, sp)
    case 1n+p M.Val.Lazy{T.Tm.Ref{d}, _} sp:
      Val.peel(p, M.Val.Rigid{M.Head.Def{d}, Nil{}}, sp)
    case 1n+p M.Val.Lazy{T.Tm.Out{k}, _} sp:
      Val.peel(p, M.Val.Rigid{M.Head.Out{k}, Nil{}}, sp)
    case 1n+p M.Val.Lazy{T.Tm.Rwt{e, P, f}, +env} sp:
      Val.peel(p, M.Val.Rigid{M.Head.Rwt{M.Val.Lazy{e, env}, P, f, env}, Nil{}}, sp)
    case 1n+p M.Val.Lazy{T.Tm.Typ{q}, env} sp:
      Val.peel(p, M.Val.Typ{M.Val.Lazy{q, env}}, sp)
    case 1n+p M.Val.Lazy{T.Tm.Min{a, b}, +env} sp:
      Val.peel(p, M.Val.Min{M.Val.Lazy{a, env}, M.Val.Lazy{b, env}}, sp)
    case 1n+p M.Val.Lazy{T.Tm.All{q, A, B}, +env} sp:
      Val.peel(p, M.Val.All{q, M.Val.Lazy{A, env}, B, env}, sp)
    case 1n+p M.Val.Lazy{T.Tm.Lam{q, f}, env} sp:
      Val.peel(p, M.Val.Lam{q, f, env}, sp)
    case 1n+p M.Val.Lazy{T.Tm.Sig{q, A, B}, +env} sp:
      Val.peel(p, M.Val.Sig{q, M.Val.Lazy{A, env}, B, env}, sp)
    case 1n+p M.Val.Lazy{T.Tm.Tup{q, a, b}, +env} sp:
      Val.peel(p, M.Val.Tup{q, M.Val.Lazy{a, env}, M.Val.Lazy{b, env}}, sp)
    case 1n+p M.Val.Lazy{T.Tm.Prj{h}, env} sp:
      Val.peel(p, M.Val.Prj{h, env}, sp)
    case 1n+p M.Val.Lazy{T.Tm.Enu{ks}, _} sp:
      Val.peel(p, M.Val.Enu{ks}, sp)
    case 1n+p M.Val.Lazy{T.Tm.Lab{k}, _} sp:
      Val.peel(p, M.Val.Lab{k}, sp)
    case 1n+p M.Val.Lazy{T.Tm.Mat{k, h, m}, env} sp:
      Val.peel(p, M.Val.Mat{k, h, m, env}, sp)
    case 1n+p M.Val.Lazy{T.Tm.Efq{}, _} sp:
      Val.peel(p, M.Val.Efq{}, sp)
    case 1n+p M.Val.Lazy{T.Tm.Eql{a, b, A}, +env} sp:
      Val.peel(p, M.Val.Eql{M.Val.Lazy{a, env}, M.Val.Lazy{b, env}, M.Val.Lazy{A, env}}, sp)
    case 1n+p M.Val.Lazy{T.Tm.Rfl{}, _} sp:
      Val.peel(p, M.Val.Rfl{}, sp)
    case 1n+_ w Nil{}:
      w
    # a value that is no λ, on an argument
    case 1n+p w Con{a, sp}:
      Val.peel(p, M.Val.Rigid{M.Head.Cut{w}, Con{a, Nil{}}}, sp)

# whether each pair of todo is one value as it stands, in at most n pairs: False says nothing
def Alike.all(n: Nat, todo: List<&2, Todo>) -> Bool:
  match n todo:
    case _ Nil{}:
      True{}
    case 0n _:
      False{}
    case 1n+p Con{Todo.pair{l, a, b}, rest}:
      Alike.all(p, Conv.next(l, Val.peel(1000n, a, Nil{}), Val.peel(1000n, b, Nil{}), rest))
    case 1n+_ _:
      False{}

# whether the values a and b are alike under l binders: then they convert, with no read of a
# def. False says nothing
def Val.alike(l: Nat, a: M.Val, b: M.Val) -> Bool:
  Alike.all(256n, Con{Todo.pair{l, a, b}, Nil{}})

def Val.tops.if(top: Bool, l: Nat, g: M.Val, h: M.Val) -> Bool:
  match top:
    case True{}:
      True{}
    case False{}:
      Val.alike(l, g, h)

# the quantity g is at least h, as the two heads stand: by the leaf of Val.qge
def Val.tops(l: Nat, +g: M.Val, +h: M.Val) -> Bool:
  Val.tops.if(
    M.Val.is_quan(g, Bk.Quan.Q2{}) || M.Val.is_quan(h, Bk.Quan.Q0{}) || M.Val.is_quan(h, Bk.Quan.Q1{}),
    l,
    g,
    h
  )

# whether each item of todo holds as the values stand, in at most n items: False says nothing
def Fits.alike(n: Nat, todo: List<&2, Fit>) -> Bool:
  match n todo:
    case _ Nil{}:
      True{}
    case 0n _:
      False{}
    case 1n+p Con{Fit.le{+l, a, b}, +rest}:
      Fits.alike(p, Fit.parts(l, Val.peel(1000n, a, Nil{}), Val.peel(1000n, b, Nil{}), rest))
    case 1n+p Con{Fit.eq{todo}, +rest}:
      Fits.alike(p, Fit.if(Alike.all(256n, todo), rest, rest))
    case 1n+p Con{Fit.qge{l, g, h}, +rest}:
      Fits.alike(p, Fit.if(Val.tops(l, Val.peel(1000n, g, Nil{}), Val.peel(1000n, h, Nil{})), rest, rest))
    case 1n+_ _:
      False{}

# whether the value a fits the value b under l binders, as the two stand, with no read of a
# def. False says nothing
def Val.suits(l: Nat, a: M.Val, b: M.Val) -> Bool:
  Fits.alike(64n, Con{Fit.le{l, a, b}, Nil{}})
