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
def Conv.all(n: Nat, +m: Nat, +tb: M.Table, todo: List<&2, Todo>) -> Ans:
  match n todo:
    case _ Nil{}:
      Ans.yes{}
    case _ Con{Todo.fail{}, _}:
      Ans.no{}
    case _ Con{Todo.stop{}, _}:
      Ans.stop{}
    case 0n _:
      Ans.stop{}
    case 1n+p Con{Todo.pair{+l, a, b}, +rest}:
      Conv.all(p, m, tb, Conv.next(l, M.Val.force(m, tb, a), M.Val.force(m, tb, b), rest))

# whether the values a and b convert
def Val.conv(n: Nat, m: Nat, tb: M.Table, a: M.Val, b: M.Val) -> Ans:
  Conv.all(n, m, tb, Con{Todo.pair{0n, a, b}, Nil{}})
