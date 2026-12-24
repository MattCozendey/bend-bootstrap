import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Theory/impl.bend as Th
import ./impl.bend as T
import ./show.bend as Sh
import ./meaning.bend as Mn
import ./machine.bend as M

# Values: what they mean
# ======================
#
# What the machine (./machine.bend) holds, as terms of the book: the term of a value, the
# terms that a state (a mode with its frames) comes from, and what a table of bodies must
# have in common with a book. ./proofs/machine.bend proves that a run takes only steps of the
# theory (../../Theory/impl.bend) on these terms.

# Values
# ------

# the terms of the values vs, under l binders: a variable of the l-th binder from the outside
# is the index that it has there, a term that nothing has read has the terms of its values put
# in, and nothing is reduced. Val.Stop{} stands for no term: it gets Efq, and no law reads it.
# It is on a list so that it needs no fuel; Val.back is the term of one value
def Env.back(+ns: Sh.Names, +l: Nat, vs: List<&2, M.Val>) -> List<&2, Bk.Term>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{M.Val.Rigid{M.Head.Var{i}, Nil{}}, rest}:
      Con{Bk.Term.Var{Nat.sub(Nat.sub(l, 1n), i)}, Env.back(ns, l, rest)}
    case Con{M.Val.Rigid{M.Head.Def{d}, Nil{}}, rest}:
      Con{Bk.Term.Ref{Sh.Names.def(ns, d)}, Env.back(ns, l, rest)}
    case Con{M.Val.Rigid{M.Head.Out{k}, Nil{}}, rest}:
      Con{Bk.Term.Ref{k}, Env.back(ns, l, rest)}
    case Con{M.Val.Rigid{M.Head.Cut{f}, Nil{}}, +rest}:
      Con{Ev.Env.sub(Env.back(ns, l, Con{f, rest}), 0n), Env.back(ns, l, rest)}
    case Con{M.Val.Rigid{M.Head.Rwt{e, P, f, +env}, Nil{}}, +rest}:
      Con{
        Bk.Term.Rwt{
          Ev.Env.sub(Env.back(ns, l, Con{e, rest}), 0n),
          Ev.Term.subst(Mn.Tm.back(ns, P), Env.back(ns, l, env), 2n),
          Ev.Term.subst(Mn.Tm.back(ns, f), Env.back(ns, l, env), 0n)
        },
        Env.back(ns, l, rest)
      }
    case Con{M.Val.Rigid{h, Con{M.Arg{q, x}, sp}}, +rest}:
      Con{
        Bk.Term.App{
          q,
          Ev.Env.sub(Env.back(ns, l, Con{M.Val.Rigid{h, sp}, rest}), 0n),
          Ev.Env.sub(Env.back(ns, l, Con{x, rest}), 0n)
        },
        Env.back(ns, l, rest)
      }
    case Con{M.Val.Lam{q, f, env}, rest}:
      Con{Bk.Term.Lam{q, Ev.Term.subst(Mn.Tm.back(ns, f), Env.back(ns, l, env), 1n)}, Env.back(ns, l, rest)}
    case Con{M.Val.Prj{h, env}, rest}:
      Con{Bk.Term.Prj{Ev.Term.subst(Mn.Tm.back(ns, h), Env.back(ns, l, env), 0n)}, Env.back(ns, l, rest)}
    case Con{M.Val.Mat{k, h, m, +env}, rest}:
      Con{
        Bk.Term.Mat{
          Mn.Label.back(ns, k),
          Ev.Term.subst(Mn.Tm.back(ns, h), Env.back(ns, l, env), 0n),
          Ev.Term.subst(Mn.Tm.back(ns, m), Env.back(ns, l, env), 0n)
        },
        Env.back(ns, l, rest)
      }
    case Con{M.Val.Efq{}, rest}:
      Con{Bk.Term.Efq{}, Env.back(ns, l, rest)}
    case Con{M.Val.Typ{q}, +rest}:
      Con{Bk.Term.Typ{Ev.Env.sub(Env.back(ns, l, Con{q, rest}), 0n)}, Env.back(ns, l, rest)}
    case Con{M.Val.Min{a, b}, +rest}:
      Con{
        Bk.Term.Min{Ev.Env.sub(Env.back(ns, l, Con{a, rest}), 0n), Ev.Env.sub(Env.back(ns, l, Con{b, rest}), 0n)},
        Env.back(ns, l, rest)
      }
    case Con{M.Val.All{q, A, B, env}, +rest}:
      Con{
        Bk.Term.All{
          q,
          Ev.Env.sub(Env.back(ns, l, Con{A, rest}), 0n),
          Ev.Term.subst(Mn.Tm.back(ns, B), Env.back(ns, l, env), 1n)
        },
        Env.back(ns, l, rest)
      }
    case Con{M.Val.Sig{q, A, B, env}, +rest}:
      Con{
        Bk.Term.Sig{
          q,
          Ev.Env.sub(Env.back(ns, l, Con{A, rest}), 0n),
          Ev.Term.subst(Mn.Tm.back(ns, B), Env.back(ns, l, env), 1n)
        },
        Env.back(ns, l, rest)
      }
    case Con{M.Val.Tup{q, a, b}, +rest}:
      Con{
        Bk.Term.Tup{q, Ev.Env.sub(Env.back(ns, l, Con{a, rest}), 0n), Ev.Env.sub(Env.back(ns, l, Con{b, rest}), 0n)},
        Env.back(ns, l, rest)
      }
    case Con{M.Val.Enu{ks}, rest}:
      Con{Bk.Term.Enu{Mn.Labels.back(ns, ks)}, Env.back(ns, l, rest)}
    case Con{M.Val.Lab{k}, rest}:
      Con{Bk.Term.Lab{Mn.Label.back(ns, k)}, Env.back(ns, l, rest)}
    case Con{M.Val.Eql{a, b, A}, +rest}:
      Con{
        Bk.Term.Eql{
          Ev.Env.sub(Env.back(ns, l, Con{a, rest}), 0n),
          Ev.Env.sub(Env.back(ns, l, Con{b, rest}), 0n),
          Ev.Env.sub(Env.back(ns, l, Con{A, rest}), 0n)
        },
        Env.back(ns, l, rest)
      }
    case Con{M.Val.Rfl{}, rest}:
      Con{Bk.Term.Rfl{}, Env.back(ns, l, rest)}
    case Con{M.Val.Lazy{t, env}, rest}:
      Con{Ev.Term.subst(Mn.Tm.back(ns, t), Env.back(ns, l, env), 0n), Env.back(ns, l, rest)}
    case Con{M.Val.Stop{}, rest}:
      Con{Bk.Term.Efq{}, Env.back(ns, l, rest)}

# the term of the value v, under l binders
def Val.back(ns: Sh.Names, l: Nat, v: M.Val) -> Bk.Term:
  Ev.Env.sub(Env.back(ns, l, Con{v, Nil{}}), 0n)

# the arguments, as the kernel's spine has them (the first one first)
def Args.back(+ns: Sh.Names, +l: Nat, xs: List<&2, M.Arg>) -> List<&2, Ev.Arg>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{M.Arg{q, x}, rest}:
      Con{Ev.Arg{q, Val.back(ns, l, x)}, Args.back(ns, l, rest)}

# the term t with the terms of the values env put in, under d binders
def Tm.close(+ns: Sh.Names, l: Nat, t: T.Tm, env: List<&2, M.Val>, d: Nat) -> Bk.Term:
  Ev.Term.subst(Mn.Tm.back(ns, t), Env.back(ns, l, env), d)

def Env.len(env: List<&2, M.Val>) -> Nat:
  match env:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Env.len(rest)

# States
# ------

# the walk of the def d is right so far: the call of d on its whole spine sp reduces to the
# tree, with the values of env put in, on the arguments that are left (xs: their terms), and
# the tree has no variable that env has no value for
def Walk.Sound(
  ds: List<&2, Bk.Def>,
  +ns: Sh.Names,
  +l: Nat,
  d: Nat,
  sp: List<&2, M.Arg>,
  +tree: T.Tm,
  +env: List<&2, M.Val>,
  xs: List<&2, Ev.Arg>
) -> Type:
  Sigma<
    Th.Pars<ds, Val.back(ns, l, M.Val.Rigid{M.Head.Def{d}, sp}), Ev.Term.spine(xs, Tm.close(ns, l, tree, env, 0n))>,
    _ => {Th.Term.is_closed(Mn.Tm.back(ns, tree), Env.len(env)) == True{} : Bool}>

# the term s reduces to the term h in the frames k: to the term that h is a part of, when
# each frame of k is put back around it. Two frames need more than a term around h:
# - Frame.let does not have the quantity of its let, so the let has some quantity;
# - Frame.walk has an argument of a walk under it, and a walk that stops gives the call back
#   as it was. So the term around is the call of d on sp as it was, and h comes from the
#   term o of the argument as the call has it, with which the walk is right so far
def Reach(ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, s: Bk.Term, k: List<&2, M.Frame>, h: Bk.Term) -> Type:
  match k:
    case Nil{}:
      Th.Pars<ds, s, h>
    case Con{M.Frame.arg{q, x, env}, rest}:
      Reach(ds, ns, l, s, rest, Bk.Term.App{q, h, Tm.close(ns, l, x, env, 0n)})
    case Con{M.Frame.app{q, x}, rest}:
      Reach(ds, ns, l, s, rest, Bk.Term.App{q, h, Val.back(ns, l, x)})
    case Con{M.Frame.fun{q, f}, rest}:
      Reach(ds, ns, l, s, rest, Bk.Term.App{q, Val.back(ns, l, f), h})
    case Con{M.Frame.let{f, env}, rest}:
      Sigma<Bk.Quan, q => Reach(ds, ns, l, s, rest, Bk.Term.Let{q, h, Tm.close(ns, l, f, env, 1n)})>
    case Con{M.Frame.rwt{P, f, +env}, rest}:
      Reach(ds, ns, l, s, rest, Bk.Term.Rwt{h, Tm.close(ns, l, P, env, 2n), Tm.close(ns, l, f, env, 0n)})
    case Con{M.Frame.min_a{b, env}, rest}:
      Reach(ds, ns, l, s, rest, Bk.Term.Min{h, Tm.close(ns, l, b, env, 0n)})
    case Con{M.Frame.min_b{a}, rest}:
      Reach(ds, ns, l, s, rest, Bk.Term.Min{Val.back(ns, l, a), h})
    case Con{M.Frame.tup_a{q, b, env}, rest}:
      Reach(ds, ns, l, s, rest, Bk.Term.Tup{q, h, Tm.close(ns, l, b, env, 0n)})
    case Con{M.Frame.tup_b{q, a}, rest}:
      Reach(ds, ns, l, s, rest, Bk.Term.Tup{q, Val.back(ns, l, a), h})
    case Con{M.Frame.walk{d, +sp, tree, env, q, args}, rest}:
      Sigma<
        Bk.Term,
        o => Sigma<
          Th.Pars<ds, o, h>,
          _ => Sigma<
            Walk.Sound(ds, ns, l, d, sp, tree, env, Con{Ev.Arg{q, o}, Args.back(ns, l, args)}),
            _ => Reach(ds, ns, l, s, rest, Val.back(ns, l, M.Val.Rigid{M.Head.Def{d}, sp}))>>>

# the term s reduces to the value v in the frames k. A run that has Val.Stop{} gives it back
# as it is, and says nothing
def Reach.val(ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, s: Bk.Term, v: M.Val, k: List<&2, M.Frame>) -> Type:
  match v:
    case M.Val.Stop{}:
      Unit
    case w:
      Reach(ds, ns, l, s, k, Val.back(ns, l, w))

# the term s reduces to the state of the machine: to the term that the mode stands for, in
# the frames k. A walk stands for the call that it is the walk of
def State.From(ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, s: Bk.Term, mode: M.Mode, k: List<&2, M.Frame>) -> Type:
  match mode:
    case M.Mode.eval{t, env}:
      Reach(ds, ns, l, s, k, Tm.close(ns, l, t, env, 0n))
    case M.Mode.ret{v}:
      Reach.val(ds, ns, l, s, v, k)
    case M.Mode.call{f, q, x}:
      Reach(ds, ns, l, s, k, Bk.Term.App{q, Val.back(ns, l, f), Val.back(ns, l, x)})
    case M.Mode.walk{d, +sp, tree, env, args}:
      Sigma<
        Walk.Sound(ds, ns, l, d, sp, tree, env, Args.back(ns, l, args)),
        _ => Reach(ds, ns, l, s, k, Val.back(ns, l, M.Val.Rigid{M.Head.Def{d}, sp}))>
    case M.Mode.push{frame, then}:
      State.From(ds, ns, l, s, then, Con{frame, k})

# what a run from the term s gives: when the fuel did not end, a value that s reduces to
def Ran.From(ds: List<&2, Bk.Def>, ns: Sh.Names, l: Nat, s: Bk.Term, r: M.Ran) -> Type:
  match r:
    case M.Ran{v, _}:
      Reach.val(ds, ns, l, s, v, Nil{})

# The table and the book
# ----------------------

# what the body v of a def of the name k asks of the book ds: the first def of that name in
# ds has the term of v as its body, and that term is closed. Whether the def is opaque is not
# asked: the theory unfolds an opaque def too
def Body.Agrees(ds: List<&2, Bk.Def>, ns: Sh.Names, k: List<&2, Word(8n)>, v: T.Tm) -> Type:
  Sigma<
    List<&2, Word(8n)>,
    n => Sigma<
      Bk.Term,
      A => Sigma<
        Bool,
        o => Sigma<
          {Ev.Book.get(ds, k) == Some{Bk.Def{n, A, Mn.Tm.back(ns, v), o}} : Maybe<Bk.Def>},
          _ => {Th.Term.is_closed(Mn.Tm.back(ns, v), 0n) == True{} : Bool}>>>>

# what an entry of the table for the def d asks. A def with no entry asks nothing: the machine
# does not unfold it, and a term reduces to itself
def Entry.Agrees(ds: List<&2, Bk.Def>, +ns: Sh.Names, d: Nat, body: Maybe<&2, T.Tm>) -> Type:
  match body:
    case None{}:
      Unit
    case Some{v}:
      Body.Agrees(ds, ns, Sh.Names.def(ns, d), v)

# the table of bodies tb agrees with the book ds under the names ns: each body that it has
def Table.Agrees(ds: List<&2, Bk.Def>, ns: Sh.Names, tb: M.Table<T.Tm>) -> Type:
  @d: Nat -> Entry.Agrees(ds, ns, d, M.Table.get(T.Tm, tb, d))

# two labels that are not the same have two names. The machine takes the other case of a
# λ-match on the numbers of the labels, and the theory on their names
def Names.Apart(ns: Sh.Names) -> Type:
  @i: T.Label -> @j: T.Label -> {T.Label.is_eq(i, j) == False{} : Bool} -> {Sd.Name.is_eq(Mn.Label.back(ns, i), Mn.Label.back(ns, j)) == False{} : Bool}

# Hypotheses
# ----------

# n values of P. A hypothesis that is a function is used once, so a run of n steps takes n of
# each one
def Many(n: Nat, P: Type) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+m:
      Sigma<P, _ => Many(m, P)>

# Scoping
# -------
#
# What the conversion's proof (./proofs/sound.bend) asks of a value under l binders, and what
# a run keeps (./proofs/scoped.bend): each variable of the value is below l, and each term of
# the value has a value for each of its variables.

# the term t has no variable from n on
def Tm.Closed(ns: Sh.Names, t: T.Tm, n: Nat) -> Data:
  {Th.Term.is_closed(Mn.Tm.back(ns, t), n) == True{} : Bool}

# each value of vs is well scoped under l binders. It is on a list, as Env.back is
def Env.Scoped(+ns: Sh.Names, +l: Nat, vs: List<&2, M.Val>) -> Data:
  match vs:
    case Nil{}:
      Unit
    case Con{M.Val.Rigid{M.Head.Var{i}, Nil{}}, rest}:
      Sigma<&2, &2, {Nat.is_lt(i, l) == True{} : Bool}, _ => Env.Scoped(ns, l, rest)>
    case Con{M.Val.Rigid{M.Head.Def{d}, Nil{}}, rest}:
      Sigma<&2, &2, Unit, _ => Env.Scoped(ns, l, rest)>
    case Con{M.Val.Rigid{M.Head.Out{k}, Nil{}}, rest}:
      Sigma<&2, &2, Unit, _ => Env.Scoped(ns, l, rest)>
    case Con{M.Val.Rigid{M.Head.Cut{f}, Nil{}}, rest}:
      Sigma<&2, &2, Env.Scoped(ns, l, Con{f, Nil{}}), _ => Env.Scoped(ns, l, rest)>
    case Con{M.Val.Rigid{M.Head.Rwt{e, P, f, +env}, Nil{}}, rest}:
      Sigma<&2, &2, Sigma<&2, &2, Env.Scoped(ns, l, Con{e, Nil{}}), _ => Sigma<&2, &2, Tm.Closed(ns, P, 2n+Env.len(env)), _ => Sigma<&2, &2, Tm.Closed(ns, f, Env.len(env)), _ => Env.Scoped(ns, l, env)>>>, _ => Env.Scoped(ns, l, rest)>
    case Con{M.Val.Rigid{h, Con{M.Arg{q, x}, sp}}, rest}:
      Sigma<&2, &2, Sigma<&2, &2, Env.Scoped(ns, l, Con{x, Nil{}}), _ => Env.Scoped(ns, l, Con{M.Val.Rigid{h, sp}, Nil{}})>, _ => Env.Scoped(ns, l, rest)>
    case Con{M.Val.Lam{q, f, +env}, rest}:
      Sigma<&2, &2, Sigma<&2, &2, Tm.Closed(ns, f, 1n+Env.len(env)), _ => Env.Scoped(ns, l, env)>, _ => Env.Scoped(ns, l, rest)>
    case Con{M.Val.Prj{h, +env}, rest}:
      Sigma<&2, &2, Sigma<&2, &2, Tm.Closed(ns, h, Env.len(env)), _ => Env.Scoped(ns, l, env)>, _ => Env.Scoped(ns, l, rest)>
    case Con{M.Val.Mat{k, h, m, +env}, rest}:
      Sigma<&2, &2, Sigma<&2, &2, Tm.Closed(ns, h, Env.len(env)), _ => Sigma<&2, &2, Tm.Closed(ns, m, Env.len(env)), _ => Env.Scoped(ns, l, env)>>, _ => Env.Scoped(ns, l, rest)>
    case Con{M.Val.Efq{}, rest}:
      Sigma<&2, &2, Unit, _ => Env.Scoped(ns, l, rest)>
    case Con{M.Val.Typ{q}, rest}:
      Sigma<&2, &2, Env.Scoped(ns, l, Con{q, Nil{}}), _ => Env.Scoped(ns, l, rest)>
    case Con{M.Val.Min{a, b}, rest}:
      Sigma<&2, &2, Sigma<&2, &2, Env.Scoped(ns, l, Con{a, Nil{}}), _ => Env.Scoped(ns, l, Con{b, Nil{}})>, _ => Env.Scoped(ns, l, rest)>
    case Con{M.Val.All{q, A, B, +env}, rest}:
      Sigma<&2, &2, Sigma<&2, &2, Env.Scoped(ns, l, Con{A, Nil{}}), _ => Sigma<&2, &2, Tm.Closed(ns, B, 1n+Env.len(env)), _ => Env.Scoped(ns, l, env)>>, _ => Env.Scoped(ns, l, rest)>
    case Con{M.Val.Sig{q, A, B, +env}, rest}:
      Sigma<&2, &2, Sigma<&2, &2, Env.Scoped(ns, l, Con{A, Nil{}}), _ => Sigma<&2, &2, Tm.Closed(ns, B, 1n+Env.len(env)), _ => Env.Scoped(ns, l, env)>>, _ => Env.Scoped(ns, l, rest)>
    case Con{M.Val.Tup{q, a, b}, rest}:
      Sigma<&2, &2, Sigma<&2, &2, Env.Scoped(ns, l, Con{a, Nil{}}), _ => Env.Scoped(ns, l, Con{b, Nil{}})>, _ => Env.Scoped(ns, l, rest)>
    case Con{M.Val.Enu{ks}, rest}:
      Sigma<&2, &2, Unit, _ => Env.Scoped(ns, l, rest)>
    case Con{M.Val.Lab{k}, rest}:
      Sigma<&2, &2, Unit, _ => Env.Scoped(ns, l, rest)>
    case Con{M.Val.Eql{a, b, A}, rest}:
      Sigma<&2, &2, Sigma<&2, &2, Env.Scoped(ns, l, Con{a, Nil{}}), _ => Sigma<&2, &2, Env.Scoped(ns, l, Con{b, Nil{}}), _ => Env.Scoped(ns, l, Con{A, Nil{}})>>, _ => Env.Scoped(ns, l, rest)>
    case Con{M.Val.Rfl{}, rest}:
      Sigma<&2, &2, Unit, _ => Env.Scoped(ns, l, rest)>
    case Con{M.Val.Lazy{t, +env}, rest}:
      Sigma<&2, &2, Sigma<&2, &2, Tm.Closed(ns, t, Env.len(env)), _ => Env.Scoped(ns, l, env)>, _ => Env.Scoped(ns, l, rest)>
    case Con{M.Val.Stop{}, rest}:
      Sigma<&2, &2, Unit, _ => Env.Scoped(ns, l, rest)>

# the value v is well scoped under l binders
def Val.Scoped(ns: Sh.Names, l: Nat, v: M.Val) -> Data:
  Env.Scoped(ns, l, Con{v, Nil{}})

def Args.Scoped(+ns: Sh.Names, +l: Nat, xs: List<&2, M.Arg>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{M.Arg{q, x}, rest}:
      Sigma<&2, &2, Val.Scoped(ns, l, x), _ => Args.Scoped(ns, l, rest)>

def Frames.Scoped(+ns: Sh.Names, +l: Nat, k: List<&2, M.Frame>) -> Data:
  match k:
    case Nil{}:
      Unit
    case Con{M.Frame.arg{q, x, +env}, rest}:
      Sigma<&2, &2, Sigma<&2, &2, Tm.Closed(ns, x, Env.len(env)), _ => Env.Scoped(ns, l, env)>, _ => Frames.Scoped(ns, l, rest)>
    case Con{M.Frame.app{q, x}, rest}:
      Sigma<&2, &2, Val.Scoped(ns, l, x), _ => Frames.Scoped(ns, l, rest)>
    case Con{M.Frame.fun{q, f}, rest}:
      Sigma<&2, &2, Val.Scoped(ns, l, f), _ => Frames.Scoped(ns, l, rest)>
    case Con{M.Frame.let{f, +env}, rest}:
      Sigma<&2, &2, Sigma<&2, &2, Tm.Closed(ns, f, 1n+Env.len(env)), _ => Env.Scoped(ns, l, env)>, _ => Frames.Scoped(ns, l, rest)>
    case Con{M.Frame.rwt{P, f, +env}, rest}:
      Sigma<&2, &2, Sigma<&2, &2, Tm.Closed(ns, P, 2n+Env.len(env)), _ => Sigma<&2, &2, Tm.Closed(ns, f, Env.len(env)), _ => Env.Scoped(ns, l, env)>>, _ => Frames.Scoped(ns, l, rest)>
    case Con{M.Frame.min_a{b, +env}, rest}:
      Sigma<&2, &2, Sigma<&2, &2, Tm.Closed(ns, b, Env.len(env)), _ => Env.Scoped(ns, l, env)>, _ => Frames.Scoped(ns, l, rest)>
    case Con{M.Frame.min_b{a}, rest}:
      Sigma<&2, &2, Val.Scoped(ns, l, a), _ => Frames.Scoped(ns, l, rest)>
    case Con{M.Frame.tup_a{q, b, +env}, rest}:
      Sigma<&2, &2, Sigma<&2, &2, Tm.Closed(ns, b, Env.len(env)), _ => Env.Scoped(ns, l, env)>, _ => Frames.Scoped(ns, l, rest)>
    case Con{M.Frame.tup_b{q, a}, rest}:
      Sigma<&2, &2, Val.Scoped(ns, l, a), _ => Frames.Scoped(ns, l, rest)>
    case Con{M.Frame.walk{d, sp, tree, +env, q, args}, rest}:
      Sigma<&2, &2, Sigma<&2, &2, Val.Scoped(ns, l, M.Val.Rigid{M.Head.Def{d}, sp}), _ => Sigma<&2, &2, Tm.Closed(ns, tree, Env.len(env)), _ => Sigma<&2, &2, Env.Scoped(ns, l, env), _ => Args.Scoped(ns, l, args)>>>, _ => Frames.Scoped(ns, l, rest)>

# the state of the machine is well scoped: the mode, and each frame of k
def State.Scoped(+ns: Sh.Names, +l: Nat, mode: M.Mode, k: List<&2, M.Frame>) -> Data:
  match mode:
    case M.Mode.eval{t, +env}:
      Sigma<&2, &2, Sigma<&2, &2, Tm.Closed(ns, t, Env.len(env)), _ => Env.Scoped(ns, l, env)>, _ => Frames.Scoped(ns, l, k)>
    case M.Mode.ret{v}:
      Sigma<&2, &2, Val.Scoped(ns, l, v), _ => Frames.Scoped(ns, l, k)>
    case M.Mode.call{f, q, x}:
      Sigma<&2, &2, Sigma<&2, &2, Val.Scoped(ns, l, f), _ => Val.Scoped(ns, l, x)>, _ => Frames.Scoped(ns, l, k)>
    case M.Mode.walk{d, sp, tree, +env, args}:
      Sigma<&2, &2, Sigma<&2, &2, Val.Scoped(ns, l, M.Val.Rigid{M.Head.Def{d}, sp}), _ => Sigma<&2, &2, Tm.Closed(ns, tree, Env.len(env)), _ => Sigma<&2, &2, Env.Scoped(ns, l, env), _ => Args.Scoped(ns, l, args)>>>, _ => Frames.Scoped(ns, l, k)>
    case M.Mode.push{frame, then}:
      State.Scoped(ns, l, then, Con{frame, k})
