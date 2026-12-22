import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../Code/impl.bend as Cd

# Faces
# =====
#
# What the callers of a def know of it before they look into its body.

type Face is Data:
  # a function, whose calls give it as many arguments as ds has; True{}: a dead
  # one. No path of its case tree needs fewer
  Face.fun{ds: List<&2, Bool>}
  # a code to run
  Face.run{}

# the arguments that a path takes: None{} when no path ends
def Flags.lam(d: Bool, r: Maybe<&2, List<&2, Bool>>) -> Maybe<&2, List<&2, Bool>>:
  match r:
    case Some{ds}:
      Some{Con{d, ds}}
    case None{}:
      None{}

# a pair in place of the next two arguments
def Flags.prj(r: Maybe<&2, List<&2, Bool>>) -> Maybe<&2, List<&2, Bool>>:
  match r:
    case Some{Con{_, Con{_, ds}}}:
      Some{Con{False{}, ds}}
    case Some{_}:
      Some{[False{}]}
    case None{}:
      None{}

# the shorter list
def Flags.min(a: List<&2, Bool>, b: List<&2, Bool>) -> List<&2, Bool>:
  match a b:
    case Con{x, xs} Con{_, ys}:
      Con{x, Flags.min(xs, ys)}
    case _ _:
      Nil{}

# a label, which only the case h takes
def Flags.mat(h: Maybe<&2, List<&2, Bool>>, m: Maybe<&2, List<&2, Bool>>) -> Maybe<&2, List<&2, Bool>>:
  match h m:
    case Some{xs} Some{Con{_, ys}}:
      Some{Con{False{}, Flags.min(xs, ys)}}
    case Some{_} Some{Nil{}}:
      Some{[False{}]}
    case Some{xs} None{}:
      Some{Con{False{}, xs}}
    case None{} Some{Con{_, ys}}:
      Some{Con{False{}, ys}}
    case None{} Some{Nil{}}:
      Some{[False{}]}
    case None{} None{}:
      None{}

def Flags.app(r: Maybe<&2, List<&2, Bool>>) -> Maybe<&2, List<&2, Bool>>:
  match r:
    case Some{Con{_, ds}}:
      Some{ds}
    case r0:
      r0

# the arguments of the shortest path of the case tree t
def Term.flags(t: Bk.Term) -> Maybe<&2, List<&2, Bool>>:
  match t:
    case Bk.Term.Lam{q, b}:
      Flags.lam(Cd.Quan.is_dead(q), Term.flags(b))
    case Bk.Term.Prj{h}:
      Flags.prj(Term.flags(h))
    case Bk.Term.Mat{_, h, m}:
      Flags.mat(Term.flags(h), Term.flags(m))
    case Bk.Term.Efq{}:
      None{}
    case Bk.Term.App{_, f, Bk.Term.Var{_}}:
      Flags.app(Term.flags(f))
    case _:
      Some{Nil{}}

# the most arguments that a call gives at once
def Face.limit() -> Nat:
  16n

def Flags.take(n: Nat, ds: List<&2, Bool>) -> List<&2, Bool>:
  match n ds:
    case 1n+p Con{d, rest}:
      Con{d, Flags.take(p, rest)}
    case _ _:
      Nil{}

def Face.if(takes: Bool, ds: Maybe<&2, List<&2, Bool>>) -> Face:
  match takes ds:
    case True{} Some{Con{d, rest}}:
      Face.fun{Flags.take(Face.limit(), Con{d, rest})}
    case True{} _:
      Face.fun{[False{}]}
    case False{} _:
      Face.run{}

# the face of a def whose body is v
def Face.of(+v: Bk.Term) -> Face:
  Face.if(El.Term.takes(v), Term.flags(v))

def Face.args(f: Face) -> List<&2, Bool>:
  match f:
    case Face.fun{ds}:
      ds
    case Face.run{}:
      Nil{}

# a function of a dead argument
def Face.is_dead(f: Face) -> Bool:
  match f:
    case Face.fun{Con{d, _}}:
      d
    case _:
      False{}
