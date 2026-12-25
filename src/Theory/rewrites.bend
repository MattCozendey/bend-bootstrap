import Base
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as Ev
import ../Solver/spec.bend as Sv
import ./impl.bend as Th
import ./claims.bend as Cl
import ./ends.bend as En
import ./proofs/typed_data.bend as TD

# Laws as rewrites
# ================
#
# The claim that lets the compiler use a law that the user proved: a def whose type is an equation
# of two calls, slow == fast, says that both give one result, so it may run either one.
#
#   Claim.one_result   at any closed typed arguments, a run of one side of a proven equation to a
#                      plain value gives a run of the other side to the same value

# x is closed, and a live term where the quantity q is live
def Arg.Live(q: Bk.Quan, +ds: List<&2, Bk.Def>, +x: Bk.Term) -> Data:
  match q:
    case Bk.Quan.Q0{}:
      {Th.Term.is_closed(x, 0n) == True{} : Bool}
    case _:
      {Cl.Term.is_live(ds, x) == True{} : Bool}

# the arguments xs are closed, and the live ones are live terms
def Args.are_live(+ds: List<&2, Bk.Def>, xs: List<&2, Ev.Arg>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Ev.Arg{q, +x}, rest}:
      Sigma<&2, &2, Arg.Live(q, ds, x), _ => Args.are_live(ds, rest)>

# the type T, at the arguments xs, is the equation {a == b : A}: each argument is typed at its
# binder's domain (Sv.Statement.At, as Data and with the quantities of the arguments)
def Equation.At(-ds: List<&2, Bk.Def>, xs: List<&2, Ev.Arg>, T: Bk.Term, a: Bk.Term, b: Bk.Term, A: Bk.Term) -> Data:
  match xs:
    case Nil{}:
      {T == Bk.Term.Eql{a, b, A} : Bk.Term}
    case Con{Ev.Arg{q, x}, rest}:
      Sigma<&2, &2, Bk.Term, D => Sigma<&2, &2, Bk.Term, C => Sigma<&2, &2, {T == Bk.Term.All{q, D, C} : Bk.Term}, _ =>
        Sigma<&2, &2, TD.TypedD<ds, Nil{}, x, D>, _ => Equation.At(ds, rest, Ev.Term.inst(C, x), a, b, A)>>>>

# t runs to u
def Runs(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term) -> Type:
  Sigma<Nat, n => {Ev.Eval.steps(n, ds, t) == Some{u} : Maybe<Bk.Term>}>

# when a runs to u, b does
def Follows(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -u: Bk.Term) -> Type:
  Runs(ds, a, u) -> Runs(ds, b, u)

def Claim.one_result() -> Type:
  @+ds: List<&2, Bk.Def> -> @+book: Cl.Defs.Typed(ds, ds) -> @+live: {Cl.Book.is_live(ds) == True{} : Bool} -> @+short: {En.Book.is_short(ds) == True{} : Bool} ->
  @+k: List<&2, Word(8n)> -> @+n: List<&2, Word(8n)> -> @+T: Bk.Term -> @+v: Bk.Term -> @+o: Bool -> @+has: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>} ->
  @+xs: List<&2, Ev.Arg> -> @+args: Args.are_live(ds, xs) ->
  @+a: Bk.Term -> @+b: Bk.Term -> @+A: Bk.Term -> @+at: Equation.At(ds, xs, T, a, b, A) ->
  @+la: {Cl.Term.is_live(ds, a) == True{} : Bool} -> @+lb: {Cl.Term.is_live(ds, b) == True{} : Bool} ->
  @+u: Bk.Term -> @+plain: {Sv.Term.is_plain(u) == True{} : Bool} ->
  Sigma<Follows(ds, a, b, u), _ => Follows(ds, b, a, u)>
