import Base
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as Ev
import ./impl.bend as Th
import ./live.bend as Lv
import ./proofs/typed_data.bend as TD

# Claims
# ======
#
# What typing and the live check say of a run of Eval. The statements are those of
# bend/bend2/bendtt.lean (Claims), on the functions of src/Eval. A claim is a type here; its
# proof is a def of that type.
#
#   Claim.keeps_live   a step keeps a closed live term closed and live (Lean: ev, pars_closed)
#   Claim.reduces      a step is a reduction (Lean: eval_pars)
#   Claim.keeps_type   a reduction keeps the type (Lean: sr)
#   Claim.value        a closed typed term with no step is a value (Lean: progress)
#   Claim.equation     a value at an equation is {==}, and its sides convert (Lean: canon_eql)
#
# No claim here says that each run ends: Bend can not prove that of all that its own check
# accepts, since a program could then run itself and give the opposite answer.

# Live
# ----

# each of the defs rest, from the index i on, has a closed body that passes the live check
def Defs.are_live(rest: List<&2, Bk.Def>, +i: Nat, +ds: List<&2, Bk.Def>) -> Bool:
  match rest:
    case Nil{}:
      True{}
    case Con{Bk.Def{_, _, +v, _}, tail}:
      (Th.Term.is_closed(v, 0n) && Lv.Def.is_live(ds, i, v)) && Defs.are_live(tail, 1n+i, ds)

def Book.is_live(+ds: List<&2, Bk.Def>) -> Bool:
  Defs.are_live(ds, 0n, ds)

# t is closed and live outside of the book: it may call each def
def Term.is_live(+ds: List<&2, Bk.Def>, +t: Bk.Term) -> Bool:
  Th.Term.is_closed(t, 0n) && Lv.Term.live(t, Lv.Guard{ds, List.length(&2, Bk.Def, ds), Nil{}, Nil{}, Nil{}}, True{})

def Claim.keeps_live() -> Type:
  @+ds: List<&2, Bk.Def> -> @book: {Book.is_live(ds) == True{} : Bool} ->
  @+t: Bk.Term -> @+u: Bk.Term -> @live: {Term.is_live(ds, t) == True{} : Bool} -> @step: {Ev.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>} ->
  {Term.is_live(ds, u) == True{} : Bool}

# Typed
# -----

# each of the defs rest is typed in the book ds (Th.Def.Typed, as Data)
def Defs.Typed(-ds: List<&2, Bk.Def>, rest: List<&2, Bk.Def>) -> Data:
  match rest:
    case Nil{}:
      Unit
    case Con{Bk.Def{_, T, v, _}, tail}:
      Sigma<&2, &2, TD.TypedD<ds, Nil{}, T, Th.Term.T1()>, _ => Sigma<&2, &2, TD.TypedD<ds, Nil{}, v, T>, _ => Defs.Typed(ds, tail)>>

def Claim.reduces() -> Type:
  @+ds: List<&2, Bk.Def> -> @book: {Book.is_live(ds) == True{} : Bool} ->
  @+t: Bk.Term -> @+u: Bk.Term -> @step: {Ev.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>} ->
  Th.Pars<ds, t, u>

def Claim.keeps_type() -> Type:
  @+ds: List<&2, Bk.Def> -> @+book: Defs.Typed(ds, ds) ->
  @-G: List<&2, Bk.Term> -> @+t: Bk.Term -> @+u: Bk.Term -> @+T: Bk.Term -> @typed: TD.TypedD<ds, G, t, T> -> @p: Th.Par<ds, t, u> ->
  TD.TypedD<ds, G, u, T>

def Claim.value() -> Type:
  @+ds: List<&2, Bk.Def> -> @+book: Defs.Typed(ds, ds) -> @+live: {Book.is_live(ds) == True{} : Bool} ->
  @+t: Bk.Term -> @+T: Bk.Term -> @typed: TD.TypedD<ds, Nil{}, t, T> -> @ends: {Ev.Eval.step(ds, t) == None{} : Maybe<Bk.Term>} ->
  {Ev.Eval.vals(ds, t, False{}) == True{} : Bool}

def Claim.equation() -> Type:
  @+ds: List<&2, Bk.Def> -> @+book: Defs.Typed(ds, ds) -> @+live: {Book.is_live(ds) == True{} : Bool} ->
  @+t: Bk.Term -> @+a: Bk.Term -> @+b: Bk.Term -> @+A: Bk.Term -> @typed: TD.TypedD<ds, Nil{}, t, Bk.Term.Eql{a, b, A}> ->
  @value: {Ev.Eval.vals(ds, t, False{}) == True{} : Bool} ->
  Sigma<{t == Bk.Term.Rfl{} : Bk.Term}, _ => Th.Conv<ds, a, b>>
