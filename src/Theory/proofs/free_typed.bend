import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../../Solver/Core/proofs/meaning.bend as Mg
import ../impl.bend as Th
import ./subst.bend as Sb
import ./meta_subst.bend as MS
import ./meta_fits.bend as MF
import ./typed_data.bend as TD
import ./typed_shift.bend as TS
import ./typed_subst.bend as TB
import ./typed_open.bend as TO
import ./free.bend as Fr
import ./act.bend as At

# Typing with free variables that are Refs
# ========================================
#
# A solver's context is a list of cells, the last one first: the term of a variable (a free one, or its value)
# and its type. Each cell is one index of the kernel's context, also a cell with a value: Bd puts the indexes
# in place of the free variables of the levels below l, and typed_let takes a value out again.

type Cell is Data:
  Cell{x: Bk.Term, t: Bk.Term}

def Cells() -> Data:
  List<&2, Cell>

def Cells.len(cs: Cells) -> Nat:
  match cs:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Cells.len(rest)

def free.len2(cs: Cells) -> Bk.Term:
  Fr.Term.free(1n+Cells.len(cs))


def free.len(cs: Cells) -> Bk.Term:
  Fr.Term.free(Cells.len(cs))


# T with an index for each free variable below l, under d binders
def Bd(+l: Nat, T: Bk.Term, +d: Nat) -> Bk.Term:
  At.Term.bound(T, 0n, l, d)

def Below(-l: Nat, -T: Bk.Term) -> Data:
  K.Yes(Mg.Term.below(T, l))

# the context of the kernel
def Ctx(cs: Cells) -> List<&2, Bk.Term>:
  match cs:
    case Nil{}:
      cs
    case Con{Cell{_, T}, +rest}:
      Con{Bd(Cells.len(rest), T, 0n), Ctx(rest)}

type GoodCell<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -l: Nat, -X: Bk.Term, -T: Bk.Term, -R: Data> is Data:
  GoodCell{
    bx: Below(1n+l, X), bt: Below(l, T), p: TD.TypedD<ds, Con{Bd(l, T, 0n), G}, Bd(1n+l, X, 0n), Bd(1n+l, T, 0n)>, r: R}

# the term of each cell has the cell's type
def Good(-ds: List<&2, Bk.Def>, cs: Cells) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{Cell{+X, +T}, +rest}:
      GoodCell<ds, Ctx(rest), Cells.len(rest), X, T, Good(ds, rest)>

# Levels
# ------

# a term with one index more, and any term put in for it
def unup(+T: Bk.Term, +x: Bk.Term) -> {Ev.Term.inst(Th.Term.up(T), x) == T : Bk.Term}:
  %Equal.sym(Bk.Term, T, Ev.Term.subst(T, Nil{}, 0n), Sb.subst_nil(T, 0n)) : {Ev.Term.inst(Th.Term.up(T), x) == _ : Bk.Term}
  TB.subst_up(T, x, Nil{})

# one level more is one index more, when the variable of that level is not in T
def bound_more(+l: Nat, +T: Bk.Term, +h: Below(l, T)) -> {Bd(1n+l, T, 0n) == Th.Term.up(Bd(l, T, 0n)) : Bk.Term}:
  %MS.bound_shift(T, 0n, l, 1n, 0n, 0n) : {Bd(1n+l, T, 0n) == _ : Bk.Term}
  %Fr.bound_open(Th.Term.up(T), 0n, l, Fr.below_shift(T, l, 1n, 0n, h)) : {Bd(1n+l, T, 0n) == _ : Bk.Term}
  %Equal.sym(Bk.Term, Ev.Term.inst(Th.Term.up(T), Fr.Term.free(l)), T, unup(T, Fr.Term.free(l))) : {Bd(1n+l, T, 0n) == Bd(1n+l, _, 0n) : Bk.Term}
  {==}

def below_more(+l: Nat, +T: Bk.Term, +h: Below(l, T)) -> Below(1n+l, T):
  Fr.below_up(T, l, 1n+l, K.le.succ(l, l, K.le.refl(l)), h)

# the types of a term with one level more
def typed_more(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +A: Bk.Term, +l: Nat, +t: Bk.Term, +T: Bk.Term, +ht: Below(l, t), +hT: Below(l, T), p: TD.TypedD<ds, G, Bd(l, t, 0n), Bd(l, T, 0n)>) -> TD.TypedD<ds, Con{A, G}, Bd(1n+l, t, 0n), Bd(1n+l, T, 0n)>:
  %Equal.sym(Bk.Term, Bd(1n+l, t, 0n), Th.Term.up(Bd(l, t, 0n)), bound_more(l, t, ht)) : TD.TypedD<ds, Con{A, G}, _, Bd(1n+l, T, 0n)>
  %Equal.sym(Bk.Term, Bd(1n+l, T, 0n), Th.Term.up(Bd(l, T, 0n)), bound_more(l, T, hT)) : TD.TypedD<ds, Con{A, G}, Th.Term.up(Bd(l, t, 0n)), _>
  TS.typed_up(ds, G, Bd(l, t, 0n), Bd(l, T, 0n), A, p)

# a free variable has the index 0 in the context that ends with it
def bound_free(+l: Nat) -> {Bk.Term.Var{0n} == Bd(1n+l, Fr.Term.free(l), 0n) : Bk.Term}:
  %Fr.index_free(0n, 1n+l, l) : {Bk.Term.Var{0n} == At.Ref.bound(_, Con{Word.zero(8n), Mg.Zeros(l)}, 0n) : Bk.Term}
  %Fr.pass_last(0n, l) : {Bk.Term.Var{0n} == At.Ref.bound(_, Con{Word.zero(8n), Mg.Zeros(l)}, 0n) : Bk.Term}
  {==}

# Cells
# -----

def good_free(+ds: List<&2, Bk.Def>, -cs: Cells, +l: Nat, el: {Cells.len(cs) == l : Nat}, +T: Bk.Term, +h: Below(l, T), g: Good(ds, cs)) -> Good(ds, Con{Cell{Fr.Term.free(l), T}, cs}):
  %Equal.sym(Nat, Cells.len(cs), l, el) : GoodCell<ds, Ctx(cs), _, Fr.Term.free(l), T, Good(ds, cs)>
  GoodCell{Fr.below_free(l), h, (
    %bound_free(l) : TD.TypedD<ds, Con{Bd(l, T, 0n), Ctx(cs)}, _, Bd(1n+l, T, 0n)>
    TD.TypedD.var{0n, Bd(l, T, 0n), {==}, {==}, bound_more(l, T, h)}
  ), g}

def Cells.get(cs: Cells, i: Nat) -> Maybe<Cell>:
  match cs i:
    case Nil{} _:
      None{}
    case Con{y, _} 0n:
      Some{y}
    case Con{_, rest} 1n+j:
      Cells.get(rest, j)

# the variable of a cell, in the whole context
type Got<-ds: List<&2, Bk.Def>, -cs: Cells, -X: Bk.Term, -T: Bk.Term> is Data:
  Got{bx: Below(Cells.len(cs), X), bt: Below(Cells.len(cs), T), p: TD.TypedD<ds, Ctx(cs), Bd(Cells.len(cs), X, 0n), Bd(Cells.len(cs), T, 0n)>}

def Cell.x(m: Maybe<Cell>) -> Bk.Term:
  match m:
    case Some{Cell{x, _}}:
      x
    case None{}:
      Bk.Term.Rfl{}

def Cell.t(m: Maybe<Cell>) -> Bk.Term:
  match m:
    case Some{Cell{_, t}}:
      t
    case None{}:
      Bk.Term.Rfl{}

def good_get(+ds: List<&2, Bk.Def>, cs: Cells, i: Nat, +X: Bk.Term, +T: Bk.Term, +e: {Cells.get(cs, i) == Some{Cell{X, T}} : Maybe<Cell>}, g: Good(ds, cs)) -> Got<ds, cs, X, T>:
  match cs i g:
    case Nil{} _ _:
      Empty.absurd(Got<ds, cs, X, T>, (%e : {\{None: Unit; \{Some: _ => Empty; \{}}} : Maybe<Cell> -> Type}(_); Unit{}))
    case Con{Cell{+Y, +V}, +rest} 0n GoodCell{+bx, +bt, p, _}:
      %e : Got<ds, cs, Cell.x(_), T>
      %e : Got<ds, cs, Y, Cell.t(_)>
      Got{bx, below_more(Cells.len(rest), V, bt), p}
    case Con{Cell{+Y, +V}, +rest} 1n+j GoodCell{_, _, _, r}:
      {\{Got: +bx2 => +bt2 => p2 => Got{ below_more(Cells.len(rest), X, bx2), below_more(Cells.len(rest), T, bt2), typed_more(ds, Ctx(rest), Bd(Cells.len(rest), V, 0n), Cells.len(rest), X, T, bx2, bt2, p2)}; \{}} : @g2: Got<ds, rest, X, T> -> Got<ds, Con{Cell{Y, V}, rest}, X, T>}(good_get(ds, rest, j, X, T, e, r))

# Conversion and fitting
# ----------------------

def typed_fits(+ds: List<&2, Bk.Def>, +so: Fr.Solid(ds), -G: List<&2, Bk.Term>, +l: Nat, -t: Bk.Term, +U: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, G, t, Bd(l, U, 0n)>, f: TD.FitsD<ds, U, T>) -> TD.TypedD<ds, G, t, Bd(l, T, 0n)>:
  TD.TypedD.conv{Bd(l, U, 0n), p, Fr.fits_bound(ds, U, T, f, so, 0n, l, 0n)}

def typed_run(+ds: List<&2, Bk.Def>, +so: Fr.Solid(ds), -G: List<&2, Bk.Term>, +l: Nat, -t: Bk.Term, +U: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, G, t, Bd(l, U, 0n)>, r: MF.Run<ds, U, T>) -> TD.TypedD<ds, G, t, Bd(l, T, 0n)>:
  typed_fits(ds, so, G, l, t, U, T, p, TD.FitsD.conv{TD.ConvD{T, r, MF.Run.refl{{==}}}})

# a ∀ whose domain runs to W, for one on W
def typed_dom(+ds: List<&2, Bk.Def>, +so: Fr.Solid(ds), -G: List<&2, Bk.Term>, +l: Nat, -t: Bk.Term, +q: Bk.Quan, +D: Bk.Term, +W: Bk.Term, +P: Bk.Term, r: MF.Run<ds, D, W>, p: TD.TypedD<ds, G, t, Bd(l, Bk.Term.All{q, W, P}, 0n)>) -> TD.TypedD<ds, G, t, Bd(l, Bk.Term.All{q, D, P}, 0n)>:
  typed_fits(ds, so, G, l, t, Bk.Term.All{q, W, P}, Bk.Term.All{q, D, P}, p, TD.FitsD.all{q, W, P, D, P, TD.FitsD.conv{TD.ConvD{W, r, MF.Run.refl{{==}}}}, TD.FitsD.conv{TD.ConvD.refl(ds, P)}, {==}, {==}})

# Binders
# -------

def open(+l: Nat, +F: Bk.Term, +h: Below(l, F)) -> {Bd(1n+l, Ev.Term.inst(F, Fr.Term.free(l)), 0n) == Bd(l, F, 1n) : Bk.Term}:
  Fr.bound_open(F, 0n, l, h)

def typed_opened(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +l: Nat, +F: Bk.Term, +K: Bk.Term, +hF: Below(l, F), +hK: Below(l, K), p: TD.TypedD<ds, G, Bd(1n+l, Ev.Term.inst(F, Fr.Term.free(l)), 0n), Bd(1n+l, Ev.Term.inst(K, Fr.Term.free(l)), 0n)>) -> TD.TypedD<ds, G, Bd(l, F, 1n), Bd(l, K, 1n)>:
  %open(l, F, hF) : TD.TypedD<ds, G, _, Bd(l, K, 1n)>
  %open(l, K, hK) : TD.TypedD<ds, G, Bd(1n+l, Ev.Term.inst(F, Fr.Term.free(l)), 0n), _>
  p

def kindof_bound(q: Bk.Quan, +l: Nat, +g: Bk.Term) -> {Bd(l, Th.Term.kindof(q, g), 0n) == Th.Term.kindof(q, Bd(l, g, 0n)) : Bk.Term}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# the body of a let has the value of its variable
def rule_let(+ds: List<&2, Bk.Def>, +so: Fr.Solid(ds), -G: List<&2, Bk.Term>, +l: Nat, +q: Bk.Quan, +X: Bk.Term, +V: Bk.Term, +V2: Bk.Term, +F: Bk.Term, +Y: Bk.Term, +pv: TD.TypedD<ds, G, Bd(l, X, 0n), Bd(l, V, 0n)>, r: MF.Run<ds, V, V2>, pd: TD.TypedD.data(ds, G, q, Bd(l, V2, 0n)), +hX: Below(l, X), +hF: Below(l, F), +hY: Below(l, Y), pf: TD.TypedD<ds, Con{Bd(l, V, 0n), G}, Bd(1n+l, Ev.Term.inst(F, X), 0n), Bd(1n+l, Y, 0n)>) -> TD.TypedD<ds, G, Bd(l, Bk.Term.Let{q, X, F}, 0n), Bd(l, Y, 0n)>:
  +t1 = Ev.Term.inst(F, X)
  TD.TypedD.lett{q, Bd(l, X, 0n), Bd(l, V2, 0n), Bd(l, F, 1n), typed_run(ds, so, G, l, Bd(l, X, 0n), V, V2, pv, r), pd, (
    %MS.bound_inst(F, X, 0n, l, 0n) : TD.TypedD<ds, G, _, Bd(l, Y, 0n)>
    %unup(Bd(l, t1, 0n), Bd(l, X, 0n)) : TD.TypedD<ds, G, _, Bd(l, Y, 0n)>
    %unup(Bd(l, Y, 0n), Bd(l, X, 0n)) : TD.TypedD<ds, G, Ev.Term.inst(Th.Term.up(Bd(l, t1, 0n)), Bd(l, X, 0n)), _>
    TO.typed_inst(ds, G, Bd(l, V, 0n), Bd(l, X, 0n), Th.Term.up(Bd(l, t1, 0n)), Th.Term.up(Bd(l, Y, 0n)), (
      %bound_more(l, t1, Fr.below_inst(F, X, l, hF, hX)) : TD.TypedD<ds, Con{Bd(l, V, 0n), G}, _, Th.Term.up(Bd(l, Y, 0n))>
      %bound_more(l, Y, hY) : TD.TypedD<ds, Con{Bd(l, V, 0n), G}, Bd(1n+l, t1, 0n), _>
      pf
    ), pv)
  ), {==}}
# Calls and pairs
# ---------------


def rule_tup(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +l: Nat, +q: Bk.Quan, +X: Bk.Term, +Y: Bk.Term, +A: Bk.Term, +K: Bk.Term, px: TD.TypedD<ds, G, Bd(l, X, 0n), Bd(l, A, 0n)>, py: TD.TypedD<ds, G, Bd(l, Y, 0n), Bd(l, Ev.Term.inst(K, X), 0n)>) -> TD.TypedD<ds, G, Bd(l, Bk.Term.Tup{q, X, Y}, 0n), Bd(l, Bk.Term.Sig{q, A, K}, 0n)>:
  TD.TypedD.tup{q, Bd(l, X, 0n), Bd(l, Y, 0n), Bd(l, A, 0n), Bd(l, K, 1n), px, (%MS.bound_inst(K, X, 0n, l, 0n) : TD.TypedD<ds, G, Bd(l, Y, 0n), _>; py), {==}, {==}}
# Enums
# -----


# Rewrites
# --------

# h in place of the index 0 of P, and x in place of the index 1
def At2(P: Bk.Term, h: Bk.Term, x: Bk.Term) -> Bk.Term:
  Ev.Term.subst(P, [h, x], 0n)

def at2_bound(+P: Bk.Term, +h: Bk.Term, +x: Bk.Term, +l: Nat) -> {Bd(l, At2(P, h, x), 0n) == Ev.Term.inst(Ev.Term.inst(Bd(l, P, 2n), Th.Term.up(Bd(l, h, 0n))), Bd(l, x, 0n)) : Bk.Term}:
  -t1 = Ev.Term.inst(Ev.Term.inst(P, Th.Term.up(h)), x)
  %{(%Equal.sym(Bk.Term, At2(P, h, x), Ev.Term.subst(Ev.Term.subst(P, [x], 1n), [h], 0n), Sb.subst_inst.at(P, [x], h, 0n)) : {t1 == _ : Bk.Term}; %unup(h, x) : {t1 == Ev.Term.subst(Ev.Term.subst(P, [x], 1n), [_], 0n) : Bk.Term}; MS.inst_subst(P, Th.Term.up(h), [x], 0n)) : {t1 == At2(P, h, x) : Bk.Term}} : {Bd(l, _, 0n) == Ev.Term.inst(Ev.Term.inst(Bd(l, P, 2n), Th.Term.up(Bd(l, h, 0n))), Bd(l, x, 0n)) : Bk.Term}
  %MS.bound_shift(h, 0n, l, 1n, 0n, 0n) : {Bd(l, t1, 0n) == Ev.Term.inst(Ev.Term.inst(Bd(l, P, 2n), _), Bd(l, x, 0n)) : Bk.Term}
  %MS.bound_inst(P, Th.Term.up(h), 0n, l, 1n) : {Bd(l, t1, 0n) == Ev.Term.inst(_, Bd(l, x, 0n)) : Bk.Term}
  MS.bound_inst(Ev.Term.inst(P, Th.Term.up(h)), x, 0n, l, 0n)

def good_value(+ds: List<&2, Bk.Def>, -cs: Cells, +l: Nat, el: {Cells.len(cs) == l : Nat}, +X: Bk.Term, +T: Bk.Term, +hx: Below(l, X), +h: Below(l, T), p: TD.TypedD<ds, Ctx(cs), Bd(l, X, 0n), Bd(l, T, 0n)>, g: Good(ds, cs)) -> Good(ds, Con{Cell{X, T}, cs}):
  %Equal.sym(Nat, Cells.len(cs), l, el) : GoodCell<ds, Ctx(cs), _, X, T, Good(ds, cs)>
  GoodCell{below_more(l, X, hx), h, typed_more(ds, Ctx(cs), Bd(l, T, 0n), l, X, T, hx, h, p), g}
