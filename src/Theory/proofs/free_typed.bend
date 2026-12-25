import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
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

# T with an index for each free variable below l, under d binders
def Bd(+l: Nat, T: Bk.Term, +d: Nat) -> Bk.Term:
  Fr.Term.bound(T, 0n, l, d)

def Below(-l: Nat, -T: Bk.Term) -> Data:
  {Mg.Term.below(T, l) == True{} : Bool}

# the context of the kernel
def Ctx(cs: Cells) -> List<&2, Bk.Term>:
  match cs:
    case Nil{}:
      Nil{}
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
  Equal.trans(Bk.Term, Ev.Term.inst(Th.Term.up(T), x), Ev.Term.subst(T, Nil{}, 0n), T, TB.subst_up(T, x, Nil{}), Equal.sym(Bk.Term, T, Ev.Term.subst(T, Nil{}, 0n), Sb.subst_nil(T, 0n)))

# one level more is one index more, when the variable of that level is not in T
def bound_more(+l: Nat, +T: Bk.Term, +h: Below(l, T)) -> {Bd(1n+l, T, 0n) == Th.Term.up(Bd(l, T, 0n)) : Bk.Term}:
  %Fr.bound_shift(T, 0n, l, 1n, 0n, 0n) : {Bd(1n+l, T, 0n) == _ : Bk.Term}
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
  %Fr.index_free(0n, 1n+l, l) : {Bk.Term.Var{0n} == Fr.Ref.bound(_, Con{Word.zero(8n), Mg.Zeros(l)}, 0n) : Bk.Term}
  %Fr.pass_last(0n, l) : {Bk.Term.Var{0n} == Fr.Ref.bound(_, Con{Word.zero(8n), Mg.Zeros(l)}, 0n) : Bk.Term}
  {==}

# Cells
# -----

def good_free(+ds: List<&2, Bk.Def>, -cs: Cells, +l: Nat, el: {Cells.len(cs) == l : Nat}, +T: Bk.Term, +h: Below(l, T), g: Good(ds, cs)) -> Good(ds, Con{Cell{Fr.Term.free(l), T}, cs}):
  %Equal.sym(Nat, Cells.len(cs), l, el) : GoodCell<ds, Ctx(cs), _, Fr.Term.free(l), T, Good(ds, cs)>
  GoodCell{Fr.below_free(l), h, (
    %bound_free(l) : TD.TypedD<ds, Con{Bd(l, T, 0n), Ctx(cs)}, _, Bd(1n+l, T, 0n)>
    TD.TypedD.var{0n, Bd(l, T, 0n), {==}, {==}, bound_more(l, T, h)}
  ), g}

def good_value(+ds: List<&2, Bk.Def>, -cs: Cells, +l: Nat, el: {Cells.len(cs) == l : Nat}, +X: Bk.Term, +T: Bk.Term, +hx: Below(l, X), +h: Below(l, T), p: TD.TypedD<ds, Ctx(cs), Bd(l, X, 0n), Bd(l, T, 0n)>, g: Good(ds, cs)) -> Good(ds, Con{Cell{X, T}, cs}):
  %Equal.sym(Nat, Cells.len(cs), l, el) : GoodCell<ds, Ctx(cs), _, X, T, Good(ds, cs)>
  GoodCell{below_more(l, X, hx), h, typed_more(ds, Ctx(cs), Bd(l, T, 0n), l, X, T, hx, h, p), g}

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

def good_get.next(+ds: List<&2, Bk.Def>, +X: Bk.Term, +T: Bk.Term, +Y: Bk.Term, +V: Bk.Term, +rest: Cells, g: Got<ds, rest, X, T>) -> Got<ds, Con{Cell{Y, V}, rest}, X, T>:
  match g:
    case Got{+bx, +bt, p}:
      Got{
        below_more(Cells.len(rest), X, bx), below_more(Cells.len(rest), T, bt),
        typed_more(ds, Ctx(rest), Bd(Cells.len(rest), V, 0n), Cells.len(rest), X, T, bx, bt, p)}

def good_get(+ds: List<&2, Bk.Def>, cs: Cells, i: Nat, +X: Bk.Term, +T: Bk.Term, +e: {Cells.get(cs, i) == Some{Cell{X, T}} : Maybe<Cell>}, g: Good(ds, cs)) -> Got<ds, cs, X, T>:
  match cs i g:
    case Nil{} _ _:
      Empty.absurd(Got<ds, Nil{}, X, T>, (%e : {\{None: Unit; \{Some: _ => Empty; \{}}} : Maybe<Cell> -> Type}(_); Unit{}))
    case Con{Cell{+Y, +V}, +rest} 0n GoodCell{+bx, +bt, p, r}:
      %Equal.cong(Maybe<Cell>, Bk.Term, Cell.x, Some{Cell{Y, V}}, Some{Cell{X, T}}, e) : Got<ds, Con{Cell{Y, V}, rest}, _, T>
      %Equal.cong(Maybe<Cell>, Bk.Term, Cell.t, Some{Cell{Y, V}}, Some{Cell{X, T}}, e) : Got<ds, Con{Cell{Y, V}, rest}, Y, _>
      Got{bx, below_more(Cells.len(rest), V, bt), p}
    case Con{Cell{+Y, +V}, +rest} 1n+j GoodCell{bx, bt, p, r}:
      good_get.next(ds, X, T, Y, V, rest, good_get(ds, rest, j, X, T, e, r))

# Conversion and fitting
# ----------------------

def typed_fits(+ds: List<&2, Bk.Def>, +so: Fr.Solid(ds), -G: List<&2, Bk.Term>, +l: Nat, -t: Bk.Term, +U: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, G, t, Bd(l, U, 0n)>, f: TD.FitsD<ds, U, T>) -> TD.TypedD<ds, G, t, Bd(l, T, 0n)>:
  TD.TypedD.conv{Bd(l, U, 0n), p, Fr.fits_bound(ds, U, T, f, so, 0n, l, 0n)}

def typed_run(+ds: List<&2, Bk.Def>, +so: Fr.Solid(ds), -G: List<&2, Bk.Term>, +l: Nat, -t: Bk.Term, +U: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, G, t, Bd(l, U, 0n)>, r: MF.Run<ds, U, T>) -> TD.TypedD<ds, G, t, Bd(l, T, 0n)>:
  typed_fits(ds, so, G, l, t, U, T, p, TD.FitsD.conv{TD.ConvD{T, r, MF.Run.refl{{==}}}})

def typed_back(+ds: List<&2, Bk.Def>, +so: Fr.Solid(ds), -G: List<&2, Bk.Term>, +l: Nat, -t: Bk.Term, +U: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, G, t, Bd(l, T, 0n)>, r: MF.Run<ds, U, T>) -> TD.TypedD<ds, G, t, Bd(l, U, 0n)>:
  typed_fits(ds, so, G, l, t, T, U, p, TD.FitsD.conv{TD.ConvD{T, MF.Run.refl{{==}}, r}})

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

# the domain is checked as its weak head W
def rule_lam(+ds: List<&2, Bk.Def>, +so: Fr.Solid(ds), -G: List<&2, Bk.Term>, +l: Nat, +q: Bk.Quan, +p: Bk.Quan, +D: Bk.Term, +W: Bk.Term, +F: Bk.Term, +K: Bk.Term, el: {Ev.Quan.lives_as(p, q) == True{} : Bool}, r: MF.Run<ds, D, W>, pd: TD.TypedD.data(ds, G, q, Bd(l, W, 0n)), +hF: Below(l, F), +hK: Below(l, K), pf: TD.TypedD<ds, Con{Bd(l, D, 0n), G}, Bd(1n+l, Ev.Term.inst(F, Fr.Term.free(l)), 0n), Bd(1n+l, Ev.Term.inst(K, Fr.Term.free(l)), 0n)>) -> TD.TypedD<ds, G, Bd(l, Bk.Term.Lam{q, F}, 0n), Bd(l, Bk.Term.All{p, D, K}, 0n)>:
  TO.typed_lam(ds, G, q, p, Bd(l, D, 0n), Bd(l, W, 0n), Bd(l, K, 1n), Bd(l, F, 1n), el, MF.Run.pars(ds, Bd(l, D, 0n), Bd(l, W, 0n), Fr.run_bound(ds, D, W, r, so, 0n, l, 0n)), pd, typed_opened(ds, Con{Bd(l, D, 0n), G}, l, F, K, hF, hK, pf))

def rule_all(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +l: Nat, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, pA: TD.TypedD<ds, G, Bd(l, A, 0n), Th.Term.kindof(q, Th.Term.T1())>, +hB: Below(l, B), pB: TD.TypedD<ds, Con{Bd(l, A, 0n), G}, Bd(1n+l, Ev.Term.inst(B, Fr.Term.free(l)), 0n), Th.Term.T1()>) -> TD.TypedD<ds, G, Bd(l, Bk.Term.All{q, A, B}, 0n), Th.Term.T1()>:
  TD.TypedD.all{q, Bd(l, A, 0n), Bd(l, B, 1n), pA, typed_opened(ds, Con{Bd(l, A, 0n), G}, l, B, Th.Term.T1(), hB, {==}, pB), {==}, {==}}

def kindof_bound(q: Bk.Quan, +l: Nat, +g: Bk.Term) -> {Bd(l, Th.Term.kindof(q, g), 0n) == Th.Term.kindof(q, Bd(l, g, 0n)) : Bk.Term}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def rule_sig(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +l: Nat, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, +g: Bk.Term, pA: TD.TypedD<ds, G, Bd(l, A, 0n), Bd(l, Th.Term.kindof(q, Bk.Term.Typ{g}), 0n)>, +hB: Below(l, B), +hg: Below(l, g), pB: TD.TypedD<ds, Con{Bd(l, A, 0n), G}, Bd(1n+l, Ev.Term.inst(B, Fr.Term.free(l)), 0n), Bd(1n+l, Bk.Term.Typ{g}, 0n)>) -> TD.TypedD<ds, G, Bd(l, Bk.Term.Sig{q, A, B}, 0n), Bd(l, Bk.Term.Typ{g}, 0n)>:
  TD.TypedD.sig{q, Bd(l, A, 0n), Bd(l, B, 1n), Bd(l, g, 0n),
    (%kindof_bound(q, l, Bk.Term.Typ{g}) : TD.TypedD<ds, G, Bd(l, A, 0n), _>; pA),
    (%bound_more(l, g, hg) : TD.TypedD<ds, Con{Bd(l, A, 0n), G}, Bd(l, B, 1n), Bk.Term.Typ{_}>;
     %open(l, B, hB) : TD.TypedD<ds, Con{Bd(l, A, 0n), G}, _, Bk.Term.Typ{Bd(1n+l, g, 0n)}>;
     pB), {==}, {==}}

# the body of a let has the value of its variable
def rule_let(+ds: List<&2, Bk.Def>, +so: Fr.Solid(ds), -G: List<&2, Bk.Term>, +l: Nat, +q: Bk.Quan, +X: Bk.Term, +V: Bk.Term, +V2: Bk.Term, +F: Bk.Term, +Y: Bk.Term, +pv: TD.TypedD<ds, G, Bd(l, X, 0n), Bd(l, V, 0n)>, r: MF.Run<ds, V, V2>, pd: TD.TypedD.data(ds, G, q, Bd(l, V2, 0n)), +hX: Below(l, X), +hF: Below(l, F), +hY: Below(l, Y), pf: TD.TypedD<ds, Con{Bd(l, V, 0n), G}, Bd(1n+l, Ev.Term.inst(F, X), 0n), Bd(1n+l, Y, 0n)>) -> TD.TypedD<ds, G, Bd(l, Bk.Term.Let{q, X, F}, 0n), Bd(l, Y, 0n)>:
  TD.TypedD.lett{q, Bd(l, X, 0n), Bd(l, V2, 0n), Bd(l, F, 1n), typed_run(ds, so, G, l, Bd(l, X, 0n), V, V2, pv, r), pd, (
    %Fr.bound_inst(F, X, 0n, l, 0n) : TD.TypedD<ds, G, _, Bd(l, Y, 0n)>
    %unup(Bd(l, Ev.Term.inst(F, X), 0n), Bd(l, X, 0n)) : TD.TypedD<ds, G, _, Bd(l, Y, 0n)>
    %unup(Bd(l, Y, 0n), Bd(l, X, 0n)) : TD.TypedD<ds, G, Ev.Term.inst(Th.Term.up(Bd(l, Ev.Term.inst(F, X), 0n)), Bd(l, X, 0n)), _>
    TO.typed_inst(ds, G, Bd(l, V, 0n), Bd(l, X, 0n), Th.Term.up(Bd(l, Ev.Term.inst(F, X), 0n)), Th.Term.up(Bd(l, Y, 0n)), (
      %bound_more(l, Ev.Term.inst(F, X), Fr.below_inst(F, X, l, hF, hX)) : TD.TypedD<ds, Con{Bd(l, V, 0n), G}, _, Th.Term.up(Bd(l, Y, 0n))>
      %bound_more(l, Y, hY) : TD.TypedD<ds, Con{Bd(l, V, 0n), G}, Bd(1n+l, Ev.Term.inst(F, X), 0n), _>
      pf
    ), pv)
  ), {==}}

# Calls and pairs
# ---------------

def rule_app(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +l: Nat, +q: Bk.Quan, +F: Bk.Term, +X: Bk.Term, +A: Bk.Term, +K: Bk.Term, pf: TD.TypedD<ds, G, Bd(l, F, 0n), Bd(l, Bk.Term.All{q, A, K}, 0n)>, px: TD.TypedD<ds, G, Bd(l, X, 0n), Bd(l, A, 0n)>) -> TD.TypedD<ds, G, Bd(l, Bk.Term.App{q, F, X}, 0n), Bd(l, Ev.Term.inst(K, X), 0n)>:
  TD.TypedD.app{q, Bd(l, F, 0n), Bd(l, X, 0n), Bd(l, A, 0n), Bd(l, K, 1n), pf, px, {==}, Fr.bound_inst(K, X, 0n, l, 0n)}

def rule_tup(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +l: Nat, +q: Bk.Quan, +X: Bk.Term, +Y: Bk.Term, +A: Bk.Term, +K: Bk.Term, px: TD.TypedD<ds, G, Bd(l, X, 0n), Bd(l, A, 0n)>, py: TD.TypedD<ds, G, Bd(l, Y, 0n), Bd(l, Ev.Term.inst(K, X), 0n)>) -> TD.TypedD<ds, G, Bd(l, Bk.Term.Tup{q, X, Y}, 0n), Bd(l, Bk.Term.Sig{q, A, K}, 0n)>:
  TD.TypedD.tup{q, Bd(l, X, 0n), Bd(l, Y, 0n), Bd(l, A, 0n), Bd(l, K, 1n), px, (%Fr.bound_inst(K, X, 0n, l, 0n) : TD.TypedD<ds, G, Bd(l, Y, 0n), _>; py), {==}, {==}}

def at_pair_bound(+r: Bk.Quan, +P: Bk.Term, +l: Nat) -> {Bd(l, Th.Term.at_pair(r, P), 2n) == Th.Term.at_pair(r, Bd(l, P, 1n)) : Bk.Term}:
  %Fr.bound_shift(P, 0n, l, 2n, 1n, 0n) : {Bd(l, Th.Term.at_pair(r, P), 2n) == Ev.Term.subst(_, [Bk.Term.Tup{r, Bk.Term.Var{1n}, Bk.Term.Var{0n}}], 0n) : Bk.Term}
  Fr.bound_inst(Ev.Term.shift(P, 2n, 1n), Bk.Term.Tup{r, Bk.Term.Var{1n}, Bk.Term.Var{0n}}, 0n, l, 2n)

def rule_prj(+ds: List<&2, Bk.Def>, +so: Fr.Solid(ds), -G: List<&2, Bk.Term>, +l: Nat, +q: Bk.Quan, +r: Bk.Quan, +H: Bk.Term, +D: Bk.Term, +A: Bk.Term, +B: Bk.Term, +P: Bk.Term, el: {Ev.Quan.live(q) == True{} : Bool}, rd: MF.Run<ds, D, Bk.Term.Sig{r, A, B}>, ph: TD.TypedD<ds, G, Bd(l, H, 0n), Bd(l, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Th.Term.at_pair(r, P)}}, 0n)>) -> TD.TypedD<ds, G, Bd(l, Bk.Term.Prj{H}, 0n), Bd(l, Bk.Term.All{q, D, P}, 0n)>:
  typed_dom(ds, so, G, l, Bd(l, Bk.Term.Prj{H}, 0n), q, D, Bk.Term.Sig{r, A, B}, P, rd,
    TD.TypedD.prj{q, r, Bd(l, H, 0n), Bd(l, A, 0n), Bd(l, B, 1n), Bd(l, P, 1n), el, (%at_pair_bound(r, P, l) : TD.TypedD<ds, G, Bd(l, H, 0n), Bk.Term.All{Ev.Quan.fld(r, q), Bd(l, A, 0n), Bk.Term.All{q, Bd(l, B, 1n), _}}>; ph), {==}, {==}})

# Enums
# -----

def rule_mat(+ds: List<&2, Bk.Def>, +so: Fr.Solid(ds), -G: List<&2, Bk.Term>, +l: Nat, +q: Bk.Quan, +k: Mg.Name, +ks: List<&2, Mg.Name>, +H: Bk.Term, +M: Bk.Term, +D: Bk.Term, +P: Bk.Term, el: {Ev.Quan.live(q) == True{} : Bool}, ek: {Th.Names.has(ks, k) == True{} : Bool}, rd: MF.Run<ds, D, Bk.Term.Enu{ks}>, ph: TD.TypedD<ds, G, Bd(l, H, 0n), Bd(l, Ev.Term.inst(P, Bk.Term.Lab{k}), 0n)>, pm: TD.TypedD<ds, G, Bd(l, M, 0n), Bd(l, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, k)}, P}, 0n)>) -> TD.TypedD<ds, G, Bd(l, Bk.Term.Mat{k, H, M}, 0n), Bd(l, Bk.Term.All{q, D, P}, 0n)>:
  typed_dom(ds, so, G, l, Bd(l, Bk.Term.Mat{k, H, M}, 0n), q, D, Bk.Term.Enu{ks}, P, rd,
    TD.TypedD.mat{q, k, ks, Bd(l, H, 0n), Bd(l, M, 0n), Bd(l, P, 1n), el, ek, (%Fr.bound_inst(P, Bk.Term.Lab{k}, 0n, l, 0n) : TD.TypedD<ds, G, Bd(l, H, 0n), _>; ph), pm, {==}, {==}})

def rule_efq(+ds: List<&2, Bk.Def>, +so: Fr.Solid(ds), -G: List<&2, Bk.Term>, +l: Nat, +q: Bk.Quan, +D: Bk.Term, +P: Bk.Term, el: {Ev.Quan.live(q) == True{} : Bool}, rd: MF.Run<ds, D, Bk.Term.Enu{Nil{}}>) -> TD.TypedD<ds, G, Bk.Term.Efq{}, Bd(l, Bk.Term.All{q, D, P}, 0n)>:
  typed_dom(ds, so, G, l, Bk.Term.Efq{}, q, D, Bk.Term.Enu{Nil{}}, P, rd, TD.TypedD.efq{q, Bd(l, P, 1n), el, {==}, {==}})

# Rewrites
# --------

# h in place of the index 0 of P, and x in place of the index 1
def At2(P: Bk.Term, h: Bk.Term, x: Bk.Term) -> Bk.Term:
  Ev.Term.subst(P, [h, x], 0n)

def at2_inst(+P: Bk.Term, +h: Bk.Term, +x: Bk.Term) -> {Ev.Term.inst(Ev.Term.inst(P, Th.Term.up(h)), x) == At2(P, h, x) : Bk.Term}:
  %Equal.sym(Bk.Term, At2(P, h, x), Ev.Term.subst(Ev.Term.subst(P, [x], 1n), [h], 0n), Sb.subst_inst.at(P, [x], h, 0n)) : {Ev.Term.inst(Ev.Term.inst(P, Th.Term.up(h)), x) == _ : Bk.Term}
  %unup(h, x) : {Ev.Term.inst(Ev.Term.inst(P, Th.Term.up(h)), x) == Ev.Term.subst(Ev.Term.subst(P, [x], 1n), [_], 0n) : Bk.Term}
  MS.inst_subst(P, Th.Term.up(h), [x], 0n)

def at2_bound(+P: Bk.Term, +h: Bk.Term, +x: Bk.Term, +l: Nat) -> {Bd(l, At2(P, h, x), 0n) == Ev.Term.inst(Ev.Term.inst(Bd(l, P, 2n), Th.Term.up(Bd(l, h, 0n))), Bd(l, x, 0n)) : Bk.Term}:
  %at2_inst(P, h, x) : {Bd(l, _, 0n) == Ev.Term.inst(Ev.Term.inst(Bd(l, P, 2n), Th.Term.up(Bd(l, h, 0n))), Bd(l, x, 0n)) : Bk.Term}
  %Fr.bound_shift(h, 0n, l, 1n, 0n, 0n) : {Bd(l, Ev.Term.inst(Ev.Term.inst(P, Th.Term.up(h)), x), 0n) == Ev.Term.inst(Ev.Term.inst(Bd(l, P, 2n), _), Bd(l, x, 0n)) : Bk.Term}
  %Fr.bound_inst(P, Th.Term.up(h), 0n, l, 1n) : {Bd(l, Ev.Term.inst(Ev.Term.inst(P, Th.Term.up(h)), x), 0n) == Ev.Term.inst(_, Bd(l, x, 0n)) : Bk.Term}
  Fr.bound_inst(Ev.Term.inst(P, Th.Term.up(h)), x, 0n, l, 0n)

# the context of a motive: x : A, and then {a == x : A}
def rule_rwt(+ds: List<&2, Bk.Def>, +so: Fr.Solid(ds), -G: List<&2, Bk.Term>, +l: Nat, +E: Bk.Term, +P: Bk.Term, +F: Bk.Term, +a: Bk.Term, +b: Bk.Term, +A: Bk.Term, +Y: Bk.Term, pe: TD.TypedD<ds, G, Bd(l, E, 0n), Bd(l, Bk.Term.Eql{a, b, A}, 0n)>, +ha: Below(l, a), +hA: Below(l, A), +hP: Below(l, P), pP: TD.TypedD<ds, Con{Bd(1n+l, Bk.Term.Eql{a, Fr.Term.free(l), A}, 0n), Con{Bd(l, A, 0n), G}}, Bd(2n+l, At2(P, Fr.Term.free(1n+l), Fr.Term.free(l)), 0n), Th.Term.T1()>, pt: TD.FitsD<ds, At2(P, E, b), Y>, pf: TD.TypedD<ds, G, Bd(l, F, 0n), Bd(l, At2(P, Bk.Term.Rfl{}, a), 0n)>) -> TD.TypedD<ds, G, Bd(l, Bk.Term.Rwt{E, P, F}, 0n), Bd(l, Y, 0n)>:
  TD.TypedD.rwt{Bd(l, E, 0n), Bd(l, P, 2n), Bd(l, F, 0n), Bd(l, a, 0n), Bd(l, b, 0n), Bd(l, A, 0n), pe,
    (%Fr.bound_open2(P, 0n, l, hP) : TD.TypedD<ds, Con{Bk.Term.Eql{Th.Term.up(Bd(l, a, 0n)), Bk.Term.Var{0n}, Th.Term.up(Bd(l, A, 0n))}, Con{Bd(l, A, 0n), G}}, _, Th.Term.T1()>;
     %bound_more(l, a, ha) : TD.TypedD<ds, Con{Bk.Term.Eql{_, Bk.Term.Var{0n}, Th.Term.up(Bd(l, A, 0n))}, Con{Bd(l, A, 0n), G}}, Bd(2n+l, At2(P, Fr.Term.free(1n+l), Fr.Term.free(l)), 0n), Th.Term.T1()>;
     %bound_more(l, A, hA) : TD.TypedD<ds, Con{Bk.Term.Eql{Bd(1n+l, a, 0n), Bk.Term.Var{0n}, _}, Con{Bd(l, A, 0n), G}}, Bd(2n+l, At2(P, Fr.Term.free(1n+l), Fr.Term.free(l)), 0n), Th.Term.T1()>;
     %Equal.sym(Bk.Term, Bk.Term.Var{0n}, Bd(1n+l, Fr.Term.free(l), 0n), bound_free(l)) : TD.TypedD<ds, Con{Bk.Term.Eql{Bd(1n+l, a, 0n), _, Bd(1n+l, A, 0n)}, Con{Bd(l, A, 0n), G}}, Bd(2n+l, At2(P, Fr.Term.free(1n+l), Fr.Term.free(l)), 0n), Th.Term.T1()>;
     pP),
    (%at2_bound(P, E, b, l) : TD.FitsD<ds, _, Bd(l, Y, 0n)>; Fr.fits_bound(ds, At2(P, E, b), Y, pt, so, 0n, l, 0n)),
    (%at2_bound(P, Bk.Term.Rfl{}, a, l) : TD.TypedD<ds, G, Bd(l, F, 0n), _>; pf), {==}}
