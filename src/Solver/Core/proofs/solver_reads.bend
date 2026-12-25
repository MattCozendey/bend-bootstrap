import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../proposal.bend as Pr
import ../solver.bend as V
import ../solver_spec.bend as Sp

# A caller reads all that a page says: Law.Reads
# ==============================================

def add_zero(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, m => 1n+m, Nat.add(p, 0n), p, add_zero(p))

def add_succ(n: Nat, -m: Nat) -> {Nat.add(n, 1n+m) == 1n+Nat.add(n, m) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 1n+m), 1n+Nat.add(p, m), add_succ(p, m))

def nothing(-G: Type, -y: V.Say, h: {None{} == Some{y} : Maybe<&2, V.Say>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, V.Say>, Bool, m => Maybe.is_some(&2, V.Say, m), None{}, Some{y}, h))

# The answer at a position
# ------------------------

# the answer y is the one at the index j of the page
type Spot<-says: List<&2, V.Say>, -from: Nat, -at: Nat, -y: V.Say> is Data:
  Spot{j: Nat, ej: {Nat.add(from, j) == at : Nat}, get: {List.get(&2, V.Say, says, j) == Some{y} : Maybe<&2, V.Say>}}

def spot_succ(-f: Nat, -says: List<&2, V.Say>, -a: Nat, -y: V.Say, s: Spot<says, f, a, y>) -> Spot<says, 1n+f, 1n+a, y>:
  match s:
    case Spot{+j, ej, get}:
      Spot{j, Equal.cong(Nat, Nat, x => 1n+x, Nat.add(f, j), a, ej), get}

def spot(from: Nat, -says: List<&2, V.Say>, at: Nat, -y: V.Say, e: {V.Says.at(says, from, at) == Some{y} : Maybe<&2, V.Say>}) -> Spot<says, from, at, y>:
  match from at:
    case 0n at:
      Spot{at, {==}, e}
    case 1n+f 0n:
      nothing(Spot<says, 1n+f, 0n, y>, y, e)
    case 1n+f 1n+a:
      spot_succ(f, says, a, y, spot(f, says, a, y, e))

def spot_at(from: Nat, -says: List<&2, V.Say>, -j: Nat, -y: V.Say, get: {List.get(&2, V.Say, says, j) == Some{y} : Maybe<&2, V.Say>}) -> {V.Says.at(says, from, Nat.add(from, j)) == Some{y} : Maybe<&2, V.Say>}:
  match from:
    case 0n:
      get
    case 1n+f:
      spot_at(f, says, j, y, get)

# The rows
# --------

def Say.or(m: Maybe<&2, V.Say>, x: V.Say) -> V.Say:
  match m:
    case Some{y}:
      y
    case None{}:
      x

def listed(says: List<&2, V.Say>, +from: Nat, j: Nat, -y: V.Say, get: {List.get(&2, V.Say, says, j) == Some{y} : Maybe<&2, V.Say>}) -> Sl.Lists(Sl.Row, V.Says.rows(says, from), V.Say.row(y, Nat.add(from, j))):
  match says j:
    case Nil{} +j:
      nothing(Sl.Lists(Sl.Row, V.Says.rows(Nil{}, from), V.Say.row(y, Nat.add(from, j))), y, get)
    case Con{+x, +rest} 0n:
      %Equal.sym(Nat, Nat.add(from, 0n), from, add_zero(from)) : Sl.Lists(Sl.Row, V.Says.rows(Con{x, rest}, from), V.Say.row(y, _))
      Inl{Equal.cong(Maybe<&2, V.Say>, Sl.Row, m => V.Say.row(Say.or(m, x), from), Some{x}, Some{y}, get)}
    case Con{+x, +rest} 1n++p:
      %Equal.sym(Nat, Nat.add(from, 1n+p), 1n+Nat.add(from, p), add_succ(from, p)) : Sl.Lists(Sl.Row, V.Says.rows(Con{x, rest}, from), V.Say.row(y, _))
      Inr{listed(rest, 1n+from, p, y, get)}

# the row r is the one of the answer y at the index j
type Row.Of<-says: List<&2, V.Say>, -from: Nat, -r: Sl.Row> is Data:
  Row.Of{j: Nat, y: V.Say, get: {List.get(&2, V.Say, says, j) == Some{y} : Maybe<&2, V.Say>}, er: {V.Say.row(y, Nat.add(from, j)) == r : Sl.Row}}

def row_next(-x: V.Say, -rest: List<&2, V.Say>, +from: Nat, -r: Sl.Row, h: Row.Of<rest, 1n+from, r>) -> Row.Of<Con{x, rest}, from, r>:
  match h:
    case Row.Of{+j, +y, get, er}:
      Row.Of{1n+j, y, get, (%Equal.sym(Nat, Nat.add(from, 1n+j), 1n+Nat.add(from, j), add_succ(from, j)) : {V.Say.row(y, _) == r : Sl.Row}; er)}

def row_of(says: List<&2, V.Say>, +from: Nat, -r: Sl.Row, l: Sl.Lists(Sl.Row, V.Says.rows(says, from), r)) -> Row.Of<says, from, r>:
  match says l:
    case Nil{} l:
      Empty.absurd(Row.Of<Nil{}, from, r>, l)
    case Con{+x, rest} Inl{e}:
      Row.Of{0n, x, {==}, (%Equal.sym(Nat, Nat.add(from, 0n), from, add_zero(from)) : {V.Say.row(x, _) == r : Sl.Row}; e)}
    case Con{x, rest} Inr{m}:
      row_next(x, rest, from, r, row_of(rest, 1n+from, r, m))

# The page
# --------

def page_row(+says: List<&2, V.Say>, +from: Nat, -at: Nat, -y: V.Say, s: Spot<says, from, at, y>) -> Sl.Lists(Sl.Row, V.Says.rows(says, from), V.Say.row(y, at)):
  match s:
    case Spot{j, ej, get}:
      %ej : Sl.Lists(Sl.Row, V.Says.rows(says, from), V.Say.row(y, _))
      listed(says, from, j, y, get)

def row_verdict(y: V.Say, -at: Nat, -v: Contract.Verdict, ev: {Sp.Say.verdict(y) == v : Contract.Verdict}) -> Sl.Row.gives(V.Say.row(y, at), at, v):
  match y:
    case V.Say.found{_}:
      Tuple{{==}, ev}
    case V.Say.unknown{_}:
      Tuple{{==}, ev}

def gives_row(p: V.Page, +at: Nat, -v: Contract.Verdict, g: Sp.Gives<p, at, v>) -> Sl.Rows.Say(V.Page.rows(p), r => Sl.Row.gives(r, at, v)):
  match p g:
    case V.Page{+from, +says} Sp.Gives{+y, e, ev}:
      Tuple{V.Say.row(y, at), Tuple{page_row(says, from, at, y, spot(from, says, at, y, e)), row_verdict(y, at, v, ev)}}

def world_row(p: V.Page, +at: Nat, +w: List<&2, Bk.Term>, g: Sp.Witnesses<p, at, w>) -> Sl.Rows.Say(V.Page.rows(p), r => Sl.Row.world(r, at, w)):
  match p g:
    case V.Page{+from, +says} Sp.Witnesses{e}:
      Tuple{V.Say.row(V.Say.found{Some{w}}, at), Tuple{page_row(says, from, at, V.Say.found{Some{w}}, spot(from, says, at, V.Say.found{Some{w}}, e)), Tuple{{==}, Inl{{==}}}}}

def verdict_back(-says: List<&2, V.Say>, -from: Nat, -j: Nat, y: V.Say, -at: Nat, -v: Contract.Verdict, e: {V.Says.at(says, from, Nat.add(from, j)) == Some{y} : Maybe<&2, V.Say>}, g: Sl.Row.gives(V.Say.row(y, Nat.add(from, j)), at, v)) -> Sp.Gives<V.Page{from, says}, at, v>:
  match y g:
    case V.Say.found{+told} Tuple{ea, ev}:
      %ea : Sp.Gives<V.Page{from, says}, _, v>
      Sp.Gives{V.Say.found{told}, e, ev}
    case V.Say.unknown{+hints} Tuple{ea, ev}:
      %ea : Sp.Gives<V.Page{from, says}, _, v>
      Sp.Gives{V.Say.unknown{hints}, e, ev}

def told_back(-says: List<&2, V.Say>, -from: Nat, -j: Nat, told: Maybe<&2, List<&2, Bk.Term>>, -at: Nat, -w: List<&2, Bk.Term>, e: {V.Says.at(says, from, Nat.add(from, j)) == Some{V.Say.found{told}} : Maybe<&2, V.Say>},
  ea: {Nat.add(from, j) == at : Nat}, l: Sl.Lists(List<&2, Bk.Term>, V.Told.list(told), w)) -> Sp.Witnesses<V.Page{from, says}, at, w>:
  match told l:
    case None{} l:
      Empty.absurd(Sp.Witnesses<V.Page{from, says}, at, w>, l)
    case Some{x} Inr{l}:
      Empty.absurd(Sp.Witnesses<V.Page{from, says}, at, w>, l)
    case Some{x} Inl{ew}:
      %ea : Sp.Witnesses<V.Page{from, says}, _, w>
      %ew : Sp.Witnesses<V.Page{from, says}, Nat.add(from, j), _>
      Sp.Witnesses{e}

def world_back(-says: List<&2, V.Say>, -from: Nat, -j: Nat, y: V.Say, -at: Nat, -w: List<&2, Bk.Term>, e: {V.Says.at(says, from, Nat.add(from, j)) == Some{y} : Maybe<&2, V.Say>}, g: Sl.Row.world(V.Say.row(y, Nat.add(from, j)), at, w)) -> Sp.Witnesses<V.Page{from, says}, at, w>:
  match y g:
    case V.Say.found{told} Tuple{ea, l}:
      told_back(says, from, j, told, at, w, e, ea, l)
    case V.Say.unknown{hints} Tuple{ea, l}:
      Empty.absurd(Sp.Witnesses<V.Page{from, says}, at, w>, l)

def gives_of(-says: List<&2, V.Say>, +from: Nat, -r: Sl.Row, -at: Nat, -v: Contract.Verdict, o: Row.Of<says, from, r>, g: Sl.Row.gives(r, at, v)) -> Sp.Gives<V.Page{from, says}, at, v>:
  match o:
    case Row.Of{j, +y, get, er}:
      verdict_back(says, from, j, y, at, v, spot_at(from, says, j, y, get), (%Equal.sym(Sl.Row, V.Say.row(y, Nat.add(from, j)), r, er) : Sl.Row.gives(_, at, v); g))

def row_gives(p: V.Page, -at: Nat, -v: Contract.Verdict, h: Sl.Rows.Say(V.Page.rows(p), r => Sl.Row.gives(r, at, v))) -> Sp.Gives<p, at, v>:
  match p h:
    case V.Page{+from, says} Tuple{+r, Tuple{l, g}}:
      gives_of(says, from, r, at, v, row_of(says, from, r, l), g)

def worlds_of(-says: List<&2, V.Say>, +from: Nat, -r: Sl.Row, -at: Nat, -w: List<&2, Bk.Term>, o: Row.Of<says, from, r>, g: Sl.Row.world(r, at, w)) -> Sp.Witnesses<V.Page{from, says}, at, w>:
  match o:
    case Row.Of{j, +y, get, er}:
      world_back(says, from, j, y, at, w, spot_at(from, says, j, y, get), (%Equal.sym(Sl.Row, V.Say.row(y, Nat.add(from, j)), r, er) : Sl.Row.world(_, at, w); g))

def row_world(p: V.Page, -at: Nat, -w: List<&2, Bk.Term>, h: Sl.Rows.Say(V.Page.rows(p), r => Sl.Row.world(r, at, w))) -> Sp.Witnesses<p, at, w>:
  match p h:
    case V.Page{+from, says} Tuple{+r, Tuple{l, g}}:
      worlds_of(says, from, r, at, w, row_of(says, from, r, l), g)

def worlds(+page: V.Page, +at: Nat, +w: List<&2, Bk.Term>) -> Sl.Same(Sp.Witnesses<page, at, w>, Sl.Rows.Say(V.Page.rows(page), r => Sl.Row.world(r, at, w))):
  Tuple{g => world_row(page, at, w, g), h => row_world(page, at, w, h)}

def reads(+page: V.Page, +at: Nat) -> Sigma<
    @v: Contract.Verdict -> Sl.Same(Sp.Gives<page, at, v>, Sl.Rows.Say(V.Page.rows(page), r => Sl.Row.gives(r, at, v))),
    _ => @w: List<&2, Bk.Term> -> Sl.Same(Sp.Witnesses<page, at, w>, Sl.Rows.Say(V.Page.rows(page), r => Sl.Row.world(r, at, w)))>:
  Tuple{
    v => Tuple{g => gives_row(page, at, v, g), h => row_gives(page, at, v, h)},
    w => worlds(page, at, w)}

def law_reads(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Sl.Law.Reads(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows):
  page => at => reads(page, at)
