import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../solver_contract/spec.bend as Contract
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../../Core/impl.bend as C
import ../../Core/laws.bend as L
import ../../Core/rest.bend as Y
import ../../Core/solver_laws.bend as Sl
import ../../Core/solver.bend as V
import ../../Core/write.bend as W
import ../../Core/proofs/write.bend as Pw
import ../../Core/proofs/top_four.bend as Fo
import ../../Core/proofs/solver_check.bend as Ck
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../protocol.bend as P
import ../spec.bend as Lw
import ../reply.bend as R
import ../same.bend as Same
import ./same.bend as Sp

# The reader gives back the page that was written
# ===============================================

# The premise
# -----------

# A partial or a fix changes only defs that it names, as Sl.Only says it. No other hint has a premise
def Hint.Near(i: D.Instance, h: Sl.Hint) -> Type:
  match h:
    case Sl.Hint.partial{filled, next}:
      Sl.Only(i, filled, next)
    case Sl.Hint.fix{changed, next}:
      Sl.Only(i, changed, next)
    case _:
      Unit

def Hints.Near(+i: D.Instance, hs: List<&2, Sl.Hint>) -> Type:
  match hs:
    case Nil{}:
      Unit
    case Con{h, rest}:
      Sigma<Hint.Near(i, h), _ => Hints.Near(i, rest)>

def Rows.Near(+i: D.Instance, rows: List<&2, Sl.Row>) -> Type:
  match rows:
    case Nil{}:
      Unit
    case Con{Sl.Row{_, _, _, hs}, rest}:
      Sigma<Hints.Near(i, hs), _ => Rows.Near(i, rest)>

def Reply.Near(i: D.Instance, r: P.Reply) -> Type:
  match r:
    case P.Reply{rows, _, _}:
      Rows.Near(i, rows)

# Lists
# -----

def items(~A: Data, ~f: A -> Bk.Term, ~g: Bk.Term -> Maybe<&2, A>, ~back: @x: A -> {g(f(x)) == Some{x} : Maybe<&2, A>}, xs: List<&2, A>, +t: Bk.Term, +acc: List<&2, A>) ->
  {R.Items.read(~A, ~g, R.Items.term(~A, ~f, xs, t), Some{acc}) == R.Items.read(~A, ~g, t, Some{K.app(A, xs, acc)}) : Maybe<&2, List<&2, A>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{head, tail}:
      +head = head
      %Equal.sym(Maybe<&2, List<&2, A>>, R.Items.read(A, g, R.Items.term(A, f, tail, Bk.Term.Min{t, f(head)}), Some{acc}), R.Items.read(A, g, Bk.Term.Min{t, f(head)}, Some{K.app(A, tail, acc)}), items(A, f, g, x => back(x), tail, Bk.Term.Min{t, f(head)}, acc)) :
        {_ == R.Items.read(A, g, t, Some{K.app(A, head <> tail, acc)}) : Maybe<&2, List<&2, A>>}
      %Equal.sym(Maybe<&2, A>, g(f(head)), Some{head}, back(head)) :
        {R.Items.read(A, g, t, R.Items.put(A, _, Some{List.append(&2, A, tail, acc)})) == R.Items.read(A, g, t, Some{K.app(A, head <> tail, acc)}) : Maybe<&2, List<&2, A>>}
      {==}

def list(~A: Data, ~f: A -> Bk.Term, ~g: Bk.Term -> Maybe<&2, A>, ~back: @x: A -> {g(f(x)) == Some{x} : Maybe<&2, A>}, +xs: List<&2, A>) ->
  {R.Items.read(~A, ~g, R.Items.term(~A, ~f, xs, Bk.Term.Efq{}), Some{Nil{}}) == Some{xs} : Maybe<&2, List<&2, A>>}:
  Equal.trans(Maybe<&2, List<&2, A>>, R.Items.read(~A, ~g, R.Items.term(~A, ~f, xs, Bk.Term.Efq{}), Some{Nil{}}), Some{K.app(A, xs, Nil{})}, Some{xs},
    items(~A, ~f, ~g, ~back, xs, Bk.Term.Efq{}, Nil{}),
    Equal.cong(List<&2, A>, Maybe<&2, List<&2, A>>, l => Some{l}, K.app(A, xs, Nil{}), xs, K.app.nil(A, xs)))

# Worlds
# ------

def world(w: List<&2, Bk.Term>) -> {R.World.read(R.World.term(w)) == Some{w} : Maybe<&2, List<&2, Bk.Term>>}:
  list(~Bk.Term, ~(v => v), ~(v => Some{v}), ~(v => {==}), w)

def World() -> Data:
  List<&2, Bk.Term>

# Items for the worlds. A lemma that itself uses items is no template argument: the book of the kernel would have it unfolded,
# and could not type it
def worlds_items(ws: List<&2, World()>, +t: Bk.Term, +acc: List<&2, World()>) ->
  {R.Items.read(~World(), ~R.World.read, R.Items.term(~World(), ~R.World.term, ws, t), Some{acc}) == R.Items.read(~World(), ~R.World.read, t, Some{K.app(World(), ws, acc)}) : Maybe<&2, List<&2, World()>>}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      %Equal.sym(Maybe<&2, List<&2, World()>>, R.Items.read(~World(), ~R.World.read, R.Items.term(~World(), ~R.World.term, rest, Bk.Term.Min{t, R.World.term(w)}), Some{acc}), R.Items.read(~World(), ~R.World.read, Bk.Term.Min{t, R.World.term(w)}, Some{K.app(World(), rest, acc)}), worlds_items(rest, Bk.Term.Min{t, R.World.term(w)}, acc)) :
        {_ == R.Items.read(~World(), ~R.World.read, t, Some{K.app(World(), Con{w, rest}, acc)}) : Maybe<&2, List<&2, World()>>}
      %Equal.sym(Maybe<&2, World()>, R.World.read(R.World.term(w)), Some{w}, world(w)) :
        {R.Items.read(~World(), ~R.World.read, t, R.Items.put(World(), _, Some{K.app(World(), rest, acc)})) == R.Items.read(~World(), ~R.World.read, t, Some{K.app(World(), Con{w, rest}, acc)}) : Maybe<&2, List<&2, World()>>}
      {==}

def worlds(+ws: List<&2, World()>) -> {R.Worlds.read(R.Worlds.term(ws)) == Some{ws} : Maybe<&2, List<&2, World()>>}:
  Equal.trans(Maybe<&2, List<&2, World()>>, R.Worlds.read(R.Worlds.term(ws)), Some{K.app(World(), ws, Nil{})}, Some{ws},
    worlds_items(ws, Bk.Term.Efq{}, Nil{}),
    Equal.cong(List<&2, World()>, Maybe<&2, List<&2, World()>>, l => Some{l}, K.app(World(), ws, Nil{}), ws, K.app.nil(World(), ws)))

# Changes
# -------

# a number in four bytes, whatever comes after it
def four(+x: U32) -> {R.Num.x(C.Num.next(C.Bytes.four(x, Nil{}))) == x : U32}:
  %Equal.sym(C.Num, C.Num.next(C.Bytes.four(x, [])), C.Num{x, []}, Fo.next_four(x, [])) :
    {R.Num.x(_) == x : U32}
  {==}

def defn(d: Bk.Def) -> {R.Def.read(R.Def.term(d)) == Some{d} : Maybe<&2, Bk.Def>}:
  match d:
    case Bk.Def{k, T, v, o}:
      match o:
        case False{}:
          {==}
        case True{}:
          {==}

def Piece.term(x: R.Piece) -> Bk.Term:
  match x:
    case R.Piece.def{d}:
      R.Def.term(d)
    case R.Piece.run{+n}:
      R.Run.term(n)
    case R.Piece.gone{}:
      Bk.Term.Efq{}

def run(fits: Bool, +n: Nat, e: {R.At.fits(n) == fits : Bool}) -> {R.Piece.read(R.Run.if(fits, n)) == Some{R.Piece.run{n}} : Maybe<&2, R.Piece>}:
  match fits:
    case True{}:
      Equal.trans(Maybe<&2, R.Piece>, Some{R.Piece.run{U32.to_nat(R.Num.x(C.Num.next(C.Bytes.four(U32.from_nat(n), Nil{}))))}}, Some{R.Piece.run{U32.to_nat(U32.from_nat(n))}}, Some{R.Piece.run{n}},
        Equal.cong(U32, Maybe<&2, R.Piece>, x => Some{R.Piece.run{U32.to_nat(x)}}, R.Num.x(C.Num.next(C.Bytes.four(U32.from_nat(n), Nil{}))), U32.from_nat(n), four(U32.from_nat(n))),
        Equal.cong(Nat, Maybe<&2, R.Piece>, x => Some{R.Piece.run{x}}, U32.to_nat(U32.from_nat(n)), n, K.eq.nat(U32.to_nat(U32.from_nat(n)), n, e)))
    case False{}:
      {==}

def piece(x: R.Piece) -> {R.Piece.read(Piece.term(x)) == Some{x} : Maybe<&2, R.Piece>}:
  match x:
    case R.Piece.def{Bk.Def{k, T, v, True{}}}:
      {==}
    case R.Piece.def{Bk.Def{k, T, v, False{}}}:
      {==}
    case R.Piece.run{+n}:
      run(R.At.fits(n), n, {==})
    case R.Piece.gone{}:
      {==}

def Defs() -> Data:
  List<&2, Bk.Def>

def Len(ds: Defs()) -> Nat:
  List.length(&2, Bk.Def, ds)

def Joined(xs: Defs(), ys: Defs()) -> Defs():
  K.app(Bk.Def, xs, ys)

# the pieces of t, before the pieces ps
def Read(t: Bk.Term, ps: List<&2, R.Piece>) -> Maybe<&2, List<&2, R.Piece>>:
  R.Items.read(~R.Piece, ~R.Piece.read, t, Some{ps})

def Pieces.run(n: Nat, ps: List<&2, R.Piece>) -> List<&2, R.Piece>:
  match n:
    case 0n:
      ps
    case 1n+p:
      Con{R.Piece.run{1n+p}, ps}

def Pieces.gone(n: Nat, ps: List<&2, R.Piece>) -> List<&2, R.Piece>:
  match n:
    case 0n:
      ps
    case 1n+p:
      Con{R.Piece.gone{}, Pieces.gone(p, ps)}

def read_piece(+x: R.Piece, +t: Bk.Term, +ps: List<&2, R.Piece>) -> {Read(Bk.Term.Min{t, Piece.term(x)}, ps) == Read(t, Con{x, ps}) : Maybe<&2, List<&2, R.Piece>>}:
  %Equal.sym(Maybe<&2, R.Piece>, R.Piece.read(Piece.term(x)), Some{x}, piece(x)) :
    {R.Items.read(R.Piece, R.Piece.read, t, R.Items.put(R.Piece, _, Some{ps})) == Read(t, x <> ps) : Maybe<&2, List<&2, R.Piece>>}
  {==}

def read_run(n: Nat, +t: Bk.Term, +ps: List<&2, R.Piece>) -> {Read(R.Run.put(n, t), ps) == Read(t, Pieces.run(n, ps)) : Maybe<&2, List<&2, R.Piece>>}:
  match n:
    case 0n:
      {==}
    case 1n+np:
      +np = np
      %Equal.sym(Maybe<&2, R.Piece>, R.Piece.read(R.Run.if(Cmp.is_eq(Nat.cmp(U32.to_nat(U32.inc(U32.from_nat(np))), 1n+np)), 1n+np)), Some{R.Piece.run{1n+np}}, run(Cmp.is_eq(Nat.cmp(U32.to_nat(U32.inc(U32.from_nat(np))), 1n+np)), 1n+np, {==})) :
        {R.Items.read(R.Piece, R.Piece.read, t, R.Items.put(R.Piece, _, Some{ps})) == Read(t, Pieces.run(1n+np, ps)) : Maybe<&2, List<&2, R.Piece>>}
      {==}

def read_gone(n: Nat, +t: Bk.Term, +ps: List<&2, R.Piece>) -> {Read(R.Gone.put(n, t), ps) == Read(t, Pieces.gone(n, ps)) : Maybe<&2, List<&2, R.Piece>>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      read_gone(p, Bk.Term.Min{t, Bk.Term.Efq{}}, ps)

def skip(pre: Defs(), +old: Defs(), +ps: List<&2, R.Piece>) -> {R.Defs.skip(Len(pre), Joined(pre, old), old => R.Pieces.fill(ps, old)) == Joined(pre, R.Pieces.fill(ps, old)) : Defs()}:
  match pre:
    case Nil{}:
      {==}
    case Con{head, tail}:
      %Equal.sym(Defs(), R.Defs.skip(Len(tail), Joined(tail, old), old1 => R.Pieces.fill(ps, old1)), Joined(tail, R.Pieces.fill(ps, old)), skip(tail, old, ps)) :
        {head <> _ == Joined(head <> tail, R.Pieces.fill(ps, old)) : Defs()}
      {==}

def fill_run(pre: Defs(), +old: Defs(), +ps: List<&2, R.Piece>) -> {R.Pieces.fill(Pieces.run(Len(pre), ps), Joined(pre, old)) == Joined(pre, R.Pieces.fill(ps, old)) : Defs()}:
  match pre:
    case Nil{}:
      {==}
    case Con{head, tail}:
      %Equal.sym(Defs(), R.Defs.skip(Len(tail), Joined(tail, old), old1 => R.Pieces.fill(ps, old1)), Joined(tail, R.Pieces.fill(ps, old)), skip(tail, old, ps)) : {head <> _ == Joined(head <> tail, R.Pieces.fill(ps, old)) : Defs()}; {==}

def fill_gone(gs: Defs(), +old: Defs(), +ps: List<&2, R.Piece>) -> {R.Pieces.fill(Pieces.gone(Len(gs), ps), Joined(gs, old)) == R.Pieces.fill(ps, old) : Defs()}:
  match gs:
    case Nil{}:
      {==}
    case Con{head, tail}:
      %Equal.sym(Defs(), R.Pieces.fill(Pieces.gone(Len(tail), ps), Joined(tail, old)), R.Pieces.fill(ps, old), fill_gone(tail, old, ps)) :
        {_ == R.Pieces.fill(ps, old) : Defs()}
      {==}

def len_end(pre: Defs(), +d: Bk.Def) -> {Len(Joined(pre, [d])) == 1n+Len(pre) : Nat}:
  +pre = pre
  %Equal.sym(Nat, K.len(Bk.Def, K.app(Bk.Def, pre, [d])), Nat.add(K.len(Bk.Def, pre), K.len(Bk.Def, [d])), K.len.app(Bk.Def, pre, [d])) :
    {_ == 1n+Len(pre) : Nat}
  %Equal.sym(Nat, Nat.add(List.length(&2, Bk.Def, pre), 1n), Nat.add(1n, List.length(&2, Bk.Def, pre)), K.add.comm(List.length(&2, Bk.Def, pre), 1n)) :
    {_ == 1n+Len(pre) : Nat}
  {==}

# the changes all are the changes t and some pieces, and these make the defs to of the defs from
def Made(all: Bk.Term, t: Bk.Term, from: Defs(), to: Defs()) -> Type:
  Sigma<List<&2, R.Piece>, ps => Sigma<{Read(all, Nil{}) == Read(t, ps) : Maybe<&2, List<&2, R.Piece>>}, _ => {R.Pieces.fill(ps, from) == to : Defs()}>>

# a run of the defs pre, and the defs gs that are gone
def made_past(-all: Bk.Term, +t: Bk.Term, +pre: Defs(), +gs: Defs(), +from: Defs(), +to: Defs(), m: Made(all, R.Gone.put(Len(gs), R.Run.put(Len(pre), t)), from, to)) -> Made(all, t, Joined(pre, Joined(gs, from)), Joined(pre, to)):
  match m:
    case Tuple{+ps, Tuple{e, f}}:
      +qs = Pieces.gone(Len(gs), ps)
      Tuple{Pieces.run(Len(pre), qs), Tuple{
        Equal.trans(Maybe<&2, List<&2, R.Piece>>, Read(all, Nil{}), Read(R.Gone.put(Len(gs), R.Run.put(Len(pre), t)), ps), Read(t, Pieces.run(Len(pre), qs)), e,
          Equal.trans(Maybe<&2, List<&2, R.Piece>>, Read(R.Gone.put(Len(gs), R.Run.put(Len(pre), t)), ps), Read(R.Run.put(Len(pre), t), qs), Read(t, Pieces.run(Len(pre), qs)), read_gone(Len(gs), R.Run.put(Len(pre), t), ps), read_run(Len(pre), t, qs))),
        Equal.trans(Defs(), R.Pieces.fill(Pieces.run(Len(pre), qs), Joined(pre, Joined(gs, from))), Joined(pre, R.Pieces.fill(qs, Joined(gs, from))), Joined(pre, to), fill_run(pre, Joined(gs, from), qs),
          Equal.cong(Defs(), Defs(), l => Joined(pre, l), R.Pieces.fill(qs, Joined(gs, from)), to, Equal.trans(Defs(), R.Pieces.fill(qs, Joined(gs, from)), R.Pieces.fill(ps, from), to, fill_gone(gs, from, ps), f)))}}

def made_def(-all: Bk.Term, +t: Bk.Term, +d: Bk.Def, +from: Defs(), +to: Defs(), m: Made(all, Bk.Term.Min{t, R.Def.term(d)}, from, to)) -> Made(all, t, from, Con{d, to}):
  match m:
    case Tuple{+ps, Tuple{e, f}}:
      Tuple{Con{R.Piece.def{d}, ps}, Tuple{
        Equal.trans(Maybe<&2, List<&2, R.Piece>>, Read(all, Nil{}), Read(Bk.Term.Min{t, R.Def.term(d)}, ps), Read(t, Con{R.Piece.def{d}, ps}), e, read_piece(R.Piece.def{d}, t, ps)),
        Equal.cong(Defs(), Defs(), l => Con{d, l}, R.Pieces.fill(ps, from), to, f)}}

# the defs without a mark
def Drop(ds: Defs(), +m: Nm.Trie<Bool>) -> Defs():
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      Sl.Defs.drop.if(Y.Marks.has(k, m), Bk.Def{k, T, v, o}, Drop(rest, m))


def Name(d: Bk.Def) -> R.Name():
  Sl.Def.name(d)

def Has(d: Bk.Def, +m: Nm.Trie<Bool>) -> Bool:
  Y.Marks.has(Name(d), m)

def drop_con(d: Bk.Def, +rest: Defs(), +m: Nm.Trie<Bool>) -> {Drop(Con{d, rest}, m) == Sl.Defs.drop.if(Has(d, m), d, Drop(rest, m)) : Defs()}:
  match d:
    case Bk.Def{k, T, v, o}:
      {==}

# what a place in the old book says: the defs gs before it are gone, and none of them is without a mark
def Spot.Is(s: R.Spot, +old: Defs(), +m: Nm.Trie<Bool>, +k: R.Name(), +g0: Nat) -> Type:
  match s:
    case R.Spot.no{}:
      Unit
    case R.Spot.at{+g, +o, +rest}:
      Sigma<Defs(), gs => Sigma<{old == Joined(gs, Con{o, rest}) : Defs()}, _ => Sigma<{g == Nat.add(Len(gs), g0) : Nat}, _ => Sigma<{Name(o) == k : R.Name()}, _ => {Drop(old, m) == Drop(Con{o, rest}, m) : Defs()}>>>>

def drop_marked(+x: Bk.Def, +rest: Defs(), +m: Nm.Trie<Bool>, h: {Has(x, m) == True{} : Bool}) -> {Drop(Con{x, rest}, m) == Drop(rest, m) : Defs()}:
  Equal.trans(Defs(), Drop(Con{x, rest}, m), Sl.Defs.drop.if(Has(x, m), x, Drop(rest, m)), Drop(rest, m), drop_con(x, rest, m),
    Equal.cong(Bool, Defs(), b => Sl.Defs.drop.if(b, x, Drop(rest, m)), Has(x, m), True{}, h))

def spot_past(s: R.Spot, +x: Bk.Def, +old: Defs(), +m: Nm.Trie<Bool>, +k: R.Name(), +g0: Nat, h: {Has(x, m) == True{} : Bool}, w: Spot.Is(s, old, m, k, 1n+g0)) -> Spot.Is(s, Con{x, old}, m, k, g0):
  match s w:
    case R.Spot.no{} _:
      Unit{}
    case R.Spot.at{+g, +o, +rest} Tuple{+gs, Tuple{e1, Tuple{e2, Tuple{e3, e4}}}}:
      Tuple{Con{x, gs}, Tuple{Equal.cong(Defs(), Defs(), l => Con{x, l}, old, Joined(gs, Con{o, rest}), e1),
        Tuple{Equal.trans(Nat, g, Nat.add(Len(gs), 1n+g0), 1n+Nat.add(Len(gs), g0), e2, K.add.succ(Len(gs), g0)),
          Tuple{e3, Equal.trans(Defs(), Drop(Con{x, old}, m), Drop(old, m), Drop(Con{o, rest}, m), drop_marked(x, old, m, h), e4)}}}}

def spot_if(b: Bool, c: Bool, +x: Bk.Def, +old: Defs(), +m: Nm.Trie<Bool>, +k: R.Name(), +g0: Nat, eb: {Nm.Name.same(Name(x), k) == b : Bool}, ec: {Has(x, m) == c : Bool}, w: Spot.Is(R.Spot.of(old, k, m, 1n+g0), old, m, k, 1n+g0)) ->
  Spot.Is(R.Spot.if(b, g0, x, old, _ => R.Spot.past(c, _ => R.Spot.of(old, k, m, 1n+g0))), Con{x, old}, m, k, g0):
  match b c:
    case True{} _:
      Tuple{Nil{}, Tuple{{==}, Tuple{{==}, Tuple{Np.same.eq(Name(x), k, eb), {==}}}}}
    case False{} True{}:
      spot_past(R.Spot.of(old, k, m, 1n+g0), x, old, m, k, g0, ec, w)
    case False{} False{}:
      Unit{}

def spot(old: Defs(), +k: R.Name(), +m: Nm.Trie<Bool>, +g0: Nat) -> Spot.Is(R.Spot.of(old, k, m, g0), old, m, k, g0):
  match old:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+j, +T, +v, +o}, +rest}:
      spot_if(Nm.Name.same(j, k), Y.Marks.has(j, m), Bk.Def{j, T, v, o}, rest, m, k, g0, {==}, {==}, spot(rest, k, m, 1n+g0))

def is_at(s: R.Spot) -> Bool:
  match s:
    case R.Spot.at{_, _, _}:
      True{}
    case R.Spot.no{}:
      False{}

def Defs.head(ds: Defs(), d: Bk.Def) -> Bk.Def:
  match ds:
    case Nil{}:
      d
    case Con{x, _}:
      x

def Defs.is_nil(ds: Defs()) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def heads(+x: Bk.Def, -a: Defs(), -y: Bk.Def, -b: Defs(), e: {Con{x, a} == Con{y, b} : Defs()}) -> {x == y : Bk.Def}:
  Equal.cong(Defs(), Bk.Def, l => Defs.head(l, x), Con{x, a}, Con{y, b}, e)

def tails(-x: Bk.Def, -a: Defs(), -y: Bk.Def, -b: Defs(), e: {Con{x, a} == Con{y, b} : Defs()}) -> {a == b : Defs()}:
  Equal.cong(Defs(), Defs(), l => R.Defs.tail(l), Con{x, a}, Con{y, b}, e)

def same_refl(+k: R.Name()) -> {Nm.Name.same(k, k) == True{} : Bool}:
  Equal.trans(Bool, Nm.Name.same(k, k), Sd.Name.is_eq(k, k), True{}, Np.same.is(k, k), Np.name.refl(k))

def there_if(b: Bool, c: Bool, +x: Bk.Def, +old: Defs(), +d: Bk.Def, +tail: Defs(), +m: Nm.Trie<Bool>, +g0: Nat, eb: {Nm.Name.same(Name(x), Name(d)) == b : Bool}, e: {Sl.Defs.drop.if(c, x, Drop(old, m)) == Con{d, tail} : Defs()},
  rec: {Drop(old, m) == Con{d, tail} : Defs()} -> {is_at(R.Spot.of(old, Name(d), m, 1n+g0)) == True{} : Bool}) ->
  {is_at(R.Spot.if(b, g0, x, old, _ => R.Spot.past(c, _ => R.Spot.of(old, Name(d), m, 1n+g0)))) == True{} : Bool}:
  match b c:
    case True{} _:
      {==}
    case False{} True{}:
      rec(e)
    case False{} False{}:
      Equal.trans(Bool, False{}, Nm.Name.same(Name(x), Name(d)), True{}, Equal.sym(Bool, Nm.Name.same(Name(x), Name(d)), False{}, eb),
        (%heads(x, Drop(old, m), d, tail, e) : {Nm.Name.same(Name(x), Name(_)) == True{} : Bool}; same_refl(Name(x))))

# the first def without a mark is found
def there(old: Defs(), +d: Bk.Def, +tail: Defs(), +m: Nm.Trie<Bool>, +g0: Nat, e: {Drop(old, m) == Con{d, tail} : Defs()}) -> {is_at(R.Spot.of(old, Name(d), m, g0)) == True{} : Bool}:
  match old:
    case Nil{}:
      K.ff({False{} == True{} : Bool}, Equal.cong(Defs(), Bool, l => Bool.not(Defs.is_nil(l)), Nil{}, Con{d, tail}, e))
    case Con{Bk.Def{+j, +T, +v, +o}, +rest}:
      there_if(Nm.Name.same(j, Name(d)), Y.Marks.has(j, m), Bk.Def{j, T, v, o}, rest, d, tail, m, g0, {==}, e, h => there(rest, d, tail, m, 1n+g0, h))

# the parts of two books that have a def of one name first. b: whether the name has a mark
def firsts(+d: Bk.Def, +o: Bk.Def, +rest: Defs(), +old: Defs(), +m: Nm.Trie<Bool>, n: {Name(o) == Name(d) : R.Name()}, e: {Drop(Con{d, rest}, m) == Drop(Con{o, old}, m) : Defs()}) ->
  {Sl.Defs.drop.if(Has(d, m), d, Drop(rest, m)) == Sl.Defs.drop.if(Has(d, m), o, Drop(old, m)) : Defs()}:
  %n : {Sl.Defs.drop.if(Has(d, m), d, Drop(rest, m)) == Sl.Defs.drop.if(Y.Marks.has(_, m), o, Drop(old, m)) : Defs()}
  %drop_con(o, old, m) : {Sl.Defs.drop.if(Has(d, m), d, Drop(rest, m)) == _ : Defs()}
  %drop_con(d, rest, m) : {_ == Drop(Con{o, old}, m) : Defs()}
  e

def past_firsts(b: Bool, +d: Bk.Def, +o: Bk.Def, +a: Defs(), +c: Defs(), e: {Sl.Defs.drop.if(b, d, a) == Sl.Defs.drop.if(b, o, c) : Defs()}) -> {a == c : Defs()}:
  match b:
    case True{}:
      e
    case False{}:
      tails(d, a, o, c, e)

def kept(b: Bool, +d: Bk.Def, +o: Bk.Def, +a: Defs(), +c: Defs(), n: {Name(o) == Name(d) : R.Name()}, e: {Sl.Defs.drop.if(b, d, a) == Sl.Defs.drop.if(b, o, c) : Defs()}, h: {R.Def.kept(b, d, o) == True{} : Bool}) -> {d == o : Bk.Def}:
  match b:
    case True{}:
      Sp.defn(d, o, Equal.sym(R.Name(), Name(o), Name(d), n), h)
    case False{}:
      heads(d, a, o, c, e)

# the changes for the defs rest, after the step s
def Go(rest: Defs(), +s: R.Step, +m: Nm.Trie<Bool>) -> Bk.Term:
  R.Changes.term(rest, R.Step.old(s), m, R.Step.run(s), R.Step.term(s))

def Rest(+rest: Defs(), +m: Nm.Trie<Bool>) -> Type:
  @+old: Defs() -> @+pre: Defs() -> @+t: Bk.Term -> @e: {Drop(rest, m) == Drop(old, m) : Defs()} ->
    Made(R.Changes.term(rest, old, m, Len(pre), t), t, Joined(pre, old), Joined(pre, rest))

def step_at(k: Bool, gs: Defs(), +d: Bk.Def, +o: Bk.Def, +rest: Defs(), +old: Defs(), +m: Nm.Trie<Bool>, +pre: Defs(), +t: Bk.Term,
  is_o: {k == True{} : Bool} -> {d == o : Bk.Def}, e: {Drop(rest, m) == Drop(old, m) : Defs()}, rec: Rest(rest, m)) ->
  Made(Go(rest, R.Step.at(k, Len(gs), d, old, Len(pre), t), m), t, Joined(pre, Joined(gs, Con{o, old})), Joined(pre, Con{d, rest})):
  match k gs:
    case True{} Nil{}:
      +p = Joined(pre, [d])
      %is_o({==}) : Made(R.Changes.term(rest, old, m, 1n+Len(pre), t), t, Joined(pre, Con{_, old}), Joined(pre, Con{d, rest}))
      %len_end(pre, d) : Made(R.Changes.term(rest, old, m, _, t), t, Joined(pre, Con{d, old}), Joined(pre, Con{d, rest}))
      %K.app.assoc(Bk.Def, pre, [d], old) : Made(R.Changes.term(rest, old, m, Len(p), t), t, _, Joined(pre, Con{d, rest}))
      %K.app.assoc(Bk.Def, pre, [d], rest) : Made(R.Changes.term(rest, old, m, Len(p), t), t, Joined(p, old), _)
      rec(old, p, t, e)
    case True{} Con{+g, +gr}:
      +u = R.Gone.put(1n+Len(gr), R.Run.put(Len(pre), t))
      made_past(R.Changes.term(rest, old, m, 1n, u), t, pre, Con{g, gr}, Con{o, old}, Con{d, rest},
        (%is_o({==}) : Made(R.Changes.term(rest, old, m, 1n, u), u, Con{_, old}, Con{d, rest}); rec(old, [d], u, e)))
    case False{} +gs:
      +u = R.Gone.put(1n+Len(gs), R.Run.put(Len(pre), t))
      +all = R.Changes.term(rest, old, m, 0n, Bk.Term.Min{u, R.Def.term(d)})
      %K.app.assoc(Bk.Def, gs, [o], old) : Made(all, t, Joined(pre, _), Joined(pre, Con{d, rest}))
      made_past(all, t, pre, Joined(gs, [o]), old, Con{d, rest},
        (%Equal.sym(Nat, Len(Joined(gs, [o])), 1n+Len(gs), len_end(gs, o)) : Made(all, R.Gone.put(_, R.Run.put(Len(pre), t)), old, Con{d, rest});
         made_def(all, u, d, old, rest, rec(old, Nil{}, Bk.Term.Min{u, R.Def.term(d)}, e))))

# a def that is not found in the old book has a mark
def step_no(b: Bool, +d: Bk.Def, +rest: Defs(), +old: Defs(), +m: Nm.Trie<Bool>, es: {R.Spot.of(old, Name(d), m, 0n) == R.Spot.no{} : R.Spot}, e: {Sl.Defs.drop.if(b, d, Drop(rest, m)) == Drop(old, m) : Defs()}) -> {Drop(rest, m) == Drop(old, m) : Defs()}:
  match b:
    case True{}:
      e
    case False{}:
      K.ff({Drop(rest, m) == Drop(old, m) : Defs()},
        (%es : {is_at(_) == True{} : Bool}; there(old, d, Drop(rest, m), m, 0n, Equal.sym(Defs(), Con{d, Drop(rest, m)}, Drop(old, m), e))))

def step(s: R.Spot, +d: Bk.Def, +rest: Defs(), +old: Defs(), +m: Nm.Trie<Bool>, +pre: Defs(), +t: Bk.Term, es: {R.Spot.of(old, Name(d), m, 0n) == s : R.Spot}, w: Spot.Is(s, old, m, Name(d), 0n),
  +e: {Drop(Con{d, rest}, m) == Drop(old, m) : Defs()}, rec: Rest(rest, m)) ->
  Made(Go(rest, R.Step.of(s, d, m, old, Len(pre), t), m), t, Joined(pre, old), Joined(pre, Con{d, rest})):
  match s w:
    case R.Spot.no{} _:
      +u = R.Run.put(Len(pre), t)
      +all = R.Changes.term(rest, old, m, 0n, Bk.Term.Min{u, R.Def.term(d)})
      made_past(all, t, pre, Nil{}, old, Con{d, rest}, made_def(all, u, d, old, rest, rec(old, Nil{}, Bk.Term.Min{u, R.Def.term(d)},
        step_no(Has(d, m), d, rest, old, m, es, (%drop_con(d, rest, m) : {_ == Drop(old, m) : Defs()}; e)))))
    case R.Spot.at{+g, +o, +next} Tuple{+gs, Tuple{e1, Tuple{e2, Tuple{+e3, e4}}}}:
      +f = {firsts(d, o, rest, next, m, e3, Equal.trans(Defs(), Drop(Con{d, rest}, m), Drop(old, m), Drop(Con{o, next}, m), e, e4)) :
        {Sl.Defs.drop.if(Has(d, m), d, Drop(rest, m)) == Sl.Defs.drop.if(Has(d, m), o, Drop(next, m)) : Defs()}}
      %Equal.sym(Nat, g, Nat.add(Len(gs), 0n), e2) : Made(Go(rest, R.Step.of(R.Spot.at{_, o, next}, d, m, old, Len(pre), t), m), t, Joined(pre, old), Joined(pre, Con{d, rest}))
      %Equal.sym(Nat, Nat.add(Len(gs), 0n), Len(gs), K.add.zero(Len(gs))) : Made(Go(rest, R.Step.of(R.Spot.at{_, o, next}, d, m, old, Len(pre), t), m), t, Joined(pre, old), Joined(pre, Con{d, rest}))
      %Equal.sym(Defs(), old, Joined(gs, Con{o, next}), e1) : Made(Go(rest, R.Step.of(R.Spot.at{Len(gs), o, next}, d, m, old, Len(pre), t), m), t, Joined(pre, _), Joined(pre, Con{d, rest}))
      step_at(R.Def.kept(Has(d, m), d, o), gs, d, o, rest, next, m, pre, t, h => kept(Has(d, m), d, o, Drop(rest, m), Drop(next, m), e3, f, h), past_firsts(Has(d, m), d, o, Drop(rest, m), Drop(next, m), f), rec)

def walk_end(old: Defs(), +pre: Defs(), +t: Bk.Term) -> Made(R.Changes.end(old, Len(pre), t), t, Joined(pre, old), Joined(pre, Nil{})):
  match old:
    case Nil{}:
      Tuple{Nil{}, Tuple{{==}, {==}}}
    case Con{+o, +rest}:
      +all = R.Gone.put(Len(Con{o, rest}), R.Run.put(Len(pre), t))
      %K.app.nil(Bk.Def, Con{o, rest}) : Made(all, t, Joined(pre, _), Joined(pre, Nil{}))
      made_past(all, t, pre, Con{o, rest}, Nil{}, Nil{}, Tuple{Nil{}, Tuple{{==}, {==}}})

# the changes make the new defs of the old ones, when these are the same but for the marked names. pre: the run so far
def walk(ds: Defs(), +old: Defs(), +m: Nm.Trie<Bool>, +pre: Defs(), +t: Bk.Term, e: {Drop(ds, m) == Drop(old, m) : Defs()}) -> Made(R.Changes.term(ds, old, m, Len(pre), t), t, Joined(pre, old), Joined(pre, ds)):
  match ds:
    case Nil{}:
      walk_end(old, pre, t)
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      step(R.Spot.of(old, k, m, 0n), Bk.Def{k, T, v, o}, rest, old, m, pre, t, {==}, spot(old, k, m, 0n), e, l => p => u => h => walk(rest, l, m, p, u, h))

# The marks
# ---------

def Names() -> Data:
  List<&2, R.Name()>

def Both(xs: Names(), ys: Names()) -> Names():
  K.app(R.Name(), xs, ys)

# the marks of the names xs, on those of the names os
def Marks(xs: Names(), os: Names()) -> Nm.Trie<Bool>:
  R.Marks.add(xs, V.Marks.of(os))

def add_same(c: Bool, +j: R.Name(), +k: R.Name(), +s: Nm.Trie<Bool>, e: {Sd.Name.is_eq(j, k) == c : Bool}, h: {Y.Marks.has(j, s) == True{} : Bool}) -> {Y.Marks.has(k, s) == Bool.or(c, Y.Marks.has(k, s)) : Bool}:
  match c:
    case True{}:
      %Np.name.eq(j, k, e) : {Y.Marks.has(_, s) == True{} : Bool}
      h
    case False{}:
      {==}

def add_if(b: Bool, +j: R.Name(), +k: R.Name(), +s: Nm.Trie<Bool>, e: {Y.Marks.has(j, s) == b : Bool}) -> {Y.Marks.has(k, R.Marks.add.if(b, j, s)) == Bool.or(Sd.Name.is_eq(j, k), Y.Marks.has(k, s)) : Bool}:
  match b:
    case True{}:
      add_same(Sd.Name.is_eq(j, k), j, k, s, {==}, e)
    case False{}:
      Ck.marks_put(Sd.Name.is_eq(j, k), j, k, s, Y.Marks.has(k, s), {==}, {==})

def or_turn(a: Bool, b: Bool, c: Bool) -> {Bool.or(b, Bool.or(a, c)) == Bool.or(Bool.or(a, b), c) : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      K.or.t(b)

def marks_add(ks: Names(), +k: R.Name(), +s: Nm.Trie<Bool>) -> {Y.Marks.has(k, R.Marks.add(ks, s)) == Bool.or(Th.Names.has(ks, k), Y.Marks.has(k, s)) : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      +u = R.Marks.add.if(Y.Marks.has(j, s), j, s)
      Equal.trans(Bool, Y.Marks.has(k, R.Marks.add(rest, u)), Bool.or(Th.Names.has(rest, k), Y.Marks.has(k, u)), Bool.or(Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(rest, k)), Y.Marks.has(k, s)), marks_add(rest, k, u),
        Equal.trans(Bool, Bool.or(Th.Names.has(rest, k), Y.Marks.has(k, u)), Bool.or(Th.Names.has(rest, k), Bool.or(Sd.Name.is_eq(j, k), Y.Marks.has(k, s))), Bool.or(Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(rest, k)), Y.Marks.has(k, s)),
          Equal.cong(Bool, Bool, b => Bool.or(Th.Names.has(rest, k), b), Y.Marks.has(k, u), Bool.or(Sd.Name.is_eq(j, k), Y.Marks.has(k, s)), add_if(Y.Marks.has(j, s), j, k, s, {==})),
          or_turn(Sd.Name.is_eq(j, k), Th.Names.has(rest, k), Y.Marks.has(k, s))))

def or_assoc(a: Bool, -b: Bool, -c: Bool) -> {Bool.or(a, Bool.or(b, c)) == Bool.or(Bool.or(a, b), c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def has_both(xs: Names(), +ys: Names(), +k: R.Name()) -> {Th.Names.has(Both(xs, ys), k) == Bool.or(Th.Names.has(xs, k), Th.Names.has(ys, k)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.trans(Bool, Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(Both(rest, ys), k)), Bool.or(Sd.Name.is_eq(j, k), Bool.or(Th.Names.has(rest, k), Th.Names.has(ys, k))), Bool.or(Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(rest, k)), Th.Names.has(ys, k)),
        Equal.cong(Bool, Bool, b => Bool.or(Sd.Name.is_eq(j, k), b), Th.Names.has(Both(rest, ys), k), Bool.or(Th.Names.has(rest, k), Th.Names.has(ys, k)), has_both(rest, ys, k)),
        or_assoc(Sd.Name.is_eq(j, k), Th.Names.has(rest, k), Th.Names.has(ys, k)))

def marked(+xs: Names(), +os: Names(), +k: R.Name()) -> {Y.Marks.has(k, Marks(xs, os)) == Th.Names.has(Both(xs, os), k) : Bool}:
  Equal.trans(Bool, Y.Marks.has(k, Marks(xs, os)), Bool.or(Th.Names.has(xs, k), Y.Marks.has(k, V.Marks.of(os))), Th.Names.has(Both(xs, os), k), marks_add(xs, k, V.Marks.of(os)),
    Equal.trans(Bool, Bool.or(Th.Names.has(xs, k), Y.Marks.has(k, V.Marks.of(os))), Bool.or(Th.Names.has(xs, k), Th.Names.has(os, k)), Th.Names.has(Both(xs, os), k),
      Equal.cong(Bool, Bool, b => Bool.or(Th.Names.has(xs, k), b), Y.Marks.has(k, V.Marks.of(os)), Th.Names.has(os, k), Ck.marks(os, k)),
      Equal.sym(Bool, Th.Names.has(Both(xs, os), k), Bool.or(Th.Names.has(xs, k), Th.Names.has(os, k)), has_both(xs, os, k))))

def marked_first(+xs: Names(), +os: Names(), +k: R.Name(), h: {Th.Names.has(xs, k) == True{} : Bool}) -> {Y.Marks.has(k, Marks(xs, os)) == True{} : Bool}:
  Equal.trans(Bool, Y.Marks.has(k, Marks(xs, os)), Bool.or(Th.Names.has(xs, k), Y.Marks.has(k, V.Marks.of(os))), True{}, marks_add(xs, k, V.Marks.of(os)),
    Equal.cong(Bool, Bool, b => Bool.or(b, Y.Marks.has(k, V.Marks.of(os))), Th.Names.has(xs, k), True{}, h))

def drop_if(b: Bool, +d: Bk.Def, +a: Defs(), +rest: Defs(), +m: Nm.Trie<Bool>, h: {b == True{} : Bool} -> {Has(d, m) == True{} : Bool}, e: {Drop(a, m) == Drop(rest, m) : Defs()}) ->
  {Drop(Sl.Defs.drop.if(b, d, a), m) == Drop(Con{d, rest}, m) : Defs()}:
  match b:
    case False{}:
      match d:
        case Bk.Def{k, T, v, o}:
          (%e : {Sl.Defs.drop.if(Maybe.is_some(&2, Bool, Nm.Trie.get(Bool, k, m)), Bk.Def{k, T, v, o}, Drop(a, m)) == Sl.Defs.drop.if(Maybe.is_some(&2, Bool, Nm.Trie.get(Bool, k, m)), Bk.Def{k, T, v, o}, _) : Defs()}; {==})
    case True{}:
      %Equal.sym(Defs(), Drop(d <> rest, m), Drop(rest, m), drop_marked(d, rest, m, h({==}))) :
        {Drop(Sl.Defs.drop.if(True{}, d, a), m) == _ : Defs()}
      e

# without the names xs, and then without the marked names, is without the marked names
def drop_drop(ds: Defs(), +xs: Names(), +os: Names()) -> {Drop(Sl.Defs.drop(ds, xs), Marks(xs, os)) == Drop(ds, Marks(xs, os)) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      drop_if(Th.Names.has(xs, k), Bk.Def{k, T, v, o}, Sl.Defs.drop(rest, xs), rest, Marks(xs, os), h => marked_first(xs, os, k, h), drop_drop(rest, xs, os))

def within_more(ks: Names(), +js: Names(), +j: R.Name(), +h: {Th.Names.within(ks, js) == True{} : Bool}) -> {Th.Names.within(ks, Con{j, js}) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{head, tail}:
      +head = head
      %Equal.sym(Bool, Th.Names.has(js, head), True{}, Np.and.l(Th.Names.has(js, head), Th.Names.within(tail, js), h)) :
        {Bool.and(Bool.or(Sd.Name.is_eq(j, head), _), Th.Names.within(tail, j <> js)) == True{} : Bool}
      %Equal.sym(Bool, Bool.or(Sd.Name.is_eq(j, head), True{}), True{}, K.or.t(Sd.Name.is_eq(j, head))) :
        {Bool.and(_, Th.Names.within(tail, j <> js)) == True{} : Bool}
      within_more(tail, js, j, Np.and.r(Th.Names.has(js, head), Th.Names.within(tail, js), h))

def within_first(ks: Names(), +zs: Names()) -> {Th.Names.within(ks, Both(ks, zs)) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{head, tail}:
      +head = head
      +tail = tail
      %Equal.sym(Bool, Sd.Name.is_eq(head, head), True{}, Np.name.refl(head)) :
        {Bool.and(Bool.or(_, Th.Names.has(List.append(&2, R.Name(), tail, zs), head)), Th.Names.within(tail, head <> List.append(&2, R.Name(), tail, zs))) == True{} : Bool}
      within_more(tail, List.append(&2, List<&2, Word.Con<7n>>, tail, zs), head, within_first(tail, zs))

def within_last(xs: Names(), +os: Names(), h: {Th.Names.within(os, os) == True{} : Bool}) -> {Th.Names.within(os, Both(xs, os)) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{head, tail}:
      +tail = tail
      within_more(os, List.append(&2, List<&2, Word.Con<7n>>, tail, os), head, within_last(tail, os, h))

# the open names are all marked
def opens_none(ks: Names(), +xs: Names(), +os: Names(), +h: {Th.Names.within(ks, Both(xs, os)) == True{} : Bool}) -> {Drop(R.Opens.of(ks), Marks(xs, os)) == Nil{} : Defs()}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +zs = Both(xs, os)
      Equal.trans(Defs(), Drop(R.Opens.of(Con{k, rest}), Marks(xs, os)), Drop(R.Opens.of(rest), Marks(xs, os)), Nil{},
        drop_marked(Bk.Def{k, Bk.Term.Efq{}, Bk.Term.Efq{}, False{}}, R.Opens.of(rest), Marks(xs, os), Equal.trans(Bool, Y.Marks.has(k, Marks(xs, os)), Th.Names.has(zs, k), True{}, marked(xs, os, k), K.and.l(Th.Names.has(zs, k), Th.Names.within(rest, zs), h))),
        opens_none(rest, xs, os, K.and.r(Th.Names.has(zs, k), Th.Names.within(rest, zs), h)))

def opens_back(ks: Names()) -> {R.Opens.names(R.Opens.of(ks)) == ks : Names()}:
  match ks:
    case Nil{}:
      {==}
    case Con{head, tail}:
      %Equal.sym(Names(), R.Opens.names(R.Opens.of(tail)), tail, opens_back(tail)) :
        {head <> _ == head <> tail : Names()}
      {==}

def within_self(+ks: Names()) -> {Th.Names.within(ks, ks) == True{} : Bool}:
  %K.app.nil(R.Name(), ks) : {Th.Names.within(ks, _) == True{} : Bool}
  within_first(ks, Nil{})

# read back
def changes(+ds: Defs(), +old: Defs(), +m: Nm.Trie<Bool>, e: {Drop(ds, m) == Drop(old, m) : Defs()}) ->
  Sigma<List<&2, R.Piece>, ps => Sigma<{R.Changes.read(R.Changes.term(ds, old, m, 0n, Bk.Term.Efq{})) == Some{ps} : Maybe<&2, List<&2, R.Piece>>}, _ => {R.Pieces.fill(ps, old) == ds : Defs()}>>:
  walk(ds, old, m, Nil{}, Bk.Term.Efq{}, e)

def Was(i: D.Instance) -> R.Was:
  R.Was.of(i)

def Base(i: D.Instance) -> Nm.Trie<Bool>:
  V.Marks.of(Sl.Instance.open(i))

def Back(-t: Bk.Term, -old: Defs(), -ds: Defs()) -> Type:
  Sigma<List<&2, R.Piece>, ps => Sigma<{R.Changes.read(t) == Some{ps} : Maybe<&2, List<&2, R.Piece>>}, _ => {R.Pieces.fill(ps, old) == ds : Defs()}>>

def instance_of(+t: Bk.Term, +u: Bk.Term, +old: Defs(), +os: Names(), +ds: Defs(), +open: Names(), a: Back(t, R.Opens.of(os), R.Opens.of(open)), b: Back(u, old, ds)) ->
  {R.Instance.of(R.Was{old, R.Opens.of(os)}, R.Changes.read(t), R.Changes.read(u)) == Some{D.Instance{ds, open}} : Maybe<&2, D.Instance>}:
  match a b:
    case Tuple{+ps, Tuple{e1, e2}} Tuple{+qs, Tuple{f1, f2}}:
      %Equal.sym(Maybe<&2, List<&2, R.Piece>>, R.Changes.read(t), Some{ps}, e1) : {R.Instance.of(R.Was{old, R.Opens.of(os)}, _, R.Changes.read(u)) == Some{D.Instance{ds, open}} : Maybe<&2, D.Instance>}
      %Equal.sym(Maybe<&2, List<&2, R.Piece>>, R.Changes.read(u), Some{qs}, f1) : {R.Instance.of(R.Was{old, R.Opens.of(os)}, Some{ps}, _) == Some{D.Instance{ds, open}} : Maybe<&2, D.Instance>}
      %Equal.sym(Defs(), R.Pieces.fill(ps, R.Opens.of(os)), R.Opens.of(open), e2) : {Some{D.Instance{R.Pieces.fill(qs, old), R.Opens.names(_)}} == Some{D.Instance{ds, open}} : Maybe<&2, D.Instance>}
      %Equal.sym(Defs(), R.Pieces.fill(qs, old), ds, f2) : {Some{D.Instance{_, R.Opens.names(R.Opens.of(open))}} == Some{D.Instance{ds, open}} : Maybe<&2, D.Instance>}
      Equal.cong(Names(), Maybe<&2, D.Instance>, l => Some{D.Instance{ds, l}}, R.Opens.names(R.Opens.of(open)), open, opens_back(open))

def instance(i: D.Instance, next: D.Instance, +ks: Names(), near: Sl.Only(i, ks, next)) -> {R.Instance.read(Was(i), R.Instance.term(Was(i), Base(i), next, ks)) == Some{next} : Maybe<&2, D.Instance>}:
  match i next near:
    case D.Instance{+old, +os} D.Instance{+ds, +open} near:
      +xs = Both(open, ks)
      +m = Marks(xs, os)
      instance_of(R.Changes.term(R.Opens.of(open), R.Opens.of(os), m, 0n, Bk.Term.Efq{}), R.Changes.term(ds, old, m, 0n, Bk.Term.Efq{}), old, os, ds, open,
        changes(R.Opens.of(open), R.Opens.of(os), m, Equal.trans(Defs(), Drop(R.Opens.of(open), m), Nil{}, Drop(R.Opens.of(os), m),
          opens_none(open, xs, os, (%Equal.sym(Names(), Both(Both(open, ks), os), Both(open, Both(ks, os)), K.app.assoc(R.Name(), open, ks, os)) : {Th.Names.within(open, _) == True{} : Bool}; within_first(open, Both(ks, os)))),
          Equal.sym(Defs(), Drop(R.Opens.of(os), m), Nil{}, opens_none(os, xs, os, within_last(xs, os, within_self(os)))))),
        changes(ds, old, m, Equal.trans(Defs(), Drop(ds, m), Drop(Sl.Defs.drop(ds, xs), m), Drop(old, m), Equal.sym(Defs(), Drop(Sl.Defs.drop(ds, xs), m), Drop(ds, m), drop_drop(ds, xs, os)),
          Equal.trans(Defs(), Drop(Sl.Defs.drop(ds, xs), m), Drop(Sl.Defs.drop(old, xs), m), Drop(old, m), Equal.cong(Defs(), Defs(), l => Drop(l, m), Sl.Defs.drop(ds, xs), Sl.Defs.drop(old, xs), near), drop_drop(old, xs, os)))))

# Hints
# -----

def choice(c: Sl.Choice) -> {R.Choice.read(R.Choice.term(c)) == Some{c} : Maybe<&2, Sl.Choice>}:
  match c:
    case Sl.Choice{k, v}:
      {==}

def choices(cs: List<&2, Sl.Choice>) -> {R.Choices.read(R.Choices.term(cs)) == Some{cs} : Maybe<&2, List<&2, Sl.Choice>>}:
  list(~Sl.Choice, ~R.Choice.term, ~R.Choice.read, ~choice, cs)

def edit(c: Sl.Change) -> {R.Edit.read(R.Edit.term(c)) == Some{c} : Maybe<&2, Sl.Change>}:
  match c:
    case Sl.Change.put{d, is_open}:
      match is_open:
        case False{}:
          %Equal.sym(Maybe<&2, Bk.Def>, R.Def.read(R.Def.term(d)), Some{d}, defn(d)) :
            {R.Edit.of(False{}, False{}, [], _) == Some{Sl.Change.put{d, False{}}} : Maybe<&2, Sl.Change>}
          {==}
        case True{}:
          %Equal.sym(Maybe<&2, Bk.Def>, R.Def.read(R.Def.term(d)), Some{d}, defn(d)) :
            {R.Edit.of(False{}, True{}, [], _) == Some{Sl.Change.put{d, True{}}} : Maybe<&2, Sl.Change>}
          {==}
    case Sl.Change.before{d1, k, is_open1}:
      match is_open1:
        case False{}:
          %Equal.sym(Maybe<&2, Bk.Def>, R.Def.read(R.Def.term(d1)), Some{d1}, defn(d1)) :
            {R.Edit.of(True{}, False{}, k, _) == Some{Sl.Change.before{d1, k, False{}}} : Maybe<&2, Sl.Change>}
          {==}
        case True{}:
          %Equal.sym(Maybe<&2, Bk.Def>, R.Def.read(R.Def.term(d1)), Some{d1}, defn(d1)) :
            {R.Edit.of(True{}, True{}, k, _) == Some{Sl.Change.before{d1, k, True{}}} : Maybe<&2, Sl.Change>}
          {==}
    case Sl.Change.drop{k1}:
      {==}

def edits(+cs: List<&2, Sl.Change>) -> {R.Edits.read(R.Edits.term(cs)) == Some{cs} : Maybe<&2, List<&2, Sl.Change>>}:
  list(~Sl.Change, ~R.Edit.term, ~R.Edit.read, ~edit, cs)

def guess(+chance: U32, +cs: List<&2, Sl.Change>, +see: Names()) -> {R.Hint.guess(C.Num.next(C.Bytes.four(chance, Nil{})), R.Edits.read(R.Edits.term(cs)), see) == Some{Sl.Hint.guess{chance, cs, see}} : Maybe<&2, Sl.Hint>}:
  %Equal.sym(Maybe<&2, List<&2, Sl.Change>>, R.Edits.read(R.Edits.term(cs)), Some{cs}, edits(cs)) :
    {R.Hint.guess(C.Num.next(C.Bytes.four(chance, [])), _, see) == Some{Sl.Hint.guess{chance, cs, see}} : Maybe<&2, Sl.Hint>}
  %Equal.sym(C.Num, C.Num.next(C.Bytes.four(chance, [])), C.Num{chance, []}, Fo.next_four(chance, [])) :
    {R.Hint.guess(_, Some{cs}, see) == Some{Sl.Hint.guess{chance, cs, see}} : Maybe<&2, Sl.Hint>}
  {==}

def by_back(by: Maybe<&2, R.Name()>) -> {R.By.read(R.By.term(by)) == by : Maybe<&2, R.Name()>}:
  match by:
    case None{}:
      {==}
    case Some{value}:
      {==}

def hint(+i: D.Instance, h: Sl.Hint, near: Hint.Near(i, h)) -> {R.Hint.read(Was(i), R.Hint.term(Was(i), Base(i), h)) == Some{h} : Maybe<&2, Sl.Hint>}:
  match h near:
    case Sl.Hint.partial{+ks, +next} near:
      Equal.cong(Maybe<&2, D.Instance>, Maybe<&2, Sl.Hint>, m => Maybe.map(&2, D.Instance, Sl.Hint, i => Sl.Hint.partial{ks, i}, m), R.Instance.read(Was(i), R.Instance.term(Was(i), Base(i), next, ks)), Some{next}, instance(i, next, ks, near))
    case Sl.Hint.fix{+ks, +next} near:
      Equal.cong(Maybe<&2, D.Instance>, Maybe<&2, Sl.Hint>, m => Maybe.map(&2, D.Instance, Sl.Hint, i => Sl.Hint.fix{ks, i}, m), R.Instance.read(Was(i), R.Instance.term(Was(i), Base(i), next, ks)), Some{next}, instance(i, next, ks, near))
    case Sl.Hint.cut{+cs} _:
      Equal.cong(Maybe<&2, List<&2, Sl.Choice>>, Maybe<&2, Sl.Hint>, m => Maybe.map(&2, List<&2, Sl.Choice>, Sl.Hint, cs => Sl.Hint.cut{cs}, m), R.Choices.read(R.Choices.term(cs)), Some{cs}, choices(cs))
    case Sl.Hint.refused{+cs, +k, +b} _:
      Equal.cong(Maybe<&2, List<&2, Sl.Choice>>, Maybe<&2, Sl.Hint>, m => Maybe.map(&2, List<&2, Sl.Choice>, Sl.Hint, cs => Sl.Hint.refused{cs, k, b}, m), R.Choices.read(R.Choices.term(cs)), Some{cs}, choices(cs))
    case Sl.Hint.missing{+by, +k} _:
      Equal.cong(Maybe<&2, R.Name()>, Maybe<&2, Sl.Hint>, m => Some{Sl.Hint.missing{m, k}}, R.By.read(R.By.term(by)), by, by_back(by))
    case Sl.Hint.twice{+by, +k} _:
      Equal.cong(Maybe<&2, R.Name()>, Maybe<&2, Sl.Hint>, m => Some{Sl.Hint.twice{m, k}}, R.By.read(R.By.term(by)), by, by_back(by))
    case Sl.Hint.gave_up{+cs, +k, +b} _:
      Equal.cong(Maybe<&2, List<&2, Sl.Choice>>, Maybe<&2, Sl.Hint>, m => Maybe.map(&2, List<&2, Sl.Choice>, Sl.Hint, cs => Sl.Hint.gave_up{cs, k, b}, m), R.Choices.read(R.Choices.term(cs)), Some{cs}, choices(cs))
    case Sl.Hint.headed{+cs, +heads, +k, +b} _:
      Equal.cong(Maybe<&2, List<&2, Sl.Choice>>, Maybe<&2, Sl.Hint>, m => Maybe.map(&2, List<&2, Sl.Choice>, Sl.Hint, cs => Sl.Hint.headed{cs, heads, k, b}, m), R.Choices.read(R.Choices.term(cs)), Some{cs}, choices(cs))
    case Sl.Hint.fuel{+k, +units} _:
      Equal.cong(C.Num, Maybe<&2, Sl.Hint>, r => R.Hint.fuel(r), C.Num.next(C.Bytes.four(units, k)), C.Num{units, k}, Fo.next_four(units, k))
    case Sl.Hint.guess{+chance, +cs, +see} _:
      guess(chance, cs, see)
    case Sl.Hint.open{D.Position{k, D.Claim.Proven{}}, Contract.Ignore{}} _:
      {==}
    case Sl.Hint.open{D.Position{k, D.Claim.Proven{}}, Contract.Obey{}} _:
      {==}
    case Sl.Hint.open{D.Position{k, D.Claim.Proven{}}, Contract.Break{}} _:
      {==}
    case Sl.Hint.open{D.Position{k, D.Claim.True{}}, Contract.Ignore{}} _:
      {==}
    case Sl.Hint.open{D.Position{k, D.Claim.True{}}, Contract.Obey{}} _:
      {==}
    case Sl.Hint.open{D.Position{k, D.Claim.True{}}, Contract.Break{}} _:
      {==}

def hints_go(+i: D.Instance, hs: List<&2, Sl.Hint>, +t: Bk.Term, +acc: List<&2, Sl.Hint>, near: Hints.Near(i, hs)) ->
  {R.Hints.go(Was(i), R.Hints.put(Was(i), Base(i), hs, t), Some{acc}) == R.Hints.go(Was(i), t, Some{K.app(Sl.Hint, hs, acc)}) : Maybe<&2, List<&2, Sl.Hint>>}:
  match hs near:
    case Nil{} _:
      {==}
    case Con{+h, +rest} Tuple{n, more}:
      Equal.trans(Maybe<&2, List<&2, Sl.Hint>>, R.Hints.go(Was(i), R.Hints.put(Was(i), Base(i), rest, Bk.Term.Min{t, R.Hint.term(Was(i), Base(i), h)}), Some{acc}), R.Hints.go(Was(i), Bk.Term.Min{t, R.Hint.term(Was(i), Base(i), h)}, Some{K.app(Sl.Hint, rest, acc)}), R.Hints.go(Was(i), t, Some{K.app(Sl.Hint, Con{h, rest}, acc)}),
        hints_go(i, rest, Bk.Term.Min{t, R.Hint.term(Was(i), Base(i), h)}, acc, more),
        Equal.cong(Maybe<&2, Sl.Hint>, Maybe<&2, List<&2, Sl.Hint>>, m => R.Hints.go(Was(i), t, R.Items.put(Sl.Hint, m, Some{K.app(Sl.Hint, rest, acc)})), R.Hint.read(Was(i), R.Hint.term(Was(i), Base(i), h)), Some{h}, hint(i, h, n)))

def hints(+i: D.Instance, +hs: List<&2, Sl.Hint>, near: Hints.Near(i, hs)) -> {R.Hints.read(Was(i), R.Hints.term(Was(i), Base(i), hs)) == Some{hs} : Maybe<&2, List<&2, Sl.Hint>>}:
  Equal.trans(Maybe<&2, List<&2, Sl.Hint>>, R.Hints.read(Was(i), R.Hints.term(Was(i), Base(i), hs)), Some{K.app(Sl.Hint, hs, Nil{})}, Some{hs}, hints_go(i, hs, Bk.Term.Efq{}, Nil{}, near),
    Equal.cong(List<&2, Sl.Hint>, Maybe<&2, List<&2, Sl.Hint>>, l => Some{l}, K.app(Sl.Hint, hs, Nil{}), hs, K.app.nil(Sl.Hint, hs)))

# Rows
# ----

def Row.head(fits: Bool, at: Nat, v: Contract.Verdict, kind: U32) -> R.Head:
  match fits:
    case True{}:
      R.Head{R.Byte(R.Verdict.byte(v)), R.Byte(kind), U32.from_nat(at)}
    case False{}:
      R.Head{R.Byte(76), R.Byte(3), 0}

# what Table.read gives for the rows, before the heads hs
def Rows.heads(rows: List<&2, Sl.Row>, hs: List<&2, R.Head>) -> List<&2, R.Head>:
  match rows:
    case Nil{}:
      hs
    case Con{Sl.Row{+at, v, ws, hints}, more}:
      Rows.heads(more, Con{Row.head(R.At.fits(at), at, v, R.Row.kind(ws, hints)), hs})

def line(fits: Bool, +at: Nat, v: Contract.Verdict, +kind: U32, +rest: P.Bytes(), +hs: List<&2, R.Head>) ->
  {R.Table.read(R.Row.line(fits, at, v, kind, rest), hs) == R.Table.read(rest, Con{Row.head(fits, at, v, kind), hs}) : R.Table}:
  match fits v:
    case True{} Contract.Verdict.Found{}:
      Equal.cong(U32, R.Table, x => R.Table.read(rest, Con{R.Head{R.Byte(49), R.Byte(kind), x}, hs}), R.Num.x(C.Num.next(C.Bytes.four(U32.from_nat(at), Nil{}))), U32.from_nat(at), four(U32.from_nat(at)))
    case True{} Contract.Verdict.None{}:
      Equal.cong(U32, R.Table, x => R.Table.read(rest, Con{R.Head{R.Byte(48), R.Byte(kind), x}, hs}), R.Num.x(C.Num.next(C.Bytes.four(U32.from_nat(at), Nil{}))), U32.from_nat(at), four(U32.from_nat(at)))
    case True{} Contract.Verdict.Unknown{}:
      Equal.cong(U32, R.Table, x => R.Table.read(rest, Con{R.Head{R.Byte(63), R.Byte(kind), x}, hs}), R.Num.x(C.Num.next(C.Bytes.four(U32.from_nat(at), Nil{}))), U32.from_nat(at), four(U32.from_nat(at)))
    case False{} v:
      {==}

def table(rows: List<&2, Sl.Row>, +book: P.Bytes(), +hs: List<&2, R.Head>) ->
  {R.Table.read(R.Rows.table(rows, Con{R.Byte(0), Con{R.Byte(0), C.Bytes.four(0, book)}}), hs) == R.Table{Rows.heads(rows, hs), book} : R.Table}:
  match rows:
    case Nil{}:
      {==}
    case Con{Sl.Row{+at, +v, +ws, +hints}, +more}:
      +rest = R.Rows.table(more, Con{R.Byte(0), Con{R.Byte(0), C.Bytes.four(0, book)}})
      +h = Row.head(R.At.fits(at), at, v, R.Row.kind(ws, hints))
      Equal.trans(R.Table, R.Table.read(R.Row.line(R.At.fits(at), at, v, R.Row.kind(ws, hints), rest), hs), R.Table.read(rest, Con{h, hs}), R.Table{Rows.heads(more, Con{h, hs}), book},
        line(R.At.fits(at), at, v, R.Row.kind(ws, hints), rest, hs), table(more, book, Con{h, hs}))

def verdict(v: Contract.Verdict) -> {R.Verdict.read(R.Byte(R.Verdict.byte(v))) == Some{v} : Maybe<&2, Contract.Verdict>}:
  match v:
    case Contract.Verdict.Found{}:
      {==}
    case Contract.Verdict.None{}:
      {==}
    case Contract.Verdict.Unknown{}:
      {==}

def then_row(+i: D.Instance, t: Maybe<&2, R.Taken>, +r: Sl.Row, +ds: List<&2, Bk.Def>, +more: List<&2, R.Head>, +rows: List<&2, Sl.Row>, h: {t == Some{R.Taken{r, ds}} : Maybe<&2, R.Taken>}) ->
  {R.Taken.then(t, rows, ds => rows => R.Rows.read(Was(i), more, ds, rows)) == R.Rows.read(Was(i), more, ds, Con{r, rows}) : Maybe<&2, List<&2, Sl.Row>>}:
  %Equal.sym(Maybe<&2, R.Taken>, t, Some{R.Taken{r, ds}}, h) : {R.Taken.then(_, rows, ds => rows => R.Rows.read(Was(i), more, ds, rows)) == R.Rows.read(Was(i), more, ds, Con{r, rows}) : Maybe<&2, List<&2, Sl.Row>>}
  {==}

# the parts of a row, each one read back
def parts(+i: D.Instance, +n: Nat, +at: Nat, +v: Contract.Verdict, +wt: Maybe<&2, List<&2, List<&2, Bk.Term>>>, +ws: List<&2, List<&2, Bk.Term>>, +ht: Maybe<&2, List<&2, Sl.Hint>>, +hs: List<&2, Sl.Hint>, +ds: List<&2, Bk.Def>, +more: List<&2, R.Head>, +rows: List<&2, Sl.Row>,
  en: {n == at : Nat}, ew: {wt == Some{ws} : Maybe<&2, List<&2, List<&2, Bk.Term>>>}, eh: {ht == Some{hs} : Maybe<&2, List<&2, Sl.Hint>>}) ->
  {R.Taken.then(R.Taken.of(n, R.Verdict.read(R.Byte(R.Verdict.byte(v))), wt, ht, ds), rows, ds => rows => R.Rows.read(Was(i), more, ds, rows)) == R.Rows.read(Was(i), more, ds, Con{Sl.Row{at, v, ws, hs}, rows}) : Maybe<&2, List<&2, Sl.Row>>}:
  then_row(i, R.Taken.of(n, R.Verdict.read(R.Byte(R.Verdict.byte(v))), wt, ht, ds), Sl.Row{at, v, ws, hs}, ds, more, rows,
    (%Equal.sym(Maybe<&2, Contract.Verdict>, R.Verdict.read(R.Byte(R.Verdict.byte(v))), Some{v}, verdict(v)) : {R.Taken.of(n, _, wt, ht, ds) == Some{R.Taken{Sl.Row{at, v, ws, hs}, ds}} : Maybe<&2, R.Taken>};
     %Equal.sym(Maybe<&2, List<&2, List<&2, Bk.Term>>>, wt, Some{ws}, ew) : {R.Taken.of(n, Some{v}, _, ht, ds) == Some{R.Taken{Sl.Row{at, v, ws, hs}, ds}} : Maybe<&2, R.Taken>};
     %Equal.sym(Maybe<&2, List<&2, Sl.Hint>>, ht, Some{hs}, eh) : {R.Taken.of(n, Some{v}, Some{ws}, _, ds) == Some{R.Taken{Sl.Row{at, v, ws, hs}, ds}} : Maybe<&2, R.Taken>};
     %Equal.sym(Nat, n, at, en) : {R.Taken.of(_, Some{v}, Some{ws}, Some{hs}, ds) == Some{R.Taken{Sl.Row{at, v, ws, hs}, ds}} : Maybe<&2, R.Taken>};
     {==}))

def take_full(+i: D.Instance, +at: Nat, +v: Contract.Verdict, +ws: List<&2, List<&2, Bk.Term>>, +hs: List<&2, Sl.Hint>, +ds: List<&2, Bk.Def>, +more: List<&2, R.Head>, +rows: List<&2, Sl.Row>, near: Hints.Near(i, hs), e: {R.At.fits(at) == True{} : Bool}) ->
  {R.Rows.read(Was(i), Con{R.Head{R.Byte(R.Verdict.byte(v)), R.Byte(2), U32.from_nat(at)}, more}, Con{Bk.Def{Nil{}, R.Worlds.term(ws), R.Hints.term(Was(i), Base(i), hs), False{}}, ds}, rows) == R.Rows.read(Was(i), more, ds, Con{Sl.Row{at, v, ws, hs}, rows}) : Maybe<&2, List<&2, Sl.Row>>}:
  parts(i, U32.to_nat(U32.from_nat(at)), at, v, R.Worlds.read(R.Worlds.term(ws)), ws, R.Hints.read(Was(i), R.Hints.term(Was(i), Base(i), hs)), hs, ds, more, rows, K.eq.nat(U32.to_nat(U32.from_nat(at)), at, e), worlds(ws), hints(i, hs, near))

# one head, with the def of its row, gives the row

def take(+i: D.Instance, fits: Bool, +at: Nat, +v: Contract.Verdict, +ws: List<&2, List<&2, Bk.Term>>, +hs: List<&2, Sl.Hint>, +ds: List<&2, Bk.Def>, +more: List<&2, R.Head>, +rows: List<&2, Sl.Row>, near: Hints.Near(i, hs), e: {R.At.fits(at) == fits : Bool}) ->
  {R.Rows.read(Was(i), Con{Row.head(fits, at, v, R.Row.kind(ws, hs)), more}, R.Row.def(Was(i), Base(i), fits, at, v, ws, hs, ds), rows) == R.Rows.read(Was(i), more, ds, Con{Sl.Row{at, v, ws, hs}, rows}) : Maybe<&2, List<&2, Sl.Row>>}:
  match fits ws hs near:
    case True{} Nil{} Nil{} _:
      parts(i, U32.to_nat(U32.from_nat(at)), at, v, Some{Nil{}}, Nil{}, Some{Nil{}}, Nil{}, ds, more, rows, K.eq.nat(U32.to_nat(U32.from_nat(at)), at, e), {==}, {==})
    case True{} Con{Nil{}, Nil{}} Nil{} _:
      parts(i, U32.to_nat(U32.from_nat(at)), at, v, Some{[Nil{}]}, [Nil{}], Some{Nil{}}, Nil{}, ds, more, rows, K.eq.nat(U32.to_nat(U32.from_nat(at)), at, e), {==}, {==})
    case True{} Nil{} Con{+h, +hr} near:
      take_full(i, at, v, Nil{}, Con{h, hr}, ds, more, rows, near, e)
    case True{} Con{Nil{}, Nil{}} Con{+h, +hr} near:
      take_full(i, at, v, [Nil{}], Con{h, hr}, ds, more, rows, near, e)
    case True{} Con{Nil{}, Con{+w, +wr}} Nil{} near:
      take_full(i, at, v, Con{Nil{}, Con{w, wr}}, Nil{}, ds, more, rows, near, e)
    case True{} Con{Nil{}, Con{+w, +wr}} Con{+h, +hr} near:
      take_full(i, at, v, Con{Nil{}, Con{w, wr}}, Con{h, hr}, ds, more, rows, near, e)
    case True{} Con{Con{+b, +br}, +wr} Nil{} near:
      take_full(i, at, v, Con{Con{b, br}, wr}, Nil{}, ds, more, rows, near, e)
    case True{} Con{Con{+b, +br}, +wr} Con{+h, +hr} near:
      take_full(i, at, v, Con{Con{b, br}, wr}, Con{h, hr}, ds, more, rows, near, e)
    case False{} +ws +hs near:
      parts(i, at, at, v, R.Worlds.read(R.Worlds.term(ws)), ws, R.Hints.read(Was(i), R.Hints.term(Was(i), Base(i), hs)), hs, ds, more, rows, {==}, worlds(ws), hints(i, hs, near))

def rows_back(+i: D.Instance, rows: List<&2, Sl.Row>, +hs: List<&2, R.Head>, +ds: List<&2, Bk.Def>, +acc: List<&2, Sl.Row>, near: Rows.Near(i, rows)) ->
  {R.Rows.read(Was(i), Rows.heads(rows, hs), R.Rows.defs(Was(i), Base(i), rows, ds), acc) == R.Rows.read(Was(i), hs, ds, K.app(Sl.Row, rows, acc)) : Maybe<&2, List<&2, Sl.Row>>}:
  match rows near:
    case Nil{} _:
      {==}
    case Con{Sl.Row{+at, +v, +ws, +hints}, +more} Tuple{n, m}:
      +h = Row.head(R.At.fits(at), at, v, R.Row.kind(ws, hints))
      +d = R.Row.def(Was(i), Base(i), R.At.fits(at), at, v, ws, hints, ds)
      Equal.trans(Maybe<&2, List<&2, Sl.Row>>, R.Rows.read(Was(i), Rows.heads(more, Con{h, hs}), R.Rows.defs(Was(i), Base(i), more, d), acc), R.Rows.read(Was(i), Con{h, hs}, d, K.app(Sl.Row, more, acc)), R.Rows.read(Was(i), hs, ds, Con{Sl.Row{at, v, ws, hints}, K.app(Sl.Row, more, acc)}),
        rows_back(i, more, Con{h, hs}, d, acc, m), take(i, R.At.fits(at), at, v, ws, hints, ds, hs, K.app(Sl.Row, more, acc), n, {==}))

# Replies
# -------

def flag(done: Bool) -> {R.Flag.read(Sd.Byte.to_u32(R.Byte(R.Flag.byte(done)))) == Some{done} : Maybe<&2, Bool>}:
  match done:
    case False{}:
      {==}
    case True{}:
      {==}

# LAW: a page comes back from its bytes, for a reader that has the instance that the questions are about, when each partial
# and each fix changes only defs that it names
def read_write(+i: D.Instance, r: P.Reply, near: Reply.Near(i, r)) -> {R.Reply.read(i, R.Reply.write(i, Some{r})) == Some{r} : Maybe<&2, P.Reply>}:
  match r:
    case P.Reply{+rows, +left, +done}:
      +ds = R.Rows.defs(Was(i), Base(i), rows, Nil{})
      +book = W.Write.book(ds)
      +rest = R.Rows.table(rows, Con{R.Byte(0), Con{R.Byte(0), C.Bytes.four(0, book)}})
      %Equal.sym(Maybe<&2, Bool>, R.Flag.read(Sd.Byte.to_u32(R.Byte(R.Flag.byte(done)))), Some{done}, flag(done)) : {R.Reply.left(Was(i), _, C.Num.next(C.Bytes.four(left, rest))) == Some{P.Reply{rows, left, done}} : Maybe<&2, P.Reply>}
      %Equal.sym(C.Num, C.Num.next(C.Bytes.four(left, rest)), C.Num{left, rest}, Fo.next_four(left, rest)) : {R.Reply.left(Was(i), Some{done}, _) == Some{P.Reply{rows, left, done}} : Maybe<&2, P.Reply>}
      %Equal.sym(R.Table, R.Table.read(rest, Nil{}), R.Table{Rows.heads(rows, Nil{}), book}, table(rows, book, Nil{})) : {R.Reply.table(Was(i), Some{done}, left, _) == Some{P.Reply{rows, left, done}} : Maybe<&2, P.Reply>}
      %Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(book), Some{ds}, Pw.read_write(ds)) : {R.Reply.book(Was(i), Some{done}, left, Rows.heads(rows, Nil{}), _) == Some{P.Reply{rows, left, done}} : Maybe<&2, P.Reply>}
      %Equal.sym(Maybe<&2, List<&2, Sl.Row>>, R.Rows.read(Was(i), Rows.heads(rows, Nil{}), ds, Nil{}), Some{K.app(Sl.Row, rows, Nil{})}, rows_back(i, rows, Nil{}, Nil{}, Nil{}, near)) : {R.Reply.of(Some{done}, left, _) == Some{P.Reply{rows, left, done}} : Maybe<&2, P.Reply>}
      Equal.cong(List<&2, Sl.Row>, Maybe<&2, P.Reply>, l => Some{P.Reply{l, left, done}}, K.app(Sl.Row, rows, Nil{}), rows, K.app.nil(Sl.Row, rows))

# LAW: no bytes are no page
def read_none(i: D.Instance) -> {R.Reply.read(i, R.Reply.write(i, None{})) == None{} : Maybe<&2, P.Reply>}:
  {==}

# The fixed places
# ----------------

# the first byte of a row
def Lead(fits: Bool, v: Contract.Verdict) -> Word(8n):
  match fits:
    case True{}:
      R.Byte(R.Verdict.byte(v))
    case False{}:
      R.Byte(76)

def Row.at(r: Sl.Row) -> Nat:
  match r:
    case Sl.Row{at, _, _, _}:
      at

def Row.lead(r: Sl.Row) -> Word(8n):
  match r:
    case Sl.Row{+at, v, _, _}:
      Lead(R.At.fits(at), v)

def is_one(m: Maybe<&2, Word(8n)>) -> Bool:
  U32.is_eq(Sd.Byte.to_u32(Maybe.default(&2, Word(8n), m, R.Byte(0))), 49)

def lead_one(fits: Bool, v: Contract.Verdict, e: {Some{Lead(fits, v)} == Some{R.Byte(49)} : Maybe<&2, Word(8n)>}) -> Sigma<{v == Contract.Verdict.Found{} : Contract.Verdict}, _ => {fits == True{} : Bool}>:
  match fits v:
    case True{} Contract.Verdict.Found{}:
      Tuple{{==}, {==}}
    case True{} Contract.Verdict.None{}:
      K.ff(Sigma<{Contract.Verdict.None{} == Contract.Verdict.Found{} : Contract.Verdict}, _ => {True{} == True{} : Bool}>, Equal.cong(Maybe<&2, Word(8n)>, Bool, m => is_one(m), Some{R.Byte(48)}, Some{R.Byte(49)}, e))
    case True{} Contract.Verdict.Unknown{}:
      K.ff(Sigma<{Contract.Verdict.Unknown{} == Contract.Verdict.Found{} : Contract.Verdict}, _ => {True{} == True{} : Bool}>, Equal.cong(Maybe<&2, Word(8n)>, Bool, m => is_one(m), Some{R.Byte(63)}, Some{R.Byte(49)}, e))
    case False{} +v:
      K.ff(Sigma<{v == Contract.Verdict.Found{} : Contract.Verdict}, _ => {False{} == True{} : Bool}>, Equal.cong(Maybe<&2, Word(8n)>, Bool, m => is_one(m), Some{R.Byte(76)}, Some{R.Byte(49)}, e))

def line_lead(b: Bool, +at: Nat, v: Contract.Verdict, +kind: U32, +rest: P.Bytes()) -> {L.Bytes.at(R.Row.line(b, at, v, kind, rest), 0n) == Some{Lead(b, v)} : Maybe<&2, Word(8n)>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def line_past(b: Bool, +at: Nat, v: Contract.Verdict, +kind: U32, +rest: P.Bytes(), +n: Nat) -> {L.Bytes.at(R.Row.line(b, at, v, kind, rest), 6n+n) == L.Bytes.at(rest, n) : Maybe<&2, Word(8n)>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def line_drop(b: Bool, +at: Nat, v: Contract.Verdict, +kind: U32, +rest: P.Bytes(), +n: Nat) -> {V.Bytes.drop(8n+n, R.Row.line(b, at, v, kind, rest)) == V.Bytes.drop(2n+n, rest) : P.Bytes()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the first byte of the row j
def lead_at(rows: List<&2, Sl.Row>, j: Nat, +r: Sl.Row, +rest: P.Bytes(), e: {List.get(&2, Sl.Row, rows, j) == Some{r} : Maybe<&2, Sl.Row>}) ->
  {L.Bytes.at(R.Rows.table(rows, rest), Nat.mul(j, 6n)) == Some{Row.lead(r)} : Maybe<&2, Word(8n)>}:
  match rows j:
    case Nil{} +j:
      K.none.some(Sl.Row, {L.Bytes.at(rest, Nat.mul(j, 6n)) == Some{Row.lead(r)} : Maybe<&2, Word(8n)>}, r, e)
    case Con{Sl.Row{+at, +v, +ws, +hs}, +more} 0n:
      %K.some.inj(Sl.Row, Sl.Row{at, v, ws, hs}, r, e) : {L.Bytes.at(R.Rows.table(Con{Sl.Row{at, v, ws, hs}, more}, rest), 0n) == Some{Row.lead(_)} : Maybe<&2, Word(8n)>}
      line_lead(R.At.fits(at), at, v, R.Row.kind(ws, hs), R.Rows.table(more, rest))
    case Con{Sl.Row{+at, +v, +ws, +hs}, +more} 1n+p:
      +p = p
      Equal.trans(Maybe<&2, Word(8n)>, L.Bytes.at(R.Rows.table(Con{Sl.Row{at, v, ws, hs}, more}, rest), 6n+Nat.mul(p, 6n)), L.Bytes.at(R.Rows.table(more, rest), Nat.mul(p, 6n)), Some{Row.lead(r)},
        line_past(R.At.fits(at), at, v, R.Row.kind(ws, hs), R.Rows.table(more, rest), Nat.mul(p, 6n)), lead_at(more, p, r, rest, e))

def Four(bs: P.Bytes()) -> U32:
  R.Num.x(C.Num.next(bs))

def line_four(b: Bool, +at: Nat, v: Contract.Verdict, +kind: U32, +rest: P.Bytes(), h: {b == True{} : Bool}) -> {Four(V.Bytes.drop(2n, R.Row.line(b, at, v, kind, rest))) == U32.from_nat(at) : U32}:
  match b:
    case True{}:
      Equal.cong(C.Num, U32, r => R.Num.x(r), C.Num.next(C.Bytes.four(U32.from_nat(at), rest)), C.Num{U32.from_nat(at), rest}, Fo.next_four(U32.from_nat(at), rest))
    case False{}:
      K.ff({Four(V.Bytes.drop(2n, R.Row.line(False{}, at, v, kind, rest))) == U32.from_nat(at) : U32}, h)

# the position of the row j
def four_at(rows: List<&2, Sl.Row>, j: Nat, +r: Sl.Row, +rest: P.Bytes(), fits: {R.At.fits(Row.at(r)) == True{} : Bool}, +e: {List.get(&2, Sl.Row, rows, j) == Some{r} : Maybe<&2, Sl.Row>}) ->
  {Four(V.Bytes.drop(2n+Nat.mul(j, 6n), R.Rows.table(rows, rest))) == U32.from_nat(Row.at(r)) : U32}:
  match rows j:
    case Nil{} +j:
      K.none.some(Sl.Row, {Four(V.Bytes.drop(2n+Nat.mul(j, 6n), rest)) == U32.from_nat(Row.at(r)) : U32}, r, e)
    case Con{Sl.Row{+at, +v, +ws, +hs}, +more} 0n:
      %K.some.inj(Sl.Row, Sl.Row{at, v, ws, hs}, r, e) : {Four(V.Bytes.drop(2n, R.Rows.table(Con{Sl.Row{at, v, ws, hs}, more}, rest))) == U32.from_nat(Row.at(_)) : U32}
      line_four(R.At.fits(at), at, v, R.Row.kind(ws, hs), R.Rows.table(more, rest),
        (%Equal.sym(Sl.Row, Sl.Row{at, v, ws, hs}, r, K.some.inj(Sl.Row, Sl.Row{at, v, ws, hs}, r, e)) : {R.At.fits(Row.at(_)) == True{} : Bool}; fits))
    case Con{Sl.Row{+at, +v, +ws, +hs}, +more} 1n+p:
      +p = p
      Equal.trans(U32, Four(V.Bytes.drop(8n+Nat.mul(p, 6n), R.Rows.table(Con{Sl.Row{at, v, ws, hs}, more}, rest))), Four(V.Bytes.drop(2n+Nat.mul(p, 6n), R.Rows.table(more, rest))), U32.from_nat(Row.at(r)),
        Equal.cong(P.Bytes(), U32, bs => Four(bs), V.Bytes.drop(8n+Nat.mul(p, 6n), R.Rows.table(Con{Sl.Row{at, v, ws, hs}, more}, rest)), V.Bytes.drop(2n+Nat.mul(p, 6n), R.Rows.table(more, rest)), line_drop(R.At.fits(at), at, v, R.Row.kind(ws, hs), R.Rows.table(more, rest), Nat.mul(p, 6n))),
        four_at(more, p, r, rest, fits, e))

def fits_of(+at: Nat, h: {U32.to_nat(U32.from_nat(at)) == at : Nat}) -> {R.At.fits(at) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(at)), at, h) : {Nat.is_eq(_, at) == True{} : Bool}
  K.eq.refl(at)

def found_fits(-v: Contract.Verdict, +at: Nat, h: Sigma<{v == Contract.Verdict.Found{} : Contract.Verdict}, _ => {R.At.fits(at) == True{} : Bool}>) -> Sigma<{v == Contract.Verdict.Found{} : Contract.Verdict}, _ => {U32.to_nat(U32.from_nat(at)) == at : Nat}>:
  match h:
    case Tuple{a, b}:
      Tuple{a, K.eq.nat(U32.to_nat(U32.from_nat(at)), at, b)}

def lead_found(+v: Contract.Verdict, +at: Nat, h: Sigma<{v == Contract.Verdict.Found{} : Contract.Verdict}, _ => {U32.to_nat(U32.from_nat(at)) == at : Nat}>) -> {Some{Lead(R.At.fits(at), v)} == Some{R.Byte(49)} : Maybe<&2, Word(8n)>}:
  match h:
    case Tuple{a, b}:
      %Equal.sym(Contract.Verdict, v, Contract.Verdict.Found{}, a) : {Some{Lead(R.At.fits(at), _)} == Some{R.Byte(49)} : Maybe<&2, Word(8n)>}
      %Equal.sym(Bool, R.At.fits(at), True{}, fits_of(at, b)) : {Some{Lead(_, Contract.Verdict.Found{})} == Some{R.Byte(49)} : Maybe<&2, Word(8n)>}
      {==}

# the table of the reply, up to its end
def After(+i: D.Instance, rows: List<&2, Sl.Row>) -> P.Bytes():
  Con{R.Byte(0), Con{R.Byte(0), C.Bytes.four(0, W.Write.book(R.Rows.defs(Was(i), Base(i), rows, Nil{})))}}

# LAW: the byte 5 + 6j is 49 exactly when the row j is a found whose position is below 2^32
def found_place(+i: D.Instance, +rows: List<&2, Sl.Row>, +left: U32, +done: Bool, +j: Nat, +at: Nat, +v: Contract.Verdict, +ws: List<&2, List<&2, Bk.Term>>, +hs: List<&2, Sl.Hint>,
  +e: {List.get(&2, Sl.Row, rows, j) == Some{Sl.Row{at, v, ws, hs}} : Maybe<&2, Sl.Row>}) ->
  Sl.Same({L.Bytes.at(R.Reply.write(i, Some{P.Reply{rows, left, done}}), 5n+Nat.mul(j, 6n)) == Some{R.Byte(49)} : Maybe<&2, Word(8n)>},
    Sigma<{v == Contract.Verdict.Found{} : Contract.Verdict}, _ => {U32.to_nat(U32.from_nat(at)) == at : Nat}>):
  +r = {Sl.Row{at, v, ws, hs} : Sl.Row}
  +b = L.Bytes.at(R.Rows.table(rows, After(i, rows)), Nat.mul(j, 6n))
  +h = lead_at(rows, j, r, After(i, rows), e)
  Tuple{
    x => found_fits(v, at, lead_one(R.At.fits(at), v, Equal.trans(Maybe<&2, Word(8n)>, Some{Lead(R.At.fits(at), v)}, b, Some{R.Byte(49)}, Equal.sym(Maybe<&2, Word(8n)>, b, Some{Lead(R.At.fits(at), v)}, h), x))),
    y => Equal.trans(Maybe<&2, Word(8n)>, b, Some{Lead(R.At.fits(at), v)}, Some{R.Byte(49)}, h, lead_found(v, at, y))}

# LAW: then the four bytes from 7 + 6j on are the position
def at_place(+i: D.Instance, +rows: List<&2, Sl.Row>, +left: U32, +done: Bool, +j: Nat, +at: Nat, +v: Contract.Verdict, +ws: List<&2, List<&2, Bk.Term>>, +hs: List<&2, Sl.Hint>,
  e: {List.get(&2, Sl.Row, rows, j) == Some{Sl.Row{at, v, ws, hs}} : Maybe<&2, Sl.Row>}, +fits: {U32.to_nat(U32.from_nat(at)) == at : Nat}) ->
  {U32.to_nat(R.Num.x(C.Num.next(V.Bytes.drop(7n+Nat.mul(j, 6n), R.Reply.write(i, Some{P.Reply{rows, left, done}}))))) == at : Nat}:
  Equal.trans(Nat, U32.to_nat(Four(V.Bytes.drop(2n+Nat.mul(j, 6n), R.Rows.table(rows, After(i, rows))))), U32.to_nat(U32.from_nat(at)), at,
    Equal.cong(U32, Nat, x => U32.to_nat(x), Four(V.Bytes.drop(2n+Nat.mul(j, 6n), R.Rows.table(rows, After(i, rows)))), U32.from_nat(at), four_at(rows, j, Sl.Row{at, v, ws, hs}, After(i, rows), fits_of(at, fits), e)), fits)

# The premise holds for the pages of the solver
# --------------------------------------------

# a true hint, of any question, is near
def hint_near(-i: D.Instance, h: Sl.Hint, -left: U32, -q: D.Question, t: Sl.Hint.True(i, left, h, q)) -> Hint.Near(i, h):
  match h:
    case Sl.Hint.partial{filled, next}:
      match t:
        case Tuple{fst, snd}:
          match snd:
            case Tuple{fst1, snd1}:
              fst1
    case Sl.Hint.fix{changed, next1}:
      match t:
        case Tuple{fst, snd}:
          fst
    case Sl.Hint.cut{choices1}:
      Unit{}
    case Sl.Hint.refused{choices2, k, b}:
      Unit{}
    case Sl.Hint.missing{by, k1}:
      Unit{}
    case Sl.Hint.twice{by1, k2}:
      Unit{}
    case Sl.Hint.gave_up{choices3, k3, b1}:
      Unit{}
    case Sl.Hint.headed{choices4, heads, k4, b2}:
      Unit{}
    case Sl.Hint.fuel{k5, units}:
      Unit{}
    case Sl.Hint.open{at, tag}:
      Unit{}
    case Sl.Hint.guess{chance, changes, see}:
      Unit{}

def asked_near(-i: D.Instance, h: Sl.Hint, -batch: List<&2, D.Question>, -left: U32, -at: Nat, x: Contract.Asked(D.domain(), batch, at, q => Sl.Hint.True(i, left, h, q))) -> Hint.Near(i, h):
  match x:
    case Tuple{q, Tuple{_, t}}:
      hint_near(i, h, left, q, t)

def row_near(+i: D.Instance, -batch: List<&2, D.Question>, -left: U32, -at: Nat, hs: List<&2, Sl.Hint>, x: Lw.Row.True(i, batch, left, at, hs)) -> Hints.Near(i, hs):
  match hs:
    case Nil{}:
      Unit{}
    case Con{head, tail}:
      match x:
        case Tuple{fst, snd}:
          Tuple{asked_near(i, head, batch, left, at, fst), row_near(i, batch, left, at, tail, snd)}

def rows_near(+i: D.Instance, -batch: List<&2, D.Question>, -left: U32, rows: List<&2, Sl.Row>, x: Lw.Rows.True(i, batch, left, rows)) -> Rows.Near(i, rows):
  match rows:
    case Nil{}:
      Unit{}
    case Con{head, tail}:
      match head:
        case Sl.Row{at, v, worlds1, hints1}:
          match x:
            case Tuple{fst, snd}:
              Tuple{row_near(i, batch, left, at, hints1, fst), rows_near(i, batch, left, tail, snd)}

# a page whose hints are true is near
def page_near(+i: D.Instance, -batch: List<&2, D.Question>, r: P.Reply, x: Lw.Page.True(i, batch, Some{r})) -> Reply.Near(i, r):
  match r:
    case P.Reply{rows, left, done}:
      rows_near(i, batch, left, rows, x)

def reads_page(+i: D.Instance, -batch: List<&2, D.Question>, page: Maybe<&2, P.Reply>, x: Lw.Page.True(i, batch, page)) -> {R.Reply.read(i, R.Reply.write(i, page)) == page : Maybe<&2, P.Reply>}:
  match page x:
    case None{} _:
      read_none(i)
    case Some{+r} x:
      read_write(i, r, page_near(i, batch, r, x))

# LAW: a reader that has the instance has back what was written, when the hints are true
def reads() -> Lw.Law.Reads():
  i => batch => page => x => reads_page(i, batch, page, x)
