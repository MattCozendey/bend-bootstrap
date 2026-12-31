# The first state of a pair
# =========================
#
# LAW, the part First of pair_parts.bend: no call, no block, nobody runs. Main waits for the word of the user, and the outside does too.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./opens.bend as Op
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./supply.bend as Su
import ./stops.bend as St
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./rows.bend as R
import ./row_start.bend as Rw
import ./says_law.bend as Sl
import ./sizes.bend as Sz
import ./pair_state.bend as Ps
import ./pair_parts.bend as Pp

type Nq is Data:
  Nq{main: Bool, cap: Nat, slots: U32, rs: List<&2, T.Bytes()>}

def nq.know(q: Nq) -> Data:
  Unit

def new(+main: Bool, +cap: Nat, +slots: U32) -> L.Link:
  L.Link.new(main, cap, slots)

# The clauses
# -----------

def spot(+main: Bool, +cap: Nat, +slots: U32, +c: U32, +k: U32, +r: U32, v: L.Who) -> I.Local(new(main, cap, slots), Tr.Tree.none{}, Tr.Tree.none{}, I.X.none(), I.Spots{v, c, k, r}):
  match main v:
    case True{} L.Who.one{}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
    case True{} L.Who.two{}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
    case True{} L.Who.out{}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
    case False{} L.Who.one{}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
    case False{} L.Who.two{}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
    case False{} L.Who.out{}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==}, Unit{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def spots.goal(q: Nq, y: I.Spots) -> Data:
  match q:
    case Nq{+main, +cap, +slots, _}:
      I.Local(new(main, cap, slots), Tr.Tree.none{}, Tr.Tree.none{}, I.X.none(), y)

def spots.each(+q: Nq, +h: Unit, +y: I.Spots) -> spots.goal(q, y):
  match q y:
    case Nq{+main, +cap, +slots, _} I.Spots{+v, +c, +k, +r}:
      spot(main, cap, slots, c, k, r, v)

# The tables
# ----------

def fits.goal(q: Nq, +k: U32) -> Data:
  match q:
    case Nq{+main, +cap, +slots, +rs}:
      W.Fits.call(Tr.Tree.get(~L.Call, L.Link.calls(new(main, cap, slots)), k))

def fits.each(+q: Nq, +h: Unit, +k: U32) -> fits.goal(q, k):
  match q:
    case Nq{True{}, _, _, _}:
      Unit{}
    case Nq{False{}, _, _, _}:
      Unit{}

def node.goal(q: Nq, +k: U32) -> Data:
  match q:
    case Nq{+main, +cap, +slots, +rs}:
      Re.Node.of(Re.seen(new(main, cap, slots)), I.sum(~L.Call, ~I.call.uses, L.Link.calls(new(main, cap, slots)), k), Re.Held{Tr.Tree.none{}, Nil{}}, k)

def node.each(+q: Nq, +h: Unit, +k: U32) -> node.goal(q, k):
  match q:
    case Nq{True{}, _, _, _}:
      Tuple{{==}, {==}}
    case Nq{False{}, _, _, _}:
      Tuple{{==}, {==}}

def calls.goal(q: Nq, +k: U32) -> Data:
  match q:
    case Nq{+main, +cap, +slots, +rs}:
      Su.Tr2(Su.below(~L.Call, 0, Tr.Tree.none{}, k))

def calls.each(+q: Nq, +h: Unit, +k: U32) -> calls.goal(q, k):
  match q:
    case Nq{True{}, _, _, _}:
      {==}
    case Nq{False{}, _, _, _}:
      {==}

def cells.goal(q: Nq, +k: U32) -> Data:
  match q:
    case Nq{+main, +cap, +slots, +rs}:
      Su.Tr2(Su.below(~U32, 0, Tr.Tree.none{}, k))

def cells.each(+q: Nq, +h: Unit, +k: U32) -> cells.goal(q, k):
  match q:
    case Nq{True{}, _, _, _}:
      {==}
    case Nq{False{}, _, _, _}:
      {==}

def bytes.goal(q: Nq, +k: U32) -> Data:
  match q:
    case Nq{+main, +cap, +slots, +rs}:
      Su.Tr2(Su.below(~T.Bytes(), 0, Tr.Tree.none{}, k))

def bytes.each(+q: Nq, +h: Unit, +k: U32) -> bytes.goal(q, k):
  match q:
    case Nq{True{}, _, _, _}:
      {==}
    case Nq{False{}, _, _, _}:
      {==}

def block.goal(q: Nq, +k: U32) -> Data:
  match q:
    case Nq{+main, +cap, +slots, +rs}:
      Bl.Block.at(Tc.bone(Unit{}, I.shape(new(main, cap, slots), k)), Bl.Mean{Tr.Tree.none{}, Tr.Tree.none{}, Tr.Tree.none{}, Bo.Names{Nil{}, Nil{}}}, k)

def block.each(+q: Nq, +h: Unit, +k: U32) -> block.goal(q, k):
  match q:
    case Nq{True{}, _, _, _}:
      Unit{}
    case Nq{False{}, _, _, _}:
      Unit{}

def size.goal(q: Nq, +k: U32) -> Data:
  match q:
    case Nq{+main, +cap, +slots, +rs}:
      {Tr.Tree.get(~Nat, Tr.Tree.none{}, k) == Sl.size(Tr.Tree.get(~T.Bytes(), Tr.Tree.none{}, k)) : Maybe<&2, Nat>}

def size.each(+q: Nq, +h: Unit, +k: U32) -> size.goal(q, k):
  match q:
    case Nq{True{}, _, _, _}:
      {==}
    case Nq{False{}, _, _, _}:
      {==}

def out.goal(q: Nq, +k: U32) -> Data:
  match q:
    case Nq{+main, +cap, +slots, +rs}:
      {Ta.talk4(Ro.Talk.new(main, rs), k) == Ta.out4(Tr.Tree.none{}, new(main, cap, slots), k) : Ta.Four}

def out.each(+q: Nq, +h: Unit, +k: U32) -> out.goal(q, k):
  match q:
    case Nq{True{}, _, _, _}:
      {==}
    case Nq{False{}, _, _, _}:
      {==}

def one.goal(q: Nq, +k: U32) -> Data:
  match q:
    case Nq{+main, +cap, +slots, +rs}:
      {Ta.talk4(Ro.Talk.new(main, rs), k) == Ta.role4(Tr.Tree.none{}, new(main, cap, slots), L.Who.one{}, k) : Ta.Four}

def one.each(+q: Nq, +h: Unit, +k: U32) -> one.goal(q, k):
  match q:
    case Nq{True{}, _, _, _}:
      {==}
    case Nq{False{}, _, _, _}:
      {==}

def two.goal(q: Nq, +k: U32) -> Data:
  match q:
    case Nq{+main, +cap, +slots, +rs}:
      {Ta.talk4(Ro.Talk.new(False{}, rs), k) == Ta.role4(Tr.Tree.none{}, new(main, cap, slots), L.Who.two{}, k) : Ta.Four}

def two.each(+q: Nq, +h: Unit, +k: U32) -> two.goal(q, k):
  match q:
    case Nq{True{}, _, _, _}:
      {==}
    case Nq{False{}, _, _, _}:
      {==}

def cover.goal(q: Nq, +k: U32) -> Data:
  match q:
    case Nq{+main, +cap, +slots, +rs}:
      Tk.Cover.at(new(main, cap, slots), Nil{}, k)

def cover.each(+q: Nq, +h: Unit, +k: U32) -> cover.goal(q, k):
  match q:
    case Nq{True{}, _, _, _}:
      {==}
    case Nq{False{}, _, _, _}:
      {==}

# The state
# ---------

def fix(+r: Ro.Run, +main: Bool, +ns: Bo.Names, +rs: List<&2, T.Bytes()>, +cap: Nat, +slots: U32) -> R.Fix:
  R.Fix{r, main, Ro.Talk.new(main, rs), new(main, cap, slots), L.Who.out{}, Tr.Tree.none{}, Tr.Tree.none{}, Tr.Tree.none{}, Tr.Tree.none{}, ns, L.Supply.new(), Tr.Tree.none{}}

def fine(+r: Ro.Run, +main: Bool, +ns: Bo.Names, +rs: List<&2, T.Bytes()>, +cap: Nat, +slots: U32) -> St.Fine(new(main, cap, slots), Rw.base(fix(r, main, ns, rs, cap, slots)), Nil{}, 0n, 0n):
  Tuple{Ge.in(~Nq, ~nq.know, ~spots.goal, ~spots.each, Nq{main, cap, slots, rs}, Unit{}),
    Tuple{Tuple{Ev.in(~Nq, ~nq.know, ~fits.goal, ~fits.each, Nq{main, cap, slots, rs}, Unit{}), Tuple{Ev.in(~Nq, ~nq.know, ~node.goal, ~node.each, Nq{main, cap, slots, rs}, Unit{}), Tuple{Tuple{{==}, {==}}, Tuple{Tuple{Ev.in(~Nq, ~nq.know, ~calls.goal, ~calls.each, Nq{main, cap, slots, rs}, Unit{}), Unit{}}, Tuple{Tuple{Ev.in(~Nq, ~nq.know, ~cells.goal, ~cells.each, Nq{main, cap, slots, rs}, Unit{}), Unit{}}, Tuple{Ev.in(~Nq, ~nq.know, ~cells.goal, ~cells.each, Nq{main, cap, slots, rs}, Unit{}), Unit{}}}}}}},
      W.Three{Tuple{Unit{}, Tuple{Unit{}, Tuple{Unit{}, Unit{}}}}, Tuple{Unit{}, Tuple{Unit{}, Tuple{Unit{}, Unit{}}}}, Tuple{Unit{}, Tuple{Unit{}, Tuple{Unit{}, Unit{}}}}}}}

def stands(+r: Ro.Run, +main: Bool, +ns: Bo.Names, +rs: List<&2, T.Bytes()>, +cap: Nat, +slots: U32) -> Sl.Stands(fix(r, main, ns, rs, cap, slots)):
  Tuple{fine(r, main, ns, rs, cap, slots), Tuple{Ev.in(~Nq, ~nq.know, ~block.goal, ~block.each, Nq{main, cap, slots, rs}, Unit{}), Tuple{Tuple{Tuple{Ev.in(~Nq, ~nq.know, ~bytes.goal, ~bytes.each, Nq{main, cap, slots, rs}, Unit{}), Unit{}}, Ev.in(~Nq, ~nq.know, ~size.goal, ~size.each, Nq{main, cap, slots, rs}, Unit{})}, Tuple{Tuple{Ev.in(~Nq, ~nq.know, ~out.goal, ~out.each, Nq{main, cap, slots, rs}, Unit{}), Tuple{Unit{}, Tuple{Unit{}, Tuple{Unit{}, Unit{}}}}}, {==}}}}}

def waits(main: Bool, +cap: Nat, +slots: U32, +rs: List<&2, T.Bytes()>) ->
  {I.is.waiting(I.s.runs(new(main, cap, slots), L.Who.one{}), L.Side.wait(L.Link.side(new(main, cap, slots), L.Who.one{})), W.wait(Ro.Talk.new(main, rs)), W.open(Ro.Talk.new(main, rs)), new(main, cap, slots)) == True{} : Bool}:
  match main:
    case True{}:
      {==}
    case False{}:
      {==}

def asked(main: Bool, +cap: Nat, +slots: U32, +rs: List<&2, T.Bytes()>) -> W.Asked(new(main, cap, slots), Ro.Talk.new(main, rs), Ro.Talk.new(main, rs)):
  match main:
    case True{}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, {==}}}}
    case False{}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, {==}}}}

def start(+r: Ro.Run, +main: Bool, +ns: Bo.Names, +rs: List<&2, T.Bytes()>, +cap: Nat, +slots: U32) -> Ps.Start(fix(r, main, ns, rs, cap, slots), Ro.Talk.new(main, rs), Ro.Talk.new(False{}, rs)):
  Tuple{Tuple{Tuple{Nil{}, Tuple{Ev.in(~Nq, ~nq.know, ~cover.goal, ~cover.each, Nq{main, cap, slots, rs}, Unit{}), Unit{}}}, Tuple{stands(r, main, ns, rs, cap, slots), Tuple{{==}, Tuple{K.and.f(main),
    Tuple{Tuple{Tuple{Ev.in(~Nq, ~nq.know, ~one.goal, ~one.each, Nq{main, cap, slots, rs}, Unit{}), Tuple{Unit{}, Tuple{Unit{}, Tuple{Unit{}, Unit{}}}}}, waits(main, cap, slots, rs)}, Tuple{Tuple{Ev.in(~Nq, ~nq.know, ~two.goal, ~two.each, Nq{main, cap, slots, rs}, Unit{}), Tuple{Unit{}, Tuple{Unit{}, Tuple{Unit{}, Unit{}}}}}, {==}}}}}}}, Tuple{{==}, asked(main, cap, slots, rs)}}

# nothing is asked, and no word is there
def small.at(main: Bool, +cap: Nat, +slots: U32, +long: Nat, +most: Nat) -> Ps.Small.of(Ro.Due{True{}, 0n, long, 0n}, Ro.Due{True{}, 0n, 0n, most}, cap, new(main, cap, slots)):
  match main:
    case True{}:
      Tuple{{==}, Tuple{K.le.of_zero(long), Tuple{K.le.of_zero(most), K.le.of_zero(most)}}}
    case False{}:
      Tuple{{==}, Tuple{K.le.of_zero(long), Tuple{K.le.of_zero(most), K.le.of_zero(most)}}}

def small(all: Ro.Due, one: Ro.Due, +main: Bool, +cap: Nat, +slots: U32) -> Ps.Small.of(all, one, cap, new(main, cap, slots)):
  match all one:
    case Ro.Due{True{}, _, +long, _} Ro.Due{True{}, _, _, +most}:
      small.at(main, cap, slots, long, most)
    case Ro.Due{True{}, _, _, _} Ro.Due{False{}, _, _, _}:
      Unit{}
    case Ro.Due{False{}, _, _, _} Ro.Due{True{}, _, _, _}:
      Unit{}
    case Ro.Due{False{}, _, _, _} Ro.Due{False{}, _, _, _}:
      Unit{}

# there is no word yet, so its bytes are right
def wordless(main: Bool, +cap: Nat, +slots: U32) -> Sz.Word.fits(Ne.Heap{L.Supply.new(), Tr.Tree.none{}}, L.Side.user(L.Link.side(new(main, cap, slots), L.Who.one{}))):
  match main:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: the exact text of pair_parts.bend
def proven(-u: Unit) -> Pp.First(u):
  +r => +main => +ns => +rs => +cap => +slots => +all => +one => +two => Tuple{Tr.Tree.none{}, Tuple{Tr.Tree.none{}, Tuple{Tr.Tree.none{}, Tuple{Tr.Tree.none{}, Tuple{start(r, main, ns, rs, cap, slots), Tuple{small(all, one, main, cap, slots), wordless(main, cap, slots)}}}}}}
