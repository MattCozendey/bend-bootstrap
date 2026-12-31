import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_leave.bend as Lv
import ./lanes_copies.bend as Cp
import ./lanes_adopt_trees.bend as At
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc

# The lane that goes on watches the frames of the one that left
# =============================================================
#
# N.Left.at of ./lanes_now.bend says what is in the place a that a lane left: the frames below its own work, and those of its offers, for everybody. After Adopt of another lane the memory is At.After of
# ./lanes_adopt_trees.bend. There the frames are the watched ones of the new lane, as S.Watched.at asks: first those of the own work, which does not run now, then those of the offers.

# what the call beside does in the frames of an offer
def Side(o: S.Offer) -> Nc.Beside:
  match o:
    case S.Offer{_, b}:
      b

# the two parts of N.Left.at that speak of frames
def Left(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +v: Mm.Buffers, +a: Nat, +ob: Nc.Beside, +ofs: S.Frames(), +es: List<&2, S.Entry>) -> Data:
  Gc.And(S.Holds.shown(m, shown, Re.Frames.tree(Nc.Beside.frames(ob, ofs)), 2n+a), S.Left.offers(es, S.Cells{m, shown, notes, ss}, v, 4n+a))

# STATEMENT. The place of the new lane is S.Space{start, lim, 960n + ba, ..}. ws: the words of the entries, as ./lanes_adopt.bend has them
def Law() -> Type:
  @+l: Rt.Layout -> @+m: H.Mem() -> @+shown: H.Spots() -> @+notes: H.Spots() -> @+ss: List<&2, S.Lane> -> @+v: Mm.Buffers -> @+a: Nat -> @+own: Nat -> @+o: S.Offer -> @+ofs: S.Frames() -> @+es: List<&2, S.Entry> -> @+ws: Lv.Ones() -> @+lane: Nat -> @+start: Nat -> @+lim: Nat -> @+ba: Nat -> @+old: Nat -> @+r: Gc.Regs -> @+new: H.Spots() -> @+olds: H.Spots() ->
    A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, ba), old, r, S.Lay{new, olds}}) -> S.Cells.fine(l, S.Cells{m, shown, notes, ss}) -> {List.length(&2, Lv.One, ws) == 1n+List.length(&2, S.Entry, es) : Nat} -> Gc.Le(List.length(&2, Lv.One, ws), 8n) -> Left(m, shown, notes, ss, v, a, Side(o), ofs, es) ->
      S.Watched.at(S.Watched.own(Some{S.Own{own, o, ofs}}, False{}, S.Watched.entries(es, Nil{})), At.After(ws, m, a, ba), S.Lay{new, olds}, shown, 1n+ba)

# Its proof
# ---------

def none(-G: Type, n: Nat, e: {0n == 1n+n : Nat}) -> G:
  K.ft(G, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 0n, 1n+n, e))

def some(-G: Type, n: Nat, e: {1n+n == 0n : Nat}) -> G:
  none(G, n, Equal.sym(Nat, 1n+n, 0n, e))

def Less(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def pred(+x: Nat, +y: Nat, e: {1n+x == 1n+y : Nat}) -> {x == y : Nat}:
  Equal.cong(Nat, Nat, z => Less(z), 1n+x, 1n+y, e)

def offers(es: List<&2, S.Entry>, ws: Lv.Ones(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +v: Mm.Buffers, +a: Nat, e: {List.length(&2, Lv.One, ws) == List.length(&2, S.Entry, es) : Nat}, h: S.Left.offers(es, S.Cells{m, shown, notes, ss}, v, a)) ->
    Cp.Shown.at(S.Watched.entries(es, Nil{}), At.Evens(ws, a), m, shown):
  match es ws e h:
    case Nil{} Nil{} _ _:
      Unit{}
    case Con{+x, +rest} Con{_, +more} e0 Tuple{t, (_, u)}:
      (t, offers(rest, more, m, shown, notes, ss, v, 2n+a, pred(List.length(&2, Lv.One, more), List.length(&2, S.Entry, rest), e0), u))
    case Nil{} Con{+w, +more} e0 _:
      some(Cp.Shown.at(Nil{}, At.Evens(Con{w, more}, a), m, shown), List.length(&2, Lv.One, more), e0)
    case Con{+x, +rest} Nil{} e0 _:
      none(Cp.Shown.at(S.Watched.entries(Con{x, rest}, Nil{}), Nil{}, m, shown), List.length(&2, S.Entry, rest), e0)

def all(+ob: Nc.Beside, +ofs: S.Frames(), +es: List<&2, S.Entry>, ws: Lv.Ones(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +v: Mm.Buffers, +a: Nat, e: {List.length(&2, Lv.One, ws) == 1n+List.length(&2, S.Entry, es) : Nat}, h: Left(m, shown, notes, ss, v, a, ob, ofs, es)) ->
    Cp.Shown.at(Con{Nc.Beside.frames(ob, ofs), S.Watched.entries(es, Nil{})}, At.Evens(ws, 2n+a), m, shown):
  match ws e h:
    case Nil{} e0 _:
      none(Cp.Shown.at(Con{Nc.Beside.frames(ob, ofs), S.Watched.entries(es, Nil{})}, Nil{}, m, shown), List.length(&2, S.Entry, es), e0)
    case Con{_, +more} e0 Tuple{t, u}:
      (t, offers(es, more, m, shown, notes, ss, v, 4n+a, pred(List.length(&2, Lv.One, more), List.length(&2, S.Entry, es), e0), u))

def watched.of(+l: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +v: Mm.Buffers, +a: Nat, +own: Nat, o: S.Offer, +ofs: S.Frames(), +es: List<&2, S.Entry>, +ws: Lv.Ones(), +lane: Nat, +start: Nat, +lim: Nat, +ba: Nat, +old: Nat, +r: Gc.Regs, +new: H.Spots(), +olds: H.Spots(),
    +e: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, ba), old, r, S.Lay{new, olds}}), +fine: S.Cells.fine(l, S.Cells{m, shown, notes, ss}), +n: {List.length(&2, Lv.One, ws) == 1n+List.length(&2, S.Entry, es) : Nat}, +few: Gc.Le(List.length(&2, Lv.One, ws), 8n), h: Left(m, shown, notes, ss, v, a, Side(o), ofs, es)) ->
      S.Watched.at(S.Watched.own(Some{S.Own{own, o, ofs}}, False{}, S.Watched.entries(es, Nil{})), At.After(ws, m, a, ba), S.Lay{new, olds}, shown, 1n+ba):
  match o h:
    case S.Offer{_, +ob} h0:
      Cp.watches(l, m, shown, notes, ss, lane, start, lim, ba, old, r, new, olds, Con{Nc.Beside.frames(ob, ofs), S.Watched.entries(es, Nil{})}, At.Evens(ws, 2n+a), e, fine,
        (%Equal.sym(Nat, List.length(&2, Nat, At.Evens(ws, 2n+a)), List.length(&2, Lv.One, ws), At.evens.len(ws, 2n+a)) : Gc.Le(_, 959n); K.le.trans(List.length(&2, Lv.One, ws), 8n, 959n, few, {==})),
        all(ob, ofs, es, ws, m, shown, notes, ss, v, a, n, h0))

def watched() -> Law():
  +l => +m => +shown => +notes => +ss => +v => +a => +own => +o => +ofs => +es => +ws => +lane => +start => +lim => +ba => +old => +r => +new => +olds => +e => +fine => +n => +few => +h =>
    watched.of(l, m, shown, notes, ss, v, a, own, o, ofs, es, ws, lane, start, lim, ba, old, r, new, olds, e, fine, n, few, h)
