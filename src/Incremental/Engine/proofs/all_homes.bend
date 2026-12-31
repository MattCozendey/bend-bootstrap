# The engine: the homes after any turns, from nothing
# ===================================================
#
# The homes are in their order (Li.the_turns_order), and each is a side of a def. So each is
# there once, and from nothing they come to the same places (part F of laws.bend).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/shared/proofs/label_sorted.bend as S
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_members.bend as Mb
import ../../../Targets/Wasm/Link/proofs/num_again.bend as Ag
import ./turns.bend as Tn
import ./laws.bend as La
import ./link_laws.bend as Li
import ./turn_homes.bend as Th
import ../../../Shared/proofs/order.bend as Ord
import ../../../Targets/shared/parts.bend as Pt

def Parts() -> Data:
  List<&2, Nb.Part>

# Each home once
# --------------

# a home that comes after p is not p
def over(+p: Nb.Part, +y: Nb.Part, h: {G.cmp(Ob.Obj, p, y) == LT{} : Cmp}) -> {Nb.Home.is_eq(G.home(Ob.Obj, y), G.home(Ob.Obj, p)) == False{} : Bool}:
  %Equal.sym(Cmp, G.cmp(Ob.Obj, y, p), Ord.flip(G.cmp(Ob.Obj, p, y)), G.flip(Ob.Obj, p, y)) : {Cmp.is_eq(_) == False{} : Bool}
  %Equal.sym(Cmp, G.cmp(Ob.Obj, p, y), LT{}, h) : {Cmp.is_eq(Ord.flip(_)) == False{} : Bool}
  {==}

# no home of ps is among qs
def Apart(ps: Parts(), +qs: Parts()) -> Data:
  S.All(Nb.Part, ps, y => {Nb.Parts.find(qs, G.home(Ob.Obj, y)) == None{} : Maybe<&2, Ob.Obj>})

def find.more(b: Bool, -o: Ob.Obj, -m: Maybe<&2, Ob.Obj>, e: {b == False{} : Bool}, h: {m == None{} : Maybe<&2, Ob.Obj>}) -> {Nb.Parts.find.if(b, o, u => m) == None{} : Maybe<&2, Ob.Obj>}:
  %Equal.sym(Bool, b, False{}, e) : {Nb.Parts.find.if(_, o, u => m) == None{} : Maybe<&2, Ob.Obj>}
  h

def apart.more(ps: Parts(), +h: Nt.Home, +o: Ob.Obj, +qs: Parts(), l: S.All(Nb.Part, ps, y => {G.cmp(Ob.Obj, Pt.Part{h, o}, y) == LT{} : Cmp}), a: Apart(ps, qs)) -> Apart(ps, Con{Pt.Part{h, o}, qs}):
  match ps:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (ly, lr) = l
      (ay, ar) = a
      (find.more(Nb.Home.is_eq(G.home(Ob.Obj, y), h), o, Nb.Parts.find(qs, G.home(Ob.Obj, y)), over(Pt.Part{h, o}, y, ly), ay), apart.more(rest, h, o, qs, lr, ar))

# FACT: homes in their order are new, when none of them is among qs
def new(ps: Parts(), +qs: Parts(), i: G.Is(Ob.Obj, ps), a: Apart(ps, qs)) -> {Nb.Parts.are_new(ps, qs) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Pt.Part{+h, +o}, +rest}:
      (+lo, +ir) = i
      (ah, ar) = a
      %Equal.sym(Maybe<&2, Ob.Obj>, Nb.Parts.find(qs, h), None{}, ah) : {Bool.and(Bool.not(Maybe.is_some(&2, Ob.Obj, _)), Nb.Parts.are_new(rest, Con{Pt.Part{h, o}, qs})) == True{} : Bool}
      new(rest, Con{Pt.Part{h, o}, qs}, ir, apart.more(rest, h, o, qs, G.lows(Ob.Obj, rest, Pt.Part{h, o}, lo, ir), ar))

# a side of a def is not the runtime
def apart.rt(ps: Parts(), +o: Ob.Obj, d: Ag.Homed(ps)) -> Apart(ps, [Pt.Part{Nt.Home.rt{}, o}]):
  match ps:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (dy, dr) = d
      (find.more(Nb.Home.is_eq(G.home(Ob.Obj, y), Nt.Home.rt{}), o, None{}, Mb.def.not.rt(G.home(Ob.Obj, y), dy), {==}), apart.rt(rest, o, dr))

# LAW
def Li.the_turns_new(t, ts, comes):
  +c = {comes : Li.Comes(t, ts)}
  new(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), [Pt.Part{Nt.Home.rt{}, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t)}], Th.turns.is(Con{t, ts}), apart.rt(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Th.next.homed(t, ts, Th.comes.fair(t, ts, c), Th.turns.homed(ts, Th.comes.right(t, ts, c)))))

# From nothing
# ------------

# each home of ps comes before y
def Before(ps: Parts(), +y: Nb.Part) -> Data:
  S.All(Nb.Part, ps, x => {G.cmp(Ob.Obj, x, y) == LT{} : Cmp})

# y goes to the end
def set.end(ps: Parts(), +y: Nb.Part, b: Before(ps, y)) -> {G.Reg.add(Ob.Obj, ps, y) == List.append(&2, Nb.Part, ps, [y]) : Parts()}:
  match ps:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      (bx, br) = b
      %Equal.sym(Cmp, G.cmp(Ob.Obj, y, x), GT{}, Equal.trans(Cmp, G.cmp(Ob.Obj, y, x), Ord.flip(G.cmp(Ob.Obj, x, y)), GT{}, G.flip(Ob.Obj, x, y), Equal.cong(Cmp, Cmp, k => Ord.flip(k), G.cmp(Ob.Obj, x, y), LT{}, bx))) :
        {Lb.Sorted.set.if(Nb.Part, _, y, x, rest, u => G.Reg.add(Ob.Obj, rest, y)) == Con{x, List.append(&2, Nb.Part, rest, [y])} : Parts()}
      Equal.cong(Parts(), Parts(), t => Con{x, t}, G.Reg.add(Ob.Obj, rest, y), List.append(&2, Nb.Part, rest, [y]), set.end(rest, y, br))

def append.nil(ps: Parts()) -> {List.append(&2, Nb.Part, ps, Nil{}) == ps : Parts()}:
  match ps:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Parts(), Parts(), t => Con{x, t}, List.append(&2, Nb.Part, rest, Nil{}), rest, append.nil(rest))

def append.more(ps: Parts(), +y: Nb.Part, +qs: Parts()) -> {List.append(&2, Nb.Part, List.append(&2, Nb.Part, ps, [y]), qs) == List.append(&2, Nb.Part, ps, Con{y, qs}) : Parts()}:
  match ps:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Parts(), Parts(), t => Con{x, t}, List.append(&2, Nb.Part, List.append(&2, Nb.Part, rest, [y]), qs), List.append(&2, Nb.Part, rest, Con{y, qs}), append.more(rest, y, qs))

def before.end(ps: Parts(), +y: Nb.Part, +z: Nb.Part, b: Before(ps, z), h: {G.cmp(Ob.Obj, y, z) == LT{} : Cmp}) -> Before(List.append(&2, Nb.Part, ps, [y]), z):
  match ps:
    case Nil{}:
      (h, Unit{})
    case Con{+x, +rest}:
      (bx, br) = b
      (bx, before.end(rest, y, z, br, h))

# each home of ps comes before each of qs
def Under(+ps: Parts(), qs: Parts()) -> Data:
  S.All(Nb.Part, qs, y => Before(ps, y))

def under.end(qs: Parts(), +ps: Parts(), +y: Nb.Part, u: Under(ps, qs), l: S.All(Nb.Part, qs, z => {G.cmp(Ob.Obj, y, z) == LT{} : Cmp})) -> Under(List.append(&2, Nb.Part, ps, [y]), qs):
  match qs:
    case Nil{}:
      Unit{}
    case Con{+z, +rest}:
      (uz, ur) = u
      (lz, lr) = l
      (before.end(ps, y, z, uz, lz), under.end(rest, ps, y, ur, lr))

# FACT: homes in their order come after those that are there, one by one
def edits.end(qs: Parts(), +ps: Parts(), i: G.Is(Ob.Obj, qs), u: Under(ps, qs)) -> {G.Reg.edits(Ob.Obj, Nb.Parts.edits(qs), ps) == List.append(&2, Nb.Part, ps, qs) : Parts()}:
  match qs:
    case Nil{}:
      Equal.sym(Parts(), List.append(&2, Nb.Part, ps, Nil{}), ps, append.nil(ps))
    case Con{Pt.Part{+h, +o}, +rest}:
      (+lo, +ir) = i
      (uh, ur) = u
      +y = {Pt.Part{h, o} : Nb.Part}
      %append.more(ps, y, rest) : {G.Reg.edits(Ob.Obj, Nb.Parts.edits(rest), G.Reg.set(Ob.Obj, ps, h, o)) == _ : Parts()}
      %Equal.sym(Parts(), G.Reg.add(Ob.Obj, ps, y), List.append(&2, Nb.Part, ps, [y]), set.end(ps, y, uh)) :
        {G.Reg.edits(Ob.Obj, Nb.Parts.edits(rest), _) == List.append(&2, Nb.Part, List.append(&2, Nb.Part, ps, [y]), rest) : Parts()}
      edits.end(rest, List.append(&2, Nb.Part, ps, [y]), ir, under.end(rest, ps, y, ur, G.lows(Ob.Obj, rest, y, lo, ir)))

def under.nil(qs: Parts()) -> Under(Nil{}, qs):
  match qs:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      (Unit{}, under.nil(rest))

# LAW
def Li.the_turns_homes(t, ts, comes):
  edits.end(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Nil{}, Th.turns.is(Con{t, ts}), under.nil(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts})))
