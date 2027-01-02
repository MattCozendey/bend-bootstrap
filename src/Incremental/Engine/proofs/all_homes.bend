# The engine: the homes after any turns, from nothing
# ===================================================
#
# The homes are in their order (La.the_turns_order), and each is a side of a def. So each is
# there once, and from nothing they come to the same places (part F of laws.bend).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_sorted.bend as S
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_members.bend as Mb
import ../../../Compiler/Wasm/Link/proofs/num_again.bend as Ag
import ./turns.bend as Tn
import ./laws.bend as La
import ./turn_homes.bend as Th
import ../../../Shared/proofs/order.bend as Ord
import ../../../Shared/proofs/kit.bend as K
import ./prog_test.bend as Sprog_t

def Parts() -> Data:
  List<&2, Nb.Part>

# no home of ps is among qs
def Apart(ps: Parts(), +qs: Parts()) -> Data:
  S.All(Nb.Part, ps, y => {Nb.Parts.find(qs, G.home(y)) == None{} : G.Obj()})

def find.more(b: Bool, -o: Ob.Obj, -m: G.Obj(), e: K.No(b), h: {m == None{} : G.Obj()}) -> {Nb.Parts.find.if(b, o, u => m) == None{} : G.Obj()}:
  %Equal.sym(Bool, b, False{}, e) : {Nb.Parts.find.if(_, o, u => m) == None{} : G.Obj()}
  h

def apart.more(ps: Parts(), +h: Nt.Home, +o: Ob.Obj, +qs: Parts(), l: S.All(Nb.Part, ps, y => {G.cmp(Nb.Part{h, o}, y) == LT{} : Cmp}), a: Apart(ps, qs)) -> Apart(ps, Con{Nb.Part{h, o}, qs}):
  match ps:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (ly, lr) = l
      (ay, ar) = a
      (find.more(Nb.Home.is_eq(G.home(y), h), o, Nb.Parts.find(qs, G.home(y)), (%Equal.sym(Cmp, G.cmp(y, Nb.Part{h, o}), Ord.flip(G.cmp(Nb.Part{h, o}, y)), G.flip(Nb.Part{h, o}, y)) : K.No(Cmp.is_eq(_)); %Equal.sym(Cmp, G.cmp(Nb.Part{h, o}, y), LT{}, ly) : K.No(Cmp.is_eq(Ord.flip(_))); {==}), ay), apart.more(rest, h, o, qs, lr, ar))

# FACT: homes in their order are new, when none of them is among qs
def new(ps: Parts(), +qs: Parts(), i: G.Is(ps), a: Apart(ps, qs)) -> K.Yes(Nb.Parts.are_new(ps, qs)):
  match ps:
    case Nil{}:
      {==}
    case Con{Nb.Part{+h, +o}, +rest}:
      (+lo, +ir) = i
      (ah, ar) = a
      %Equal.sym(G.Obj(), Nb.Parts.find(qs, h), None{}, ah) : K.Yes(Bool.and(Bool.not(Maybe.is_some(&2, Ob.Obj, _)), Nb.Parts.are_new(rest, Con{Nb.Part{h, o}, qs})))
      new(rest, Con{Nb.Part{h, o}, qs}, ir, apart.more(rest, h, o, qs, S.lows(~Nb.Part, ~G.cmp, ~G.trans, rest, Nb.Part{h, o}, lo, ir), ar))

# a side of a def is not the runtime
def apart.rt(ps: Parts(), +o: Ob.Obj, d: Ag.Homed(ps)) -> Apart(ps, [Nb.Part{Nt.Home.rt{}, o}]):
  match ps:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (dy, dr) = d
      (find.more(Nb.Home.is_eq(G.home(y), Nt.Home.rt{}), o, None{}, Mb.def.not.rt(G.home(y), dy), {==}), apart.rt(rest, o, dr))

# LAW
def La.the_turns_new(t, ts, comes):
  +c = {comes : La.Comes(t, ts)}
  new(Tn.Turns.homes(Con{t, ts}), [Nb.Part{Nt.Home.rt{}, Tn.Turn.runtime(t)}], Sprog_t.turns.is(Con{t, ts}),
    apart.rt(Tn.Turns.homes(Con{t, ts}), Tn.Turn.runtime(t), Th.next.homed(t, ts, Th.comes.fair(t, ts, c), Th.turns.homed(ts, Th.comes.right(t, ts, c)))))

# From nothing
# ------------

# each home of ps comes before y
def Before(ps: Parts(), +y: Nb.Part) -> Data:
  S.All(Nb.Part, ps, x => {G.cmp(x, y) == LT{} : Cmp})

# y goes to the end
def set.end(ps: Parts(), +y: Nb.Part, b: Before(ps, y)) -> {Lk.Sorted.set(~Nb.Part, ~G.cmp, ps, y) == List.append(&2, Nb.Part, ps, [y]) : Parts()}:
  match ps:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      (bx, br) = b
      %Equal.sym(Cmp, G.cmp(y, x), GT{}, (%bx : {G.cmp(y, x) == Ord.flip(_) : Cmp}; G.flip(x, y))) :
        {Lk.Sorted.set.if(Nb.Part, _, y, x, rest, u => Lk.Sorted.set(~Nb.Part, ~G.cmp, rest, y)) == Con{x, List.append(&2, Nb.Part, rest, [y])} : Parts()}
      %set.end(rest, y, br) : {Con{x, Lk.Sorted.set(~Nb.Part, ~G.cmp, rest, y)} == Con{x, _} : Parts()}
      {==}

def append.nil(ps: Parts()) -> {List.append(&2, Nb.Part, ps, Nil{}) == ps : Parts()}:
  match ps:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %append.nil(rest) : {Con{x, List.append(&2, Nb.Part, rest, Nil{})} == Con{x, _} : Parts()}
      {==}

def append.more(ps: Parts(), +y: Nb.Part, +qs: Parts()) -> {List.append(&2, Nb.Part, List.append(&2, Nb.Part, ps, [y]), qs) == List.append(&2, Nb.Part, ps, Con{y, qs}) : Parts()}:
  match ps:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %append.more(rest, y, qs) : {Con{x, List.append(&2, Nb.Part, List.append(&2, Nb.Part, rest, [y]), qs)} == Con{x, _} : Parts()}
      {==}

def before.end(ps: Parts(), +y: Nb.Part, +z: Nb.Part, b: Before(ps, z), h: {G.cmp(y, z) == LT{} : Cmp}) -> Before(List.append(&2, Nb.Part, ps, [y]), z):
  match ps:
    case Nil{}:
      (h, Unit{})
    case Con{_, +rest}:
      (bx, br) = b
      (bx, before.end(rest, y, z, br, h))

# each home of ps comes before each of qs
def Under(+ps: Parts(), qs: Parts()) -> Data:
  S.All(Nb.Part, qs, y => Before(ps, y))

def under.end(qs: Parts(), +ps: Parts(), +y: Nb.Part, u: Under(ps, qs), l: S.All(Nb.Part, qs, z => {G.cmp(y, z) == LT{} : Cmp})) -> Under(List.append(&2, Nb.Part, ps, [y]), qs):
  match qs:
    case Nil{}:
      Unit{}
    case Con{+z, +rest}:
      (uz, ur) = u
      (lz, lr) = l
      (before.end(ps, y, z, uz, lz), under.end(rest, ps, y, ur, lr))

# FACT: homes in their order come after those that are there, one by one
def edits.end(qs: Parts(), +ps: Parts(), i: G.Is(qs), u: Under(ps, qs)) -> {G.Reg.edits(Nb.Parts.edits(qs), ps) == List.append(&2, Nb.Part, ps, qs) : Parts()}:
  match qs:
    case Nil{}:
      Equal.sym(Parts(), List.append(&2, Nb.Part, ps, qs), ps, append.nil(ps))
    case Con{Nb.Part{+h, +o}, +rest}:
      (+lo, +ir) = i
      (uh, ur) = u
      +y = {Nb.Part{h, o} : Nb.Part}
      %append.more(ps, y, rest) : {G.Reg.edits(Nb.Parts.edits(rest), G.Reg.set(ps, h, o)) == _ : Parts()}
      %Equal.sym(Parts(), Lk.Sorted.set(~Nb.Part, ~G.cmp, ps, y), List.append(&2, Nb.Part, ps, [y]), set.end(ps, y, uh)) :
        {G.Reg.edits(Nb.Parts.edits(rest), _) == List.append(&2, Nb.Part, List.append(&2, Nb.Part, ps, [y]), rest) : Parts()}
      edits.end(rest, List.append(&2, Nb.Part, ps, [y]), ir, under.end(rest, ps, y, ur, S.lows(~Nb.Part, ~G.cmp, ~G.trans, rest, y, lo, ir)))

def under.nil(qs: Parts()) -> Under(Nil{}, qs):
  match qs:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      (Unit{}, under.nil(rest))

# LAW
def La.the_turns_homes(t, ts, comes):
  edits.end(Tn.Turns.homes(Con{t, ts}), Nil{}, Sprog_t.turns.is(Con{t, ts}), under.nil(Tn.Turns.homes(Con{t, ts})))
