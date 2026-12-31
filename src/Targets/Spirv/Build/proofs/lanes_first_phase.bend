# The phase that the first lane knows is the word of its last entry
# =================================================================
#
# Phase.code of ./lanes_lane.bend right after the pass in which the lane decides. Top sets Phase to the word of the last entry when all entries are offered, and to 0 else, and it leaves that word as it is.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as De
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/top_text.bend as To
import ./lanes_links.bend as Ln
import ./lanes_owner_last.bend as La
import ../../../../Shared/proofs/u32.bend as Nu
import ../../Machine/proofs/operand.bend as O
import ./lanes_first_ends.bend as Fe
import ../../Machine/proofs/decide_text.bend as D
import ../../Shader/impl.bend as Sh
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_first_stays.bend as Fs

import ./lanes_lane.bend as Lv
import ../../Machine/proofs/marks.bend as Mr
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

def Rs(+two: Nat) -> Ar.Areas():
  Ln.Areas(Ln.Halves(two))

def Test() -> Sh.Exp:
  Ma.Or0(Ma.And(Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc()))), G.M(G.Last(1)))

# f: how many entries are offered. x: the word that G.Last names
def Known(+two: Nat, +k: Nat, +f: U32) -> L.Sets():
  [L.Known{G.Rel(), U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0)}, L.Known{G.Base(), 0}, L.Known{G.Ent(), U32.from_nat(k)}, L.Known{G.Fc(), f}]

def Value(+k: Nat, +f: U32, +x: U32) -> U32:
  Me.Pick(U32.and(Me.Bit(U32.is_ne(U32.from_nat(k), 0)), Me.Bit(U32.is_eq(U32.from_nat(k), f))), x, 0)

# where the word is
def Spot(k: Nat) -> U32:
  match k:
    case 0n:
      63
    case 1n+(+j):
      U32.add(65, U32.shln(U32.from_nat(j), 1n))

def Gives(+ws: Xs(), +es: Mm.Buffers, +two: Nat, +k: Nat, +f: U32, +x: U32) -> Data:
  {V.Num(Test(), 0, ws, es) == Some{Value(k, f, x)} : Maybe<&2, U32>}

def at(+ws: Xs(), +es: Mm.Buffers, +two: Nat, +k: Nat, +f: U32, +x: U32, +sm: Sw.Small(two), +r: L.Room(ws), +h: L.Has.all(Known(two, k, f), ws), +hb: Bt.Vars.has(ws, G.Base(), 0), +hx: V.Holds(1n, Spot(k), x, Rs(two), 0, es),
  +e: {V.Sx(Test(), Nil{}, [V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{0}}, V.Fact{G.Ent(), Ar.Num{U32.from_nat(k)}}, V.Fact{G.Fc(), Ar.Num{f}}], [V.Cell{1n, Spot(k), Ar.Num{x}}], Rs(two)) == Some{Ar.Num{Value(k, f, x)}} : Maybe<&2, Ar.Val>}) -> Gives(ws, es, two, k, f, x):
  R.value(Test(), 0, Nil{}, ws, [V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{0}}, V.Fact{G.Ent(), Ar.Num{U32.from_nat(k)}}, V.Fact{G.Fc(), Ar.Num{f}}], [V.Cell{1n, Spot(k), Ar.Num{x}}], es, Rs(two), 0, Ar.Num{Value(k, f, x)}, r, Ln.fine(two, sm), (h, ({==}, (hb, (hx, Unit{})))), e)

def gives(k: Nat, +ws: Xs(), +es: Mm.Buffers, +two: Nat, +f: U32, +x: U32, +sm: Sw.Small(two), +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +r: L.Room(ws), +h: L.Has.all(Known(two, k, f), ws), +hb: Bt.Vars.has(ws, G.Base(), 0), +hx: V.Holds(1n, Spot(k), x, Rs(two), 0, es)) -> Gives(ws, es, two, k, f, x):
  match k:
    case 0n:
      at(ws, es, two, 0n, f, x, sm, r, h, hb, hx, {==})
    case 1n:
      at(ws, es, two, 1n, f, x, sm, r, h, hb, hx, {==})
    case 2n:
      at(ws, es, two, 2n, f, x, sm, r, h, hb, hx, {==})
    case 3n:
      at(ws, es, two, 3n, f, x, sm, r, h, hb, hx, {==})
    case 4n:
      at(ws, es, two, 4n, f, x, sm, r, h, hb, hx, {==})
    case 5n:
      at(ws, es, two, 5n, f, x, sm, r, h, hb, hx, {==})
    case 6n:
      at(ws, es, two, 6n, f, x, sm, r, h, hb, hx, {==})
    case 7n:
      at(ws, es, two, 7n, f, x, sm, r, h, hb, hx, {==})
    case 8n:
      at(ws, es, two, 8n, f, x, sm, r, h, hb, hx, {==})
    case 9n+(+j):
      K.lt.zero(Gives(ws, es, two, 9n+j, f, x), j, hk)

# What Top sets
# -------------

def Told(k: Nat, q: Bool, +ph: U32) -> U32:
  match k:
    case 0n:
      0
    case 1n+_:
      Bool.pick(U32, q, ph, 0)

def told(k: Nat, q: Bool, +w2: Xs(), +two: Nat, +a: Nat, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +wt: Ar.Val, +ph: U32) -> {L.Look(Fe.Us(two, a, k, q, fc, rv, rp, sp, wt, Ar.Num{ph}), w2, G.Phase()) == Some{Told(k, q, ph)} : Maybe<&2, U32>}:
  match k q:
    case 0n True{}:
      {==}
    case 0n False{}:
      {==}
    case 1n+_ True{}:
      {==}
    case 1n+_ False{}:
      {==}

def none(b: Bool, +x: U32) -> {Me.Pick(U32.and(0, Me.Bit(b)), x, 0) == 0 : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def some(b: Bool, +x: U32) -> {Me.Pick(U32.and(1, Me.Bit(b)), x, 0) == Bool.pick(U32, b, x, 0) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def values(k: Nat, +f: U32, +x: U32, +hk: {Nat.is_lt(k, 9n) == True{} : Bool}) -> {Value(k, f, x) == Told(k, U32.is_eq(U32.from_nat(k), f), x) : U32}:
  match k:
    case 0n:
      none(U32.is_eq(0, f), x)
    case 1n:
      some(U32.is_eq(1, f), x)
    case 2n:
      some(U32.is_eq(2, f), x)
    case 3n:
      some(U32.is_eq(3, f), x)
    case 4n:
      some(U32.is_eq(4, f), x)
    case 5n:
      some(U32.is_eq(5, f), x)
    case 6n:
      some(U32.is_eq(6, f), x)
    case 7n:
      some(U32.is_eq(7, f), x)
    case 8n:
      some(U32.is_eq(8, f), x)
    case 9n+(+j):
      K.lt.zero(({Value(9n+j, f, x) == Told(9n+j, U32.is_eq(U32.from_nat(9n+j), f), x) : U32}), j, hk)

# the word of the last entry, or the one before the first entry
def last(k: Nat, +es: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +ph: U32, +z: U32, +hz: V.Holds(1n, 63, z, Rs(two), 0, es), h: V.All(To.Words(k, o0, o1, wt, Ar.Num{ph}), La.Ts(two, a), 0, es)) -> Hp.Ex(U32, x => Gc.And(V.Holds(1n, Spot(k), x, Rs(two), 0, es), {Told(k, True{}, ph) == Told(k, True{}, x) : U32})):
  match k h:
    case 0n _:
      (z, (hz, {==}))
    case 1n+(+j) Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+p, _}}}}}:
      (ph, (p, {==}))

def on(k: Nat, +q: Bool, +ph: U32, +x: U32, h: {Told(k, True{}, ph) == Told(k, True{}, x) : U32}) -> {Told(k, q, ph) == Told(k, q, x) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      Equal.cong(U32, U32, z => Bool.pick(U32, q, z, 0), ph, x, h)

def still.of(+ws2: Xs(), +es: Mm.Buffers, +two: Nat, +k: Nat, +f: U32, +ph: U32, +sm: Sw.Small(two), +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +r: L.Room(ws2), +h: L.Has.all(Known(two, k, f), ws2), +hb: Bt.Vars.has(ws2, G.Base(), 0), +hp: Bt.Vars.has(ws2, G.Phase(), Told(k, U32.is_eq(U32.from_nat(k), f), ph)),
  x: Hp.Ex(U32, x => Gc.And(V.Holds(1n, Spot(k), x, Rs(two), 0, es), {Told(k, True{}, ph) == Told(k, True{}, x) : U32}))) -> Lv.Stays(Lv.Phase.code(), 0, Me.St{ws2, es}):
  match x:
    case (+x, (+hx, +e)):
      +q = U32.is_eq(U32.from_nat(k), f)
      Ag.still.set(G.Phase(), Mr.X(Test()), Ma.End(), 0, ws2, es, Value(k, f, x), gives(k, ws2, es, two, f, x, sm, hk, r, h, hb, hx),
        (%Equal.sym(U32, Value(k, f, x), Told(k, U32.is_eq(U32.from_nat(k), f), x), values(k, f, x, hk)) : Bt.Vars.has(ws2, G.Phase(), _); %on(k, U32.is_eq(U32.from_nat(k), f), ph, x, e) : Bt.Vars.has(ws2, G.Phase(), _); hp), {==})

def knows(+ws2: Xs(), +two: Nat, +k: Nat, +md: U32, +ru: Bool, +b: Bool, +fc: U32, +rv: U32, +rp: U32, +sp: U32, h: Fe.Ends(ws2, two, k, md, ru, b, fc, rv, rp, sp)) -> L.Has.all(Known(two, k, Fe.Fc.end(ru, k, fc)), ws2):
  match h:
    case (_, ((_, (_, (_, (_, (+rl, (+ba, (_, (+en, _)))))))), (+hf, _))):
      (rl, (ba, (en, (hf, Unit{}))))

def base(+ws2: Xs(), +two: Nat, +k: Nat, +f: U32, h: L.Has.all(Known(two, k, f), ws2)) -> Bt.Vars.has(ws2, G.Base(), 0):
  match h:
    case (_, (b, _)):
      b

# LAW. z: the word before the entries
def still(+ws: Xs(), +cs: Mm.Buffers, +ws2: Xs(), +es: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +x: U32, +k: Nat, +md: U32, +fc: U32, +rv: U32, +lt: U32, +rp: U32, +sp: U32, +fl: U32, +b: Bool, +z: U32, +sm: Sw.Small(two), +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +r: L.Room(ws), +hz: V.Holds(1n, 63, z, Rs(two), 0, es),
    +en: Fe.Ends(ws2, two, k, md, True{}, b, fc, rv, rp, sp), t: La.Tops(ws, cs, ws2, es, two, a, o0, o1, wt, x, k, md, True{}, fc, rv, lt, rp, sp, fl, b)) -> Lv.Stays(Lv.Phase.code(), 0, Me.St{ws2, es}):
  match t:
    case (+ph, (+lt1, (_, (_, (_, (+e, (_, (+ac, _)))))))):
      +q = U32.is_eq(U32.from_nat(k), To.Less(k, fc))
      +w2 = De.Known(ws, Me.Bit(U32.is_ne(x, 0)), lt1)
      +us = {Fe.Us(two, a, k, q, fc, rv, rp, sp, wt, Ar.Num{ph}) : L.Sets()}
      +g = {K.p2.fst(L.Yes(L.Sets.ok(us)), L.Yes(L.Sets.of(us, Fe.Set.vars())), Fs.lists.good(w2, us, k, fc, rv, rp, sp, Fe.lists(k, q, w2, two, a, fc, rv, rp, sp, wt, Ar.Num{ph}))) : L.Yes(L.Sets.ok(us))}
      +kn = {knows(ws2, two, k, md, True{}, b, fc, rv, rp, sp, en) : L.Has.all(Known(two, k, To.Less(k, fc)), ws2)}
      still.of(ws2, es, two, k, To.Less(k, fc), ph, sm, hk, K.p2.fst(L.Room(ws2), Gc.And(L.Has.all(Fe.Same(two, k, md, True{}, b), ws2), L.Has.all(Fe.Cuts(True{}, k, fc, rv, rp, sp), ws2)), en), kn, base(ws2, two, k, To.Less(k, fc), kn),
        (%Equal.sym(Xs(), ws2, L.Puts(Fe.Us(two, a, k, q, fc, rv, rp, sp, wt, Ar.Num{ph}), w2), e) : Bt.Vars.has(_, G.Phase(), Told(k, q, ph));
          Equal.trans(Maybe<&2, U32>, Me.At(U32, L.Puts(us, w2), G.Phase(), 0), L.Look(us, w2, G.Phase()), Some{Told(k, q, ph)}, L.look(us, w2, G.Phase(), L.room.puts(Fe.First(Me.Bit(U32.is_ne(x, 0)), lt1), ws, r), g), told(k, q, w2, two, a, fc, rv, rp, sp, wt, ph))),
        last(k, es, two, a, U32.from_nat(k), To.Keeps(0, md), wt, ph, z, hz, ac))
