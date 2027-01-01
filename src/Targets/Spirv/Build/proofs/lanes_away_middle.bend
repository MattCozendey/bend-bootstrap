# The first lane away from its place: from Owner.start to the first part of Work.start
# ====================================================================================
#
# ./lanes_away_start.bend ends behind Owner.start, which ends as e says (Lo.End). Here: what the lane knows then, for any list of variables that neither Owner.start nor what is before it sets, and the boards that it read.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/list_order.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as De
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/near.bend as Nr
import ../../Machine/proofs/owner_gives.bend as Og
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/takes_text.bend as X
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_first_writes.bend as Fa
import ./lanes_left_quiet.bend as Lq
import ./lanes_links.bend as Ln
import ./lanes_owner_done.bend as Od
import ./lanes_owner_start.bend as Lo
import ./lanes_owner_work.bend as Ow

def Xs() -> Data:
  List<&2, U32>

# the variables that Owner.start and the part before it set
def Mets() -> Xs():
  [G.Ready(), G.Aged(), G.Allowed(), G.Stage()]

# ea: whether frames are pushed in time
def Stay(+two: Nat, +b: Bool, +p: U32, +k: Nat, +lt: U32, +ea: U32) -> L.Sets():
  [L.Known{G.Me(), 0}, L.Known{G.Base(), 0}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, L.Known{Ma.Two(), Gr.U(two)}, L.Known{G.Aside(), p}, L.Known{G.Bank(), Me.Bit(b)}, L.Known{G.Ent(), U32.from_nat(k)}, L.Known{G.Late.var(), lt}, L.Known{G.Flat(), 0}, L.Known{G.Fail(), 0}, L.Known{G.Goes(), 0}, L.Known{G.Again(), 0}, L.Known{G.Early.var(), ea}]

# before Work.start. rv: the results that are there, q: whether it wants a stop, fr: what it may offer, pc: its pages
def Later(+k: Nat, +rv: U32, +q: Bool, +fr: U32, +pc: U32) -> L.Sets():
  [L.Known{G.Stage(), 0}, L.Known{Ma.Run(), 1}, L.Known{G.Mode(), G.Mode.many()}, L.Known{G.Ready(), rv}, L.Known{G.Wish(), Me.Bit(q)}, L.Known{G.Allowed(), fr}, L.Known{G.Piece(), pc}, L.Known{G.Aged(), U32.from_nat(k)}]

def Ready(+two: Nat, +b: Bool, +p: U32, +k: Nat, +lt: U32, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +ws: Xs()) -> Data:
  Gc.And(L.Room(ws), Gc.And(L.Has.all(Stay(two, b, p, k, lt, ea), ws), L.Has.all(Later(k, rv, q, fr, pc), ws)))

# the same, when the entries are not as old as Top says: g is what Aged counts
def Aged(+two: Nat, +b: Bool, +p: U32, +k: Nat, +g: Nat, +lt: U32, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +ws: Xs()) -> Data:
  Gc.And(L.Room(ws), Gc.And(L.Has.all(Stay(two, b, p, k, lt, ea), ws), L.Has.all(Later(g, rv, q, fr, pc), ws)))

# Owner.start with the mode many
# ------------------------------

def Many(e: Lo.End) -> Bool:
  match e:
    case Lo.End.many{_, _, _, _, _, _}:
      True{}
    case Lo.End.plain{}:
      False{}
    case Lo.End.asked{_, _}:
      False{}

def many(e: Lo.End, +n: U32, +vs: Xs(), +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +t2: U32, +u0: U32, +fl: U32, +fh: U32, h: Lo.End.says(e, n, vs, two, bs, cs, G.Mode.many(), t2, u0, fl, fh)) -> {Many(e) == True{} : Bool}:
  match e h:
    case Lo.End.many{_, _, _, _, _, _} _:
      {==}
    case Lo.End.plain{} Tuple{_, +a}:
      K.ft({False{} == True{} : Bool}, a)
    case Lo.End.asked{_, _} Tuple{+a, _}:
      %a : {U32.is_eq(G.Mode.many(), _) == True{} : Bool}
      {==}

# its variables
def Modes(+e: Lo.End, +q: Bool) -> Data:
  Gc.And(Gc.And({Ow.End.runs(e) == True{} : Bool}, {Lo.End.mode(e, G.Mode.many()) == G.Mode.many() : U32}), {Ow.End.wish(e, 0) == Me.Bit(q) : U32})

def Same(+e: Lo.End, +f: U32, +p: U32) -> Data:
  Gc.And({Ow.End.allowed(e, f) == f : U32}, {Ow.End.piece(e, p) == p : U32})

def modes(e: Lo.End, h: {Many(e) == True{} : Bool}) -> Hp.Ex(Bool, q => Modes(e, q)):
  match e:
    case Lo.End.many{True{}, True{}, _, _, _, _}:
      (True{}, (({==}, {==}), {==}))
    case Lo.End.many{True{}, False{}, _, +pays, _, _}:
      (pays, (({==}, {==}), {==}))
    case Lo.End.many{False{}, _, _, +pays, _, _}:
      (pays, (({==}, {==}), {==}))
    case Lo.End.plain{}:
      K.ff(Hp.Ex(Bool, q => Modes(Lo.End.plain{}, q)), h)
    case Lo.End.asked{+how, +cl}:
      K.ff(Hp.Ex(Bool, q => Modes(Lo.End.asked{how, cl}, q)), h)

def same(e: Lo.End, +f: U32, +p: U32, h: {Many(e) == True{} : Bool}) -> Same(e, f, p):
  match e:
    case Lo.End.many{_, _, _, _, _, _}:
      ({==}, {==})
    case Lo.End.plain{}:
      K.ff(Same(Lo.End.plain{}, f, p), h)
    case Lo.End.asked{+how, +cl}:
      K.ff(Same(Lo.End.asked{how, cl}, f, p), h)

# Variables
# ---------

def Before(+k: Nat, +fr: U32, +rv: U32) -> L.Sets():
  [L.Known{G.Ready(), rv}, L.Known{G.Aged(), U32.from_nat(k)}, L.Known{G.Allowed(), fr}, L.Known{G.Stage(), 0}]

def At(+e: Lo.End, +two: Nat, +vs: Xs(), +k: Nat, +fr: U32, +rv: U32) -> Xs():
  L.Puts(Ow.Sets(e, two), De.Met(vs, U32.from_nat(k), fr, rv))

def stay(+e: Lo.End, +two: Nat, +b: Bool, +p: U32, +k: Nat, +lt: U32, +ea: U32, +rv: U32, +fr: U32, +vs: Xs(), +r: L.Room(vs), +h: L.Has.all(Stay(two, b, p, k, lt, ea), vs)) -> L.Has.all(Stay(two, b, p, k, lt, ea), At(e, two, vs, k, fr, rv)):
  Ow.vars(Stay(two, b, p, k, lt, ea), e, two, De.Met(vs, U32.from_nat(k), fr, rv), L.room.puts(Before(k, fr, rv), vs, r),
    L.keep(Stay(two, b, p, k, lt, ea), Before(k, fr, rv), Mets(), vs, r, {==}, {==}, h, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))),
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))

def lists.of(+ws: Xs(), +k: Nat, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +e: Lo.End, +a: L.Has.all([L.Known{G.Stage(), 0}, L.Known{G.Ready(), rv}, L.Known{G.Aged(), U32.from_nat(k)}], ws), +m: L.Has.all([L.Known{Ma.Run(), Me.Bit(Ow.End.runs(e))}, L.Known{G.Mode(), Lo.End.mode(e, G.Mode.many())}], ws), +o: L.Has.all(Ow.Others(e, pc, fr, 0), ws), kd: Modes(e, q), sa: Same(e, fr, pc)) -> L.Has.all(Later(k, rv, q, fr, pc), ws):
  match a m o kd sa:
    case Tuple{+a0, Tuple{+a1, Tuple{+a2, _}}} Tuple{+m0, Tuple{+m1, _}} Tuple{+o0, Tuple{+o1, Tuple{+o2, _}}} Tuple{Tuple{+k0, +k1}, +k2} Tuple{+s0, +s1}:
      (a0, ((%k0 : Bt.Vars.has(ws, Ma.Run(), Me.Bit(_)); m0), ((%k1 : Bt.Vars.has(ws, G.Mode(), _); m1), (a1, ((%k2 : Bt.Vars.has(ws, G.Wish(), _); o2), ((%s0 : Bt.Vars.has(ws, G.Allowed(), _); o1), ((%s1 : Bt.Vars.has(ws, G.Piece(), _); o0), (a2, Unit{}))))))))

def lists(+e: Lo.End, +two: Nat, +k: Nat, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +vs: Xs(), +r: L.Room(vs), +en: {Many(e) == True{} : Bool}, +kd: Modes(e, q), h: L.Has.all([L.Known{Ma.Run(), 1}, L.Known{G.Mode(), G.Mode.many()}, L.Known{G.Wish(), 0}, L.Known{G.Piece(), pc}], vs)) -> L.Has.all(Later(k, rv, q, fr, pc), At(e, two, vs, k, fr, rv)):
  match h:
    case Tuple{+h0, Tuple{+h1, Tuple{+h2, Tuple{+h3, _}}}}:
      +us = Before(k, fr, rv)
      +r1 = {L.room.puts(us, vs, r) : L.Room(De.Met(vs, U32.from_nat(k), fr, rv))}
      +ms = De.Met(vs, U32.from_nat(k), fr, rv)
      lists.of(At(e, two, vs, k, fr, rv), k, rv, q, fr, pc, e, Ow.vars([L.Known{G.Stage(), 0}, L.Known{G.Ready(), rv}, L.Known{G.Aged(), U32.from_nat(k)}], e, two, ms, r1, (L.look(us, vs, G.Stage(), r, {==}), (L.look(us, vs, G.Ready(), r, {==}), (L.look(us, vs, G.Aged(), r, {==}), Unit{}))), ({==}, ({==}, ({==}, Unit{})))),
        Ow.runs(e, two, ms, G.Mode.many(), r1, L.knows(us, vs, Ma.Run(), 1, r, {==}, h0), L.knows(us, vs, G.Mode(), G.Mode.many(), r, {==}, h1)),
        Ow.others(e, two, ms, pc, fr, 0, r1, L.knows(us, vs, G.Piece(), pc, r, {==}, h3), L.look(us, vs, G.Allowed(), r, {==}), L.knows(us, vs, G.Wish(), 0, r, {==}, h2)), kd, same(e, fr, pc, en))

# LEMMA. vs: at the start of the pass
def here(+e: Lo.End, +two: Nat, +b: Bool, +p: U32, +k: Nat, +lt: U32, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +vs: Xs(), +r: L.Room(vs), +en: {Many(e) == True{} : Bool}, +kd: Modes(e, q), +h: L.Has.all(Stay(two, b, p, k, lt, ea), vs), +g: L.Has.all([L.Known{Ma.Run(), 1}, L.Known{G.Mode(), G.Mode.many()}, L.Known{G.Wish(), 0}, L.Known{G.Piece(), pc}], vs)) -> Ready(two, b, p, k, lt, ea, rv, q, fr, pc, At(e, two, vs, k, fr, rv)):
  (L.room.puts(Ow.Sets(e, two), De.Met(vs, U32.from_nat(k), fr, rv), L.room.puts(Before(k, fr, rv), vs, r)), (stay(e, two, b, p, k, lt, ea, rv, fr, vs, r, h), lists(e, two, k, rv, q, fr, pc, vs, r, en, kd, g)))
