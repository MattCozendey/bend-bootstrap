# The first lane away from its place: the first part of Work.start, when it takes no offer
# =======================================================================================
#
# From what the lane knows behind Owner.start (Ready of ./lanes_away_middle.bend) to what it knows when the second part of Work.start begins. It may mark offers that others take: cs is the memory before, ds with the marks.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as De
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/takes_text.bend as X
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_first.bend as Af
import ./lanes_away_middle.bend as Am
import ./lanes_lane_reads.bend as Rd
import ./lanes_left_pass.bend as Lp
import ./lanes_left_quiet.bend as Lq
import ./lanes_owner_start.bend as Lo
import ./lanes_owner_work.bend as Ow

def Xs() -> Data:
  List<&2, U32>

# Lists
# -----

def join(us: L.Sets(), +ks: L.Sets(), +vs: Xs(), h: L.Has.all(us, vs), g: L.Has.all(ks, vs)) -> L.Has.all(List.append(&2, L.Known, us, ks), vs):
  match us h:
    case Nil{} _:
      g
    case Con{L.Known{+i, +x}, +rest} Tuple{a, more}:
      (a, join(rest, ks, vs, more, g))

def cut.con(+us: L.Sets(), +ks: L.Sets(), +vs: Xs(), +i: U32, +x: U32, a: Bt.Vars.has(vs, i, x), h: Gc.And(L.Has.all(us, vs), L.Has.all(ks, vs))) -> Gc.And(L.Has.all(Con{L.Known{i, x}, us}, vs), L.Has.all(ks, vs)):
  match h:
    case Tuple{b, c}:
      ((a, b), c)

def cut(us: L.Sets(), +ks: L.Sets(), +vs: Xs(), h: L.Has.all(List.append(&2, L.Known, us, ks), vs)) -> Gc.And(L.Has.all(us, vs), L.Has.all(ks, vs)):
  match us h:
    case Nil{} h:
      (Unit{}, h)
    case Con{L.Known{+i, +x}, +rest} Tuple{a, more}:
      cut.con(rest, ks, vs, i, x, a, cut(rest, ks, vs, more))

def long(us: L.Sets(), +vs: Xs()) -> {List.length(&2, U32, L.Puts(us, vs)) == List.length(&2, U32, vs) : Nat}:
  match us:
    case Nil{}:
      {==}
    case Con{L.Known{+i, +x}, +rest}:
      Equal.trans(Nat, List.length(&2, U32, Me.With(U32, L.Puts(rest, vs), i, 0, x)), List.length(&2, U32, L.Puts(rest, vs)), List.length(&2, U32, vs), Le.with(L.Puts(rest, vs), i, 0, x), long(rest, vs))

def enough(+us: L.Sets(), +vs: Xs(), +h: Le.Enough(vs)) -> Le.Enough(L.Puts(us, vs)):
  %Equal.sym(Nat, List.length(&2, U32, L.Puts(us, vs)), List.length(&2, U32, vs), long(us, vs)) : {Nat.is_le(U32.to_nat(G.Vars()), _) == True{} : Bool}
  h

# The boards, behind Owner.start
# ------------------------------

def read(+e: Lo.End, +two: Nat, +k: Nat, +fr: U32, +rv: U32, +xs: Xs(), +vs: Xs(), +r: L.Room(vs), h: Bt.Board.read(vs, xs)) -> Bt.Board.read(Am.At(e, two, vs, k, fr, rv), xs):
  match h:
    case Tuple{+j, Tuple{Tuple{+v0, +v1}, Tuple{Tuple{+v2, +v3}, Tuple{Tuple{+v4, +v5}, Tuple{+v6, +v7}}}}}:
      +ms = De.Met(vs, U32.from_nat(k), fr, rv)
      Ow.read.of(Am.At(e, two, vs, k, fr, rv), xs, Ow.vars(Ow.Read.vars(xs), e, two, ms, L.room.puts(Am.Before(k, fr, rv), vs, r),
        L.keep(Ow.Read.vars(xs), Am.Before(k, fr, rv), Am.Mets(), vs, r, {==}, {==}, (j, (v0, (v1, (v2, (v3, (v4, (v5, (v6, (v7, Unit{}))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))

def offered(+e: Lo.End, +two: Nat, +k: Nat, +fr: U32, +rv: U32, +f: U32, +vs: Xs(), +r: L.Room(vs), +h: Bt.Vars.has(vs, G.Fc(), f)) -> Bt.Vars.has(Am.At(e, two, vs, k, fr, rv), G.Fc(), f):
  +ms = De.Met(vs, U32.from_nat(k), fr, rv)
  K.p2.fst(Bt.Vars.has(Am.At(e, two, vs, k, fr, rv), G.Fc(), f), Unit, Ow.vars([L.Known{G.Fc(), f}], e, two, ms, L.room.puts(Am.Before(k, fr, rv), vs, r), L.keep([L.Known{G.Fc(), f}], Am.Before(k, fr, rv), Am.Mets(), vs, r, {==}, {==}, (h, Unit{}), ({==}, Unit{})), ({==}, Unit{})))

# The first part
# --------------

def Both(+two: Nat, +b: Bool, +p: U32, +k: Nat, +lt: U32, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32) -> L.Sets():
  List.append(&2, L.Known, Am.Stay(two, b, p, k, lt, ea), Am.Later(k, rv, q, fr, pc))

# what there is when the second part begins. f: the offers that are marked now
def Second(+ws: Xs(), +cs: Mm.Buffers, +ds: Mm.Buffers, +f: U32, +two: Nat, +b: Bool, +p: U32, +k: Nat, +lt: U32, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32) -> Data:
  Hp.Ex(Xs(), us => Gc.And({T.Code(X.First(), 0, ws, cs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, Gc.And(Bt.Vars.has(us, G.Fc(), f), Gc.And(Le.Enough(us), Am.Ready(two, b, p, k, lt, ea, rv, q, fr, pc, us)))))

def second.of(+ws: Xs(), +cs: Mm.Buffers, +ds: Mm.Buffers, +f: U32, +two: Nat, +b: Bool, +p: U32, +k: Nat, +lt: U32, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +en: Le.Enough(ws), h: Af.Ends(0, ws, cs, ds, Both(two, b, p, k, lt, ea, rv, q, fr, pc), f)) -> Second(ws, cs, ds, f, two, b, p, k, lt, ea, rv, q, fr, pc):
  match h:
    case (+us, (+run, (+n, (+hf, +a)))):
      (us, (run, (hf, ((%Equal.sym(Nat, List.length(&2, U32, us), List.length(&2, U32, ws), n) : {Nat.is_le(U32.to_nat(G.Vars()), _) == True{} : Bool}; en), (Lp.many(ws, us, en, n), cut(Am.Stay(two, b, p, k, lt, ea), Am.Later(k, rv, q, fr, pc), us, a))))))

def knows(+ws: Xs(), +cs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +p: U32, +k: Nat, +lt: U32, +ea: U32, +r: L.Room(ws), +se: Bt.Slot.is(cs, two, 0n, 47n, e), h: L.Has.all(Am.Stay(two, b, p, k, lt, ea), ws)) -> Gc.And(Bt.Knows(ws, cs, two, 0n, b, e), Bt.Vars.has(ws, G.Aside(), p)):
  match h:
    case Tuple{+m, Tuple{+s, Tuple{+l, Tuple{+t, Tuple{+a, Tuple{+q, _}}}}}}:
      ((r, (m, (s, (l, (t, (q, se)))))), a)

# LEMMA. xs: what the boards show
def half(+ws: Xs(), +cs: Mm.Buffers, +ds: Mm.Buffers, +xs: Xs(), +f: Nat, +w: U32, +e: U32, +two: Nat, +b: Bool, +p: U32, +k: Nat, +lt: U32, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +en: Le.Enough(ws), +gv: Af.Gives(xs, 0n, f, cs, two, ds, p), +n64: As.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)), +se: Bt.Slot.is(cs, two, 0n, 47n, e), +sw: Bt.Slot.is(cs, two, 0n, Bt.Place(b, 0n), w), +br: Bt.Board.read(ws, xs), +sh: Bt.Shown(xs, 0n, cs, two, b, e), +hf: Bt.Vars.has(ws, G.Fc(), Gr.U(f)), h: Am.Ready(two, b, p, k, lt, ea, rv, q, fr, pc, ws)) ->
    Second(ws, cs, ds, Gr.U(Nat.add(f, As.Gives(xs, 0n))), two, b, p, k, lt, ea, rv, q, fr, pc):
  match h:
    case (+r, (+st, +la)):
      +kn = {knows(ws, cs, two, b, e, p, k, lt, ea, r, se, st) : Gc.And(Bt.Knows(ws, cs, two, 0n, b, e), Bt.Vars.has(ws, G.Aside(), p))}
      second.of(ws, cs, ds, Gr.U(Nat.add(f, As.Gives(xs, 0n))), two, b, p, k, lt, ea, rv, q, fr, pc, en,
        Af.reads(ws, cs, ds, two, 0n, b, e, xs, f, p, w, Both(two, b, p, k, lt, ea, rv, q, fr, pc), gv, ((n64, {==}), ((K.p2.fst(Bt.Knows(ws, cs, two, 0n, b, e), Bt.Vars.has(ws, G.Aside(), p), kn), br), ((hf, K.p2.snd(Bt.Knows(ws, cs, two, 0n, b, e), Bt.Vars.has(ws, G.Aside(), p), kn)), (sh, sw)))),
          join(Am.Stay(two, b, p, k, lt, ea), Am.Later(k, rv, q, fr, pc), ws, st, la), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))

# it gives nothing
def none(+xs: Xs(), +f: Nat, +cs: Mm.Buffers, +two: Nat, +p: U32, +o: {As.Open(Gr.Nth(0n, xs)) == 0n : Nat}, +g: {X.Goes(xs, 0n, p) == False{} : Bool}) -> Af.Gives(xs, 0n, f, cs, two, cs, p):
  ((Lq.few(xs, 0n, o), Lq.taken(xs, 0n, o)), (g, (%Equal.sym(Nat, As.Gives(xs, 0n), 0n, Lq.none(xs, 0n, o)) : {Bt.Marked(_, f, cs, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}; {==})))
