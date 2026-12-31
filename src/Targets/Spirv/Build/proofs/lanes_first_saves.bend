# The first lane saves its words, on the buffers
# ==============================================
#
# ./lanes_save_plain.bend is on what the lane sees (its view). Here it is on the buffers, by M2 of ../../Machine/proofs/slice.bend. Nothing failed, and the lane is at its place.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Kq
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Sv
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/spots_far.bend as Sf
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/frames.bend as Fr
import ./lanes_state.bend as S
import ./lanes_lane.bend as L
import ./lanes_steps_known.bend as Kn
import ./lanes_save_plain.bend as Sp

def Rel(+two: Nat) -> U32:
  Gr.U(Sl.Slice.links(two))

# The words of the slice are there
# --------------------------------

def word.in(+two: Nat, +v: Mm.Buffers, +i: Nat, +h: Li.Le(1n+i, Sl.Slice.size(two)), sm: Sw.Small(two), +s: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}) -> W.In(v, 0, Gr.U(i)):
  match sm:
    case (+f, +g):
      +z = Sl.Slice.size(two)
      +l = K.le.lt(i, z, h)
      (Gr.U(z), (s, K.and.i(U32.is_lt(Gr.U(i), 1073741824), U32.is_lt(Gr.U(i), Gr.U(z)), Fr.lt.pow30(i, Nu.fits.le(Nm.n30(), i, z, K.lt.weak(i, z, l), g)), Sv.u.lt(i, z, Nu.fits.le(Nm.n32(), i, z, K.lt.weak(i, z, l), f), f, l))))

def low.in(+two: Nat, +v: Mm.Buffers, +i: Nat, +x: U32, +e: {Gr.U(i) == x : U32}, +h: Li.Le(1n+i, 128n), +sm: Sw.Small(two), +s: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}) -> W.In(v, 0, x):
  %e : W.In(v, 0, _)
  word.in(two, v, i, K.le.trans(1n+i, 128n, Sl.Slice.size(two), h, {==}), sm, s)

def up.in(+two: Nat, +v: Mm.Buffers, +i: Nat, +x: U32, +e: {Gr.U(i) == x : U32}, +h: Li.Le(1n+i, 128n), +sm: Sw.Small(two), +s: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}) -> W.In(v, 0, U32.add(Rel(two), x)):
  %e : W.In(v, 0, U32.add(Rel(two), _))
  %Gr.nat(Sl.Slice.links(two), i) : W.In(v, 0, _)
  word.in(two, v, Nat.add(Sl.Slice.links(two), i), Sl.link.word(two, i, h), sm, s)

# What the save does
# ------------------

# the machine, and what the lane keeps
type Kept is Data:
  Kept{pc: U32, fp: U32, alt: U32, sp: U32, acc: U32, ripe: U32, ent: U32, join: U32, spec: U32, ready: U32}

# f: how many entries are offered
def Has.of(h: Kept, +two: Nat, +f: Nat) -> Sp.Has:
  match h:
    case Kept{pc, fp, alt, sp, acc, ripe, ent, join, spec, ready}:
      Sp.Has{pc, fp, alt, sp, acc, 0, 0, Rel(two), ripe, ent, join, spec, Gr.U(f), ready}

def Kept.ripe(h: Kept) -> U32:
  match h:
    case Kept{_, _, _, _, _, ripe, _, _, _, _}:
      ripe

def Vars(h: Kept, +vs: List<&2, U32>) -> Data:
  match h:
    case Kept{+pc, +fp, +alt, +sp, +acc, +ripe, +ent, +join, +spec, +ready}:
      Gc.And(Gc.And(Bt.Vars.has(vs, Ma.Pc(), pc), Gc.And(Bt.Vars.has(vs, Ma.Fp(), fp), Gc.And(Bt.Vars.has(vs, Ma.Alt(), alt), Gc.And(Bt.Vars.has(vs, Ma.Sp(), sp), Bt.Vars.has(vs, Ma.Acc(), acc))))),
        Gc.And(Bt.Vars.has(vs, G.Ripe(), ripe), Gc.And(Bt.Vars.has(vs, G.Ent(), ent), Gc.And(Bt.Vars.has(vs, G.Join(), join), Gc.And(Bt.Vars.has(vs, G.Spec(), spec), Bt.Vars.has(vs, G.Ready(), ready))))))

# whether the first entry that is not offered may be, and has no record: then the lane goes on over it. r: its record
def Over(k: Bool, +h: Kept, +f: Nat, +v: Mm.Buffers, +two: Nat) -> Data:
  match k:
    case True{}:
      Gc.And({Bool.and(U32.is_lt(Gr.U(f), Kept.ripe(h)), U32.is_lt(Gr.U(f), 8)) == True{} : Bool}, S.Link.is(v, two, U32.add(64, O.Left(Gr.U(f), 1n)), 0))
    case False{}:
      Unit

# STATEMENT. v: what the lane sees before, u: after it
def Goal(+h: Kept, +f: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Hp.Ex(Bool, k => Hp.Ex(List<&2, U32>, ws => Hp.Ex(Mm.Buffers, cs => Gc.And({T.Code(L.Save.code(), 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, Gc.And(S.View.of(cs, 0n, two, St.After(Sp.Saved(Has.of(h, two, f), k, Nil{}), v)), Over(k, h, f, v, two))))))

# Its proof
# ---------

def local() -> {Sc.Code.is_local(L.Save.code()) == True{} : Bool}:
  {==}

def far(+two: Nat, +f: Nat, +hf: Li.Le(f, 31n), sm: Sw.Small(two)) -> {U32.is_le(64, U32.add(Rel(two), U32.add(64, O.Left(Gr.U(f), 1n)))) == True{} : Bool}:
  match sm:
    case (+g, _):
      +n = Nat.add(64n, Nat.double(f))
      +a = Nat.add(Sl.Slice.links(two), n)
      +l = {Sl.link.word(two, n, Li.le([f], [Li.Two{Li.E.v{0n}, Li.E.k{31n}}, Li.Two{Li.E.v{0n}, Li.E.k{31n}}], Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{128n}, (hf, (hf, Unit{})), {==})) : Li.Le(1n+a, Sl.Slice.size(two))}
      %Equal.sym(U32, U32.add(64, O.Left(Gr.U(f), 1n)), Gr.U(n), P.twice(64n, f)) : {U32.is_le(64, U32.add(Rel(two), _)) == True{} : Bool}
      %Gr.nat(Sl.Slice.links(two), n) : {U32.is_le(64, _) == True{} : Bool}
      Sf.le(64n, a, {==}, Nu.fits.le(Nm.n32(), a, Sl.Slice.size(two), K.lt.weak(a, Sl.Slice.size(two), K.le.lt(a, Sl.Slice.size(two), l)), g), K.le.trans(64n, n, a, K.le.add(64n, Nat.double(f)), K.le.right(Sl.Slice.links(two), n)))

def ends.of(+h: Kept, +f: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +k: Bool, +ws: List<&2, U32>, +o: Over(k, h, f, v, two), e: Sc.Ends(T.Code(L.Save.code(), 0, vs, bs), 0, Sl.Slice.size(two), bs, ws, St.After(Sp.Saved(Has.of(h, two, f), k, Nil{}), v), 0)) -> Goal(h, f, two, vs, bs, v):
  match e:
    case (+cs, (+e, (+w, _))):
      (k, (ws, (cs, (e, (w, o)))))

def run.of(+h: Kept, +f: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +k: Bool, +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +hb: Bt.Vars.has(vs, G.Base(), 0), +o: Over(k, h, f, v, two), run: Kn.Does(L.Save.code(), Kn.At{0, Nil{}, vs, Nil{}, v}, Kn.At{0, Sp.Fc.vars(k, Gr.U(f), Nil{}), vs, Sp.Saved(Has.of(h, two, f), k, Nil{}), v})) -> Goal(h, f, two, vs, bs, v):
  ends.of(h, f, two, vs, bs, v, k, Le.Puts(Sp.Fc.vars(k, Gr.U(f), Nil{}), vs), o, Sc.slice(L.Save.code(), 0, 0, 0, 0, vs, v, bs, 0, Sl.Slice.size(two), Le.Puts(Sp.Fc.vars(k, Gr.U(f), Nil{}), vs), St.After(Sp.Saved(Has.of(h, two, f), k, Nil{}), v), 0,
    K.p2.fst(Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Sc.Yes(Nu.fits(Nm.n30(), Sl.Slice.size(two))), sm), local(), hb, vw, run))

def Rec.link(+f: Nat) -> U32:
  U32.add(64, O.Left(Gr.U(f), 1n))

def knows(h: Kept, +f: Nat, +two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +hm: Bt.Vars.has(vs, G.Me(), 0), +ha: Bt.Vars.has(vs, G.Aside(), 0), +hl: Bt.Vars.has(vs, G.Fail(), 0), +hr: Bt.Vars.has(vs, G.Rel(), Rel(two)), +hf: Bt.Vars.has(vs, G.Fc(), Gr.U(f)), g: Vars(h, vs)) -> Sp.Knows(Kn.At{0, Nil{}, vs, Nil{}, v}, Has.of(h, two, f)):
  match h g:
    case Kept{_, _, _, _, _, _, _, _, _, _} Tuple{a, (b, (c, (d, (e, x))))}:
      (a, ((hm, (ha, (hl, hr))), ((b, (c, d)), (e, (hf, x)))))

def ups(+two: Nat, +v: Mm.Buffers, +sm: Sw.Small(two), +s: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}) -> Sp.Up.in(v, Rel(two)):
  (up.in(two, v, 45n, 45, {==}, {==}, sm, s), (up.in(two, v, 20n, 20, {==}, {==}, sm, s), (up.in(two, v, 21n, 21, {==}, {==}, sm, s), (up.in(two, v, 22n, 22, {==}, {==}, sm, s), (up.in(two, v, 44n, 44, {==}, {==}, sm, s), up.in(two, v, 103n, G.At.ready(), {==}, {==}, sm, s))))))

def lows(+two: Nat, +v: Mm.Buffers, +sm: Sw.Small(two), +s: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}) -> Sp.Low.in(v):
  (low.in(two, v, 6n, 6, {==}, {==}, sm, s), (low.in(two, v, 7n, 7, {==}, {==}, sm, s), (low.in(two, v, 8n, 8, {==}, {==}, sm, s), (low.in(two, v, 9n, 9, {==}, {==}, sm, s), low.in(two, v, 10n, 10, {==}, {==}, sm, s)))))

def places(h: Kept, +two: Nat, +f: Nat, +v: Mm.Buffers, u: Sp.Up.in(v, Rel(two)), +w: {U32.is_le(64, U32.add(Rel(two), Rec.link(f))) == True{} : Bool}) -> Gc.And(Sp.Up.in(v, Sp.Has.rel(Has.of(h, two, f))), {U32.is_le(64, U32.add(Sp.Has.rel(Has.of(h, two, f)), U32.add(64, O.Left(Sp.Has.fc(Has.of(h, two, f)), 1n)))) == True{} : Bool}):
  match h:
    case Kept{_, _, _, _, _, _, _, _, _, _}:
      (u, w)

def Skips(+t: Bool, +k: Bool, +h: Kept, +two: Nat, +f: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +r: U32) -> Data:
  Gc.And({Bool.and(U32.is_lt(Sp.Has.fc(Has.of(h, two, f)), Sp.Has.ripe(Has.of(h, two, f))), U32.is_lt(Sp.Has.fc(Has.of(h, two, f)), 8)) == t : Bool}, Sp.Skips(t, k, Kn.At{0, Nil{}, vs, Nil{}, v}, Sp.Has.rel(Has.of(h, two, f)), Sp.Has.fc(Has.of(h, two, f)), r))

def skips(h: Kept, +t: Bool, +k: Bool, +two: Nat, +f: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +r: U32, +e: {Bool.and(U32.is_lt(Gr.U(f), Kept.ripe(h)), U32.is_lt(Gr.U(f), 8)) == t : Bool}, s: Sp.Skips(t, k, Kn.At{0, Nil{}, vs, Nil{}, v}, Rel(two), Gr.U(f), r)) -> Skips(t, k, h, two, f, vs, v, r):
  match h:
    case Kept{_, _, _, _, _, _, _, _, _, _}:
      (e, s)

def go(+h: Kept, +t: Bool, +k: Bool, +f: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +s: U32, +r: U32, +rm: Le.Room(vs), +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +hs: S.Control.is(v, 0, s), +ne: {U32.is_eq(s, 6) == False{} : Bool}, +hb: Bt.Vars.has(vs, G.Base(), 0), +o: Over(k, h, f, v, two),
    +kn: Sp.Knows(Kn.At{0, Nil{}, vs, Nil{}, v}, Has.of(h, two, f)), +lo: Sp.Low.in(v), p: Gc.And(Sp.Up.in(v, Sp.Has.rel(Has.of(h, two, f))), {U32.is_le(64, U32.add(Sp.Has.rel(Has.of(h, two, f)), U32.add(64, O.Left(Sp.Has.fc(Has.of(h, two, f)), 1n)))) == True{} : Bool}), q: Skips(t, k, h, two, f, vs, v, r), +fc: {Sp.Has.fc(Has.of(h, two, f)) == Gr.U(f) : U32}) -> Goal(h, f, two, vs, bs, v):
  match p q:
    case Tuple{+hi, +fa} Tuple{+et, +sk}:
      run.of(h, f, two, vs, bs, v, k, sm, vw, hb, o, (%fc : Kn.Does(L.Save.code(), Kn.At{0, Nil{}, vs, Nil{}, v}, Kn.At{0, Sp.Fc.vars(k, _, Nil{}), vs, Sp.Saved(Has.of(h, two, f), k, Nil{}), v}); Sp.save(Has.of(h, two, f), t, k, 0, Nil{}, vs, Nil{}, v, s, r, (rm, ({==}, Unit{})), lo, hi, fa, hs, ne, et, sk, kn)))

def fc.of(h: Kept, +two: Nat, +f: Nat) -> {Sp.Has.fc(Has.of(h, two, f)) == Gr.U(f) : U32}:
  match h:
    case Kept{_, _, _, _, _, _, _, _, _, _}:
      {==}

# whether it goes on over an entry
def Answer(+h: Kept, +two: Nat, +f: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +r: U32) -> Data:
  Hp.Ex(Bool, t => Hp.Ex(Bool, k => Gc.And(Skips(t, k, h, two, f, vs, v, r), Over(k, h, f, v, two))))

def zero.at(+r: U32, +v: Mm.Buffers, +j: U32, +e: {U32.is_eq(r, 0) == True{} : Bool}, h: {Me.Read(v, 0, j) == Some{r} : Maybe<&2, U32>}) -> {Me.Read(v, 0, j) == Some{0} : Maybe<&2, U32>}:
  %Kq.eq.of(r, 0, e) : {Me.Read(v, 0, j) == Some{_} : Maybe<&2, U32>}
  h

def answer.rec(k: Bool, +h: Kept, +two: Nat, +f: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +r: U32, +e: {Bool.and(U32.is_lt(Gr.U(f), Kept.ripe(h)), U32.is_lt(Gr.U(f), 8)) == True{} : Bool}, +hr: S.Link.is(v, two, Rec.link(f), r), +q: {U32.is_eq(r, 0) == k : Bool}) -> Answer(h, two, f, vs, v, r):
  match k:
    case True{}:
      (True{}, (True{}, (skips(h, True{}, True{}, two, f, vs, v, r, e, (hr, q)), (e, zero.at(r, v, U32.add(Rel(two), Rec.link(f)), q, hr)))))
    case False{}:
      (True{}, (False{}, (skips(h, True{}, False{}, two, f, vs, v, r, e, (hr, q)), Unit{})))

def answer(t: Bool, +h: Kept, +two: Nat, +f: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +r: U32, +e: {Bool.and(U32.is_lt(Gr.U(f), Kept.ripe(h)), U32.is_lt(Gr.U(f), 8)) == t : Bool}, +hr: S.Link.is(v, two, Rec.link(f), r)) -> Answer(h, two, f, vs, v, r):
  match t:
    case True{}:
      answer.rec(U32.is_eq(r, 0), h, two, f, vs, v, r, e, hr, {==})
    case False{}:
      (False{}, (False{}, (skips(h, False{}, False{}, two, f, vs, v, r, e, {==}), Unit{})))

def in.read(+v: Mm.Buffers, +i: U32, h: W.In(v, 0, i)) -> Hp.Ex(U32, x => {Me.Read(v, 0, i) == Some{x} : Maybe<&2, U32>}):
  match h:
    case (+n, (+e, +l)):
      Sw.has.there(Mm.Buffers.at(v, 0), i, n, e, l)

def rec.in(+two: Nat, +f: Nat, +v: Mm.Buffers, +hf: Li.Le(f, 31n), +sm: Sw.Small(two), +s: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}) -> Hp.Ex(U32, x => S.Link.is(v, two, Rec.link(f), x)):
  in.read(v, U32.add(Rel(two), Rec.link(f)), up.in(two, v, Nat.add(64n, Nat.double(f)), Rec.link(f), Equal.sym(U32, Rec.link(f), Gr.U(Nat.add(64n, Nat.double(f))), P.twice(64n, f)), Li.le([f], [Li.Two{Li.E.v{0n}, Li.E.k{31n}}, Li.Two{Li.E.v{0n}, Li.E.k{31n}}], Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{128n}, (hf, (hf, Unit{})), {==}), sm, s))

def with.rec(+h: Kept, +f: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +s: U32, +rm: Le.Room(vs), +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +hs: S.Control.is(v, 0, s), +ne: {U32.is_eq(s, 6) == False{} : Bool}, +hb: Bt.Vars.has(vs, G.Base(), 0), +kn: Sp.Knows(Kn.At{0, Nil{}, vs, Nil{}, v}, Has.of(h, two, f)), +hf: Li.Le(f, 31n),
    +sz: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}, +r: U32, a: Answer(h, two, f, vs, v, r)) -> Goal(h, f, two, vs, bs, v):
  match a:
    case (+t, (+k, (+q, +o))):
      go(h, t, k, f, two, vs, bs, v, s, r, rm, sm, vw, hs, ne, hb, o, kn, lows(two, v, sm, sz), places(h, two, f, v, ups(two, v, sm, sz), far(two, f, hf, sm)), q, fc.of(h, two, f))

def read.on(+h: Kept, +f: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +s: U32, +rm: Le.Room(vs), +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +hs: S.Control.is(v, 0, s), +ne: {U32.is_eq(s, 6) == False{} : Bool}, +hb: Bt.Vars.has(vs, G.Base(), 0), +kn: Sp.Knows(Kn.At{0, Nil{}, vs, Nil{}, v}, Has.of(h, two, f)), +hf: Li.Le(f, 31n),
    +sz: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}, x: Hp.Ex(U32, x => S.Link.is(v, two, Rec.link(f), x))) -> Goal(h, f, two, vs, bs, v):
  match x:
    case (+r, +hr):
      with.rec(h, f, two, vs, bs, v, s, rm, sm, vw, hs, ne, hb, kn, hf, sz, r, answer(Bool.and(U32.is_lt(Gr.U(f), Kept.ripe(h)), U32.is_lt(Gr.U(f), 8)), h, two, f, vs, v, r, {==}, hr))

# LAW. s: what the machine says to the host
def saves(+h: Kept, +f: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +s: U32, +rm: Le.Room(vs), +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +hs: S.Control.is(v, 0, s), +ne: {U32.is_eq(s, 6) == False{} : Bool}, +hf: Li.Le(f, 31n), +hb: Bt.Vars.has(vs, G.Base(), 0), +hm: Bt.Vars.has(vs, G.Me(), 0), +ha: Bt.Vars.has(vs, G.Aside(), 0), +hl: Bt.Vars.has(vs, G.Fail(), 0),
    +hr: Bt.Vars.has(vs, G.Rel(), Rel(two)), +hc: Bt.Vars.has(vs, G.Fc(), Gr.U(f)), +g: Vars(h, vs)) -> Goal(h, f, two, vs, bs, v):
  +sz = {K.p2.fst({W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}, Sc.Shared.same(v, bs), K.p2.snd(Sc.Words.same(Sl.Slice.size(two), v, bs, 0), K.P2({W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}, Sc.Shared.same(v, bs)), vw)) : {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}}
  read.on(h, f, two, vs, bs, v, s, rm, sm, vw, hs, ne, hb, knows(h, f, two, vs, v, hm, ha, hl, hr, hc, g), hf, sz, rec.in(two, f, v, hf, sm, sz))
