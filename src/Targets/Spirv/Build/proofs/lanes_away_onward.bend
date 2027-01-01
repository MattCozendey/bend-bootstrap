# The first lane away goes on with its work: from behind the second half of Work.start to Turns (case 8)
# ======================================================================================================
#
# Onward of ./lanes_away_worked.bend, and ./lanes_away_turns.bend.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/work_away_pass.bend as Ap
import ../../Machine/proofs/work_over_text.bend as P
import ../../Machine/proofs/writes.bend as W
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_homes.bend as Ho
import ./lanes_away_middle.bend as Am
import ./lanes_away_none.bend as An
import ./lanes_away_rests.bend as Ar
import ./lanes_away_room.bend as Ao
import ./lanes_away_same.bend as Sa
import ./lanes_away_turns.bend as At
import ./lanes_away_worked.bend as Wo
import ./lanes_call_knows.bend as Kn
import ./lanes_end_rests.bend as Er
import ./lanes_enter_ready.bend as Re
import ./lanes_home_kept.bend as Hk
import ./lanes_links.bend as Ln
import ./lanes_noted_left.bend as Nd
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

# The variables
# -------------

# those of At.Kn without Run, which the second half sets
def Kr(+two: Nat, +m: U32, +g: U32, +b: Bool, +fc: U32, +rv: U32, +rp: U32, +sp: U32) -> L.Sets():
  [L.Known{G.Stage(), 0}, L.Known{G.Fail(), 0}, L.Known{G.Goes(), 0}, L.Known{G.Again(), 0}, L.Known{G.Mode(), G.Mode.many()}, L.Known{G.Me(), 0}, L.Known{G.Flat(), 0}, L.Known{G.Rel(), U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0)}, L.Known{G.Base(), 0}, L.Known{G.Bank(), Me.Bit(b)}, L.Known{G.Fc(), fc}, L.Known{G.Ready(), rv}, L.Known{G.Late.var(), 0}, L.Known{G.Ent(), m}, L.Known{G.Aged(), g}, L.Known{G.Ripe(), rp}, L.Known{G.Spec(), sp}]

def rows(+two: Nat, +b: Bool, +p: U32, +m: Nat, +g: Nat, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +fc: U32, +rp: U32, +sp: U32, +us: Xs(), +hf: Bt.Vars.has(us, G.Fc(), fc), +hr: Bt.Vars.has(us, G.Ripe(), rp), +hs: Bt.Vars.has(us, G.Spec(), sp), h: L.Has.all(Am.Stay(two, b, p, m, 0, ea), us), la: L.Has.all(Am.Later(g, rv, q, fr, pc), us)) -> L.Has.all(Kr(two, U32.from_nat(m), U32.from_nat(g), b, fc, rv, rp, sp), us):
  match h la:
    case Tuple{+me, Tuple{+ba, Tuple{+rl, Tuple{_, Tuple{_, Tuple{+bk, Tuple{+en, Tuple{+lt, Tuple{+fl, Tuple{+fa, Tuple{+go, Tuple{+ag, _}}}}}}}}}}}} Tuple{+st, Tuple{_, Tuple{+mo, Tuple{+rd, Tuple{_, Tuple{_, Tuple{_, Tuple{+ad, _}}}}}}}}:
      (st, (fa, (go, (ag, (mo, (me, (fl, (Kn.rel.sum(us, two, rl), (ba, (bk, (hf, (rd, (lt, (en, (ad, (hr, (hs, Unit{})))))))))))))))))

def runs.of(o: Bool, +e: {o == False{} : Bool}, +two: Nat, +own: Nat, +m: U32, +g: U32, +b: Bool, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +us: Xs(), +r: L.Room(us), +h: L.Has.all(Kr(two, m, g, b, fc, rv, rp, sp), us)) -> L.Has.all(Kr(two, m, g, b, fc, rv, rp, sp), L.Puts(V.Un(P.Sets(o), P.Areas(Ar.Half(two), own)), us)):
  match o e:
    case True{} e:
      K.ft(L.Has.all(Kr(two, m, g, b, fc, rv, rp, sp), L.Puts(V.Un(P.Sets(True{}), P.Areas(Ar.Half(two), own)), us)), e)
    case False{} _:
      L.keep(Kr(two, m, g, b, fc, rv, rp, sp), V.Un(P.Sets(False{}), P.Areas(Ar.Half(two), own)), [Ma.Run()], us, r, {==}, {==}, h, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))

def knows(+two: Nat, +n: Nat, +g: Nat, +b: Bool, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +ws: Xs(), +ru: Bt.Vars.has(ws, Ma.Run(), 1), h: L.Has.all(Kr(two, U32.from_nat(n), U32.from_nat(g), b, fc, rv, rp, sp), ws)) -> L.Has.all(At.Kn(two, n, g, b, fc, rv, rp, sp), ws):
  match h:
    case Tuple{+st, more}:
      (st, (ru, more))

# The entries
# -----------

def same(+two: Nat, +us: Mm.Buffers, +m: Nat, +n: Nat, +a: S.Link.is(us, two, 20, U32.from_nat(m)), +b: S.Link.is(us, two, 20, Gr.U(n))) -> {U32.from_nat(m) == U32.from_nat(n) : U32}:
  Equal.trans(U32, U32.from_nat(m), Gr.U(n), U32.from_nat(n), An.one(two, us, 20, U32.from_nat(m), Gr.U(n), a, b), Equal.sym(U32, U32.from_nat(n), Gr.U(n), Nu.u32.from(n)))

# The memory
# ----------

def reads(+n: Nat, +two: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +sm: Sw.Small(two), +vw: S.View.of(cs, 0n, two, v), +h24: Gc.Le(n, 24n), +z: Nd.Sized(cs, q), f: Ao.Found(cs, q)) -> Ao.Reads(n, two, cs):
  match f:
    case Tuple{+s, Tuple{+r, +p}}:
      Ao.reads(s, n, two, cs, v, q, z, K.p2.snd({W.Size(cs, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}, z), sm, vw, h24, p, r)

def reads.view(+n: Nat, +two: Nat, +cs: Mm.Buffers, +q: Nat, +sm: Sw.Small(two), +h24: Gc.Le(n, 24n), +z: Nd.Sized(cs, q), +f: Ao.Found(cs, q), vw: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 0n, two, v))) -> Ao.Reads(n, two, cs):
  match vw:
    case Tuple{+v, +w}:
      reads(n, two, cs, v, q, sm, w, h24, z, f)

# what the memory has, for the whole pass
def Solid(+two: Nat, +q: Nat, +cs: Mm.Buffers) -> Data:
  Gc.And(Ao.Found(cs, q), Gc.And(Nd.Sized(cs, q), Hk.Long(two, cs)))

def solid(+two: Nat, +q: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: Sa.Same(bs, cs), h: Solid(two, q, bs)) -> Solid(two, q, cs):
  match h:
    case Tuple{+f, Tuple{+z, +l}}:
      (Sa.found(q, bs, cs, e, f), (Sa.sized(q, bs, cs, e, z), Sa.long(two, bs, cs, e, l)))

# The end
# -------

def close(+v0: Xs(), +b0: Mm.Buffers, +two: Nat, +b: Bool, +n: Nat, +g: Nat, +q: Nat, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +gr: U32, +ws: Xs(), +cs: Mm.Buffers, +sm: Sw.Small(two), +h1: Gc.Le(1n, n), +h24: Gc.Le(n, 24n), +r: L.Room(ws), +e: {T.Code(Dt.Rest(), 0, v0, b0) == T.Code(Dt.Last(), 0, ws, cs) : Maybe<&2, Me.St>}, +ri: Ho.Rich(two, cs, gr), +kn: L.Has.all(At.Kn(two, n, g, b, fc, rv, rp, sp), ws), h: Solid(two, q, cs)) -> At.Lives(v0, b0, two):
  match h:
    case Tuple{+f, Tuple{+z, +l}}:
      +vw = {Er.view(0n, two, cs, {==}, l) : Hp.Ex(Mm.Buffers, v => S.View.of(cs, 0n, two, v))}
      At.lives(v0, b0, ws, cs, two, n, g, b, fc, rv, rp, sp, gr, sm, h1, h24, r, ri, e, kn, vw, reads.view(n, two, cs, q, sm, h24, z, f, vw))

def last.of(+v0: Xs(), +b0: Mm.Buffers, +us: Xs(), +ds: Mm.Buffers, +two: Nat, +b: Bool, +pk: U32, +w: Bool, +own: Nat, +m: Nat, +g: Nat, +n: Nat, +q: Nat, +ea: U32, +rv: U32, +fr: U32, +pc: U32, +fc: U32, +rp: U32, +sp: U32, +sm: Sw.Small(two), +h1: Gc.Le(1n, n), +h24: Gc.Le(n, 24n), +em: {U32.from_nat(m) == U32.from_nat(n) : U32}, +r: L.Room(us), +hf: Bt.Vars.has(us, G.Fc(), fc), +hr: Bt.Vars.has(us, G.Ripe(), rp), +hs: Bt.Vars.has(us, G.Spec(), sp),
    +st: L.Has.all(Am.Stay(two, b, pk, m, 0, ea), us), +la: L.Has.all(Am.Later(g, rv, w, fr, pc), us), +so: Solid(two, q, ds), h: Wo.Onward(v0, b0, us, ds, two, b, pk, w, own)) -> At.Lives(v0, b0, two):
  match h:
    case Tuple{+cs, Tuple{+y, Tuple{+gr, Tuple{Tuple{+ny, +ru}, Tuple{+e, Tuple{+sa, +ri}}}}}}:
      +ws = Ap.Runs(us, y, Ar.Half(two), own)
      +kr = {runs.of(U32.is_ne(y, 0), ny, two, own, U32.from_nat(m), U32.from_nat(g), b, fc, rv, rp, sp, us, r, rows(two, b, pk, m, g, ea, rv, w, fr, pc, fc, rp, sp, us, hf, hr, hs, st, la)) : L.Has.all(Kr(two, U32.from_nat(m), U32.from_nat(g), b, fc, rv, rp, sp), ws)}
      close(v0, b0, two, b, n, g, q, fc, rv, rp, sp, gr, ws, cs, sm, h1, h24, L.room.puts(V.Un(P.Sets(U32.is_ne(y, 0)), P.Areas(Ar.Half(two), own)), us, r), e, ri,
        knows(two, n, g, b, fc, rv, rp, sp, ws, ru, (%em : L.Has.all(Kr(two, _, U32.from_nat(g), b, fc, rv, rp, sp), ws); kr)), solid(two, q, ds, cs, sa, so))

def some(+v0: Xs(), +b0: Mm.Buffers, +us: Xs(), +ds: Mm.Buffers, +two: Nat, +b: Bool, +pk: U32, +w: Bool, +own: Nat, +m: Nat, +g: Nat, +n: Nat, +q: Nat, +ea: U32, +rv: U32, +fr: U32, +pc: U32, +fc: U32, +sm: Sw.Small(two), +h1: Gc.Le(1n, n), +h24: Gc.Le(n, 24n), +em: {U32.from_nat(m) == U32.from_nat(n) : U32}, +r: L.Room(us), +hf: Bt.Vars.has(us, G.Fc(), fc),
    +st: L.Has.all(Am.Stay(two, b, pk, m, 0, ea), us), +la: L.Has.all(Am.Later(g, rv, w, fr, pc), us), +so: Solid(two, q, ds), +h: Wo.Onward(v0, b0, us, ds, two, b, pk, w, own), hr: Hp.Ex(U32, a => Bt.Vars.has(us, G.Ripe(), a)), hs: Hp.Ex(U32, a => Bt.Vars.has(us, G.Spec(), a))) -> At.Lives(v0, b0, two):
  match hr hs:
    case Tuple{+rp, +h1r} Tuple{+sp, +h1s}:
      last.of(v0, b0, us, ds, two, b, pk, w, own, m, g, n, q, ea, rv, fr, pc, fc, rp, sp, sm, h1, h24, em, r, hf, h1r, h1s, st, la, so, h)

# LEMMA. m: the entries as the variables have them, in numbers of 32 bits. q: the pages of the memory
def onward(+v0: Xs(), +b0: Mm.Buffers, +us: Xs(), +ds: Mm.Buffers, +two: Nat, +b: Bool, +pk: U32, +w: Bool, +own: Nat, +m: Nat, +g: Nat, +n: Nat, +q: Nat, +ea: U32, +rv: U32, +fr: U32, +pc: U32, +fc: U32, +sm: Sw.Small(two), +h1: Gc.Le(1n, n), +h24: Gc.Le(n, 24n), +em: {U32.from_nat(m) == U32.from_nat(n) : U32}, +hf: Bt.Vars.has(us, G.Fc(), fc), +so: Solid(two, q, ds), +h: Wo.Onward(v0, b0, us, ds, two, b, pk, w, own), rd: Am.Aged(two, b, pk, m, g, 0, ea, rv, w, fr, pc, us)) -> At.Lives(v0, b0, two):
  match rd:
    case Tuple{+r, Tuple{+st, +la}}:
      some(v0, b0, us, ds, two, b, pk, w, own, m, g, n, q, ea, rv, fr, pc, fc, sm, h1, h24, em, r, hf, st, la, so, h, Re.held(us, G.Ripe(), r, {==}), Re.held(us, G.Spec(), r, {==}))
