import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/near.bend as Nr
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/decides_text.bend as De
import ../../Machine/proofs/owner_gives.bend as Og
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_first_writes.bend as Fa
import ./lanes_make_words.bend as Mw
import ./lanes_asks.bend as La
import ./lanes_owner_start.bend as Lo
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/ones.bend as On
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides.bend as Dp
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/top.bend as Tp
import ../../Machine/proofs/owner_marks.bend as Mk
import ../../Machine/proofs/owner_rest.bend as Or
import ./lanes_starts.bend as Lt
import ./lanes_epoch.bend as Le
import ./lanes_owner_work.bend as Ow

# The first lane decides at its place: the last entry, and the end of the pass
# ============================================================================
#
# De.Last of ../../Machine/proofs/decides_text.bend after Work.start, in the first lane. When it asks the host again, nothing more happens. Else Top finds the last entry, and writes two words behind the watched frames.

def Rs(+two: Nat) -> Ar.Areas():
  Ln.Areas(Ln.Halves(two))

# a: where the watched frames are, in words of 64 bits
def Ts(+two: Nat, +a: Nat) -> Ar.Areas():
  To.Areas(Ln.Halves(two), a)

# the words that Top writes
def Top.words() -> V.Cells():
  [V.Cell{2n, 0, Ar.Num{0}}, V.Cell{2n, 1918, Ar.Num{0}}]

# The words that it reads, after the marks
# ----------------------------------------

def Same(+bs: Mm.Buffers, +cs: Mm.Buffers, +c: U32, +j: U32) -> Data:
  {Me.Read(cs, c, j) == Me.Read(bs, c, j) : Maybe<&2, U32>}

# the word ph of the phase is there, and the others stayed
def Lasts(+k: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +two: Nat, +a: Nat, +cs: Mm.Buffers) -> Data:
  Hp.Ex(U32, ph => V.All(To.Words(k, o0, o1, wt, Ar.Num{ph}), Ts(two, a), 0, cs))

def low(+q: U32, h: {U32.is_lt(q, 128) == True{} : Bool}) -> Li.Le(1n+U32.to_nat(q), 128n):
  Fa.less(q, h)

# a link is there
def link(+two: Nat, +a: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +q: U32, +h: {Ar.Has(Ts(two, a), 1n, q) == True{} : Bool}, +sm: Sw.Small(two), +vw: Sw.View.of(cs, 0n, two, v)) -> Hp.Ex(U32, x => {Me.Read(cs, 0, Ar.Addr(Ts(two, a), 0, 1n, q)) == Some{x} : Maybe<&2, U32>}):
  %Ar.as.nat(q) : Hp.Ex(U32, x => {Me.Read(cs, 0, U32.add(0, U32.add(Gr.U(Nat.double(Ln.Halves(two))), _))) == Some{x} : Maybe<&2, U32>})
  %Fa.link.at(two, U32.to_nat(q)) : Hp.Ex(U32, x => {Me.Read(cs, 0, _) == Some{x} : Maybe<&2, U32>})
  Og.there(cs, two, U32.to_nat(q), v, low(q, h), sm, vw)

def lasts.one(+p: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +two: Nat, +a: Nat, +cs: Mm.Buffers, +c0: V.Holds(0n, G.Reg.base(), Ar.Real(Ar.Ptr{2n, 1920}, Ts(two, a)), Ts(two, a), 0, cs), +c1: V.Holds(2n, 0, o0, Ts(two, a), 0, cs), +c2: V.Holds(2n, 1918, o1, Ts(two, a), 0, cs), +c3: V.Holds(2n, U32.add(2, U32.shln(U32.from_nat(p), 1n)), Ar.Real(wt, Ts(two, a)), Ts(two, a), 0, cs), +g: {Ar.Has(Ts(two, a), 1n, U32.add(65, U32.shln(U32.from_nat(p), 1n))) == True{} : Bool},
    x: Hp.Ex(U32, x => {Me.Read(cs, 0, Ar.Addr(Ts(two, a), 0, 1n, U32.add(65, U32.shln(U32.from_nat(p), 1n)))) == Some{x} : Maybe<&2, U32>})) -> Lasts(1n+p, o0, o1, wt, two, a, cs):
  match x:
    case (+ph, +e):
      (ph, (c0, (c1, (c2, (c3, ((e, g), Unit{}))))))

def moved(+r: Nat, +q: U32, +x: U32, +two: Nat, +a: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: Same(bs, cs, Ar.Buf(Ts(two, a), r), Ar.Addr(Ts(two, a), 0, r, q)), h: V.Holds(r, q, x, Ts(two, a), 0, bs)) -> V.Holds(r, q, x, Ts(two, a), 0, cs):
  match h:
    case (d, g):
      (Equal.trans(Maybe<&2, U32>, Me.Read(cs, Ar.Buf(Ts(two, a), r), Ar.Addr(Ts(two, a), 0, r, q)), Me.Read(bs, Ar.Buf(Ts(two, a), r), Ar.Addr(Ts(two, a), 0, r, q)), Some{x}, e, d), g)

# e: any word of the memory stays, as often as one asks: given as the two runs that lead there
def Path(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +e: Lo.End, +kk: Nat, +g: Nat, +f: Nat) -> Data:
  K.P2(Sw.Small(two), K.P2(Nr.Near(kk, Rs(two), 0, Lo.End.words(e), bs, ds), K.P2(Li.Le(Nat.add(f, g), 31n), {Bt.Marked(g, f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>})))

def buf.zero(r: Nat, +q: U32, +two: Nat, h: {Ar.Has(Rs(two), r, q) == True{} : Bool}) -> {Ar.Buf(Rs(two), r) == 0 : U32}:
  match r:
    case 0n:
      {==}
    case 1n+(0n):
      {==}
    case 1n+(1n+(+m)):
      K.lt.zero({Ar.Buf(Rs(two), 1n+(1n+m)) == 0 : U32}, m, K.and.l(Nat.is_lt(1n+(1n+m), List.length(&2, Ar.Area, Rs(two))), U32.is_lt(q, Ar.Area.n(Ar.Nth(Rs(two), 1n+(1n+m)))), h))

def miss(ws: V.Cells(), +two: Nat, +c: U32, +j: U32, +e: {U32.is_eq(c, 0) == False{} : Bool}, +h: {Fa.Firsts(ws, Rs(two)) == True{} : Bool}) -> R.Miss(ws, Rs(two), 0, c, j):
  match ws:
    case Nil{}:
      Unit{}
    case Con{V.Cell{+r, +q, +v}, +rest}:
      ((%Equal.sym(U32, Ar.Buf(Rs(two), r), 0, buf.zero(r, q, two, K.and.l(Ar.Has(Rs(two), r, q), Fa.Firsts(rest, Rs(two)), h))) : {W.Apart(_, Ar.Addr(Rs(two), 0, r, q), c, j) == True{} : Bool}; Mk.buffer(U32.is_eq(c, 0), c, Ar.Addr(Rs(two), 0, r, q), j, {==}, e)),
        miss(rest, two, c, j, e, K.and.r(Ar.Has(Rs(two), r, q), Fa.Firsts(rest, Rs(two)), h)))

def firsts(+e: Lo.End, +two: Nat) -> {Fa.Firsts(Lo.End.words(e), Rs(two)) == True{} : Bool}:
  K.p2.fst({Fa.Firsts(Lo.End.words(e), Rs(two)) == True{} : Bool}, K.P2({Mw.Free(Lo.End.words(e), 1n, Gr.U(Bt.Place(True{}, 0n)), Rs(two)) == True{} : Bool}, {Mw.Free(Lo.End.words(e), 1n, 47, Rs(two)) == True{} : Bool}), Ow.clear(e, two, True{}))

# any word of another buffer than control
def memory(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +e: Lo.End, +kk: Nat, +g: Nat, +f: Nat, +c: U32, +j: U32, +ne: {U32.is_eq(c, 0) == False{} : Bool}, p: Path(two, bs, ds, cs, e, kk, g, f)) -> Same(bs, cs, c, j):
  match p:
    case (+sm, (+n, (+h, +mk))):
      Equal.trans(Maybe<&2, U32>, Me.Read(cs, c, j), Me.Read(ds, c, j), Me.Read(bs, c, j), K.p2.fst({Me.Read(cs, c, j) == Me.Read(ds, c, j) : Maybe<&2, U32>}, {W.Size(cs, c) == W.Size(ds, c) : Maybe<&2, U32>}, Mk.marked(g, f, ds, cs, two, c, j, sm, Inl{ne}, h, mk)),
        K.p2.fst({Me.Read(ds, c, j) == Me.Read(bs, c, j) : Maybe<&2, U32>}, {W.Size(ds, c) == W.Size(bs, c) : Maybe<&2, U32>}, Nr.kept(kk, Rs(two), 0, Lo.End.words(e), bs, ds, Ln.fine(two, sm), c, j, miss(Lo.End.words(e), two, c, j, ne, firsts(e, two)), n)))

# whether the word q of the machine is none that Owner.start writes
def Control.free(+e: Lo.End, +two: Nat, +q: U32) -> Data:
  {Mw.Free(Lo.End.words(e), 0n, q, Rs(two)) == True{} : Bool}

def frees(e: Lo.End, +two: Nat) -> K.P2(Control.free(e, two, G.Reg.base()), Control.free(e, two, G.Reg.start())):
  match e:
    case Lo.End.plain{}:
      ({==}, {==})
    case Lo.End.many{_, _, _, _, _, _}:
      ({==}, {==})
    case Lo.End.asked{_, _}:
      ({==}, {==})

def before(+two: Nat, +i: Nat, h: Li.Le(1n+i, 65n)) -> Li.Le(1n+i, Nat.add(Sl.Slice.links(two), 65n)):
  K.le.trans(1n+i, 65n, Nat.add(Sl.Slice.links(two), 65n), h, K.le.right(Sl.Slice.links(two), 65n))

# a word of the machine: its address is q
def control(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +e: Lo.End, +kk: Nat, +g: Nat, +f: Nat, +q: U32, +hq: Li.Le(1n+U32.to_nat(q), 65n), +has: {Ar.Has(Rs(two), 0n, q) == True{} : Bool}, +fr: Control.free(e, two, q), p: Path(two, bs, ds, cs, e, kk, g, f)) -> Same(bs, cs, 0, Ar.Addr(Rs(two), 0, 0n, q)):
  match p:
    case (+sm, (+n, (+h, +mk))):
      +j = Ar.Addr(Rs(two), 0, 0n, q)
      Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, j), Me.Read(ds, 0, j), Me.Read(bs, 0, j), K.p2.fst({Me.Read(cs, 0, j) == Me.Read(ds, 0, j) : Maybe<&2, U32>}, {W.Size(cs, 0) == W.Size(ds, 0) : Maybe<&2, U32>}, Mk.marked(g, f, ds, cs, two, 0, j, sm, Inr{(U32.to_nat(q), (Equal.sym(U32, Gr.U(U32.to_nat(q)), j, Fa.first.at(q)), before(two, U32.to_nat(q), hq)))}, h, mk)),
        K.p2.fst({Me.Read(ds, 0, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>}, {W.Size(ds, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, Nr.kept(kk, Rs(two), 0, Lo.End.words(e), bs, ds, Ln.fine(two, sm), 0, j, Mw.misses(Lo.End.words(e), 0n, q, Rs(two), Ln.fine(two, sm), has, {==}, fr), n)))

def lasts(k: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +two: Nat, +a: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +e: Lo.End, +kk: Nat, +g: Nat, +f: Nat, +p: Path(two, bs, ds, cs, e, kk, g, f), +sm: Sw.Small(two), +vw: Sw.View.of(cs, 0n, two, v), h: V.All(To.Words(k, o0, o1, wt, po), Ts(two, a), 0, bs)) -> Lasts(k, o0, o1, wt, two, a, cs):
  match k h:
    case 0n Tuple{c0, (c1, (c2, _))}:
      (0, (moved(0n, G.Reg.base(), Ar.Real(Ar.Ptr{2n, 1920}, Ts(two, a)), two, a, bs, cs, control(two, bs, ds, cs, e, kk, g, f, G.Reg.base(), {==}, {==}, K.p2.fst(Control.free(e, two, G.Reg.base()), Control.free(e, two, G.Reg.start()), frees(e, two)), p), c0),
        (moved(2n, 0, o0, two, a, bs, cs, memory(two, bs, ds, cs, e, kk, g, f, 1, Ar.Addr(Ts(two, a), 0, 2n, 0), {==}, p), c1), (moved(2n, 1918, o1, two, a, bs, cs, memory(two, bs, ds, cs, e, kk, g, f, 1, Ar.Addr(Ts(two, a), 0, 2n, 1918), {==}, p), c2), Unit{}))))
    case 1n+(+i) Tuple{c0, (c1, (c2, (c3, ((_, +g4), _))))}:
      +y = U32.add(2, U32.shln(U32.from_nat(i), 1n))
      lasts.one(i, o0, o1, wt, two, a, cs, moved(0n, G.Reg.base(), Ar.Real(Ar.Ptr{2n, 1920}, Ts(two, a)), two, a, bs, cs, control(two, bs, ds, cs, e, kk, g, f, G.Reg.base(), {==}, {==}, K.p2.fst(Control.free(e, two, G.Reg.base()), Control.free(e, two, G.Reg.start()), frees(e, two)), p), c0),
        moved(2n, 0, o0, two, a, bs, cs, memory(two, bs, ds, cs, e, kk, g, f, 1, Ar.Addr(Ts(two, a), 0, 2n, 0), {==}, p), c1), moved(2n, 1918, o1, two, a, bs, cs, memory(two, bs, ds, cs, e, kk, g, f, 1, Ar.Addr(Ts(two, a), 0, 2n, 1918), {==}, p), c2),
        moved(2n, y, Ar.Real(wt, Ts(two, a)), two, a, bs, cs, memory(two, bs, ds, cs, e, kk, g, f, 1, Ar.Addr(Ts(two, a), 0, 2n, y), {==}, p), c3), g4, link(two, a, cs, v, U32.add(65, U32.shln(U32.from_nat(i), 1n)), g4, sm, vw))

# The variables before it
# -----------------------

# md: the mode. ru: whether the lane runs. fc: the entries that are offered now. rv: a bit for each entry with a result. lt, fl, rp, sp: the other variables that the lane keeps. All as ../../Machine/proofs/decides_text.bend has them
def Vars(+two: Nat, +k: Nat, +md: U32, +ru: Bool, +fc: U32, +rv: U32, +lt: U32, +rp: U32, +sp: U32, +fl: U32, +b: Bool) -> L.Sets():
  [L.Known{G.Stage(), 0}, L.Known{Ma.Run(), Me.Bit(ru)}, L.Known{G.Me(), 0}, L.Known{G.Flat(), fl}, L.Known{G.Mode(), md}, L.Known{G.Rel(), U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0)}, L.Known{G.Base(), 0}, L.Known{G.Bank(), Me.Bit(b)}, L.Known{G.Fc(), fc}, L.Known{G.Ready(), rv}, L.Known{G.Late.var(), lt},
    L.Known{G.Ent(), U32.from_nat(k)}, L.Known{G.Aged(), U32.from_nat(k)}, L.Known{G.Ripe(), rp}, L.Known{G.Spec(), sp}]

# STATEMENT. The last part of the pass ends in ws2 and es. x: the first word of the flat arrays
def Quits(+ws: List<&2, U32>, +cs: Mm.Buffers, +ws2: List<&2, U32>, +es: Mm.Buffers) -> Data:
  K.P2({ws2 == ws : List<&2, U32>}, {es == cs : Mm.Buffers})

# lt1: whether the frame of an entry with a result is on top, or the lane has to look for the forks. ph: the phase of the last entry
def Tops(+ws: List<&2, U32>, +cs: Mm.Buffers, +ws2: List<&2, U32>, +es: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +x: U32, +k: Nat, +md: U32, +ru: Bool, +fc: U32, +rv: U32, +lt: U32, +rp: U32, +sp: U32, +fl: U32, +b: Bool) -> Data:
  Hp.Ex(U32, ph => Hp.Ex(U32, lt1 => Hp.Ex(List<&2, D.Seen>, xs => Gc.And({lt1 == D.Lates(8n, 0n, xs, fc, rv, Bool.pick(U32, U32.is_eq(md, G.Mode.new()), 2, lt)) : U32}, Gc.And({T.Code(G.Top(), 0, De.Known(ws, Me.Bit(U32.is_ne(x, 0)), lt1), cs) == Some{Me.St{ws2, es}} : Maybe<&2, Me.St>}, Gc.And({ws2 == L.Puts(V.Un(R.State.us(To.Topped(k, 0, md, U32.from_nat(k), fc, rp, sp, rv, wt, Ar.Num{ph})), Ts(two, a)), De.Known(ws, Me.Bit(U32.is_ne(x, 0)), lt1)) : List<&2, U32>},
    Gc.And(V.All(To.Words(k, o0, o1, wt, Ar.Num{ph}), Ts(two, a), 0, cs), Gc.And(V.All(R.State.ps(To.Topped(k, 0, md, U32.from_nat(k), fc, rp, sp, rv, wt, Ar.Num{ph})), Ts(two, a), 0, es), Nr.One(Ts(two, a), 0, Top.words(), cs, es)))))))))

def Ended(+ws: List<&2, U32>, +cs: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +x: U32, +k: Nat, +md: U32, +ru: Bool, +fc: U32, +rv: U32, +lt: U32, +rp: U32, +sp: U32, +fl: U32, +b: Bool) -> Data:
  Hp.Ex(List<&2, U32>, ws2 => Hp.Ex(Mm.Buffers, es => Gc.And({T.Code(De.Last(), 0, ws, cs) == Some{Me.St{ws2, es}} : Maybe<&2, Me.St>},
    Gc.Alt(Gc.And({ru == False{} : Bool}, Quits(ws, cs, ws2, es)), Gc.And({ru == True{} : Bool}, Tops(ws, cs, ws2, es, two, a, o0, o1, wt, x, k, md, ru, fc, rv, lt, rp, sp, fl, b))))))

# Its proof
# ---------

def top.same(k: Nat, +o0: U32, +o1: U32, +w: Ar.Val, +ph: Ar.Val, +n0: U32, +n1: U32) -> On.Same.but(To.Words(k, o0, o1, w, ph), To.Words(k, n0, n1, w, ph), Top.words()):
  match k:
    case 0n:
      (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, Unit{})))
    case 1n+(+p):
      (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{})))))

def top.runs(+w2: List<&2, U32>, +cs: Mm.Buffers, +two: Nat, +a: Nat, +k: Nat, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rv: U32, +o0: U32, +o1: U32, +wt: Ar.Val, +ph: U32, +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +r: L.Room(w2), +gi: Ar.Areas.fine(Ts(two, a)), +ha: L.Has.all(V.Un(To.Facts(0, k, 0, md, ag, fc, rp, sp, rv), Ts(two, a)), w2), +al: V.All(To.Words(k, o0, o1, wt, Ar.Num{ph}), Ts(two, a), 0, cs)) ->
    Nr.Runs(G.Top(), Ma.End(), 0, R.State.us(To.Topped(k, 0, md, ag, fc, rp, sp, rv, wt, Ar.Num{ph})), w2, R.State.ps(To.Topped(k, 0, md, ag, fc, rp, sp, rv, wt, Ar.Num{ph})), Ts(two, a), 0, Top.words(), cs):
  +fs = To.Facts(0, k, 0, md, ag, fc, rp, sp, rv)
  Nr.runs(G.Top(), Ma.End(), 0, R.State.us(To.Topped(k, 0, md, ag, fc, rp, sp, rv, wt, Ar.Num{ph})), w2, fs, To.Words(k, o0, o1, wt, Ar.Num{ph}), R.State.ps(To.Topped(k, 0, md, ag, fc, rp, sp, rv, wt, Ar.Num{ph})), Ts(two, a), 0, Top.words(), cs, r, gi, (ha, ({==}, (V.known(fs, w2, G.Base(), Ar.Num{0}, Ts(two, a), ha, {==}), al))), {==}, {==},
    top.same(k, o0, o1, wt, Ar.Num{ph}, U32.from_nat(k), To.Keeps(0, md)), Tp.goes(k, Ln.Halves(two), a, 0, 0, md, ag, fc, rp, sp, rv, o0, o1, wt, Ar.Num{ph}, hk))

def end.of(+ws: List<&2, U32>, +cs: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +x: U32, +k: Nat, +md: U32, +fc: U32, +rv: U32, +lt: U32, +rp: U32, +sp: U32, +fl: U32, +b: Bool, +ph: U32, +lt1: U32, +xs: List<&2, D.Seen>, +el: {lt1 == D.Lates(8n, 0n, xs, fc, rv, Bool.pick(U32, U32.is_eq(md, G.Mode.new()), 2, lt)) : U32}, +et: {T.Code(De.Last(), 0, ws, cs) == T.Code(G.Top(), 0, De.Known(ws, Me.Bit(U32.is_ne(x, 0)), lt1), cs) : Maybe<&2, Me.St>}, +al: V.All(To.Words(k, o0, o1, wt, Ar.Num{ph}), Ts(two, a), 0, cs), h: Nr.Runs(G.Top(), Ma.End(), 0, R.State.us(To.Topped(k, 0, md, U32.from_nat(k), fc, rp, sp, rv, wt, Ar.Num{ph})), De.Known(ws, Me.Bit(U32.is_ne(x, 0)), lt1), R.State.ps(To.Topped(k, 0, md, U32.from_nat(k), fc, rp, sp, rv, wt, Ar.Num{ph})), Ts(two, a), 0, Top.words(), cs)) -> Ended(ws, cs, two, a, o0, o1, wt, x, k, md, True{}, fc, rv, lt, rp, sp, fl, b):
  match h:
    case (+es, (+o, (+run, (_, +al1)))):
      +ws2 = L.Puts(V.Un(R.State.us(To.Topped(k, 0, md, U32.from_nat(k), fc, rp, sp, rv, wt, Ar.Num{ph})), Ts(two, a)), De.Known(ws, Me.Bit(U32.is_ne(x, 0)), lt1))
      (ws2, (es, (Equal.trans(Maybe<&2, Me.St>, T.Code(De.Last(), 0, ws, cs), T.Code(G.Top(), 0, De.Known(ws, Me.Bit(U32.is_ne(x, 0)), lt1), cs), Some{Me.St{ws2, es}}, et, run), Inr{({==}, (ph, (lt1, (xs, (el, (run, ({==}, (al, (al1, o)))))))))})))

def top.of(+ws: List<&2, U32>, +cs: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +x: U32, +k: Nat, +md: U32, +fc: U32, +rv: U32, +lt: U32, +rp: U32, +sp: U32, +fl: U32, +b: Bool, +ph: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +sa: U32, +hs: {U32.is_ne(sa, 0) == True{} : Bool}, +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +hx: {Me.Read(cs, 2, 0) == Some{x} : Maybe<&2, U32>}, +sm: Sw.Small(two), +r: L.Room(ws), +gi: Ar.Areas.fine(Ts(two, a)), +ps: V.All(Con{V.Cell{0n, G.Reg.start(), Ar.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, Rs(two), 0, cs), +al: V.All(To.Words(k, o0, o1, wt, Ar.Num{ph}), Ts(two, a), 0, cs), h: L.Has.all(Vars(two, k, md, True{}, fc, rv, lt, rp, sp, fl, b), ws)) -> Ended(ws, cs, two, a, o0, o1, wt, x, k, md, True{}, fc, rv, lt, rp, sp, fl, b):
  match h:
    case (+hst, (+hrn, (+hme, (+hff, (+hmo, (+hrl, (+hba, (+hbk, (+hfo, (+hrd, (+hla, (+hen, (+hag, (+hri, (+hse, _))))))))))))))):
      +lt1 = D.Lates(8n, 0n, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], fc, rv, Bool.pick(U32, U32.is_eq(md, G.Mode.new()), 2, lt))
      +us = {[L.Known{G.Late.var(), lt1}, L.Known{G.Flat(), Me.Bit(U32.is_ne(x, 0))}] : L.Sets()}
      +rm = {L.room.puts(us, ws, r) : L.Room(L.Puts(us, ws))}
      end.of(ws, cs, two, a, o0, o1, wt, x, k, md, fc, rv, lt, rp, sp, fl, b, ph, lt1, [D.Seen{r0, p0, 0}, D.Seen{r1, p1, 0}, D.Seen{r2, p2, 0}, D.Seen{r3, p3, 0}, D.Seen{r4, p4, 0}, D.Seen{r5, p5, 0}, D.Seen{r6, p6, 0}, D.Seen{r7, p7, 0}], {==},
        Dp.turn()(ws)(cs)(Ln.Halves(two))(0)(0)(b)(fc)(rv)(lt)(r0)(p0)(r1)(p1)(r2)(p2)(r3)(p3)(r4)(p4)(r5)(p5)(r6)(p6)(r7)(p7)(0)(0)(0)(0)(0)(0)(0)(0)(0)(True{})(0)(sa)(fl)(x)(md)(hs)(Inr{hx})(Ln.fine(two, sm))(r)((hst, (hrn, (hme, (hff, (hmo, (hrl, (hba, (hbk, (hfo, (hrd, (hla, Unit{}))))))))))))(ps),
        al, top.runs(L.Puts(us, ws), cs, two, a, k, md, U32.from_nat(k), fc, rp, sp, rv, o0, o1, wt, ph, hk, rm, gi, L.keep(V.Un(To.Facts(0, k, 0, md, U32.from_nat(k), fc, rp, sp, rv), Ts(two, a)), us, [G.Late.var(), G.Flat()], ws, r, {==}, {==}, (hrl, (hba, (hen, (hme, (hmo, (hag, (hfo, (hri, (hse, (hrd, Unit{})))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))), al))

# the entries are there, whatever their words are
def top.read(+ws: List<&2, U32>, +cs: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +x: U32, +k: Nat, +md: U32, +fc: U32, +rv: U32, +lt: U32, +rp: U32, +sp: U32, +fl: U32, +b: Bool, +ph: U32, +sa: U32, +hst: S.Control.is(cs, G.Reg.start(), sa), +hs: {U32.is_ne(sa, 0) == True{} : Bool}, +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +hx: {Me.Read(cs, 2, 0) == Some{x} : Maybe<&2, U32>}, +sm: Sw.Small(two), +r: L.Room(ws), +gi: Ar.Areas.fine(Ts(two, a)), +al: V.All(To.Words(k, o0, o1, wt, Ar.Num{ph}), Ts(two, a), 0, cs), +h: L.Has.all(Vars(two, k, md, True{}, fc, rv, lt, rp, sp, fl, b), ws), y0: Sigma<&2, &2, U32, x => S.Link.is(cs, two, Gr.U(64n), x)>, y1: Sigma<&2, &2, U32, x => S.Link.is(cs, two, Gr.U(65n), x)>, y2: Sigma<&2, &2, U32, x => S.Link.is(cs, two, Gr.U(66n), x)>, y3: Sigma<&2, &2, U32, x => S.Link.is(cs, two, Gr.U(67n), x)>, y4: Sigma<&2, &2, U32, x => S.Link.is(cs, two, Gr.U(68n), x)>, y5: Sigma<&2, &2, U32, x => S.Link.is(cs, two, Gr.U(69n), x)>, y6: Sigma<&2, &2, U32, x => S.Link.is(cs, two, Gr.U(70n), x)>, y7: Sigma<&2, &2, U32, x => S.Link.is(cs, two, Gr.U(71n), x)>, y8: Sigma<&2, &2, U32, x => S.Link.is(cs, two, Gr.U(72n), x)>, y9: Sigma<&2, &2, U32, x => S.Link.is(cs, two, Gr.U(73n), x)>, y10: Sigma<&2, &2, U32, x => S.Link.is(cs, two, Gr.U(74n), x)>, y11: Sigma<&2, &2, U32, x => S.Link.is(cs, two, Gr.U(75n), x)>, y12: Sigma<&2, &2, U32, x => S.Link.is(cs, two, Gr.U(76n), x)>, y13: Sigma<&2, &2, U32, x => S.Link.is(cs, two, Gr.U(77n), x)>, y14: Sigma<&2, &2, U32, x => S.Link.is(cs, two, Gr.U(78n), x)>, y15: Sigma<&2, &2, U32, x => S.Link.is(cs, two, Gr.U(79n), x)>) -> Ended(ws, cs, two, a, o0, o1, wt, x, k, md, True{}, fc, rv, lt, rp, sp, fl, b):
  match y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15:
    case Tuple{+r0, +g0} Tuple{+p0, +g1} Tuple{+r1, +g2} Tuple{+p1, +g3} Tuple{+r2, +g4} Tuple{+p2, +g5} Tuple{+r3, +g6} Tuple{+p3, +g7} Tuple{+r4, +g8} Tuple{+p4, +g9} Tuple{+r5, +g10} Tuple{+p5, +g11} Tuple{+r6, +g12} Tuple{+p6, +g13} Tuple{+r7, +g14} Tuple{+p7, +g15}:
      top.of(ws, cs, two, a, o0, o1, wt, x, k, md, fc, rv, lt, rp, sp, fl, b, ph, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, sa, hs, hk, hx, sm, r, gi, ((hst, {==}), (Le.root(cs, two, Ln.Halves(two), 64, r0, Ln.halves(two), {==}, g0), (Le.root(cs, two, Ln.Halves(two), 65, p0, Ln.halves(two), {==}, g1), (Le.root(cs, two, Ln.Halves(two), 66, r1, Ln.halves(two), {==}, g2), (Le.root(cs, two, Ln.Halves(two), 67, p1, Ln.halves(two), {==}, g3), (Le.root(cs, two, Ln.Halves(two), 68, r2, Ln.halves(two), {==}, g4), (Le.root(cs, two, Ln.Halves(two), 69, p2, Ln.halves(two), {==}, g5), (Le.root(cs, two, Ln.Halves(two), 70, r3, Ln.halves(two), {==}, g6), (Le.root(cs, two, Ln.Halves(two), 71, p3, Ln.halves(two), {==}, g7), (Le.root(cs, two, Ln.Halves(two), 72, r4, Ln.halves(two), {==}, g8), (Le.root(cs, two, Ln.Halves(two), 73, p4, Ln.halves(two), {==}, g9), (Le.root(cs, two, Ln.Halves(two), 74, r5, Ln.halves(two), {==}, g10), (Le.root(cs, two, Ln.Halves(two), 75, p5, Ln.halves(two), {==}, g11), (Le.root(cs, two, Ln.Halves(two), 76, r6, Ln.halves(two), {==}, g12), (Le.root(cs, two, Ln.Halves(two), 77, p6, Ln.halves(two), {==}, g13), (Le.root(cs, two, Ln.Halves(two), 78, r7, Ln.halves(two), {==}, g14), (Le.root(cs, two, Ln.Halves(two), 79, p7, Ln.halves(two), {==}, g15), Unit{}))))))))))))))))), al, h)

# the word that says whether the lane has its memory, as the shader reads it
def start(+ws: List<&2, U32>, +cs: Mm.Buffers, +two: Nat, +sa: U32, +sm: Sw.Small(two), +r: L.Room(ws), +hr: Bt.Vars.has(ws, G.Rel(), U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0)), +hb: Bt.Vars.has(ws, G.Base(), 0), +h: S.Control.is(cs, G.Reg.start(), sa)) -> {V.Num(G.Reg(G.Reg.start()), 0, ws, cs) == Some{sa} : Maybe<&2, U32>}:
  +fs = {[V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{0}}] : V.Facts()}
  R.value(G.Reg(G.Reg.start()), 0, Nil{}, ws, fs, [V.Cell{0n, G.Reg.start(), Ar.Num{sa}}], cs, Rs(two), 0, Ar.Num{sa}, r, Ln.fine(two, sm), ((hr, (hb, Unit{})), ({==}, (hb, ((h, {==}), Unit{})))), {==})

def quits(+ws: List<&2, U32>, +cs: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +x: U32, +k: Nat, +md: U32, +fc: U32, +rv: U32, +lt: U32, +rp: U32, +sp: U32, +fl: U32, +b: Bool, +sa: U32, +hst: S.Control.is(cs, G.Reg.start(), sa), +sm: Sw.Small(two), +r: L.Room(ws), h: L.Has.all(Vars(two, k, md, False{}, fc, rv, lt, rp, sp, fl, b), ws)) -> Ended(ws, cs, two, a, o0, o1, wt, x, k, md, False{}, fc, rv, lt, rp, sp, fl, b):
  match h:
    case (+hst0, (+hrn, (+hme, (+hff, (+hmo, (+hrl, (+hba, (+hbk, (+hfo, (+hrd, (+hla, (+hen, (+hag, (+hri, (+hse, _))))))))))))))):
      (ws, (cs, (Or.waits()(ws)(cs)(0)(0)(hst0)(hrn)((sa, start(ws, cs, two, sa, sm, r, hrl, hba, hst))), Inl{({==}, ({==}, {==}))})))

def ended(ru: Bool, +ws: List<&2, U32>, +cs: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +x: U32, +k: Nat, +md: U32, +fc: U32, +rv: U32, +lt: U32, +rp: U32, +sp: U32, +fl: U32, +b: Bool, +ph: U32, +sa: U32, +hst: S.Control.is(cs, G.Reg.start(), sa), +hs: {U32.is_ne(sa, 0) == True{} : Bool}, +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +hx: {Me.Read(cs, 2, 0) == Some{x} : Maybe<&2, U32>}, +sm: Sw.Small(two), +r: L.Room(ws), +gi: Ar.Areas.fine(Ts(two, a)), +v: Mm.Buffers, +vw: S.View.of(cs, 0n, two, v), +al: V.All(To.Words(k, o0, o1, wt, Ar.Num{ph}), Ts(two, a), 0, cs), +h: L.Has.all(Vars(two, k, md, ru, fc, rv, lt, rp, sp, fl, b), ws)) -> Ended(ws, cs, two, a, o0, o1, wt, x, k, md, ru, fc, rv, lt, rp, sp, fl, b):
  match ru:
    case False{}:
      quits(ws, cs, two, a, o0, o1, wt, x, k, md, fc, rv, lt, rp, sp, fl, b, sa, hst, sm, r, h)
    case True{}:
      top.read(ws, cs, two, a, o0, o1, wt, x, k, md, fc, rv, lt, rp, sp, fl, b, ph, sa, hst, hs, hk, hx, sm, r, gi, al, h, Lt.link(cs, two, v, 64n, {==}, sm, vw), Lt.link(cs, two, v, 65n, {==}, sm, vw), Lt.link(cs, two, v, 66n, {==}, sm, vw), Lt.link(cs, two, v, 67n, {==}, sm, vw), Lt.link(cs, two, v, 68n, {==}, sm, vw), Lt.link(cs, two, v, 69n, {==}, sm, vw), Lt.link(cs, two, v, 70n, {==}, sm, vw), Lt.link(cs, two, v, 71n, {==}, sm, vw), Lt.link(cs, two, v, 72n, {==}, sm, vw), Lt.link(cs, two, v, 73n, {==}, sm, vw), Lt.link(cs, two, v, 74n, {==}, sm, vw), Lt.link(cs, two, v, 75n, {==}, sm, vw), Lt.link(cs, two, v, 76n, {==}, sm, vw), Lt.link(cs, two, v, 77n, {==}, sm, vw), Lt.link(cs, two, v, 78n, {==}, sm, vw), Lt.link(cs, two, v, 79n, {==}, sm, vw))
