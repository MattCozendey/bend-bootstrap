# The last word of a lane that is not the first
# ==============================================
#
# Last of ./lanes_end_facts.bend for a lane from 1 on: it writes how often it collected, behind all slices. So no word of a slice changes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/dry.bend as Dr
import ../../Machine/proofs/first_start.bend as Fi
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/names.bend as Na
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/sizes.bend as Sz
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/width.bend as Wd
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_main.bend as M
import ./lanes_lane.bend as Lane
import ./lanes_links.bend as Ln
import ./lanes_end_step.bend as St
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/nat.bend as Nt
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/report_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/together_step.bend as Ts
import ../../Shader/proofs/code.bend as C
import ./lanes_still.bend as Q
import ./lanes_end_facts.bend as Ef
import ./lanes_end_words.bend as Ew
import ./lanes_end_report.bend as Er
import ./lanes_end_skip.bend as Es
import ./lanes_end_there.bend as Et
import ./lanes_end_own.bend as Eo
import ./lanes_end_move.bend as Em
import ./lanes_end_run.bend as Ru
import ./lanes_end_told.bend as Tl
import ../../Machine/proofs/end_means.bend as Em0
import ../../Machine/proofs/park_turn.bend as Tu
import ../../../../Shared/proofs/numop.bend as No
import ../../Link/proofs/frames.bend as Fr
import ../../Machine/proofs/slice_view.bend as Sv
import ../../Machine/proofs/stores.bend as So

def Vs() -> Data:
  List<&2, U32>

def Areas(+two: Nat) -> Ar.Areas():
  Ln.Areas(Ln.Halves(two))

# Behind the slices
# -----------------

def Place(+l: Nat, +two: Nat) -> U32:
  Gr.U(Em0.Count.word(l, two))

def inside(+l: Nat, +two: Nat, +cs: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), h: Et.Longs(two, cs)) -> Gc.And(W.In(cs, 0, Place(l, two)), S.Yes(Nu.fits(Nm.n32(), Em0.Count.word(l, two)))):
  match h:
    case (+n, (+a, (+b, +c))):
      +m = {Nat.mul(64n, Sl.Slice.size(two)) : Nat}
      +q = {Em0.Count.word(l, two) : Nat}
      +k = {U32.to_nat(n) : Nat}
      +lt = {K.le.trans(1n+q, Nat.add(m, 64n), k, (%K.add.succ(m, l) : Gc.Le(_, Nat.add(m, 64n)); K.le.mono(m, 1n+l, 64n, hl)), c) : Gc.Le(1n+q, k)}
      +le = {K.le.trans(q, 1n+q, k, K.le.succ(q, q, K.le.refl(q)), lt) : Gc.Le(q, k)}
      +f = {Nu.fits.le(Nm.n32(), q, k, le, Nt.to.fits(n)) : S.Yes(Nu.fits(Nm.n32(), q))}
      ((n, (a, K.and.i(U32.is_lt(Gr.U(q), 1073741824), U32.is_lt(Gr.U(q), n), Fr.lt.pow30(q, Nu.fits.le(Nm.n30(), q, k, le, b)), (%Equal.sym(U32, n, Gr.U(k), Fn.of(n)) : {U32.is_lt(Gr.U(q), _) == True{} : Bool}; Sv.u.lt(q, k, f, Nt.to.fits(n), K.le.lt(q, k, lt)))))), f)

def apart.of(+l: Nat, +i: Nat, +two: Nat, +p: Nat, +hi: Gc.Le(1n+i, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +f: Ew.All.fits(two), +fq: S.Yes(Nu.fits(Nm.n32(), Em0.Count.word(l, two))), e: {U32.add(Sw.At(i, two), Gr.U(p)) == Place(l, two) : U32}) -> Empty:
  +z = Sl.Slice.size(two)
  +m = {Nat.mul(64n, z) : Nat}
  +a = {Nat.add(Nat.mul(i, z), p) : Nat}
  +q = {Em0.Count.word(l, two) : Nat}
  +en = {Equal.trans(Nat, a, U32.to_nat(U32.add(Sw.At(i, two), Gr.U(p))), q, Equal.sym(Nat, U32.to_nat(U32.add(Sw.At(i, two), Gr.U(p))), a, Ew.number(i, two, p, hi, hp, f)), Equal.trans(Nat, U32.to_nat(U32.add(Sw.At(i, two), Gr.U(p))), U32.to_nat(Place(l, two)), q, Equal.cong(U32, Nat, x => U32.to_nat(x), U32.add(Sw.At(i, two), Gr.U(p)), Place(l, two), e), Fn.to(q, fq))) : {a == q : Nat}}
  +le = {K.le.trans(1n+a, m, a, Ew.under(i, z, p, hi, hp), (%Equal.sym(Nat, a, q, en) : Gc.Le(m, _); K.le.add(m, l))) : Gc.Le(1n+a, a)}
  K.ff(Empty, Equal.trans(Bool, False{}, Nat.is_le(1n+a, a), True{}, Equal.sym(Bool, Nat.is_le(1n+a, a), False{}, Ew.never(a)), le))

def apart(+l: Nat, +i: Nat, +two: Nat, +p: Nat, +hi: Gc.Le(1n+i, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +f: Ew.All.fits(two), +fq: S.Yes(Nu.fits(Nm.n32(), Em0.Count.word(l, two)))) -> {U32.is_eq(Place(l, two), U32.add(Sw.At(i, two), Gr.U(p))) == False{} : Bool}:
  R.never(U32.is_eq(Place(l, two), U32.add(Sw.At(i, two), Gr.U(p))), e => apart.of(l, i, two, p, hi, hp, f, fq, Equal.sym(U32, Place(l, two), U32.add(Sw.At(i, two), Gr.U(p)), No.eq.of(Place(l, two), U32.add(Sw.At(i, two), Gr.U(p)), e))))

def Put(+l: Nat, +two: Nat, +cs: Mm.Buffers, +x: U32) -> Mm.Buffers:
  So.Do(cs, 0, Place(l, two), x)

def word(+l: Nat, +i: Nat, +two: Nat, +p: Nat, +x: U32, +cs: Mm.Buffers, +hi: Gc.Le(1n+i, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +f: Ew.All.fits(two), +fq: S.Yes(Nu.fits(Nm.n32(), Em0.Count.word(l, two))), +hin: W.In(cs, 0, Place(l, two))) -> Ew.Word.but(Nat.is_eq(i, l), Nil{}, Sl.Slice.links(two), Sw.At(i, two), cs, Put(l, two, cs, x), p):
  +j = {U32.add(Sw.At(i, two), Gr.U(p)) : U32}
  Inr{Equal.trans(Maybe<&2, U32>, Me.Read(Put(l, two, cs, x), 0, j), Bool.pick(Maybe<&2, U32>, So.Same(0, Place(l, two), 0, j), Some{x}, Me.Read(cs, 0, j)), Me.Read(cs, 0, j), So.get.do(cs, 0, Place(l, two), x, 0, j, hin),
    (%Equal.sym(Bool, U32.is_eq(Place(l, two), j), False{}, apart(l, i, two, p, hi, hp, f, fq)) : {Bool.pick(Maybe<&2, U32>, U32.is_eq(0, 0) && _, Some{x}, Me.Read(cs, 0, j)) == Me.Read(cs, 0, j) : Maybe<&2, U32>}; {==}))}

def slice(m: Nat, +l: Nat, +i: Nat, +two: Nat, +x: U32, +cs: Mm.Buffers, +hi: Gc.Le(1n+i, 64n), +hm: Gc.Le(m, Sl.Slice.size(two)), +f: Ew.All.fits(two), +fq: S.Yes(Nu.fits(Nm.n32(), Em0.Count.word(l, two))), +hin: W.In(cs, 0, Place(l, two))) -> Ew.Slice.but(m, Nat.is_eq(i, l), Nil{}, Sl.Slice.links(two), Sw.At(i, two), cs, Put(l, two, cs, x)):
  match m:
    case 0n:
      Unit{}
    case 1n++p:
      (word(l, i, two, p, x, cs, hi, hm, f, fq, hin), slice(p, l, i, two, x, cs, hi, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), hm), f, fq, hin))

def slices(k: Nat, +l: Nat, +two: Nat, +x: U32, +cs: Mm.Buffers, +hk: Gc.Le(k, 64n), +f: Ew.All.fits(two), +fq: S.Yes(Nu.fits(Nm.n32(), Em0.Count.word(l, two))), +hin: W.In(cs, 0, Place(l, two))) -> Ew.Slices.but(k, l, Nil{}, two, cs, Put(l, two, cs, x)):
  match k:
    case 0n:
      Unit{}
    case 1n++i:
      (slice(Sl.Slice.size(two), l, i, two, x, cs, hk, K.le.refl(Sl.Slice.size(two)), f, fq, hin), slices(i, l, two, x, cs, K.le.trans(i, 1n+i, 64n, K.le.succ(i, i, K.le.refl(i)), hk), f, fq, hin))

def not.zero(+i: Nat, +h: Gc.Le(1n+i, 64n)) -> {U32.is_ne(Gr.U(1n+i), 0) == True{} : Bool}:
  +f = {Nu.fits.le(Nm.n32(), 1n+i, 64n, h, {==}) : S.Yes(Nu.fits(Nm.n32(), 1n+i))}
  Equal.cong(Bool, Bool, b => Bool.not(b), U32.is_eq(Gr.U(1n+i), 0), False{}, R.never(U32.is_eq(Gr.U(1n+i), 0), e => K.zero.succ(Empty, i, Equal.trans(Nat, 0n, U32.to_nat(Gr.U(1n+i)), 1n+i, Equal.sym(Nat, U32.to_nat(Gr.U(1n+i)), 0n, Equal.cong(U32, Nat, x => U32.to_nat(x), Gr.U(1n+i), 0, No.eq.of(Gr.U(1n+i), 0, e))), Fn.to(1n+i, f)))))

# The step
# --------

def Counted(+l: Nat, +two: Nat, +vs: Vs(), +cs: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And({T.Code(Ef.Last(), Gr.U(l), vs, cs) == Some{Me.St{vs, z}} : Maybe<&2, Me.St>}, Gc.And(Ew.But(l, Nil{}, two, cs, z), Gc.And({W.Size(z, 0) == W.Size(cs, 0) : Maybe<&2, U32>}, Sc.Shared.same(z, cs))))

# the value as the slice has it
def Exp.count() -> Sh.Exp:
  Sh.Exp.at{0, Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), G.K(G.At.count())))}

def Own.put() -> Sh.Code:
  Ma.Put(0, Ma.Sub(Ma.Add(G.Counts(), G.V(G.Me())), G.V(G.Base())), G.M(G.K(G.At.count())), Ma.End())

# the lane is not the first one
def other(l: Nat, +vs: Vs(), +cs: Mm.Buffers, +hl: Gc.Le(1n, l), +hs: Gc.Le(l, 64n), +hm: Ef.Has(vs, G.Me(), Gr.U(l))) -> {T.Code(Ef.Last(), Gr.U(l), vs, cs) == T.Code(Own.put(), Gr.U(l), vs, cs) : Maybe<&2, Me.St>}:
  match l hl:
    case 0n h:
      K.ff({T.Code(Ef.Last(), Gr.U(0n), vs, cs) == T.Code(Own.put(), Gr.U(0n), vs, cs) : Maybe<&2, Me.St>}, h)
    case 1n++i _:
      +n = Gr.U(1n+i)
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Me(), 0), Some{n}, hm) : {Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(Own.put(), n, vs, cs), T.Code(G.Owner.end(), n, vs, cs)), us => ds => Some{Me.St{us, ds}})) == T.Code(Own.put(), n, vs, cs) : Maybe<&2, Me.St>}
      %Equal.sym(Bool, U32.is_ne(n, 0), True{}, not.zero(i, hs)) : {Me.St.then(Bool.pick(Maybe<&2, Me.St>, _, T.Code(Own.put(), n, vs, cs), T.Code(G.Owner.end(), n, vs, cs)), us => ds => Some{Me.St{us, ds}}) == T.Code(Own.put(), n, vs, cs) : Maybe<&2, Me.St>}
      T.whole(T.Code(Own.put(), n, vs, cs))

def value(+l: Nat, +two: Nat, +vs: Vs(), +cs: Mm.Buffers, +hm: L.Has.all(V.Un([V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{Ln.Start(l, two)}}], Areas(two)), vs), +fi: Ar.Areas.fine(Areas(two)), +rm: L.Room(vs), +x: U32, +h: V.Holds(1n, 88, x, Areas(two), Ln.Start(l, two), cs)) -> {V.Num(G.M(G.K(G.At.count())), Gr.U(l), vs, cs) == Some{x} : Maybe<&2, U32>}:
  +fs = {[V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{Ln.Start(l, two)}}] : V.Facts()}
  R.value(G.M(G.K(G.At.count())), Gr.U(l), Nil{}, vs, fs, [V.Cell{1n, 88, Ar.Num{x}}], cs, Areas(two), Ln.Start(l, two), Ar.Num{x}, rm, fi, (hm, ({==}, (V.known(fs, vs, G.Base(), Ar.Num{Ln.Start(l, two)}, Areas(two), hm, {==}), (h, Unit{})))), {==})

def two.facts(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), f: Ef.Fix(l, two, b, w, vs)) -> L.Has.all(V.Un([V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{Ln.Start(l, two)}}], Areas(two)), vs):
  match f:
    case (_, (h1, (_, (h3, _)))):
      (h3, (h1, Unit{}))

def counted.of(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +cs: Mm.Buffers, +hl: Gc.Le(1n, l), +hs: Gc.Le(1n+l, 64n), +g: Et.Longs(two, cs), +rm: L.Room(vs), +f: Ef.Fix(l, two, b, w, vs), +hm: Ef.Has(vs, G.Me(), Gr.U(l)), +ht: Ef.Has(vs, Ma.Two(), Gr.U(two)), +hb: Ef.Has(vs, G.Base(), Ln.Start(l, two)),
  c: Et.Cell(l, two, Ln.Halves(two), cs, 1n, 88), q: Gc.And(W.In(cs, 0, Place(l, two)), S.Yes(Nu.fits(Nm.n32(), Em0.Count.word(l, two))))) -> Hp.Ex(Mm.Buffers, z => Counted(l, two, vs, cs, z)):
  match c q:
    case Tuple{+x, +hx} Tuple{+hin, +fq}:
      +n = Gr.U(l)
      +fi = {Ln.fine(two, Et.small(two, cs, g)) : Ar.Areas.fine(Areas(two))}
      +fa = {Et.all.fits(two, cs, g) : Ew.All.fits(two)}
      +le = {K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), hs) : Gc.Le(l, 64n)}
      +w1 = {So.do.is(cs, 0, Place(l, two), x, hin) : {Me.Write(cs, 0, Place(l, two), x) == Some{Put(l, two, cs, x)} : Maybe<&2, Mm.Buffers>}}
      (Put(l, two, cs, x), (Equal.trans(Maybe<&2, Me.St>, T.Code(Ef.Last(), n, vs, cs), T.Code(Own.put(), n, vs, cs), Some{Me.St{vs, Put(l, two, cs, x)}}, other(l, vs, cs, hl, le, hm),
          Tu.put.of(0, Em0.Count.exp(), Exp.count(), Ma.End(), n, vs, cs, Place(l, two), x, Em0.count.at(n, l, two, vs, cs, hb, (hm, (ht, Unit{}))), value(l, two, vs, cs, two.facts(l, two, b, w, vs, f), fi, rm, x, hx), hin)),
        (slices(64n, l, two, x, cs, {==}, fa, fq, hin), (So.do.size(cs, 0, Place(l, two), x, 0, hin), (Sc.buffer.keep(cs, 0, Place(l, two), x, Put(l, two, cs, x), 1, {==}, w1), (Sc.buffer.keep(cs, 0, Place(l, two), x, Put(l, two, cs, x), 2, {==}, w1), Sc.buffer.keep(cs, 0, Place(l, two), x, Put(l, two, cs, x), 3, {==}, w1)))))))

def counted.fix(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +cs: Mm.Buffers, +hl: Gc.Le(1n, l), +hs: Gc.Le(1n+l, 64n), +g: Et.Longs(two, cs), +rm: L.Room(vs), +f: Ef.Fix(l, two, b, w, vs), h: Ef.Fix(l, two, b, w, vs)) -> Hp.Ex(Mm.Buffers, z => Counted(l, two, vs, cs, z)):
  match h:
    case (h0, (h1, (h2, _))):
      counted.of(l, two, b, w, vs, cs, hl, hs, g, rm, f, h0, h2, h1, Et.link(l, two, Ln.Halves(two), cs, 88n, Ln.halves(two), hs, {==}, {==}, g), inside(l, two, cs, hs, g))

# ANOTHER LANE ENDS
def counted(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +cs: Mm.Buffers, +hl: Gc.Le(1n, l), +hs: Gc.Le(1n+l, 64n), +g: Et.Longs(two, cs), +rm: L.Room(vs), +f: Ef.Fix(l, two, b, w, vs)) -> Hp.Ex(Mm.Buffers, z => Counted(l, two, vs, cs, z)):
  counted.fix(l, two, b, w, vs, cs, hl, hs, g, rm, f, f)
