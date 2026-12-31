# Right after Enter and Top, Top changes nothing
# ==============================================
#
# Watches of ./lanes_lane.bend asks for this. Of ../../Machine/proofs/top_again.bend, with the words that the lane has from the state: one entry, and the watched frames of its memory.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Code/impl.bend as Cd
import ../../Link/proofs/exp.bend as Ex
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/spares.bend as Sp
import ../../Machine/proofs/top.bend as Tp
import ../../Machine/proofs/top_again.bend as Ta
import ../../Machine/proofs/top_text.bend as Y
import ../../Machine/proofs/writes.bend as W
import ./lanes_enter_numbers.bend as En
import ./lanes_links.bend as Ln
import ./lanes_note_law.bend as Nl
import ./lanes_state.bend as S
import ./lanes_takes_on.bend as To
import ./lanes_topped.bend as Td2
import ./lanes_watch.bend as Wa
import ./lanes_atop.bend as At
import ./lanes_top_phase.bend as Tph
import ./lanes_lane.bend as La
import ../../Machine/proofs/again.bend as Ag

def Xs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# Any number of entries
# ---------------------

def vs.of(+d: Xs(), m: End()) -> Xs():
  match m:
    case None{}:
      d
    case Some{Me.St{ys, _}}:
      ys

def bs.of(+d: Mm.Buffers, m: End()) -> Mm.Buffers:
  match m:
    case None{}:
      d
    case Some{Me.St{_, bs}}:
      bs

def fixed.of(+links: Nat, +a: Nat, +s: U32, +n: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +o0: U32, +o1: U32, +w: A.Val, +ph: A.Val, +t: U32, +vs: Xs(), +bs: Mm.Buffers, +hn: {Nat.is_lt(n, 9n) == True{} : Bool}, +fi: A.Areas.fine(Y.Areas(links, a)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs), +al: V.All(Y.Words(n, o0, o1, w, ph), Y.Areas(links, a), s, bs),
  +ys: Xs(), +cs: Mm.Buffers, +r1: {T.Code(G.Top(), t, vs, bs) == Some{Me.St{ys, cs}} : End()}, x: R.Ends(T.Code(G.Top(), t, vs, bs), Y.Topped(n, me, md, ag, fc, rp, sp, rd, w, ph), vs, Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), bs, Y.Areas(links, a), s, 2, 0)) -> {T.Code(G.Top(), t, ys, cs) == Some{Me.St{ys, cs}} : End()}:
  match x:
    case Tuple{+es, Tuple{+go, Tuple{Tuple{_, Tuple{_, Tuple{_, +ac}}}, _}}}:
      +zs = L.Puts(V.Un(Ta.Us(n, U32.is_eq(U32.from_nat(n), Y.Less(n, fc)), w, ph, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs)
      +e = {Equal.trans(End(), Some{Me.St{zs, es}}, T.Code(G.Top(), t, vs, bs), Some{Me.St{ys, cs}}, Equal.sym(End(), T.Code(G.Top(), t, vs, bs), Some{Me.St{zs, es}}, go), r1) : {Some{Me.St{zs, es}} == Some{Me.St{ys, cs}} : End()}}
      +e1 = {Equal.cong(End(), Xs(), m => vs.of(zs, m), Some{Me.St{zs, es}}, Some{Me.St{ys, cs}}, e) : {zs == ys : Xs()}}
      +e2 = {Equal.cong(End(), Mm.Buffers, m => bs.of(es, m), Some{Me.St{zs, es}}, Some{Me.St{ys, cs}}, e) : {es == cs : Mm.Buffers}}
      %e1 : {T.Code(G.Top(), t, _, cs) == Some{Me.St{_, cs}} : End()}
      %e2 : {T.Code(G.Top(), t, zs, _) == Some{Me.St{zs, _}} : End()}
      Ta.again(links, a, s, n, me, md, ag, fc, rp, sp, rd, o0, o1, w, ph, t, vs, bs, hn, fi, r, ha, al, zs, es, {==}, ac, go)

# LEMMA. When the first Top ends with ys and cs, Top changes nothing there
def fixed(+links: Nat, +a: Nat, +s: U32, +n: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +o0: U32, +o1: U32, +w: A.Val, +ph: A.Val, +t: U32, +vs: Xs(), +bs: Mm.Buffers, +hn: {Nat.is_lt(n, 9n) == True{} : Bool}, +fi: A.Areas.fine(Y.Areas(links, a)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs), +al: V.All(Y.Words(n, o0, o1, w, ph), Y.Areas(links, a), s, bs),
  +ys: Xs(), +cs: Mm.Buffers, +r1: {T.Code(G.Top(), t, vs, bs) == Some{Me.St{ys, cs}} : End()}) -> {T.Code(G.Top(), t, ys, cs) == Some{Me.St{ys, cs}} : End()}:
  fixed.of(links, a, s, n, me, md, ag, fc, rp, sp, rd, o0, o1, w, ph, t, vs, bs, hn, fi, r, ha, al, ys, cs, r1, Tp.tops()(vs)(bs)(links)(a)(t)(s)(n)(me)(md)(ag)(fc)(rp)(sp)(rd)(o0)(o1)(w)(ph)(2)(0)(hn)(fi)(r)(ha)(al)(Sp.misses(Y.Words(n, o0, o1, w, ph), Y.Areas(links, a), s)))

# the phase is that of the last entry
def phase.of(+links: Nat, +a: Nat, +s: U32, +k: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +o0: U32, +o1: U32, +w: A.Val, +ph: A.Val, +t: U32, +vs: Xs(), +bs: Mm.Buffers, +hn: {Nat.is_lt(1n+k, 9n) == True{} : Bool}, +h8: Gc.Le(1n+k, 8n), +fi: A.Areas.fine(Y.Areas(links, a)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(s, 1n+k, me, md, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs), +al: V.All(Y.Words(1n+k, o0, o1, w, ph), Y.Areas(links, a), s, bs),
  +ys: Xs(), +cs: Mm.Buffers, +r1: {T.Code(G.Top(), t, vs, bs) == Some{Me.St{ys, cs}} : End()}, x: R.Ends(T.Code(G.Top(), t, vs, bs), Y.Topped(1n+k, me, md, ag, fc, rp, sp, rd, w, ph), vs, Y.Facts(s, 1n+k, me, md, ag, fc, rp, sp, rd), bs, Y.Areas(links, a), s, 2, 0)) -> Ag.Still(G.Group.slice(La.Phase.code()), t, ys, cs):
  match x:
    case Tuple{+es, Tuple{+go, Tuple{Tuple{_, Tuple{_, Tuple{_, +ac}}}, _}}}:
      +zs = L.Puts(V.Un(Ta.Us(1n+k, U32.is_eq(U32.from_nat(1n+k), Y.Less(1n+k, fc)), w, ph, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs)
      +e = {Equal.trans(End(), Some{Me.St{zs, es}}, T.Code(G.Top(), t, vs, bs), Some{Me.St{ys, cs}}, Equal.sym(End(), T.Code(G.Top(), t, vs, bs), Some{Me.St{zs, es}}, go), r1) : {Some{Me.St{zs, es}} == Some{Me.St{ys, cs}} : End()}}
      +e1 = {Equal.cong(End(), Xs(), m => vs.of(zs, m), Some{Me.St{zs, es}}, Some{Me.St{ys, cs}}, e) : {zs == ys : Xs()}}
      +e2 = {Equal.cong(End(), Mm.Buffers, m => bs.of(es, m), Some{Me.St{zs, es}}, Some{Me.St{ys, cs}}, e) : {es == cs : Mm.Buffers}}
      %e1 : Ag.Still(G.Group.slice(La.Phase.code()), t, _, cs)
      %e2 : Ag.Still(G.Group.slice(La.Phase.code()), t, zs, _)
      Tph.topped(k, links, a, s, me, md, ag, fc, rp, sp, rd, U32.from_nat(1n+k), Y.Keeps(me, md), w, ph, t, vs, es, h8, fi, r, ha, ac)

# LEMMA. When the first Top ends with ys and cs, Phase.code changes nothing there
def phase(+links: Nat, +a: Nat, +s: U32, +k: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +o0: U32, +o1: U32, +w: A.Val, +ph: A.Val, +t: U32, +vs: Xs(), +bs: Mm.Buffers, +hn: {Nat.is_lt(1n+k, 9n) == True{} : Bool}, +h8: Gc.Le(1n+k, 8n), +fi: A.Areas.fine(Y.Areas(links, a)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(s, 1n+k, me, md, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs), +al: V.All(Y.Words(1n+k, o0, o1, w, ph), Y.Areas(links, a), s, bs),
  +ys: Xs(), +cs: Mm.Buffers, +r1: {T.Code(G.Top(), t, vs, bs) == Some{Me.St{ys, cs}} : End()}) -> Ag.Still(G.Group.slice(La.Phase.code()), t, ys, cs):
  phase.of(links, a, s, k, me, md, ag, fc, rp, sp, rd, o0, o1, w, ph, t, vs, bs, hn, h8, fi, r, ha, al, ys, cs, r1, Tp.tops()(vs)(bs)(links)(a)(t)(s)(1n+k)(me)(md)(ag)(fc)(rp)(sp)(rd)(o0)(o1)(w)(ph)(2)(0)(hn)(fi)(r)(ha)(al)(Sp.misses(Y.Words(1n+k, o0, o1, w, ph), Y.Areas(links, a), s)))

# The words of a lane with one entry
# ----------------------------------

def Rs(+two: Nat, +b: Nat) -> A.Areas():
  Y.Areas(Ln.Halves(two), b)

# the space starts 960 words behind the watched frames
def base.bytes(+b: Nat) -> {Cd.Low8(Nat.add(960n, b)) == U32.add(Gr.U(Nat.mul(8n, b)), 7680) : U32}:
  %En.low8(Nat.add(960n, b)) : {_ == U32.add(Gr.U(Nat.mul(8n, b)), 7680) : U32}
  %Gr.nat(Nat.mul(8n, b), 7680n) : {S.Bytes(Nat.add(960n, b)) == _ : U32}
  Equal.cong(Nat, U32, z => Gr.U(z), Nat.mul(8n, Nat.add(960n, b)), Nat.add(Nat.mul(8n, b), 7680n), Li.lineq([b], Li.Ex.mul{8n, Li.Ex.add{Li.Ex.k{960n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{0n}}, Li.Ex.k{7680n}}, {==}))

def base.of(+n: Lr.Nums, +v: Mm.Buffers, +a: Nat, h: Ls.Has(n, Nt.Wd.adr{a}, v, 0, 27n)) -> {Me.Read(v, 0, 54) == Some{Cd.Low8(a)} : Maybe<&2, U32>}:
  (+lo, (_, ((_, (e, _)), (x, _)))) = h
  %Equal.trans(U32, lo, Lr.Number(n, Cd.Word32.k{Cd.Low8(a)}), Cd.Low8(a), e, Ex.number.k(n, Cd.Low8(a))) : {Me.Read(v, 0, 54) == Some{_} : Maybe<&2, U32>}
  x

# a word of 32 bits of the watched frames, from what the lane sees
def cell(+two: Nat, +l: Nat, +b: Nat, +i: Nat, +j: Nat, +q: U32, +u: Mm.Buffers, +cs: Mm.Buffers, +p: Nat, +fq: Wa.Fits16(p), +pg: Wa.Pages(u, p), +le: Gc.Le(1n+Nat.add(i, b), Q.times2(13n, p)), +vw: S.View.of(cs, l, two, u), +e: {Nat.add(Nat.double(b), j) == Nat.double(Nat.add(i, b)) : Nat}, +eq: {Gr.U(j) == q : U32}, +g: {A.Has(Rs(two, b), 2n, q) == True{} : Bool}) ->
  V.Holds(2n, q, Pw.Val(Me.Read(u, 1, Ls.At(Nat.add(i, b)))), Rs(two, b), Ln.Start(l, two), cs):
  (_, (_, (o, _))) = vw
  +k = Nat.add(i, b)
  +x = Pw.Val(Me.Read(u, 1, Ls.At(k)))
  +h = {Pw.read.some(u, 1, Ls.At(k), Td2.slot(u, k, p, fq, pg, le)) : {Me.Read(u, 1, Ls.At(k)) == Some{x} : Maybe<&2, U32>}}
  +at = {Equal.trans(U32, Ls.At(k), Gr.U(Nat.double(k)), U32.add(Gr.U(Nat.double(b)), q), Ls.at.u(k), (%e : {Gr.U(_) == U32.add(Gr.U(Nat.double(b)), q) : U32}; %eq : {Gr.U(Nat.add(Nat.double(b), j)) == U32.add(Gr.U(Nat.double(b)), _) : U32}; Gr.nat(Nat.double(b), j))) : {Ls.At(k) == U32.add(Gr.U(Nat.double(b)), q) : U32}}
  ((%at : {Me.Read(cs, 1, _) == Some{x} : Maybe<&2, U32>}; Sc.read.other(1, u, cs, Ls.At(k), x, o, h)), g)

def first.eq(+b: Nat) -> {Nat.add(Nat.double(b), 0n) == Nat.double(Nat.add(0n, b)) : Nat}:
  K.add.zero(Nat.double(b))

def next.eq(+b: Nat) -> {Nat.add(Nat.double(b), 2n) == Nat.double(Nat.add(1n, b)) : Nat}:
  Li.eq([b], [], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{2n}}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Unit{}, {==}, {==})

def last.eq(+b: Nat) -> {Nat.add(Nat.double(b), 1918n) == Nat.double(Nat.add(959n, b)) : Nat}:
  Li.eq([b], [], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1918n}}, Li.E.d{Li.E.a{Li.E.k{959n}, Li.E.v{0n}}}, Unit{}, {==}, {==})

def Seen(+u: Mm.Buffers, +b: Nat, +i: Nat) -> U32:
  Pw.Val(Me.Read(u, 1, Ls.At(Nat.add(i, b))))

def words(+two: Nat, +l: Nat, +b: Nat, +u: Mm.Buffers, +cs: Mm.Buffers, +p: Nat, +sm: Sw.Small(two), +fq: Wa.Fits16(p), +pg: Wa.Pages(u, p), +le: Td2.Long(b, p), +vw: S.View.of(cs, l, two, u), +h54: {Me.Read(u, 0, 54) == Some{Cd.Low8(Nat.add(960n, b))} : Maybe<&2, U32>}, +h65: S.Link.is(u, two, 65, 3)) ->
  V.All(Y.Words(1n, Seen(u, b, 0n), Seen(u, b, 959n), A.Num{Seen(u, b, 1n)}, A.Num{3}), Rs(two, b), Ln.Start(l, two), cs):
  +s = Ln.Start(l, two)
  +c0 = {Sc.read.zero(u, cs, s, Sl.Slice.size(two), 54, Cd.Low8(Nat.add(960n, b)), Ln.fits(two, sm), vw, h54) : {Me.Read(cs, 0, U32.add(s, 54)) == Some{Cd.Low8(Nat.add(960n, b))} : Maybe<&2, U32>}}
  (((%base.bytes(b) : {Me.Read(cs, 0, U32.add(s, 54)) == Some{_} : Maybe<&2, U32>}; c0), {==}),
    (cell(two, l, b, 0n, 0n, 0, u, cs, p, fq, pg, Td2.long.low(b, p, le), vw, first.eq(b), {==}, {==}), (cell(two, l, b, 959n, 1918n, 1918, u, cs, p, fq, pg, le, vw, last.eq(b), {==}, {==}),
      (cell(two, l, b, 1n, 2n, 2, u, cs, p, fq, pg, K.le.trans(2n+b, 960n+b, Q.times2(13n, p), Li.le([b], [], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, Unit{}, {==}), le), vw, next.eq(b), {==}, {==}), (To.at(cs, two, l, u, 65n, 65, 3, sm, vw, {==}, h65, {==}), Unit{})))))
