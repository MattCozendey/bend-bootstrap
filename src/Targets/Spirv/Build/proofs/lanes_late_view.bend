import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/slice_view.bend as Vw
import ../../Link/proofs/state.bend as Ls
import ./lanes_links.bend as Ln
import ./lanes_leave.bend as Lv
import ../../Machine/proofs/late_text.bend as X
import ../../Machine/proofs/late.bend as La
import ../../Machine/proofs/slice_zero.bend as Z
import ../../Machine/proofs/bulk_slide.bend as B
import ./lanes_adopt.bend as Da
import ./lanes_jumps.bend as J
import ./lanes_late.bend as Lt
import ./lanes_run_ends.bend as En

# A late result on what the lane sees
# ===================================
#
# Late.law of ./lanes_late.bend speaks of the code on the slice of a lane, and Before.lates.law of ./lanes_jumps.bend asks for the code itself on what the lane sees. The view of a lane is the slice of a lane 0 in it, and a slice at
# 0 is the code (../../Machine/proofs/slice_zero.bend).

def Vs() -> Data:
  List<&2, U32>

def words(n: Nat, +v: Mm.Buffers) -> Sc.Words.same(n, v, v, 0):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      ((%Equal.sym(U32, U32.add(0, Gr.U(p)), Gr.U(p), Gr.zero.l(Gr.U(p))) : {Me.Read(v, 0, Gr.U(p)) == Me.Read(v, 0, _) : Maybe<&2, U32>}; {==}), words(p, v))

# LEMMA: what a lane sees is its own view, as the slice of a lane 0
def own(+bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, h: S.View.of(bs, l, two, v)) -> S.View.of(v, 0n, two, v):
  (_, (e, _)) = h
  (words(Sl.Slice.size(two), v), (e, ({==}, ({==}, {==}))))

def kept(+vs: Vs(), +i: U32, +x: U32, +n: {U32.is_eq(G.Base(), i) == False{} : Bool}, h: S.Vars.has(vs, i, x)) -> S.Vars.has(Z.Z(vs), i, x):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, Z.Z(vs), i, 0), Me.At(U32, vs, i, 0), Some{x}, B.with.other(vs, G.Base(), i, 0, 0, n), h)

def facts(+vs: Vs(), +rs: Ar.Areas(), +a: U32, +fc: U32, +ready: U32, +own: U32, h: L.Has.all(V.Un(X.Facts(a, fc, ready, own), rs), vs)) -> L.Has.all(V.Un(X.Facts(0, fc, ready, own), rs), Z.Z(vs)):
  match h:
    case (hr, (hb, (hf, (hc, (hy, (hp, _)))))):
      (kept(vs, G.Rel(), Ar.Real(Ar.Wrd{1n, 0}, rs), {==}, hr), (Z.zero.is(vs, a, hb), (kept(vs, Ma.Fp(), Ar.Real(Ar.Hlf{4n}, rs), {==}, hf), (kept(vs, G.Fc(), fc, {==}, hc), (kept(vs, G.Ready(), ready, {==}, hy), (kept(vs, G.Phase(), own, {==}, hp), Unit{}))))))

def based(+vs: Vs(), +rs: Ar.Areas(), +a: U32, +fc: U32, +ready: U32, +own: U32, h: L.Has.all(V.Un(X.Facts(a, fc, ready, own), rs), vs)) -> Z.Has(vs, a):
  match h:
    case (_, (hb, _)):
      hb

# STATEMENT. As Late.law, for the code itself on the view v. a: where the slice of the lane starts. Z.Z(xs): the variables after it, but for this start, which stays
def View.law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+n: U32 -> @+id: Nat -> @+ba: Nat -> @+fp: Nat -> @+g: Nat -> @+kl: U32 -> @+kh: U32 -> @+gh: U32 -> @+hd: U32 -> @+e: U32 -> @+a: U32 -> @+fc: U32 -> @+ready: U32 -> @+own: U32 -> @+i: U32 -> @+j: U32 -> @+v: Mm.Buffers -> @+ws: Lv.Ones() -> @+f: Nat ->
    L.Yes(Nat.is_eq(List.length(&2, Lv.One, ws), 8n)) -> {Lt.At(ws, f) == Some{Lv.One{S.Bytes(g), gh, S.Bytes(id), 2}} : Maybe<&2, Lv.One>} -> X.None.late(Lt.Shape(ws), f, fc, ready, 0) -> {X.Is.late(X.Ent{Ar.Num{S.Bytes(id)}, 2}, fc, ready, U32.from_nat(f)) == True{} : Bool} -> Sw.Small(two) -> Ar.Areas.fine(X.Areas(Ln.Halves(two), id, ba, fp, g)) -> L.Room(vs) -> L.Has.all(V.Un(X.Facts(a, fc, ready, own), X.Areas(Ln.Halves(two), id, ba, fp, g)), vs) -> S.View.of(bs, l, two, v) -> Li.Le(Nat.add(Nat.double(fp), 4n), Sl.Slice.size(two)) -> S.Link.is(v, two, G.At.epoch(), e) -> S.Control.is(v, G.Reg.base(), U32.add(S.Bytes(ba), 7680)) -> Gc.And(S.Note.is(v, id, 4, kl), S.Note.is(v, id, 5, kh)) -> S.Note.is(v, g, 0, hd) -> Lv.Two.at(v, Nat.add(1n+f, ba), S.Bytes(g), gh) -> Hp.Ex(U32, x => Hp.Ex(U32, y => Hp.Ex(U32, z => Hp.Ex(U32, w => Da.Args.at(v, fp, x, y, z, w))))) -> Lv.Entries.at(ws, v, two, 0n) -> Lt.Other(two, 0n, id, ba, fp, g, U32.from_nat(f), i, j) ->
      Hp.Ex(Mm.Buffers, cs => Hp.Ex(List<&2, U32>, xs => Gc.And(J.Runs(G.Late(), vs, v, xs, cs), Gc.And(Gc.And({L.Puts(V.Un(X.Sets(U32.from_nat(f), Ar.Num{kl}, Ar.Num{kh}, Ar.Num{gh}, hd), X.Areas(Ln.Halves(two), id, ba, fp, g)), Z.Z(vs)) == Z.Z(xs) : Vs()}, Z.Has(xs, a)), Gc.And(Lt.Went(cs, two, 0n, fp, g, kl, kh, gh, e, ws), {Me.Read(cs, i, j) == Me.Read(v, i, j) : Maybe<&2, U32>})))))

def there(+vs: Vs(), +v: Mm.Buffers, +a: U32, +q: Vs(), +cs: Mm.Buffers, -W: Data, w: W, h: Z.Same(G.Late(), 0, vs, v, a, q, cs)) -> Hp.Ex(List<&2, U32>, xs => Gc.And(J.Runs(G.Late(), vs, v, xs, cs), Gc.And(Gc.And({q == Z.Z(xs) : Vs()}, Z.Has(xs, a)), W))):
  match h:
    case (+xs, (r, (e, b))):
      (xs, (r, ((e, b), w)))

def ended(+vs: List<&2, U32>, +two: Nat, +n: U32, +id: Nat, +ba: Nat, +fp: Nat, +g: Nat, +kl: U32, +kh: U32, +gh: U32, +hd: U32, +e: U32, +a: U32, +fc: U32, +ready: U32, +own: U32, +i: U32, +j: U32, +v: Mm.Buffers, +ws: Lv.Ones(), +f: Nat, +hb: Z.Has(vs, a), h: Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Late()), n, 0, 0, Z.Z(vs), v) == Some{Me.St{L.Puts(V.Un(X.Sets(U32.from_nat(f), Ar.Num{kl}, Ar.Num{kh}, Ar.Num{gh}, hd), X.Areas(Ln.Halves(two), id, ba, fp, g)), Z.Z(vs)), cs}} : Maybe<&2, Me.St>}, Gc.And(Lt.Went(cs, two, 0n, fp, g, kl, kh, gh, e, ws), {Me.Read(cs, i, j) == Me.Read(v, i, j) : Maybe<&2, U32>})))) ->
    Hp.Ex(Mm.Buffers, cs => Hp.Ex(List<&2, U32>, xs => Gc.And(J.Runs(G.Late(), vs, v, xs, cs), Gc.And(Gc.And({L.Puts(V.Un(X.Sets(U32.from_nat(f), Ar.Num{kl}, Ar.Num{kh}, Ar.Num{gh}, hd), X.Areas(Ln.Halves(two), id, ba, fp, g)), Z.Z(vs)) == Z.Z(xs) : Vs()}, Z.Has(xs, a)), Gc.And(Lt.Went(cs, two, 0n, fp, g, kl, kh, gh, e, ws), {Me.Read(cs, i, j) == Me.Read(v, i, j) : Maybe<&2, U32>}))))):
  match h:
    case (+cs, (+r, w)):
      (cs, there(vs, v, a, L.Puts(V.Un(X.Sets(U32.from_nat(f), Ar.Num{kl}, Ar.Num{kh}, Ar.Num{gh}, hd), X.Areas(Ln.Halves(two), id, ba, fp, g)), Z.Z(vs)), cs, Gc.And(Lt.Went(cs, two, 0n, fp, g, kl, kh, gh, e, ws), {Me.Read(cs, i, j) == Me.Read(v, i, j) : Maybe<&2, U32>}), w,
        Z.same(G.Late(), n, 0, vs, v, a, L.Puts(V.Un(X.Sets(U32.from_nat(f), Ar.Num{kl}, Ar.Num{kh}, Ar.Num{gh}, hd), X.Areas(Ln.Halves(two), id, ba, fp, g)), Z.Z(vs)), cs, hb, Z.late.free(), r)))

def late.view() -> View.law():
  +vs => +bs => +two => +l => +n => +id => +ba => +fp => +g => +kl => +kh => +gh => +hd => +e => +a => +fc => +ready => +own1 => +i => +j => +v => +ws => +f => +p0 => +p1 => +p2 => +p3 => +sm => +p4 => +p5 => +p6 => +p7 => +p8 => +p9 => +p10 => +p11 => +p12 => +p13 => +p14 => +p15 => +p16 =>
    ended(vs, two, n, id, ba, fp, g, kl, kh, gh, hd, e, a, fc, ready, own1, i, j, v, ws, f, based(vs, X.Areas(Ln.Halves(two), id, ba, fp, g), a, fc, ready, own1, p6), Lt.late()(Z.Z(vs))(v)(two)(0n)(n)(id)(ba)(fp)(g)(kl)(kh)(gh)(hd)(e)(fc)(ready)(own1)(i)(j)(v)(ws)(f)(p0)(p1)(p2)(p3)(sm)(p4)(L.room.puts([L.Known{G.Base(), 0}], vs, p5))(facts(vs, X.Areas(Ln.Halves(two), id, ba, fp, g), a, fc, ready, own1, p6))(own(bs, l, two, v, p7))(p8)(p9)(p10)(p11)(p12)(p13)(p14)(p15)(p16))
