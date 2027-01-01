# lanes: the turns that load the words of the call can begin
# ===========================================================
#
# Goes.law of lanes_home_goes.bend: Keep of lanes_loads.bend, from the turn with Back.go.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as As
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_holds.bend as H
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Code/impl.bend as Cd
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/group.bend as G
import ../../Machine/proofs/fetch.bend as Fe
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../tuning.bend as Tu
import ./lanes_boots_act.bend as Boa
import ./lanes_clean_code.bend as Cc
import ./lanes_ground.bend as Eg
import ./lanes_home.bend as Hm
import ./lanes_home_kept.bend as Hk
import ./lanes_loads.bend as Lo
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ../../Link/proofs/cells.bend as Cz
import ./lanes_words.bend as Lw
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/back_flat_text.bend as Hf
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as Sx
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/back_text.bend as Y
import ./lanes_links.bend as Ln
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_places.bend as Mp
import ./lanes_home_turn.bend as H2
import ./lanes_home_turn_proof.bend as Hq
import ./lanes_home_goes.bend as Go
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../Machine/proofs/spares.bend as Sp
import ../../Machine/proofs/back_flat.bend as Bf
import ../../Machine/proofs/operand.bend as O
import ./lanes_home_arrays.bend as Aw
import ./lanes_home_cells.bend as Ce
import ./lanes_home_frame.bend as Fw
import ./lanes_home_heap.bend as Hh
import ./lanes_home_regs.bend as Rg
import ./lanes_home_state.bend as St2
import ./lanes_home_view.bend as Vw
import ./lanes_loads_proof.bend as Lp
import ../../Machine/proofs/slot_view.bend as Sw
import ../../../../Compiler/Native/proofs/view.bend as Vi

def Ws() -> Data:
  List<&2, Nt.Wd>

# The words of the call
# ---------------------

def sub(j: Nat, +kk: Nat, +x: Nat, +nn: Lr.Nums, +m: H.Mem(), +o0: Nat, +v: Mm.Buffers, +lt: Gc.Le(Nat.add(j, x), kk), +h: Ls.Words(Hp.Mem.words(kk, m, o0), nn, v, 1, o0)) -> Ls.Words(Hp.Mem.words(j, m, Nat.add(x, o0)), nn, v, 1, Nat.add(x, o0)):
  match j:
    case 0n:
      Unit{}
    case 1n+(+i):
      (Lp.word.if(kk, x, nn, m, o0, v, h, K.le.trans(1n+x, 1n+Nat.add(i, x), kk, K.le.right(i, x), lt)), sub(i, kk, 1n+x, nn, m, o0, v, (%Equal.sym(Nat, Nat.add(i, 1n+x), 1n+Nat.add(i, x), K.add.succ(i, x)) : Gc.Le(_, kk); lt), h))

def less(+j: Nat, +x: Nat, +o0: Nat, +kk: Nat, h: Gc.Le(Nat.add(j, Nat.add(x, o0)), Nat.add(kk, o0))) -> Gc.Le(Nat.add(j, x), kk):
  Li.lin([j, x, o0, kk], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{3n}, {==}, (h, {==}))

def from.old(+a: Nat, +oa: Gc.Le(Hh.Old(), a)) -> {Nat.add(Nat.sub(a, Hh.Old()), Hh.Old()) == a : Nat}:
  Hh.span(a, oa)

def call.at(+j: Nat, +nn: Lr.Nums, +b: Nat, +a: Nat, +m: H.Mem(), +v: Mm.Buffers, +l: Gc.Le(Hh.Old(), b), +oa: Gc.Le(Hh.Old(), a), +ja: Gc.Le(Nat.add(j, a), b), +h: Ls.Words(Hp.Mem.words(Eg.Below(Hh.Y(), b), m, Hh.Old()), nn, v, 1, Hh.Old())) -> Ls.Words(Hp.Mem.words(j, m, a), nn, v, 1, a):
  +x = {Nat.sub(a, Hh.Old()) : Nat}
  %from.old(a, oa) : Ls.Words(Hp.Mem.words(j, m, _), nn, v, 1, _)
  sub(j, Eg.Below(Hh.Y(), b), x, nn, m, Hh.Old(), v, less(j, x, Hh.Old(), Eg.Below(Hh.Y(), b), (%Equal.sym(Nat, Nat.add(x, Hh.Old()), a, from.old(a, oa)) : Gc.Le(Nat.add(j, _), Nat.add(Eg.Below(Hh.Y(), b), Hh.Old())); %Equal.sym(Nat, Nat.add(Eg.Below(Hh.Y(), b), Hh.Old()), b, Hh.span(b, l)) : Gc.Le(Nat.add(j, a), _); ja)), h)

def one(+ds: Mm.Buffers, +two: Nat, h: Sc.Shared.same(Vw.View(ds, two), ds)) -> {Mm.Buffers.at(Vw.View(ds, two), 1) == Mm.Buffers.at(ds, 1) : Maybe<&2, Mm.Buffer>}:
  match h:
    case (a, _):
      a

def two.same(+ds: Mm.Buffers, +two: Nat, h: Sc.Shared.same(Vw.View(ds, two), ds)) -> {Mm.Buffers.at(Vw.View(ds, two), 2) == Mm.Buffers.at(ds, 2) : Maybe<&2, Mm.Buffer>}:
  match h:
    case (_, (a, _)):
      a

def three(+ds: Mm.Buffers, +two: Nat, h: Sc.Shared.same(Vw.View(ds, two), ds)) -> {Mm.Buffers.at(Vw.View(ds, two), 3) == Mm.Buffers.at(ds, 3) : Maybe<&2, Mm.Buffer>}:
  match h:
    case (_, (_, a)):
      a

# LEMMA call: the words of the call, in the view
def call(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +ms: Lw.Marks(), +b: Nat, +a: Nat, +ar: U32, +m: H.Mem(), +f: Nt.Wd, +lg: Hk.Long(two, ds), +en: {nn == Lw.Marked(nn, ms) : Lr.Nums}, +l: Gc.Le(Hh.Old(), b), +oa: Gc.Le(Hh.Old(), a), +ja: Gc.Le(Nat.add(U32.to_nat(ar), a), b),
  +h: Lw.Words(Hp.Mem.words(Eg.Below(Hh.Y(), b), m, Hh.Old()), nn, ms, ds, 1, Hh.Old())) -> Ls.Words(Lo.Words(Hh.Mem(f, b, m), a, ar), nn, Vw.View(ds, two), 1, a):
  %Equal.sym(Ws(), Lo.Words(Hh.Mem(f, b, m), a, ar), Lo.Words(m, a, ar), Hh.part(U32.to_nat(ar), f, b, m, a, l, oa, ja)) : Ls.Words(_, nn, Vw.View(ds, two), 1, a)
  Vw.words(Lo.Words(m, a, ar), nn, ds, Vw.View(ds, two), 1, a, one(ds, two, Vw.shared(ds, two, lg)), (%Equal.sym(Lr.Nums, nn, Lw.Marked(nn, ms), en) : Ls.Words(Lo.Words(m, a, ar), _, ds, 1, a); call.at(U32.to_nat(ar), Lw.Marked(nn, ms), b, a, m, ds, l, oa, ja, h)))

# The rest
# --------

def size.v(+ds: Mm.Buffers, +two: Nat, +b: U32, +x: U32, +e: {Mm.Buffers.at(Vw.View(ds, two), b) == Mm.Buffers.at(ds, b) : Maybe<&2, Mm.Buffer>}, h: {W.Size(ds, b) == Some{x} : Maybe<&2, U32>}) -> {W.Size(Vw.View(ds, two), b) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, W.Size(Vw.View(ds, two), b), W.Size(ds, b), Some{x}, Bf.size.at(ds, Vw.View(ds, two), b, e), h)

def counts(+w: Bool, +ds: Mm.Buffers, +two: Nat, +b: U32, +i: Nat, +p: Nat, +lg: Hk.Long(two, ds), +e: {Mm.Buffers.at(Vw.View(ds, two), b) == Mm.Buffers.at(ds, b) : Maybe<&2, Mm.Buffer>}, +l1: Gc.Le(1n+i, 64n), +l2: Gc.Le(2n+i, 64n), x: Ls.Counts(w, ds, b, i, p)) -> Ls.Counts(w, Vw.View(ds, two), b, i, p):
  match x:
    case (+q, (a, (b0, (c, (d1, d2))))):
      (q, (a, (b0, (size.v(ds, two, b, U32.mul(U32.from_nat(q), 16384), e, c), (Vw.slot(ds, two, i, Ls.Shown(w, p), 0, Vw.in.small(two, i, l1), lg, d1), Vw.slot(ds, two, 1n+i, Ls.Shown(w, q), 0, Vw.in.small(two, 1n+i, l2), lg, d2))))))

def arrays.v(+ds: Mm.Buffers, +two: Nat, +nn: Lr.Nums, +f: Nt.Wd, +lg: Hk.Long(two, ds), x: Gc.And(Ls.Arrays(f, nn, ds), S.Arrays.zero(ds, f))) -> Gc.And(Ls.Arrays(f, nn, Vw.View(ds, two)), S.Arrays.zero(Vw.View(ds, two), f)):
  match x:
    case ((w, c), zs):
      ((Vw.words(Nt.Flat.ws(f), nn, ds, Vw.View(ds, two), 2, 0n, two.same(ds, two, Vw.shared(ds, two, lg)), w), counts(Lr.Nums.has_host(nn), ds, two, 2, 18n, Nt.Flat.pages(f), lg, two.same(ds, two, Vw.shared(ds, two, lg)), {==}, {==}, c)), Cz.flat.zero.move(ds, Vw.View(ds, two), Vi.Wds.length(Nt.Flat.ws(f)), two.same(ds, two, Vw.shared(ds, two, lg)), zs))

def ground(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +tp: Nat, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), +lg: Hk.Long(two, ds), x: N.Ground.frame(0n, nn, tp, bs)) -> N.Ground.frame(0n, nn, tp, Vw.View(ds, two)):
  match x:
    case (+t, (+bank, (pl, (a, b)))):
      (t, (bank, (pl, (Vw.ctl(ds, two, 64n, U32.add(t, 33), {==}, lg, Rg.ctl.on(flat, vs, bs, two, n, tb, k, z, le, 64, cs, ds, U32.add(t, 33), {==}, {==}, {==}, h, r, a)), Vw.ctl(ds, two, 65n, Gr.U(Fr.Fp(0n, tp, bank)), {==}, lg, Rg.ctl.on(flat, vs, bs, two, n, tb, k, z, le, 65, cs, ds, Gr.U(Fr.Fp(0n, tp, bank)), {==}, {==}, {==}, h, r, b))))))

# a word of the code
def code(+bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +lg: Hk.Long(two, ds), +i: U32, +x: U32, +e3: {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}, h: {Me.Read(bs, 3, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(Vw.View(ds, two), 3, i) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(Vw.View(ds, two), 3, i), Me.Read(bs, 3, i), Some{x}, Sp.reads(Vw.View(ds, two), bs, 3, i, Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Vw.View(ds, two), 3), Mm.Buffers.at(ds, 3), Mm.Buffers.at(bs, 3), three(ds, two, Vw.shared(ds, two, lg)), e3)), h)

def ends(+tp: Nat, +two: Nat, +e2: {two == Nat.double(tp) : Nat}) -> Gc.Le(Nat.double(Fr.Frame.end(tp)), Sl.Slice.size(two)):
  %e2 : Gc.Le(Nat.double(Nat.add(64n, Nat.mul(16n, _))), Sl.Slice.size(two))
  %Li.twice(Nat.add(64n, Nat.mul(16n, two))) : Gc.Le(_, Sl.Slice.size(two))
  Li.lin([two], [], Li.Ex.add{Li.Ex.add{Li.Ex.k{64n}, Li.Ex.mul{16n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{64n}, Li.Ex.mul{16n, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, {==}, {==})

def room.of(+bs: Mm.Buffers, +ds: Mm.Buffers, +tp: Nat, +two: Nat, +lg: Hk.Long(two, ds), +e2: {two == Nat.double(tp) : Nat}, +e3: {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}, x: Fr.Room(bs, tp), sm: Sw.Small(two), vw: S.View.of(ds, 0n, two, Vw.View(ds, two))) -> Fr.Room(Vw.View(ds, two), tp):
  match x sm vw:
    case Tuple{_, w} Tuple{_, f3} Tuple{_, Tuple{sz, _}}:
      ((Sl.Slice.size(two), (sz, (f3, ends(tp, two, e2)))), code(bs, ds, two, lg, 4, U32.from_nat(Nat.double(tp)), e3, w))

# LEMMA keep
def keep(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nn: Lr.Nums, +ms: Lw.Marks(), +tp: Nat, +b: Nat, +m: H.Mem(), +f: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e: Nat, +next: Nt.Wd, +olds: H.Spots(), +a: Nat, +fw: U32, +ar: U32, +p: Nat, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), +lg: Hk.Long(two, ds), +e2: {two == Nat.double(tp) : Nat}, +e3: {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}, hz: Go.Zeros(Go.Highs(), bs),
  rm: Fr.Room(bs, tp), +k0: S.Link.is(bs, two, G.At.back(), S.Bytes(a)), +k1: S.Link.is(bs, two, U32.inc(G.At.back()), fw), fe: Fe.At(bs, 3, fw, ar), wds: Ls.Words(Lo.Words(Hh.Mem(f, b, m), a, ar), nn, Vw.View(ds, two), 1, a), sp: S.Space.at(nn, ds, Hm.Space(Hh.Y(), from, to, top, full, e, next, olds)), gf: N.Ground.frame(0n, nn, tp, bs), aw: Gc.And(Ls.Arrays(f, nn, ds), S.Arrays.zero(ds, f)),
  ct: Ls.Counts(True{}, ds, 1, 16n, p), ee: {e == Nat.mul(p, N.Page.words()) : Nat}, mem: Lw.Words(Hh.Mem(f, b, m), nn, ms, ds, 1, 0n)) -> Lo.Keep(nn, ms, Hh.Mem(f, b, m), Hm.Space(Hh.Y(), from, to, top, full, e, next, olds), tp, a, fw, 1920, ar, Vw.View(ds, two)):
  match hz:
    case (+z1, (+z5, (+z17, (+z19, (+z21, (+z25, (+z41, (+z43, (+z45, (+z51, (+z55, (+z57, _)))))))))))):
      (room.of(bs, ds, tp, two, lg, e2, e3, rm, Hk.small(two, ds, lg), Vw.view(ds, two, lg)), ((Vw.ctl(ds, two, 0n, 0, {==}, lg, Hk.got(bs, two, z, ds, 0n, 0, A.Num{0}, {==}, al)), (Vw.ctl(ds, two, 1n, 0, {==}, lg, Rg.ctl.on(flat, vs, bs, two, n, tb, k, z, le, 1, cs, ds, 0, {==}, {==}, {==}, h, r, z1)), Vw.ctl(ds, two, 5n, 0, {==}, lg, Rg.ctl.on(flat, vs, bs, two, n, tb, k, z, le, 5, cs, ds, 0, {==}, {==}, {==}, h, r, z5)))), (Fw.first(flat, vs, bs, two, n, tb, k, z, le, cs, ds, tp, a, e2, lg, al, k0), (Fw.second(flat, vs, bs, two, n, tb, k, z, le, cs, ds, tp, fw, e2, lg, al, k1),
        (code(bs, ds, two, lg, fw, ar, e3, fe), (wds, (Vw.space(ds, two, nn, lg, Hm.Space(Hh.Y(), from, to, top, full, e, next, olds), sp), ((Vw.ctl(ds, two, 57n, 0, {==}, lg, Rg.ctl.on(flat, vs, bs, two, n, tb, k, z, le, 57, cs, ds, 0, {==}, {==}, {==}, h, r, z57)), Vw.has(ds, two, nn, Nt.Wd.adr{Rt.Layout.old(Hh.Y())}, 28n, {==}, lg, Mp.has(nn, Rt.Layout.old(Hh.Y()), ds, 28n, Rg.old.near(), Rg.same.on(ds, 56, G.Old.bytes(), S.Bytes(Rt.Layout.old(Hh.Y())), Rg.old.bytes(), Hk.got(bs, two, z, ds, 0n, 56, A.Num{G.Old.bytes()}, {==}, al)), Rg.ctl.on(flat, vs, bs, two, n, tb, k, z, le, 57, cs, ds, 0, {==}, {==}, {==}, h, r, z57)))), (ground(flat, vs, bs, two, n, tb, k, z, le, cs, ds, nn, tp, h, r, al, lg, gf),
          ((arrays.v(ds, two, nn, f, lg, aw), (p, (ee, counts(True{}, ds, two, 1, 16n, p, lg, one(ds, two, Vw.shared(ds, two, lg)), {==}, {==}, ct)))), Vw.words(Hh.Mem(f, b, m), Lw.Marked(nn, ms), ds, Vw.View(ds, two), 1, 0n, one(ds, two, Vw.shared(ds, two, lg)), mem)))))))))))
