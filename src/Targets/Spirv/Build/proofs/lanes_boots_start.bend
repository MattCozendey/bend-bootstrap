# The first lane from the start of a dispatch to its first turn, on all buffers
# ===========================================================================
#
# ./lanes_boots_begin.bend with all words that the start reads in one place, and what is there after it: these are the words that ./lanes_boots.bend speaks of.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32.bend as U3
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/first_start.bend as Fs
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/decides.bend as Dc
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/boots_given.bend as Bg
import ../../Machine/proofs/boots_hears.bend as Bh
import ../../Machine/proofs/owner_start_text.bend as Yo
import ../../Machine/proofs/idle_loop.bend as Il
import ../../Machine/proofs/idle_end.bend as Ie
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_links.bend as Ln
import ./lanes_idle_run.bend as Ru
import ./lanes_boots_words.bend as Bw
import ./lanes_boots_decide.bend as De
import ./lanes_boots_begin.bend as Bg2
import ./lanes_boots_pass.bend as Bp
import ./lanes_epoch.bend as Le
import ./lanes_idle_apart.bend as Ap
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/spares.bend as Sp

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def RS(+two: Nat) -> A.Areas():
  Y.Areas(two)

# What the start reads
# --------------------

# THE WORDS. se, rd: the words for frames that were seen and are ready. cl: the class. f: the word of the freed pages. r0, ..: the eight places of the free lists. k, hr, al, tw, sh: what the lane asked for, and what the host says. sa: the
# start of the frames. wb, ep: its board and its epoch. x, o: the first word of the arrays, and the spare word of the memory
type Vals is Data:
  Vals{se: U32, rd: U32, cl: U32, f: U32, r0: U32, p0: U32, r1: U32, p1: U32, r2: U32, p2: U32, r3: U32, p3: U32, r4: U32, p4: U32, r5: U32, p5: U32, r6: U32, p6: U32, r7: U32, p7: U32, k: Yo.Ask, hr: U32, al: U32, tw: U32, sh: U32, sa: U32, wb: U32, ep: U32, x: U32, o: U32}

def Given(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, v: Vals, +bs: Mm.Buffers) -> Data:
  match v:
    case Vals{+se, +rd, +cl, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +k, +hr, +al, +tw, +sh, +sa, +wb, +ep, +x, +o}:
      K.P2(V.All(De.Words(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), RS(two), 0, bs), K.P2(V.All([V.Cell{1n, G.At.echo(), A.Num{0}}], RS(two), 0, bs), K.P2(V.All(Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), RS(two), 0, bs), K.P2(V.All(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, RS(two), 0, bs), K.P2(V.All(Bg2.Brd(b, wb, ep), RS(two), 0, bs),
        K.P2(Either<&2, &2, {Bg.Same(wb, ep) == False{} : Bool}, {U32.and(wb, 29) == 0 : U32}>, K.P2({Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>},
          Either<&2, &2, {sa == 0 : U32}, K.P2({U32.is_ne(sa, 0) == True{} : Bool}, K.P2({Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}, V.All(To.Words(0n, 0, o, A.Num{0}, A.Num{0}), Bw.Tops(two), 0, bs)))>)))))))

# Another word
# ------------

# the word j of the buffer i is none that the answer of the host changes
def Place(+two: Nat, +i: U32, +j: U32) -> Data:
  Either<&2, &2, (Sigma<&2, &2, Nat, n => K.P2({0 == i : U32}, K.P2({Gr.U(n) == j : U32}, K.P2(Bw.Fits(n), Bw.Quiet(two, n))))>), {U32.is_eq(i, 0) == False{} : Bool}>

# and none that Top writes, or the place of the frames
def Top.place(+two: Nat, +i: U32, +j: U32) -> Data:
  Either<&2, &2, (Sigma<&2, &2, Nat, n => K.P2({0 == i : U32}, K.P2({Gr.U(n) == j : U32}, K.P2(Bw.Fits(n), {Nat.is_eq(n, 54n) == False{} : Bool})))>),
    Either<&2, &2, K.P2({1 == i : U32}, K.P2({U32.is_eq(j, 128) == False{} : Bool}, {U32.is_eq(j, 2046) == False{} : Bool})), K.P2({U32.is_eq(i, 0) == False{} : Bool}, {U32.is_eq(i, 1) == False{} : Bool})>>

def heard.miss(+two: Nat, +i: U32, +j: U32, +hr: U32, +al: U32, +tw: U32, +ak: U32, +sh: U32, +fs: Bw.Fits(Sl.Slice.size(two)), h: Place(two, i, j)) -> R.Miss(Bh.Words(hr, al, tw, ak, sh), RS(two), 0, i, j):
  match h:
    case Inl{Tuple{+n, Tuple{+e, Tuple{+g, Tuple{+fj, +qu}}}}}:
      %e : R.Miss(Bh.Words(hr, al, tw, ak, sh), RS(two), 0, _, j)
      %g : R.Miss(Bh.Words(hr, al, tw, ak, sh), RS(two), 0, 0, _)
      Bw.hears(two, n, hr, al, tw, ak, sh, fs, fj, qu)
    case Inr{+o}:
      Bw.hears.far(two, i, j, hr, al, tw, ak, sh, o)

def top.miss(+two: Nat, +i: U32, +j: U32, +o: U32, +fs: Bw.Fits(Sl.Slice.size(two)), h: Top.place(two, i, j)) -> R.Miss(To.Words(0n, 0, o, A.Num{0}, A.Num{0}), Bw.Tops(two), 0, i, j):
  match h:
    case Inl{Tuple{+n, Tuple{+e, Tuple{+g, Tuple{+fj, +ne}}}}}:
      %e : R.Miss(To.Words(0n, 0, o, A.Num{0}, A.Num{0}), Bw.Tops(two), 0, _, j)
      %g : R.Miss(To.Words(0n, 0, o, A.Num{0}, A.Num{0}), Bw.Tops(two), 0, 0, _)
      Bw.tops(two, n, o, fs, fj, ne)
    case Inr{Inl{Tuple{+e, Tuple{+n1, +n2}}}}:
      %e : R.Miss(To.Words(0n, 0, o, A.Num{0}, A.Num{0}), Bw.Tops(two), 0, _, j)
      Bw.tops.memory(two, j, o, n1, n2)
    case Inr{Inr{Tuple{+n0, +n1}}}:
      Bw.tops.far(two, i, j, o, n0, n1)

# What is there after it
# ----------------------

def First(+vs: Vs(), +bs: Mm.Buffers) -> Mst():
  Me.St.then(T.Code(G.Group.start(), 0, vs, bs), ws => cs => Me.Code.run(Re.Loop(), 0, 0, 0, ws, cs))

def Begins(+m: Nat, +vs: Vs(), +bs: Mm.Buffers) -> Mst():
  Me.St.then(T.Code(G.Group.start(), 0, vs, bs), ws => cs => Bp.Loop(m, ws, cs))

# the word i of control: as it was, for a reason, or what the host said in the word 4, when that was asked for
def Pages(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +i: U32, -why: Data, -ask: Data) -> Data:
  Either<&2, &2, K.P2({Me.Read(bs, 0, i) == Me.Read(ds, 0, i) : Maybe<&2, U32>}, why), K.P2(ask, Sigma<&2, &2, U32, y => K.P2(S.Control.is(bs, 4, y), S.Control.is(ds, i, y))>)>

# why the word 34 is as it was: the lane did not ask for more memory for itself, or the answer is no more than it says
def Memory.stays(+two: Nat, +bs: Mm.Buffers) -> Data:
  Either<&2, &2, Sigma<&2, &2, U32, x => K.P2(S.Link.is(bs, two, G.At.short(), x), {U32.is_eq(x, 2) == False{} : Bool})>, Sigma<&2, &2, U32, x => Sigma<&2, &2, U32, y => K.P2(S.Control.is(bs, 34, x), K.P2(S.Control.is(bs, 4, y), {U32.is_lt(x, y) == False{} : Bool}))>>>

def Said(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  K.P2({Me.Read(bs, 0, 4) == Me.Read(ds, 0, 4) : Maybe<&2, U32>}, K.P2(Pages(two, bs, ds, 34, Memory.stays(two, bs), Either<&2, &2, S.Link.is(bs, two, G.At.asks(), 1), S.Link.is(bs, two, G.At.short(), 2)>), K.P2(Pages(two, bs, ds, 38, Unit, S.Link.is(bs, two, G.At.asks(), 2)),
    K.P2(S.Link.is(ds, two, G.At.asks(), 0), Sigma<&2, &2, U32, s2 => K.P2(S.Link.is(ds, two, G.At.short(), s2), {U32.is_eq(s2, 2) == False{} : Bool})>))))

# the lane has no registers yet, or its frames begin at 8192: then the lists of the watched frames are empty, and the spare word is that of the mode
def Watched(+q: Bool, +bs: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  Either<&2, &2, S.Control.is(bs, G.Reg.start(), 0), K.P2(K.P2(S.Control.is(bs, 54, 8192), S.Control.is(ds, 54, 8192)), K.P2({Me.Read(ds, 1, 128) == Some{0} : Maybe<&2, U32>}, {Me.Read(ds, 1, 2046) == Some{To.Keeps(0, De.Md(q))} : Maybe<&2, U32>}))>

# lv: in the mode new it looks for frames once there are registers. wa: the frame that it watches, or none
def Late(+q: Bool, +lv: U32, +wa: U32) -> Data:
  K.P2(Either<&2, &2, {lv == 0 : U32}, K.P2({q == True{} : Bool}, {lv == 2 : U32})>, Either<&2, &2, {wa == 0 : U32}, {wa == 4294967295 : U32}>)

# where there are registers, Top ran. bs: the words before the start
def Lefts(+two: Nat, +bs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers) -> Data:
  Either<&2, &2, S.Control.is(bs, G.Reg.start(), 0), Sigma<&2, &2, U32, cl => K.P2({Me.Read(bs, 0, A.Addr(RS(two), 0, 1n, G.At.class())) == Some{cl} : Maybe<&2, U32>}, De.Left(two, cl, ws, ds))>>

def lefts(+two: Nat, +sa: U32, +cl: U32, +bs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +hs: S.Control.is(bs, G.Reg.start(), sa), +hc: {Me.Read(bs, 0, A.Addr(RS(two), 0, 1n, G.At.class())) == Some{cl} : Maybe<&2, U32>}, h: Either<&2, &2, {sa == 0 : U32}, De.Left(two, cl, ws, ds)>) -> Lefts(two, bs, ws, ds):
  match h:
    case Inl{+e}:
      Inl{(%e : S.Control.is(bs, G.Reg.start(), _); hs)}
    case Inr{+h}:
      Inr{(cl, (hc, h))}

# WHAT THE START GIVES. i, j: a word that is as it was
def Out(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +vs: Vs(), +bs: Mm.Buffers, +i: U32, +j: U32) -> Data:
  Sigma<&2, &2, Vs(), ws => Sigma<&2, &2, Mm.Buffers, ds => Sigma<&2, &2, U32, sf => Sigma<&2, &2, U32, rf => Sigma<&2, &2, U32, lv => Sigma<&2, &2, U32, wa =>
    K.P2({First(vs, bs) == Some{Me.St{ws, ds}} : Mst()}, K.P2(L.Room(ws), K.P2(L.Has.all(V.Un(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), RS(two)), ws), K.P2(Late(q, lv, wa), K.P2(Watched(q, bs, ds), K.P2(Said(two, bs, ds), K.P2(C.Kept(bs, ds, i, j), K.P2(K.P2({Mm.Buffers.at(ds, 2) == Mm.Buffers.at(bs, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}), Lefts(two, bs, ws, ds)))))))))>>>>>>

def first.is(+vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ws: Vs(), +ds: Mm.Buffers, +e: {T.Code(G.Group.start(), 0, vs, bs) == Some{Me.St{us, bs}} : Mst()}, +g: {Me.Code.run(Re.Loop(), 0, 0, 0, us, bs) == Some{Me.St{ws, ds}} : Mst()}) -> {First(vs, bs) == Some{Me.St{ws, ds}} : Mst()}:
  %Equal.sym(Mst(), T.Code(G.Group.start(), 0, vs, bs), Some{Me.St{us, bs}}, e) : {Me.St.then(_, ws => cs => Me.Code.run(Re.Loop(), 0, 0, 0, ws, cs)) == Some{Me.St{ws, ds}} : Mst()}
  g

# a known word of the first slice that stays. Its place is Off of ./lanes_idle_apart.bend
def cell(+two: Nat, +r: Nat, +q: U32, +x: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +hr: {Nat.is_lt(r, 2n) == True{} : Bool}, k: C.Kept(cs, ds, 0, Gr.U(Ap.Off(two, r, q))), h: V.Holds(r, q, x, RS(two), 0, cs)) -> V.Holds(r, q, x, RS(two), 0, ds):
  match k h:
    case Tuple{+k1, _} Tuple{+e, +g}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(ds, A.Buf(RS(two), r), A.Addr(RS(two), 0, r, q)), Me.Read(cs, A.Buf(RS(two), r), A.Addr(RS(two), 0, r, q)), Some{x},
        (%Equal.sym(U32, A.Addr(RS(two), 0, r, q), Gr.U(Ap.Off(two, r, q)), Ap.at(two, 0n, r, q, hr)) : {Me.Read(ds, A.Buf(RS(two), r), _) == Me.Read(cs, A.Buf(RS(two), r), _) : Maybe<&2, U32>};
          (%Equal.sym(U32, A.Buf(RS(two), r), 0, Ap.buf(two, r, hr)) : {Me.Read(ds, _, Gr.U(Ap.Off(two, r, q))) == Me.Read(cs, _, Gr.U(Ap.Off(two, r, q))) : Maybe<&2, U32>}; k1)), e), g)

def link.back(+two: Nat, +q: U32, +x: U32, +cs: Mm.Buffers, h: V.Holds(1n, q, x, RS(two), 0, cs)) -> S.Link.is(cs, two, q, x):
  Le.root.back(cs, two, Y.Halves(two), q, x, Ln.halves(two), h)

def reg.of(+two: Nat, +q: U32, +x: U32, +cs: Mm.Buffers, h: V.Holds(0n, q, x, RS(two), 0, cs)) -> S.Control.is(cs, q, x):
  match h:
    case Tuple{+e, _}:
      %Gr.zero.l(q) : {Me.Read(cs, 0, _) == Some{x} : Maybe<&2, U32>}
      %Gr.zero.l(U32.add(0, q)) : {Me.Read(cs, 0, _) == Some{x} : Maybe<&2, U32>}
      e

def no.regs(+sa: U32, +bs: Mm.Buffers, +n: {U32.is_ne(sa, 0) == True{} : Bool}, +a: S.Control.is(bs, G.Reg.start(), sa), +z: S.Control.is(bs, G.Reg.start(), 0)) -> Empty:
  +e = K.some.inj(U32, sa, 0, Equal.trans(Maybe<&2, U32>, Some{sa}, Me.Read(bs, 0, G.Reg.start()), Some{0}, Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, G.Reg.start()), Some{sa}, a), z))
  K.ff(Empty, (%e : {U32.is_ne(_, 0) == True{} : Bool}; n))

# the words that Top reads and writes, for the word j of the buffer i
def mem.at(+two: Nat, +sa: U32, +x: U32, +o: U32, +bs: Mm.Buffers, +i: U32, +j: U32, +sm: Sw.Small(two), +fs: Bw.Fits(Sl.Slice.size(two)), +hs: S.Control.is(bs, G.Reg.start(), sa),
  t: Either<&2, &2, S.Control.is(bs, G.Reg.start(), 0), Top.place(two, i, j)>, h: Either<&2, &2, {sa == 0 : U32}, K.P2({U32.is_ne(sa, 0) == True{} : Bool}, K.P2({Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}, V.All(To.Words(0n, 0, o, A.Num{0}, A.Num{0}), Bw.Tops(two), 0, bs)))>) -> De.Memory(two, sa, x, o, bs, i, j):
  match t h:
    case _ Inl{+e}:
      Inl{e}
    case Inl{+z} Inr{Tuple{+n, Tuple{+hx, +a}}}:
      Empty.absurd(De.Memory(two, sa, x, o, bs, i, j), no.regs(sa, bs, n, hs, z))
    case Inr{+p} Inr{Tuple{+n, Tuple{+hx, +a}}}:
      Inr{(n, (hx, (Bw.tops.fine(two, sm), (a, top.miss(two, i, j, o, fs, p)))))}

# The proof
# ---------

def start.reg(+two: Nat, +sa: U32, +bs: Mm.Buffers, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, h: V.All(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, RS(two), 0, bs)) -> S.Control.is(bs, G.Reg.start(), sa):
  match h:
    case Tuple{+a, _}:
      reg.of(two, G.Reg.start(), sa, bs, a)

def to.ds(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +se: U32, +rd: U32, +cl: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +f: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +us: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Yo.Ask, +hr: U32, +al: U32, +tw: U32, +sh: U32, +sa: U32, +wb: U32, +ep: U32, +x: U32, +o: U32, +ws: Vs(), +ds: Mm.Buffers, +n: Nat, +fi: A.Areas.fine(RS(two)), +ru: L.Room(us), +hb: L.Has.all(V.Un(De.Began(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), RS(two)), us), +aw: V.All(Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), RS(two), 0, bs),
  +ce: V.All(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, RS(two), 0, bs), +cq: V.All(Bg2.Brd(b, wb, ep), RS(two), 0, bs), +oq: Either<&2, &2, {Bg.Same(wb, ep) == False{} : Bool}, {U32.and(wb, 29) == 0 : U32}>, +fs: Bw.Fits(Sl.Slice.size(two)), +hf: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}, +sm: Sw.Small(two),
  +run: {T.Code(G.Owner.start(), 0, L.Puts(V.Un(De.Met.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), RS(two)), us), bs) == Some{Me.St{L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), RS(two)), us), cs}} : Mst()}, +e: {T.Code(Dt.Rest(), 0, L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), RS(two)), us), cs) == Some{Me.St{ws, ds}} : Mst()},
  +me: Either<&2, &2, {sa == 0 : U32}, K.P2({U32.is_ne(sa, 0) == True{} : Bool}, K.P2({Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}, V.All(To.Words(0n, 0, o, A.Num{0}, A.Num{0}), Bw.Tops(two), 0, bs)))>,
  +fj: Bw.Fits(n), +ne: {Nat.is_eq(n, 54n) == False{} : Bool}) -> C.Kept(cs, ds, 0, Gr.U(n)):
  Bg2.rest.kept.of(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, sa, L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), RS(two)), us), cs, ws, ds, 0, Gr.U(n), e, Bg2.work(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, us, bs, cs, k, hr, al, tw, sh, sa, wb, ep, x, o, 0, Gr.U(n), fi, ru, hb, aw, ce, cq, oq, fs, hf, sm, run,
    mem.at(two, sa, x, o, bs, 0, Gr.U(n), sm, fs, start.reg(two, sa, bs, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, ce), Inr{Inl{(n, ({==}, ({==}, (fj, ne))))}}, me)))

def asked.flat(k: Yo.Ask, +hr: U32, +tw: U32) -> Either<&2, &2, {Bh.Two(k, hr, tw) == tw : U32}, K.P2({Yo.Ask.num(k) == 2 : U32}, {Bh.Two(k, hr, tw) == hr : U32})>:
  match k:
    case Yo.Ask.none{}:
      Inl{{==}}
    case Yo.Ask.memory{}:
      Inl{{==}}
    case Yo.Ask.flat{}:
      Inr{({==}, {==})}

def is.two(+x: U32, h: {U32.is_eq(x, 2) == True{} : Bool}) -> {x == 2 : U32}:
  U3.u32.eq(x, 2, h)

def stays(+bs: Mm.Buffers, +ds: Mm.Buffers, +i: U32, +x: U32, +y: U32, +e: {y == x : U32}, +a: S.Control.is(bs, i, x), +c: S.Control.is(ds, i, y)) -> {Me.Read(bs, 0, i) == Me.Read(ds, 0, i) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, i), Some{x}, Me.Read(ds, 0, i), a, (%e : {Some{_} == Me.Read(ds, 0, i) : Maybe<&2, U32>}; Equal.sym(Maybe<&2, U32>, Me.Read(ds, 0, i), Some{y}, c)))

def now(+two: Nat, +cs: Mm.Buffers, +i: U32, +x: U32, +y: U32, e: {x == y : U32}, h: S.Link.is(cs, two, i, x)) -> S.Link.is(cs, two, i, y):
  %e : S.Link.is(cs, two, i, _)
  h

def nows(+cs: Mm.Buffers, +i: U32, +x: U32, +y: U32, e: {x == y : U32}, h: S.Control.is(cs, i, x)) -> S.Control.is(cs, i, y):
  %e : S.Control.is(cs, i, _)
  h

def said.memory(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +ak: U32, +hr: U32, +al: U32, +sh: U32, +a2: U32, +h4: S.Control.is(bs, 4, hr), +ha: S.Control.is(bs, 34, al), +hk: S.Link.is(bs, two, G.At.asks(), ak), +hs: S.Link.is(bs, two, G.At.short(), sh), +hd: S.Control.is(ds, 34, a2),
  h: Either<&2, &2, Either<&2, &2, K.P2({a2 == al : U32}, Bh.Stays(sh, hr, al)), K.P2({ak == 1 : U32}, {a2 == hr : U32})>, K.P2({U32.is_eq(sh, 2) == True{} : Bool}, {a2 == hr : U32})>) -> Pages(two, bs, ds, 34, Memory.stays(two, bs), Either<&2, &2, S.Link.is(bs, two, G.At.asks(), 1), S.Link.is(bs, two, G.At.short(), 2)>):
  match h:
    case Inl{Inl{Tuple{+e, Inl{+n}}}}:
      Inl{(stays(bs, ds, 34, al, a2, e, ha, hd), Inl{(sh, (hs, n))})}
    case Inl{Inl{Tuple{+e, Inr{+n}}}}:
      Inl{(stays(bs, ds, 34, al, a2, e, ha, hd), Inr{(al, (hr, (ha, (h4, n))))})}
    case Inl{Inr{Tuple{+n, +e}}}:
      Inr{(Inl{now(two, bs, G.At.asks(), ak, 1, n, hk)}, (hr, (h4, nows(ds, 34, a2, hr, e, hd))))}
    case Inr{Tuple{+n, +e}}:
      Inr{(Inr{now(two, bs, G.At.short(), sh, 2, is.two(sh, n), hs)}, (hr, (h4, nows(ds, 34, a2, hr, e, hd))))}

def said.flat(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +ak: U32, +hr: U32, +tw: U32, +t2: U32, +h4: S.Control.is(bs, 4, hr), +ha: S.Control.is(bs, 38, tw), +hk: S.Link.is(bs, two, G.At.asks(), ak), +hd: S.Control.is(ds, 38, t2),
  h: Either<&2, &2, {t2 == tw : U32}, K.P2({ak == 2 : U32}, {t2 == hr : U32})>) -> Pages(two, bs, ds, 38, Unit, S.Link.is(bs, two, G.At.asks(), 2)):
  match h:
    case Inl{+e}:
      Inl{(stays(bs, ds, 38, tw, t2, e, ha, hd), Unit{})}
    case Inr{Tuple{+n, +e}}:
      Inr{(now(two, bs, G.At.asks(), ak, 2, n, hk), (hr, (h4, nows(ds, 38, t2, hr, e, hd))))}

def first.way(k: Yo.Ask, +hr: U32, +al: U32, +sh: U32, +a2: U32, h: Bh.Pages.now(sh, hr, Bh.All(k, hr, al), a2)) ->
  Either<&2, &2, Either<&2, &2, K.P2({a2 == al : U32}, Bh.Stays(sh, hr, al)), K.P2({Yo.Ask.num(k) == 1 : U32}, {a2 == hr : U32})>, K.P2({U32.is_eq(sh, 2) == True{} : Bool}, {a2 == hr : U32})>:
  match k h:
    case _ Inr{+e}:
      Inr{e}
    case Yo.Ask.none{} Inl{+e}:
      Inl{Inl{e}}
    case Yo.Ask.memory{} Inl{Tuple{+e, _}}:
      Inl{Inr{({==}, e)}}
    case Yo.Ask.flat{} Inl{+e}:
      Inl{Inl{e}}

# ds: with the words that the lane heard
def said(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +k: Yo.Ask, +hr: U32, +al: U32, +tw: U32, +sh: U32, +a2: U32, +s2: U32, +aw: V.All(Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), RS(two), 0, bs), +ad: V.All(Bh.Words(hr, a2, Bh.Two(k, hr, tw), 0, s2), RS(two), 0, ds), +ns: {U32.is_eq(s2, 2) == False{} : Bool},
  h: Bh.Pages.now(sh, hr, Bh.All(k, hr, al), a2)) -> Said(two, bs, ds):
  match aw ad:
    case Tuple{+w1, Tuple{+w2, Tuple{+w3, Tuple{+w4, Tuple{+w5, _}}}}} Tuple{+d1, Tuple{+d2, Tuple{+d3, Tuple{+d4, Tuple{+d5, _}}}}}:
      +h4 = reg.of(two, 4, hr, bs, w1)
      +hk = link.back(two, G.At.asks(), Yo.Ask.num(k), bs, w4)
      (stays(bs, ds, 4, hr, hr, {==}, h4, reg.of(two, 4, hr, ds, d1)), (said.memory(two, bs, ds, Yo.Ask.num(k), hr, al, sh, a2, h4, reg.of(two, 34, al, bs, w2), hk, link.back(two, G.At.short(), sh, bs, w5), reg.of(two, 34, a2, ds, d2), first.way(k, hr, al, sh, a2, h)),
        (said.flat(two, bs, ds, Yo.Ask.num(k), hr, tw, Bh.Two(k, hr, tw), h4, reg.of(two, 38, tw, bs, w3), hk, reg.of(two, 38, Bh.Two(k, hr, tw), ds, d3), asked.flat(k, hr, tw)),
          (link.back(two, G.At.asks(), 0, ds, d4), (s2, (link.back(two, G.At.short(), s2, ds, d5), ns))))))

def off.fits(+two: Nat, +q: U32, +fs: Bw.Fits(Sl.Slice.size(two)), +hq: {U32.is_lt(q, 128) == True{} : Bool}) -> Bw.Fits(Ap.Off(two, 1n, q)):
  +x = Ap.Off(two, 1n, q)
  Nu.fits.le(Nm.n32(), x, Sl.Slice.size(two), K.le.trans(x, 1n+x, Sl.Slice.size(two), K.le.succ(x, x, K.le.refl(x)), Ap.off.in(two, 1n, q, K.lt.le(U32.to_nat(q), 128n, No.lt.nat(q, 128, hq)))), fs)

def heard(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +se: U32, +rd: U32, +cl: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +f: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +us: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Yo.Ask, +hr: U32, +al: U32, +tw: U32, +sh: U32, +sa: U32, +wb: U32, +ep: U32, +x: U32, +o: U32, +ws: Vs(), +ds: Mm.Buffers, +a2: U32, +s2: U32, +fi: A.Areas.fine(RS(two)), +ru: L.Room(us), +hb: L.Has.all(V.Un(De.Began(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), RS(two)), us), +aw: V.All(Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), RS(two), 0, bs),
  +ce: V.All(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, RS(two), 0, bs), +cq: V.All(Bg2.Brd(b, wb, ep), RS(two), 0, bs), +oq: Either<&2, &2, {Bg.Same(wb, ep) == False{} : Bool}, {U32.and(wb, 29) == 0 : U32}>, +fs: Bw.Fits(Sl.Slice.size(two)), +hf: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}, +sm: Sw.Small(two),
  +run: {T.Code(G.Owner.start(), 0, L.Puts(V.Un(De.Met.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), RS(two)), us), bs) == Some{Me.St{L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), RS(two)), us), cs}} : Mst()}, +e: {T.Code(Dt.Rest(), 0, L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), RS(two)), us), cs) == Some{Me.St{ws, ds}} : Mst()}, +me: Either<&2, &2, {sa == 0 : U32}, K.P2({U32.is_ne(sa, 0) == True{} : Bool}, K.P2({Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}, V.All(To.Words(0n, 0, o, A.Num{0}, A.Num{0}), Bw.Tops(two), 0, bs)))>,
  h: V.All(Bh.Words(hr, a2, Bh.Two(k, hr, tw), 0, s2), RS(two), 0, cs)) -> V.All(Bh.Words(hr, a2, Bh.Two(k, hr, tw), 0, s2), RS(two), 0, ds):
  match h:
    case Tuple{+c1, Tuple{+c2, Tuple{+c3, Tuple{+c4, Tuple{+c5, _}}}}}:
      (cell(two, 0n, 4, hr, cs, ds, {==}, to.ds(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, us, bs, cs, k, hr, al, tw, sh, sa, wb, ep, x, o, ws, ds, 4n, fi, ru, hb, aw, ce, cq, oq, fs, hf, sm, run, e, me, {==}, {==}), c1),
        (cell(two, 0n, 34, a2, cs, ds, {==}, to.ds(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, us, bs, cs, k, hr, al, tw, sh, sa, wb, ep, x, o, ws, ds, 34n, fi, ru, hb, aw, ce, cq, oq, fs, hf, sm, run, e, me, {==}, {==}), c2),
          (cell(two, 0n, 38, Bh.Two(k, hr, tw), cs, ds, {==}, to.ds(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, us, bs, cs, k, hr, al, tw, sh, sa, wb, ep, x, o, ws, ds, 38n, fi, ru, hb, aw, ce, cq, oq, fs, hf, sm, run, e, me, {==}, {==}), c3),
            (cell(two, 1n, G.At.asks(), 0, cs, ds, {==}, to.ds(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, us, bs, cs, k, hr, al, tw, sh, sa, wb, ep, x, o, ws, ds, Ap.Off(two, 1n, G.At.asks()), fi, ru, hb, aw, ce, cq, oq, fs, hf, sm, run, e, me, off.fits(two, G.At.asks(), fs, {==}), {==}), c4),
              (cell(two, 1n, G.At.short(), s2, cs, ds, {==}, to.ds(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, us, bs, cs, k, hr, al, tw, sh, sa, wb, ep, x, o, ws, ds, Ap.Off(two, 1n, G.At.short()), fi, ru, hb, aw, ce, cq, oq, fs, hf, sm, run, e, me, off.fits(two, G.At.short(), fs, {==}), {==}), c5), Unit{})))))

def watched(+two: Nat, +q: Bool, +sa: U32, +x: U32, +o: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +hs: S.Control.is(bs, G.Reg.start(), sa), me: Either<&2, &2, {sa == 0 : U32}, K.P2({U32.is_ne(sa, 0) == True{} : Bool}, K.P2({Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}, V.All(To.Words(0n, 0, o, A.Num{0}, A.Num{0}), Bw.Tops(two), 0, bs)))>,
  h: Either<&2, &2, K.P2({sa == 0 : U32}, {ds == cs : Mm.Buffers}), K.P2({Me.Read(ds, 0, 54) == Some{8192} : Maybe<&2, U32>}, K.P2({Me.Read(ds, 1, 128) == Some{0} : Maybe<&2, U32>}, {Me.Read(ds, 1, 2046) == Some{To.Keeps(0, De.Md(q))} : Maybe<&2, U32>}))>) -> Watched(q, bs, ds):
  match me h:
    case Inl{+e} _:
      Inl{nows(bs, G.Reg.start(), sa, 0, e, hs)}
    case Inr{_} Inl{Tuple{+e, _}}:
      Inl{nows(bs, G.Reg.start(), sa, 0, e, hs)}
    case Inr{Tuple{_, Tuple{_, Tuple{Tuple{+m0, _}, _}}}} Inr{Tuple{+g0, +g}}:
      Inr{((m0, g0), g)}

# no part of it writes to the program
def program(+vs: Vs(), +us: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +run: {T.Code(G.Owner.start(), 0, vs, bs) == Some{Me.St{us, cs}} : Mst()}, +e: {T.Code(Dt.Rest(), 0, us, cs) == Some{Me.St{ws, ds}} : Mst()}) -> K.P2({Mm.Buffers.at(ds, 2) == Mm.Buffers.at(bs, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}):
  (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(ds, 2), Mm.Buffers.at(cs, 2), Mm.Buffers.at(bs, 2), Sp.spares(Dt.Rest(), 2, {==})(0)(us)(cs)(ws)(ds)(e), Sp.spares(G.Owner.start(), 2, {==})(0)(vs)(bs)(us)(cs)(run)), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(ds, 3), Mm.Buffers.at(cs, 3), Mm.Buffers.at(bs, 3), Sp.spares(Dt.Rest(), 3, {==})(0)(us)(cs)(ws)(ds)(e), Sp.spares(G.Owner.start(), 3, {==})(0)(vs)(bs)(us)(cs)(run)))

def out.of(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +se: U32, +rd: U32, +cl: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +f: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +vs: Vs(), +bs: Mm.Buffers, +k: Yo.Ask, +hr: U32, +al: U32, +tw: U32, +sh: U32, +sa: U32, +wb: U32, +ep: U32, +x: U32, +o: U32, +i: U32, +j: U32, +e0: {T.Code(G.Group.start(), 0, vs, bs) == Some{Me.St{L.Puts(V.Un(De.Sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), RS(two)), vs), bs}} : Mst()}, +fi: A.Areas.fine(RS(two)), +ru: L.Room(L.Puts(V.Un(De.Sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), RS(two)), vs)), +hb: L.Has.all(V.Un(De.Began(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), RS(two)), L.Puts(V.Un(De.Sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), RS(two)), vs)), +aw: V.All(Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), RS(two), 0, bs),
  +ce: V.All(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, RS(two), 0, bs), +cq: V.All(Bg2.Brd(b, wb, ep), RS(two), 0, bs), +oq: Either<&2, &2, {Bg.Same(wb, ep) == False{} : Bool}, {U32.and(wb, 29) == 0 : U32}>, +fs: Bw.Fits(Sl.Slice.size(two)), +hf: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}, +sm: Sw.Small(two), +me: Either<&2, &2, {sa == 0 : U32}, K.P2({U32.is_ne(sa, 0) == True{} : Bool}, K.P2({Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}, V.All(To.Words(0n, 0, o, A.Num{0}, A.Num{0}), Bw.Tops(two), 0, bs)))>, +mi: R.Miss(Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), RS(two), 0, i, j), +mj: De.Memory(two, sa, x, o, bs, i, j), +wd: V.All(De.Words(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), RS(two), 0, bs),
  h: Bg2.Begun(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, k, hr, al, tw, sh, sa, L.Puts(V.Un(De.Sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), RS(two)), vs), bs, i, j)) -> Out(two, b, q, tn, w, pc, kp, ax, sp, ac, vs, bs, i, j):
  match h:
    case Tuple{+cs, Tuple{+a2, Tuple{+s2, Tuple{+run, Tuple{+ep2, Tuple{+aw2, Tuple{Tuple{+ns, +w2}, Tuple{+ws, Tuple{+ds, Tuple{+sf, Tuple{+rf, Tuple{+lv, Tuple{+wa, Tuple{+e, Tuple{+rw, Tuple{+hw, Tuple{+late, Tuple{+wt, Tuple{_, +lf}}}}}}}}}}}}}}}}}}}:
      +us = {L.Puts(V.Un(De.Sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), RS(two)), vs) : Vs()}
      (ws, (ds, (sf, (rf, (lv, (wa, (first.is(vs, bs, us, ws, ds, e0, Equal.trans(Mst(), T.Code(G.Group.pass(), 0, us, bs), T.Code(Dt.Rest(), 0, L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), RS(two)), us), cs), Some{Me.St{ws, ds}}, ep2, e)), (rw, (hw, (late, (watched(two, q, sa, x, o, bs, cs, ds, start.reg(two, sa, bs, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, ce), me, wt),
        (said(two, bs, ds, k, hr, al, tw, sh, a2, s2, aw, heard(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, us, bs, cs, k, hr, al, tw, sh, sa, wb, ep, x, o, ws, ds, a2, s2, fi, ru, hb, aw, ce, cq, oq, fs, hf, sm, run, e, me, aw2), ns, w2),
          (Bg2.pass.kept(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, us, bs, cs, k, hr, al, tw, sh, sa, wb, ep, x, o, ws, ds, i, j, fi, ru, hb, aw, ce, cq, oq, fs, hf, sm, run, e, mi, mj), program(L.Puts(V.Un(De.Met.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), RS(two)), us), L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), RS(two)), us), bs, cs, ws, ds, run, e), lefts(two, sa, cl, bs, ws, ds, start.reg(two, sa, bs, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, ce), K.p2.fst({Me.Read(bs, 0, A.Addr(RS(two), 0, 1n, G.At.class())) == Some{cl} : Maybe<&2, U32>}, {A.Has(RS(two), 1n, G.At.class()) == True{} : Bool}, V.find(De.Words(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), 1n, G.At.class(), A.Num{cl}, RS(two), 0, bs, wd, {==})), lf))))))))))))))

# LEMMA. The start and the first pass. i, j: a word that is as it was
def start(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, v: Vals, +vs: Vs(), +bs: Mm.Buffers, +i: U32, +j: U32, +code: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +sm: Sw.Small(two), +fs: Bw.Fits(Sl.Slice.size(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(De.Before(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac), RS(two)), vs),
  +p: Place(two, i, j), +t: Either<&2, &2, S.Control.is(bs, G.Reg.start(), 0), Top.place(two, i, j)>, h: Given(two, b, q, tn, w, pc, kp, ax, sp, ac, v, bs)) -> Out(two, b, q, tn, w, pc, kp, ax, sp, ac, vs, bs, i, j):
  match v h:
    case Vals{+se, +rd, +cl, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +k, +hr, +al, +tw, +sh, +sa, +wb, +ep, +x, +o} Tuple{+wd, Tuple{+he, Tuple{+aw, Tuple{+ce, Tuple{+cq, Tuple{+oq, Tuple{+hf, +me}}}}}}}:
      +fi = Ln.fine(two, sm)
      +us = {L.Puts(V.Un(De.Sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), RS(two)), vs) : Vs()}
      +ru = L.room.puts(V.Un(De.Sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), RS(two)), vs, r)
      +hb = De.began(vs, two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, r, ha)
      +mj = mem.at(two, sa, x, o, bs, i, j, sm, fs, start.reg(two, sa, bs, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, ce), t, me)
      out.of(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, vs, bs, k, hr, al, tw, sh, sa, wb, ep, x, o, i, j, De.starts(vs, two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, bs, code, fi, r, ha, wd, he), fi, ru, hb, aw, ce, cq, oq, fs, hf, sm, me, heard.miss(two, i, j, hr, al, tw, Yo.Ask.num(k), sh, fs, p), mj, wd,
        Bg2.begun(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, us, bs, k, hr, al, tw, sh, sa, wb, ep, x, o, i, j, fi, ru, hb, aw, ce, cq, oq, fs, hf, sm, mj))

# The loop goes on from there
# ---------------------------

def Finish(+m: Nat, +ws: Vs(), +cs: Mm.Buffers) -> Mst():
  Il.Finish(m, 0, ws, cs)

def finish.step(+m: Nat, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +r: S.Vars.has(us, Ma.Run(), 1), +e: {Me.Code.run(Re.Loop(), 0, 0, 0, us, bs) == Some{Me.St{ws, ds}} : Mst()}) -> {Finish(1n+m, us, bs) == Finish(m, ws, ds) : Mst()}:
  Equal.cong(Mst(), Mst(), x => Me.St.then(x, a => b => Me.Code.run(Il.Close(), 0, 0, 0, a, b)), Bp.Loop(1n+m, us, bs), Bp.Loop(m, ws, ds), Bp.step(m, us, bs, ws, ds, r, e))

def begins.of(+m: Nat, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ws: Vs(), +ds: Mm.Buffers, +e0: {T.Code(G.Group.start(), 0, vs, bs) == Some{Me.St{us, bs}} : Mst()}, +r: S.Vars.has(us, Ma.Run(), 1), +e: {First(vs, bs) == Some{Me.St{ws, ds}} : Mst()}) -> {Me.St.then(T.Code(G.Group.start(), 0, vs, bs), a => b => Finish(1n+m, a, b)) == Finish(m, ws, ds) : Mst()}:
  +e1 = {(%e0 : {Me.St.then(_, a => b => Me.Code.run(Re.Loop(), 0, 0, 0, a, b)) == Some{Me.St{ws, ds}} : Mst()}; e) : {Me.Code.run(Re.Loop(), 0, 0, 0, us, bs) == Some{Me.St{ws, ds}} : Mst()}}
  %Equal.sym(Mst(), T.Code(G.Group.start(), 0, vs, bs), Some{Me.St{us, bs}}, e0) : {Me.St.then(_, a => b => Finish(1n+m, a, b)) == Finish(m, ws, ds) : Mst()}
  finish.step(m, us, bs, ws, ds, r, e1)

# LEMMA. The run from the start on, with one pass less
def begins(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, v: Vals, +m: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +code: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +sm: Sw.Small(two), +r: L.Room(vs), +ha: L.Has.all(V.Un(De.Before(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac), RS(two)), vs), +e: {First(vs, bs) == Some{Me.St{ws, ds}} : Mst()}, h: Given(two, b, q, tn, w, pc, kp, ax, sp, ac, v, bs)) ->
  {Me.St.then(T.Code(G.Group.start(), 0, vs, bs), a => b => Finish(1n+m, a, b)) == Finish(m, ws, ds) : Mst()}:
  match v h:
    case Vals{+se, +rd, +cl, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +k, +hr, +al, +tw, +sh, +sa, +wb, +ep, +x, +o} Tuple{+wd, Tuple{+he, _}}:
      +us = {L.Puts(V.Un(De.Sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), RS(two)), vs) : Vs()}
      begins.of(m, vs, bs, us, ws, ds, De.starts(vs, two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, bs, code, Ln.fine(two, sm), r, ha, wd, he), V.known(De.Began(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), us, Ma.Run(), A.Num{1}, RS(two), De.began(vs, two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, r, ha), {==}), e)
