# The state between two dispatches gives the words that the start reads
# ====================================================================
#
# Boots of ./lanes_boots.bend speaks of the view of the first lane, ./lanes_boots_given.bend of all buffers.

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
import ./lanes_boots_start.bend as Bs
import ./lanes_boots_given.bend as Gi
import ./lanes_boots.bend as B
import ./lanes_boards.bend as Bo
import ./lanes_idle_board.bend as Rb
import ./lanes_boots_act.bend as Act
import ../../Model/proofs/up.bend as Up
import ../../Link/proofs/boot.bend as Lb
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/order.bend as Oo
import ../../../../Shared/proofs/order_inc.bend as Oi
import ./lanes_boots_run.bend as Br
import ./lanes_idle_clock.bend as Ck
import ./lanes_first.bend as Fi
import ./lanes_first_turn.bend as Ft
import ./lanes_epoch.bend as Le
import ./lanes_idle_apart.bend as Ap
import ../../Machine/proofs/reads.bend as Re

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def RS(+two: Nat) -> A.Areas():
  Y.Areas(two)

# A word of the view
# ------------------

def lk(+two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +i: Nat, +x: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), h: S.Link.is(v, two, Gr.U(i), x), +g: {A.Has(Ln.Areas(Y.Halves(two)), 1n, Gr.U(i)) == True{} : Bool}) -> V.Holds(1n, Gr.U(i), x, RS(two), 0, bs):
  Ln.holds(bs, two, 0n, Y.Halves(two), v, i, x, Ln.halves(two), sm, vw, h, g)

def rg(+two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +q: U32, +x: U32, +fs: Bw.Fits(Sl.Slice.size(two)), +vw: S.View.of(bs, 0n, two, v), +hq: {U32.is_lt(q, 128) == True{} : Bool}, +g: {A.Has(RS(two), 0n, q) == True{} : Bool}, +h: {Me.Read(v, 0, Gr.U(U32.to_nat(q))) == Some{x} : Maybe<&2, U32>}) -> V.Holds(0n, q, x, RS(two), 0, bs):
  Gi.holds.at(two, bs, 0n, q, x, {==}, g, Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, Gr.U(U32.to_nat(q))), Me.Read(v, 0, Gr.U(U32.to_nat(q))), Some{x},
    Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(U32.to_nat(q))), Me.Read(bs, 0, Gr.U(U32.to_nat(q))), Ft.inside(v, bs, Sl.Slice.size(two), U32.to_nat(q), K.le.lt(U32.to_nat(q), Sl.Slice.size(two), Ap.off.in(two, 0n, q, K.lt.le(U32.to_nat(q), 128n, No.lt.nat(q, 128, hq)))), vw)), h))

# the memory and the arrays are the same ones
def shared(+two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, vw: S.View.of(bs, 0n, two, v)) -> K.P2({Mm.Buffers.at(v, 1) == Mm.Buffers.at(bs, 1) : Maybe<&2, Mm.Buffer>}, K.P2({Mm.Buffers.at(v, 2) == Mm.Buffers.at(bs, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(v, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>})):
  match vw:
    case Tuple{_, Tuple{_, +s}}:
      s

def of.memory(+v: Mm.Buffers, +bs: Mm.Buffers, +k: U32, +i: U32, +x: U32, +e: {Mm.Buffers.at(v, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}, h: {Me.Read(v, k, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(bs, k, i) == Some{x} : Maybe<&2, U32>}:
  %e : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, i)) == Some{x} : Maybe<&2, U32>}
  h

# The spare word of the memory
# ----------------------------

# whole pages with a word 128 have the word 2046
def far.up(z: Bool, +n: U32, +e: {U32.is_lt(2046, n) == z : Bool}, +l: {U32.is_le(16384, n) == True{} : Bool}) -> {z == True{} : Bool}:
  match z:
    case True{}:
      {==}
    case False{}:
      Oo.le.trans(16384, n, 2046, l, Oi.u32.lt_not_le(2046, n, e))

def one() -> {U32.mul(1, 16384) == 16384 : U32}:
  {==}

def none.zero(+n: U32, +e: {U32.mul(0, 16384) == n : U32}, +h: {U32.is_lt(128, n) == True{} : Bool}) -> {False{} == True{} : Bool}:
  (%Equal.sym(U32, U32.mul(0, 16384), n, e) : {U32.is_lt(128, _) == True{} : Bool}; h)

def page.of(m: Nat, +d: U32, +n: U32, +e: {U32.from_nat(m) == d : U32}, +em: {m == U32.to_nat(d) : Nat}, +lo: {U32.is_lt(d, 65536) == True{} : Bool}, +en: {U32.mul(d, 16384) == n : U32}, +h: {U32.is_lt(128, n) == True{} : Bool}) -> {U32.is_lt(2046, n) == True{} : Bool}:
  match m:
    case 0n:
      K.ff({U32.is_lt(2046, n) == True{} : Bool}, none.zero(n, (%Equal.sym(U32, 0, d, e) : {U32.mul(_, 16384) == n : U32}; en), h))
    case 1n+q:
      +l0 = {Lb.u32.mul.page.le(1, d, Lb.u32.le.of.nat(1, d, (%em : Gc.Le(1n, _); K.le.add(1n, q))), lo) : {U32.is_le(U32.mul(1, 16384), U32.mul(d, 16384)) == True{} : Bool}}
      +le = {(%one() : {U32.is_le(_, U32.mul(d, 16384)) == True{} : Bool}; l0) : {U32.is_le(16384, U32.mul(d, 16384)) == True{} : Bool}}
      +ln = {(%en : {U32.is_le(16384, _) == True{} : Bool}; le) : {U32.is_le(16384, n) == True{} : Bool}}
      far.up(U32.is_lt(2046, n), n, {==}, ln)

def page(+n: U32, h: Up.Paged(n), +g: {U32.is_lt(128, n) == True{} : Bool}) -> {U32.is_lt(2046, n) == True{} : Bool}:
  match h:
    case Tuple{+lo, +en}:
      page.of(U32.to_nat(U32.div(n, 16384)), U32.div(n, 16384), n, Na.from.to(U32.div(n, 16384)), {==}, lo, en, g)

def has.of(q: Bool, +w: U32, +x: U32, h: {Bool.pick(Maybe<&2, U32>, q, Some{w}, None{}) == Some{x} : Maybe<&2, U32>}) -> {q == True{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      K.none.some(U32, {False{} == True{} : Bool}, x, h)

def spare.of(m: Maybe<&2, Mm.Buffer>, +n: U32, +s: {W.Size.of(m) == Some{n} : Maybe<&2, U32>}, +pg: Up.Paged(n), +h: {Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, 128)) == Some{0} : Maybe<&2, U32>}) -> Sigma<&2, &2, U32, o => {Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, 2046)) == Some{o} : Maybe<&2, U32>}>:
  match m:
    case None{}:
      K.none.some(U32, Sigma<&2, &2, U32, o => {None{} == Some{o} : Maybe<&2, U32>}>, 0, h)
    case Some{+b}:
      +e = K.some.inj(U32, Mm.Buffer.size(b), n, s)
      +l = {K.and.r(U32.is_lt(128, 1073741824), U32.is_lt(128, Mm.Buffer.size(b)), has.of(Me.Has(b, 128), U32{Mm.Buffer.word(b, 128)}, 0, h)) : {U32.is_lt(128, Mm.Buffer.size(b)) == True{} : Bool}}
      Fi.read.of(Some{b}, n, 2046n, s, page(n, pg, (%e : {U32.is_lt(128, _) == True{} : Bool}; l)), {==})

def spare(+v: Mm.Buffers, h: B.Memory(v), +z: {Me.Read(v, 1, 128) == Some{0} : Maybe<&2, U32>}) -> Sigma<&2, &2, U32, o => {Me.Read(v, 1, 2046) == Some{o} : Maybe<&2, U32>}>:
  match h:
    case Tuple{+n, Tuple{+s, +pg}}:
      spare.of(Mm.Buffers.at(v, 1), n, s, pg, z)

# The words that Top reads
# ------------------------

def zero.of(z: Bool, +sa: U32, +e: {U32.is_ne(sa, 0) == z : Bool}) -> Either<&2, &2, {sa == 0 : U32}, {U32.is_ne(sa, 0) == True{} : Bool}>:
  match z:
    case True{}:
      Inr{e}
    case False{}:
      Inl{Rb.zero(sa, e)}

def Tops(+two: Nat, +sa: U32, +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, x => Sigma<&2, &2, U32, o => Either<&2, &2, {sa == 0 : U32}, K.P2({U32.is_ne(sa, 0) == True{} : Bool}, K.P2({Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}, V.All(To.Words(0n, 0, o, A.Num{0}, A.Num{0}), Bw.Tops(two), 0, bs)))>>>

def tops.some(+two: Nat, +sa: U32, +v: Mm.Buffers, +bs: Mm.Buffers, +n: {U32.is_ne(sa, 0) == True{} : Bool}, +fs: Bw.Fits(Sl.Slice.size(two)), +vw: S.View.of(bs, 0n, two, v), +c0: S.Control.is(v, 54, 8192), +c1: {Me.Read(v, 1, 128) == Some{0} : Maybe<&2, U32>}, +e1: {Mm.Buffers.at(v, 1) == Mm.Buffers.at(bs, 1) : Maybe<&2, Mm.Buffer>}, +e2: {Mm.Buffers.at(v, 2) == Mm.Buffers.at(bs, 2) : Maybe<&2, Mm.Buffer>},
  c: Hp.Ex(U32, x => {Me.Read(v, 2, 0) == Some{x} : Maybe<&2, U32>}), h: Sigma<&2, &2, U32, o => {Me.Read(v, 1, 2046) == Some{o} : Maybe<&2, U32>}>) -> Tops(two, sa, bs):
  match c h:
    case Tuple{+x, +hx} Tuple{+o, +ho}:
      (x, (o, Inr{(n, (of.memory(v, bs, 2, 0, x, e2, hx), (rg(two, bs, v, 54, 8192, fs, vw, {==}, {==}, c0), ((of.memory(v, bs, 1, 128, 0, e1, c1), {==}), ((of.memory(v, bs, 1, 2046, o, e1, ho), {==}), Unit{})))))}))

def tops.of(+two: Nat, +sa: U32, +v: Mm.Buffers, +bs: Mm.Buffers, +fs: Bw.Fits(Sl.Slice.size(two)), +vw: S.View.of(bs, 0n, two, v), +hs: S.Control.is(v, G.Reg.start(), sa), +mem: B.Memory(v), s: K.P2({Mm.Buffers.at(v, 1) == Mm.Buffers.at(bs, 1) : Maybe<&2, Mm.Buffer>}, K.P2({Mm.Buffers.at(v, 2) == Mm.Buffers.at(bs, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(v, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>})),
  z: Either<&2, &2, {sa == 0 : U32}, {U32.is_ne(sa, 0) == True{} : Bool}>, c: B.Count.zero(v)) -> Tops(two, sa, bs):
  match s z c:
    case _ Inl{+e} _:
      (0, (0, Inl{e}))
    case _ Inr{+n} Inl{+y}:
      Empty.absurd(Tops(two, sa, bs), Bs.no.regs(sa, v, n, hs, y))
    case Tuple{+e1, Tuple{+e2, _}} Inr{+n} Inr{Tuple{+c0, Tuple{+c1, +c2}}}:
      tops.some(two, sa, v, bs, n, fs, vw, c0, c1, e1, e2, c2, spare(v, mem, c1))

# What the host said
# ------------------

def ask.nat(m: Nat, +h: {Nat.is_lt(m, 3n) == True{} : Bool}) -> Sigma<&2, &2, Yo.Ask, k => {Yo.Ask.num(k) == U32.from_nat(m) : U32}>:
  match m:
    case 0n:
      (Yo.Ask.none{}, {==})
    case 1n:
      (Yo.Ask.memory{}, {==})
    case 2n:
      (Yo.Ask.flat{}, {==})
    case 3n++p:
      K.lt.zero(Sigma<&2, &2, Yo.Ask, k => {Yo.Ask.num(k) == U32.from_nat(3n+p) : U32}>, p, h)

def ask.of(+x: U32, h: {U32.is_lt(x, 3) == True{} : Bool}) -> Sigma<&2, &2, Yo.Ask, k => {Yo.Ask.num(k) == x : U32}>:
  %Na.from.to(x) : Sigma<&2, &2, Yo.Ask, k => {Yo.Ask.num(k) == _ : U32}>
  ask.nat(U32.to_nat(x), No.lt.nat(x, 3, h))

def Asked(+two: Nat, +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, Yo.Ask, k => V.Holds(1n, G.At.asks(), Yo.Ask.num(k), RS(two), 0, bs)>

def asked.at(+two: Nat, +bs: Mm.Buffers, +x: U32, +h: V.Holds(1n, G.At.asks(), x, RS(two), 0, bs), k: Sigma<&2, &2, Yo.Ask, k => {Yo.Ask.num(k) == x : U32}>) -> Asked(two, bs):
  match k:
    case Tuple{+k, +e}:
      (k, (%Equal.sym(U32, Yo.Ask.num(k), x, e) : V.Holds(1n, G.At.asks(), _, RS(two), 0, bs); h))

def asked(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), h: B.Asks.said(two, v)) -> Asked(two, bs):
  match h:
    case Tuple{+x, Tuple{+l, Inl{+e}}}:
      asked.at(two, bs, x, lk(two, bs, v, 123n, x, sm, vw, l, {==}), (Yo.Ask.none{}, Equal.sym(U32, x, 0, e)))
    case Tuple{+x, Tuple{+l, Inr{Tuple{+n, _}}}}:
      asked.at(two, bs, x, lk(two, bs, v, 123n, x, sm, vw, l, {==}), ask.of(x, n))

# The mode, and the board
# -----------------------

def mode.of(+m: U32, h: B.Calm.mode(m)) -> Sigma<&2, &2, Bool, q => {De.Md(q) == m : U32}>:
  match h:
    case Inl{+e}:
      (False{}, Equal.sym(U32, m, G.Mode.none(), e))
    case Inr{+e}:
      (True{}, Equal.sym(U32, m, G.Mode.new(), e))

def Board(+two: Nat, +b: Bool, +e: U32, +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, w => K.P2(V.Holds(1n, Gr.U(Bt.Place(b, 0n)), w, RS(two), 0, bs), Either<&2, &2, {Bg.Same(w, e) == False{} : Bool}, {U32.and(w, 29) == 0 : U32}>)>

def board.way(+w: U32, +e: U32, h: Gc.Alt(Gc.And(N.Board.epoch(w, U32.sub(e, 1)), S.Yes(U32.is_lt(0, e))), Gc.And(N.Board.epoch(w, e), {U32.and(w, 29) == 0 : U32}))) -> Either<&2, &2, {Bg.Same(w, e) == False{} : Bool}, {U32.and(w, 29) == 0 : U32}>:
  match h:
    case Inl{Tuple{+a, _}}:
      Inl{(%Lb.u32.shrn.eq(16n, w) : {U32.is_eq(_, U32.and(e, 65535)) == False{} : Bool}; (%Equal.sym(U32, U32.shrn(w, 16n), U32.and(U32.sub(e, 1), 65535), a) : {U32.is_eq(_, U32.and(e, 65535)) == False{} : Bool}; Bo.before(e)))}
    case Inr{Tuple{_, +a}}:
      Inr{a}

def board(b: Bool, +two: Nat, +e: U32, +bs: Mm.Buffers, +sm: Sw.Small(two), h: N.Board.quiet(bs, two, Me.Bit(b), e, 0n)) -> Board(two, b, e, bs):
  match b h:
    case True{} Tuple{+v, Tuple{+vw, Tuple{+w, Tuple{+l, +a}}}}:
      (w, (lk(two, bs, v, 114n, w, sm, vw, l, {==}), board.way(w, e, a)))
    case False{} Tuple{+v, Tuple{+vw, Tuple{+w, Tuple{+l, +a}}}}:
      (w, (lk(two, bs, v, 109n, w, sm, vw, l, {==}), board.way(w, e, a)))

# All of it
# ---------

# WHAT THE START FINDS. q: whether the mode is new
def Opens(+two: Nat, +b: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +v: Mm.Buffers, +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, Bool, q => K.P2(S.Link.is(v, two, G.At.mode(), De.Md(q)), Gi.All.given(two, b, q, tn, w, pc, kp, ax, sp, ac, bs))>

def known(+two: Nat, +b: Bool, +q: Bool, +m: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +e: U32, +v: Mm.Buffers, +bs: Mm.Buffers, +fs: Bw.Fits(Sl.Slice.size(two)), +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +par: S.Link.is(bs, two, G.At.parity(), Me.Bit(b)), +hm: S.Link.is(v, two, G.At.mode(), De.Md(q)),
  sv: S.Cpu.saved(S.Cpu{pc, kp, ax, sp, ac}, v), rq: B.Root.quiet(two, e, v)) -> Sigma<&2, &2, U32, cl => K.P2(V.All(Gi.Knows(two, b, q, pc, kp, ax, sp, ac, cl), RS(two), 0, bs), V.Holds(1n, 47, e, RS(two), 0, bs))>:
  match sv rq:
    case Tuple{+s6, Tuple{+s7, Tuple{+s8, Tuple{+s9, +s10}}}} Tuple{Tuple{+r1, Tuple{+r2, Tuple{+r3, Tuple{+r4, +r5}}}}, Tuple{Tuple{Tuple{+r6, +r7}, Tuple{_, Tuple{+r9, _}}}, Tuple{Tuple{+cl, Tuple{+hc, _}}, Tuple{+r11, _}}}}:
      (cl, ((rg(two, bs, v, 6, pc, fs, vw, {==}, {==}, s6), (rg(two, bs, v, 7, kp, fs, vw, {==}, {==}, s7), (rg(two, bs, v, 8, ax, fs, vw, {==}, {==}, s8), (rg(two, bs, v, 9, sp, fs, vw, {==}, {==}, s9), (rg(two, bs, v, 10, ac, fs, vw, {==}, {==}, s10), (lk(two, bs, v, 20n, 0, sm, vw, r2, {==}), (lk(two, bs, v, 21n, 0, sm, vw, r3, {==}), (lk(two, bs, v, 44n, 0, sm, vw, r4, {==}), (lk(two, bs, v, 45n, 0, sm, vw, r5, {==}), (Le.root(bs, two, Y.Halves(two), G.At.parity(), Me.Bit(b), Ln.halves(two), {==}, par), (lk(two, bs, v, 124n, 0, sm, vw, r11, {==}), (lk(two, bs, v, 49n, De.Md(q), sm, vw, hm, {==}), (lk(two, bs, v, 119n, 0, sm, vw, r6, {==}), (lk(two, bs, v, 100n, cl, sm, vw, hc, {==}), (lk(two, bs, v, 104n, 0, sm, vw, r7, {==}), Unit{}))))))))))))))), lk(two, bs, v, 47n, e, sm, vw, r9, {==})))

def class.ok(+two: Nat, +e: U32, +v: Mm.Buffers, rq: B.Root.quiet(two, e, v)) -> Sigma<&2, &2, U32, m => K.P2(S.Link.is(v, two, G.At.mode(), m), B.Calm.mode(m))>:
  match rq:
    case Tuple{_, Tuple{Tuple{_, Tuple{+h, _}}, _}}:
      h

def short.some(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +size: U32, +fine: Fi.Fine(bs, two, size), +fs: Bw.Fits(Sl.Slice.size(two))) -> Gi.Some.word(two, bs, 1n, G.At.short()):
  Gi.some.word(two, bs, size, 1n, G.At.short(), fine, fs, {==}, {==}, {==})

def start.some(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +fs: Bw.Fits(Sl.Slice.size(two)), +vw: S.View.of(bs, 0n, two, v), h: Gi.Some.word(two, bs, 0n, G.Reg.start())) -> Sigma<&2, &2, U32, sa => K.P2(V.Holds(0n, G.Reg.start(), sa, RS(two), 0, bs), S.Control.is(v, G.Reg.start(), sa))>:
  match h:
    case Tuple{+sa, +a}:
      (sa, (a, Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, G.Reg.start()), Me.Read(bs, 0, G.Reg.start()), Some{sa}, Ft.inside(v, bs, Sl.Slice.size(two), 40n, {==}, vw), Bs.reg.of(two, G.Reg.start(), sa, bs, a))))

def put.all(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +e: U32, +v: Mm.Buffers, +bs: Mm.Buffers, +size: U32, +fine: Fi.Fine(bs, two, size), +fs: Bw.Fits(Sl.Slice.size(two)), +sa: U32, +hsa: V.Holds(0n, G.Reg.start(), sa, RS(two), 0, bs),
  t: Tops(two, sa, bs), k: Asked(two, bs), o: Board(two, b, e, bs), s: Gi.Some.word(two, bs, 1n, G.At.short()), n: Sigma<&2, &2, U32, cl => K.P2(V.All(Gi.Knows(two, b, q, pc, kp, ax, sp, ac, cl), RS(two), 0, bs), V.Holds(1n, 47, e, RS(two), 0, bs))>) -> Gi.All.given(two, b, q, tn, w, pc, kp, ax, sp, ac, bs):
  match t k o s n:
    case Tuple{+x, Tuple{+o, +me}} Tuple{+k, +hk} Tuple{+wb, Tuple{+hb, +oq}} Tuple{+sh, +hs} Tuple{+cl, Tuple{+kn, +h47}}:
      Gi.given(two, b, q, tn, w, pc, kp, ax, sp, ac, bs, size, fine, fs, cl, k, sh, sa, wb, e, x, o, kn, hk, hs, hsa, (hb, (h47, Unit{})), oq, me)

def opens.sa(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +e: U32, +v: Mm.Buffers, +bs: Mm.Buffers, +size: U32, +fine: Fi.Fine(bs, two, size), +fs: Bw.Fits(Sl.Slice.size(two)), +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +par: S.Link.is(bs, two, G.At.parity(), Me.Bit(b)), +hm: S.Link.is(v, two, G.At.mode(), De.Md(q)), +sv: S.Cpu.saved(S.Cpu{pc, kp, ax, sp, ac}, v), +rq: B.Root.quiet(two, e, v),
  +mem: B.Memory(v), +cz: B.Count.zero(v), +as: B.Asks.said(two, v), +br: N.Board.quiet(bs, two, Me.Bit(b), e, 0n), h: Sigma<&2, &2, U32, sa => K.P2(V.Holds(0n, G.Reg.start(), sa, RS(two), 0, bs), S.Control.is(v, G.Reg.start(), sa))>) -> Gi.All.given(two, b, q, tn, w, pc, kp, ax, sp, ac, bs):
  match h:
    case Tuple{+sa, Tuple{+a, +a2}}:
      put.all(two, b, q, tn, w, pc, kp, ax, sp, ac, e, v, bs, size, fine, fs, sa, a, tops.of(two, sa, v, bs, fs, vw, a2, mem, shared(two, bs, v, vw), zero.of(U32.is_ne(sa, 0), sa, {==}), cz), asked(two, v, bs, sm, vw, as), board(b, two, e, bs, sm, br), short.some(two, v, bs, size, fine, fs),
        known(two, b, q, De.Md(q), pc, kp, ax, sp, ac, e, v, bs, fs, sm, vw, par, hm, sv, rq))

def opens.mode(+two: Nat, +b: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +e: U32, +v: Mm.Buffers, +bs: Mm.Buffers, +size: U32, +fine: Fi.Fine(bs, two, size), +fs: Bw.Fits(Sl.Slice.size(two)), +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +par: S.Link.is(bs, two, G.At.parity(), Me.Bit(b)), +sv: S.Cpu.saved(S.Cpu{pc, kp, ax, sp, ac}, v), +rq: B.Root.quiet(two, e, v),
  +mem: B.Memory(v), +cz: B.Count.zero(v), +as: B.Asks.said(two, v), +br: N.Board.quiet(bs, two, Me.Bit(b), e, 0n), +m: U32, +hm: S.Link.is(v, two, G.At.mode(), m), h: Sigma<&2, &2, Bool, q => {De.Md(q) == m : U32}>) -> Opens(two, b, tn, w, pc, kp, ax, sp, ac, v, bs):
  match h:
    case Tuple{+q, +eq}:
      +hq = {(%Equal.sym(U32, De.Md(q), m, eq) : S.Link.is(v, two, G.At.mode(), _); hm) : S.Link.is(v, two, G.At.mode(), De.Md(q))}
      (q, (hq, opens.sa(two, b, q, tn, w, pc, kp, ax, sp, ac, e, v, bs, size, fine, fs, sm, vw, par, hq, sv, rq, mem, cz, as, br, start.some(two, v, bs, fs, vw, Gi.some.word(two, bs, size, 0n, G.Reg.start(), fine, fs, {==}, {==}, {==})))))

def opens.of(+two: Nat, +b: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +e: U32, +v: Mm.Buffers, +bs: Mm.Buffers, +size: U32, +fine: Fi.Fine(bs, two, size), +fs: Bw.Fits(Sl.Slice.size(two)), +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +par: S.Link.is(bs, two, G.At.parity(), Me.Bit(b)), +sv: S.Cpu.saved(S.Cpu{pc, kp, ax, sp, ac}, v), +rq: B.Root.quiet(two, e, v),
  +mem: B.Memory(v), +cz: B.Count.zero(v), +as: B.Asks.said(two, v), +br: N.Board.quiet(bs, two, Me.Bit(b), e, 0n), h: Sigma<&2, &2, U32, m => K.P2(S.Link.is(v, two, G.At.mode(), m), B.Calm.mode(m))>) -> Opens(two, b, tn, w, pc, kp, ax, sp, ac, v, bs):
  match h:
    case Tuple{+m, Tuple{+hm, +c}}:
      opens.mode(two, b, tn, w, pc, kp, ax, sp, ac, e, v, bs, size, fine, fs, sm, vw, par, sv, rq, mem, cz, as, br, m, hm, mode.of(m, c))

# LEMMA. v: the view of the first lane
def opens(+two: Nat, +b: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +e: U32, +v: Mm.Buffers, +bs: Mm.Buffers, +size: U32, +fine: Fi.Fine(bs, two, size), +fs: Bw.Fits(Sl.Slice.size(two)), +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +par: S.Link.is(bs, two, G.At.parity(), Me.Bit(b)), +sv: S.Cpu.saved(S.Cpu{pc, kp, ax, sp, ac}, v), +rq: B.Root.quiet(two, e, v),
  +mem: B.Memory(v), +cz: B.Count.zero(v), +as: B.Asks.said(two, v), +br: N.Board.quiet(bs, two, Me.Bit(b), e, 0n)) -> Opens(two, b, tn, w, pc, kp, ax, sp, ac, v, bs):
  opens.of(two, b, tn, w, pc, kp, ax, sp, ac, e, v, bs, size, fine, fs, sm, vw, par, sv, rq, mem, cz, as, br, class.ok(two, e, v, rq))
