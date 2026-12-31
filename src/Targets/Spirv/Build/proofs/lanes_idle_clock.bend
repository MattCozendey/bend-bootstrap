import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/frames.bend as Fr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/bits.bend as Bi
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/assign.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/columns.bend as C
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/places.bend as Pl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/cells.bend as Ce
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as Rr
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/width.bend as Wi
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/report_text.bend as Rt
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/idle_pass.bend as Ip
import ../../Machine/proofs/idle_loop.bend as Il
import ../../Machine/proofs/idle_end.bend as Ie
import ../../Machine/proofs/idle_run.bend as Ir
import ../../Machine/proofs/idle_reads.bend as Ird
import ../../Machine/proofs/idle_first.bend as If
import ../../Machine/proofs/idle_start.bend as Is
import ../../Machine/proofs/idle_begin.bend as Ib
import ../../Machine/proofs/epoch.bend as Ep
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/park_pass.bend as Pp
import ./lanes_links.bend as Ln
import ./lanes_idle_run.bend as Ru
import ./lanes_idle_board.bend as Rb
import ./lanes_idle_whole.bend as Wh
import ./lanes_idle_apart.bend as Ap
import ./lanes_idle_words.bend as Wd
import ./lanes_first.bend as Fi
import ./lanes_idle_new.bend as Nw
import ./lanes_idle_slice.bend as Ls
import ./lanes_idle_shows.bend as Sh2
import ./lanes_idle_ready.bend as Rd
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/banks_run.bend as Bu

# A lane writes its clock first
# =============================
#
# The word 23 behind its machine. What the state says of a lane without work holds after it too, and what the lane leaves is as if it was not written.

def Xs() -> Data:
  List<&2, U32>

def Clock(+two: Nat, +l: Nat) -> Nat:
  Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 23n))

def Put(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat) -> Data:
  Sigma<&2, &2, U32, y => {Bt.Hold.go(bs, two, l, 23n, y) == Some{cs} : Maybe<&2, Mm.Buffers>}>

# Any other word
# --------------

def left(a: Nat, +x: Nat, +y: Nat) -> {Nat.is_eq(Nat.add(a, x), Nat.add(a, y)) == Nat.is_eq(x, y) : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+(+q):
      left(q, x, y)

def in.slice(+two: Nat, +i: Nat, +hi: Li.Le(1n+i, 128n)) -> Li.Le(1n+i, Sl.Slice.size(two)):
  K.le.trans(1n+i, 128n, Sl.Slice.size(two), hi, K.le.add(128n, Sl.Slice.links(two)))

def clock.low(+two: Nat, +l: Nat, +lt: Li.Le(1n+l, 64n)) -> Li.Le(Clock(two, l), Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n)):
  +c = Clock(two, l)
  K.le.trans(c, Nat.mul(64n, Sl.Slice.size(two)), Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), K.le.trans(c, 1n+c, Nat.mul(64n, Sl.Slice.size(two)), K.le.succ(c, c, K.le.refl(c)), Ls.inside(l, two, Nat.add(Sl.Slice.links(two), 23n), lt, Wd.links.in(two, 23n, {==}))), K.le.add(Nat.mul(64n, Sl.Slice.size(two)), 64n))

def kept.of(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +j: U32, +a: {Wr.Apart(0, Gr.U(Clock(two, l)), 0, j) == True{} : Bool}, p: Put(bs, cs, two, l)) -> Ce.Kept(bs, cs, 0, j):
  match p:
    case Tuple{+y, +e}:
      (Wr.other(bs, 0, Gr.U(Clock(two, l)), y, cs, 0, j, e, a), Wr.size(bs, 0, Gr.U(Clock(two, l)), y, cs, 0, e))

def kept(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +f30: Wd.Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +p: Put(bs, cs, two, l), +j: Nat, +hj: Li.Le(j, Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n)), +ne: {Nat.is_eq(j, Clock(two, l)) == False{} : Bool}) -> Ce.Kept(bs, cs, 0, Gr.U(j)):
  +c = Clock(two, l)
  +a = {(%Equal.sym(Bool, U32.is_eq(Gr.U(j), Gr.U(c)), False{}, Pp.other.word(j, c, Wd.fits.all(two, f30, j, hj), Wd.fits.all(two, f30, c, clock.low(two, l, lt)), ne)) : {Bool.not(U32.is_eq(0, 0)) || Bool.not(_) == True{} : Bool}; {==}) : {Wr.Apart(0, Gr.U(c), 0, Gr.U(j)) == True{} : Bool}}
  kept.of(bs, cs, two, l, Gr.U(j), a, p)

def other.ne(z: Bool, +two: Nat, +l: Nat, +q: Nat, +i: Nat, +ez: {Nat.is_eq(q, l) == z : Bool}, +ni: {Nat.is_eq(i, 23n) == False{} : Bool}, +hi: Li.Le(1n+i, 128n)) -> {Nat.is_eq(Nat.add(Nat.mul(q, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i)), Clock(two, l)) == False{} : Bool}:
  match z:
    case True{}:
      +m = Nat.mul(l, Sl.Slice.size(two))
      %Equal.sym(Nat, q, l, K.eq.nat(q, l, ez)) : {Nat.is_eq(Nat.add(Nat.mul(_, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i)), Clock(two, l)) == False{} : Bool}
      Equal.trans(Bool, Nat.is_eq(Nat.add(m, Nat.add(Sl.Slice.links(two), i)), Clock(two, l)), Nat.is_eq(Nat.add(Sl.Slice.links(two), i), Nat.add(Sl.Slice.links(two), 23n)), False{}, left(m, Nat.add(Sl.Slice.links(two), i), Nat.add(Sl.Slice.links(two), 23n)), Equal.trans(Bool, Nat.is_eq(Nat.add(Sl.Slice.links(two), i), Nat.add(Sl.Slice.links(two), 23n)), Nat.is_eq(i, 23n), False{}, left(Sl.Slice.links(two), i, 23n), ni))
    case False{}:
      Ap.ne(l, two, Nat.add(Nat.mul(q, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i)), Nat.add(Sl.Slice.links(two), 23n), Wd.links.in(two, 23n, {==}), Ap.may.link(two, 23n), Ap.past(l, two, Nat.add(Nat.mul(q, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i)), Ap.other(Nat.is_lt(q, l), l, q, two, Nat.add(Sl.Slice.links(two), i), {==}, ez, Wd.links.in(two, i, hi))))

def own.ne(+two: Nat, +l: Nat, +i: Nat, +hi: Li.Le(1n+i, 128n)) -> {Nat.is_eq(Nat.add(Nat.mul(l, Sl.Slice.size(two)), i), Clock(two, l)) == False{} : Bool}:
  +y = Nat.add(Sl.Slice.links(two), 23n)
  Equal.trans(Bool, Nat.is_eq(Nat.add(Nat.mul(l, Sl.Slice.size(two)), i), Clock(two, l)), Nat.is_eq(i, y), False{}, left(Nat.mul(l, Sl.Slice.size(two)), i, y),
    Ap.less.ne(Nat.is_eq(i, y), i, y, {==}, K.le.trans(1n+i, 128n, y, hi, K.le.trans(128n, Sl.Slice.links(two), y, K.le.add(128n, Nat.mul(32n, two)), K.le.add(Sl.Slice.links(two), 23n)))))

# A slot, and a word as the lane reads it
# ---------------------------------------

def room(+two: Nat, +q: Nat, +i: Nat, +hq: Li.Le(1n+q, 64n), +hi: Li.Le(1n+i, Sl.Slice.size(two))) -> Li.Le(Nat.add(Nat.mul(q, Sl.Slice.size(two)), i), Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n)):
  +j = Nat.add(Nat.mul(q, Sl.Slice.size(two)), i)
  K.le.trans(j, Nat.mul(64n, Sl.Slice.size(two)), Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), K.le.trans(j, 1n+j, Nat.mul(64n, Sl.Slice.size(two)), K.le.succ(j, j, K.le.refl(j)), Ls.inside(q, two, i, hq, hi)), K.le.add(Nat.mul(64n, Sl.Slice.size(two)), 64n))

def slot.kept(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +f30: Wd.Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +p: Put(bs, cs, two, l), +q: Nat, +i: Nat, +hq: Li.Le(1n+q, 64n), +ni: {Nat.is_eq(i, 23n) == False{} : Bool}, +hi: Li.Le(1n+i, 128n)) -> Ce.Kept(bs, cs, 0, Gr.U(Nat.add(Nat.mul(q, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i)))):
  kept(bs, cs, two, l, f30, l1, lt, p, Nat.add(Nat.mul(q, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i)), room(two, q, Nat.add(Sl.Slice.links(two), i), hq, Wd.links.in(two, i, hi)), other.ne(Nat.is_eq(q, l), two, l, q, i, {==}, ni, hi))

def slot(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +f30: Wd.Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +p: Put(bs, cs, two, l), +q: Nat, +i: Nat, +x: U32, +hq: Li.Le(1n+q, 64n), +ni: {Nat.is_eq(i, 23n) == False{} : Bool}, +hi: Li.Le(1n+i, 128n), h: Bt.Slot.is(bs, two, q, i, x)) -> Bt.Slot.is(cs, two, q, i, x):
  +j = Nat.add(Nat.mul(q, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i))
  Nw.read.kept(bs, cs, Gr.U(j), Gr.U(j), x, {==}, slot.kept(bs, cs, two, l, f30, l1, lt, p, q, i, hq, ni, hi), h)

def same.get(+bs: Mm.Buffers, +cs: Mm.Buffers, +a: U32, +j: U32, +e: {a == j : U32}, k: Ce.Kept(bs, cs, 0, j)) -> {Ls.Get.of(Me.Read(cs, 0, a)) == Ls.Get.of(Me.Read(bs, 0, a)) : U32}:
  match k:
    case Tuple{+h, _}:
      %Equal.sym(U32, a, j, e) : {Ls.Get.of(Me.Read(cs, 0, _)) == Ls.Get.of(Me.Read(bs, 0, _)) : U32}
      Equal.cong(Maybe<&2, U32>, U32, m => Ls.Get.of(m), Me.Read(cs, 0, j), Me.Read(bs, 0, j), h)

def link(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +f30: Wd.Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +p: Put(bs, cs, two, l), +i: Nat, +ni: {Nat.is_eq(i, 23n) == False{} : Bool}, +hi: Li.Le(1n+i, 128n)) -> {Ls.Get(cs, two, l, 1n, Gr.U(i)) == Ls.Get(bs, two, l, 1n, Gr.U(i)) : U32}:
  same.get(bs, cs, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, Gr.U(i)), Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i))), Ln.place(two, l, Ln.Halves(two), i, Ln.halves(two)), slot.kept(bs, cs, two, l, f30, l1, lt, p, l, i, lt, ni, hi))

def own(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +f30: Wd.Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +p: Put(bs, cs, two, l), +i: Nat, +hi: Li.Le(1n+i, 128n)) -> {Ls.Get(cs, two, l, 0n, Gr.U(i)) == Ls.Get(bs, two, l, 0n, Gr.U(i)) : U32}:
  same.get(bs, cs, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 0n, Gr.U(i)), Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), i)), Ls.own.place(l, two, i), kept(bs, cs, two, l, f30, l1, lt, p, Nat.add(Nat.mul(l, Sl.Slice.size(two)), i), room(two, l, i, lt, in.slice(two, i, hi)), own.ne(two, l, i, hi)))

def board(b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +f30: Wd.Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +p: Put(bs, cs, two, l)) -> {Ls.Get(cs, two, l, 1n, Rt.Board(Bool.not(b))) == Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))) : U32}:
  match b:
    case True{}:
      link(bs, cs, two, l, f30, l1, lt, p, 114n, {==}, {==})
    case False{}:
      link(bs, cs, two, l, f30, l1, lt, p, 109n, {==}, {==})

# What the state says
# -------------------

def fit(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +z: U32, +e: {Wr.Size(cs, 0) == Wr.Size(bs, 0) : Maybe<&2, U32>}, h: Rd.Fit(bs, two, z)) -> Rd.Fit(cs, two, z):
  match h:
    case Tuple{Tuple{+s, +a}, +g}:
      ((Equal.trans(Maybe<&2, U32>, Wr.Size(cs, 0), Wr.Size(bs, 0), Some{z}, e, s), a), g)

def class.low(+l: Nat, +lt: Li.Le(1n+l, 64n)) -> Li.Le(1n+Nat.add(90n, Bn.Class(l)), 128n):
  K.le.trans(Bn.Class(l), 31n, 37n, Bi.log2.le(Gr.U(l)), {==})

def bank(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +f30: Wd.Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +p: Put(bs, cs, two, l), +b: Bool, h: Bn.Bank.of(bs, two, b, l)) -> Bn.Bank.of(cs, two, b, l):
  match h:
    case Tuple{+x, Tuple{+y, Tuple{+sx, Tuple{+sy, +e}}}}:
      (x, (y, (slot(bs, cs, two, l, f30, l1, lt, p, l, 48n, x, lt, {==}, {==}, sx), (slot(bs, cs, two, l, f30, l1, lt, p, 0n, Nat.add(90n, Bn.Class(l)), y, {==}, {==}, class.low(l, lt), sy), e))))

def told.ne(+b: Bool, +c: Nat, +h: Li.Le(24n, c)) -> {Nat.is_eq(Nat.add(c, A.One(b)), 23n) == False{} : Bool}:
  Ap.more.ne(Nat.is_eq(Nat.add(c, A.One(b)), 23n), Nat.add(c, A.One(b)), 23n, {==}, K.le.trans(24n, c, Nat.add(c, A.One(b)), h, K.le.add(c, A.One(b))))

def told(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +f30: Wd.Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +p: Put(bs, cs, two, l), +b: Bool, +e: U32, +u: Nat, h: Rd.Told(bs, two, b, e, u)) -> Rd.Told(cs, two, b, e, u):
  match h:
    case Tuple{+t1, Tuple{+t2, +t3}}:
      (slot(bs, cs, two, l, f30, l1, lt, p, 0n, Nat.add(50n, A.One(b)), e, {==}, told.ne(b, 50n, {==}), Wd.bank.in(b, 50n, {==}), t1), (slot(bs, cs, two, l, f30, l1, lt, p, 0n, Nat.add(52n, A.One(b)), 0, {==}, told.ne(b, 52n, {==}), Wd.bank.in(b, 52n, {==}), t2),
        slot(bs, cs, two, l, f30, l1, lt, p, 0n, Nat.add(82n, A.One(b)), Gr.U(u), {==}, told.ne(b, 82n, {==}), Wd.bank.in(b, 82n, {==}), t3)))

def place.ne(b: Bool) -> {Nat.is_eq(Bt.Place(b, 0n), 23n) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def shown(xs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +f30: Wd.Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +p: Put(bs, cs, two, l), +q: Nat, +b: Bool, +e: U32, +hq: Li.Le(Nat.add(List.length(&2, U32, xs), q), 64n), h: Bt.Shown(xs, q, bs, two, b, e)) -> Bt.Shown(xs, q, cs, two, b, e):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{(+y, Tuple{+hy, ex}), more}:
      +n = List.length(&2, U32, rest)
      +g = {(%Equal.trans(Nat, 1n+Nat.add(n, q), 1n+Nat.add(q, n), Nat.add(n, 1n+q), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(n, q), Nat.add(q, n), K.add.comm(n, q)), K.add.comm(1n+q, n)) : Li.Le(_, 64n); hq) : Li.Le(Nat.add(n, 1n+q), 64n)}
      ((y, (slot(bs, cs, two, l, f30, l1, lt, p, q, Bt.Place(b, 0n), y, K.le.trans(1n+q, Nat.add(n, 1n+q), 64n, K.le.right(n, 1n+q), g), place.ne(b), Nw.place.in(b), hy), ex)), shown(rest, bs, cs, two, l, f30, l1, lt, p, 1n+q, b, e, g, more))

def boards(+xs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +f30: Wd.Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +p: Put(bs, cs, two, l), +b: Bool, +e: U32, +u: Nat, +wn: Nat, +u64: Li.Le(u, 64n), h: Rd.Boards(xs, bs, two, b, e, u, wn)) -> Rd.Boards(xs, cs, two, b, e, u, wn):
  match h:
    case Tuple{+ln, Tuple{+ca, +sh}}:
      (ln, (ca, shown(xs, bs, cs, two, l, f30, l1, lt, p, 0n, b, e, (%Equal.sym(Nat, Nat.add(List.length(&2, U32, xs), 0n), List.length(&2, U32, xs), K.add.zero(List.length(&2, U32, xs))) : Li.Le(_, 64n); %Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(u, wn), ln) : Li.Le(_, 64n); K.le.trans(Nat.min(u, wn), u, 64n, Mx.min.l(u, wn), u64)), sh)))

def ages(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +f30: Wd.Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +p: Put(bs, cs, two, l), +e: U32, h: Rd.Ages(bs, two, l, e)) -> Rd.Ages(cs, two, l, e):
  match h:
    case Inl{+ne}:
      Inl{(%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 47), Ls.Get(bs, two, l, 1n, 47), link(bs, cs, two, l, f30, l1, lt, p, 47n, {==}, {==})) : {U32.is_ne(e, _) == True{} : Bool}; ne)}
    case Inr{Tuple{+ee, Tuple{+z45, Tuple{+z44, Tuple{+z17, Tuple{+z104, Inl{+hf}}}}}}}:
      Inr{((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 47), Ls.Get(bs, two, l, 1n, 47), link(bs, cs, two, l, f30, l1, lt, p, 47n, {==}, {==})) : {e == _ : U32}; ee), ((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 45), Ls.Get(bs, two, l, 1n, 45), link(bs, cs, two, l, f30, l1, lt, p, 45n, {==}, {==})) : {_ == 0 : U32}; z45), ((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 44), Ls.Get(bs, two, l, 1n, 44), link(bs, cs, two, l, f30, l1, lt, p, 44n, {==}, {==})) : {_ == 0 : U32}; z44), ((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 17), Ls.Get(bs, two, l, 1n, 17), link(bs, cs, two, l, f30, l1, lt, p, 17n, {==}, {==})) : {_ == 0 : U32}; z17), ((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 104), Ls.Get(bs, two, l, 1n, 104), link(bs, cs, two, l, f30, l1, lt, p, 104n, {==}, {==})) : {_ == 0 : U32}; z104), Inl{(%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 87), Ls.Get(bs, two, l, 1n, 87), link(bs, cs, two, l, f30, l1, lt, p, 87n, {==}, {==})) : {_ == 0 : U32}; hf)})))))}
    case Inr{Tuple{+ee, Tuple{+z45, Tuple{+z44, Tuple{+z17, Tuple{+z104, Inr{+hf}}}}}}}:
      Inr{((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 47), Ls.Get(bs, two, l, 1n, 47), link(bs, cs, two, l, f30, l1, lt, p, 47n, {==}, {==})) : {e == _ : U32}; ee), ((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 45), Ls.Get(bs, two, l, 1n, 45), link(bs, cs, two, l, f30, l1, lt, p, 45n, {==}, {==})) : {_ == 0 : U32}; z45), ((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 44), Ls.Get(bs, two, l, 1n, 44), link(bs, cs, two, l, f30, l1, lt, p, 44n, {==}, {==})) : {_ == 0 : U32}; z44), ((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 17), Ls.Get(bs, two, l, 1n, 17), link(bs, cs, two, l, f30, l1, lt, p, 17n, {==}, {==})) : {_ == 0 : U32}; z17), ((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 104), Ls.Get(bs, two, l, 1n, 104), link(bs, cs, two, l, f30, l1, lt, p, 104n, {==}, {==})) : {_ == 0 : U32}; z104), Inr{(%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 87), Ls.Get(bs, two, l, 1n, 87), link(bs, cs, two, l, f30, l1, lt, p, 87n, {==}, {==})) : {_ == 1 : U32}; hf)})))))}

def rests(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +f30: Wd.Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +p: Put(bs, cs, two, l), +e: U32, h: Rd.Rests(bs, two, l, e)) -> Rd.Rests(cs, two, l, e):
  match h:
    case Tuple{+hy, Tuple{+hq, +a}}:
      ((%Equal.sym(U32, Ls.Get(cs, two, l, 0n, 0), Ls.Get(bs, two, l, 0n, 0), own(bs, cs, two, l, f30, l1, lt, p, 0n, {==})) : {U32.is_eq(_, 6) == False{} : Bool}; hy), ((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 86), Ls.Get(bs, two, l, 1n, 86), link(bs, cs, two, l, f30, l1, lt, p, 86n, {==}, {==})) : {U32.is_eq(_, U32.add(e, 1)) == False{} : Bool}; hq), ages(bs, cs, two, l, f30, l1, lt, p, e, a)))
