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
import ../../Machine/proofs/together_order.bend as Or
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
import ./lanes_idle_clock.bend as Ck
import ./lanes_idle_lane.bend as Lo2
import ./lanes_idle_all.bend as Al
import ./lanes_idle_after.bend as Af
import ./lanes_boards.bend as Bo
import ./lanes_boots_act.bend as Ac
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/order_inc.bend as Oi
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_bridge.bend as Br
import ../../Machine/proofs/slice_view.bend as Sv
import ../../Machine/proofs/only_control.bend as Oc
import ../../Machine/proofs/group_control.bend as Gc2
import ./lanes_idle_prelude.bend as Pe
import ../../Machine/proofs/width_text.bend as Wt
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/banks_run.bend as Bu

# What the state says of a lane without work, in the words that its run reads
# ==========================================================================

def Xs() -> Data:
  List<&2, U32>

# a link of its view, and a word of its machine
def link(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +vw: S.View.of(bs, l, two, v), +i: Nat, +x: U32, h: S.Link.is(v, two, Gr.U(i), x)) -> {Ls.Get(bs, two, l, 1n, Gr.U(i)) == x : U32}:
  Rd.slot(bs, two, l, i, x, Sw.link.slot(bs, l, two, v, i, x, f, vw, h))

def status(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +vw: S.View.of(bs, l, two, v), +x: U32, h: S.Control.is(v, 0, x)) -> {Ls.Get(bs, two, l, 0n, 0) == x : U32}:
  %Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, U32.add(Gr.U(Nat.mul(l, Sl.Slice.size(two))), 0)), Some{x}, Sc.read.zero(v, bs, Gr.U(Nat.mul(l, Sl.Slice.size(two))), Sl.Slice.size(two), 0, x, f, vw, h)) : {Ls.Get.of(_) == x : U32}
  {==}

# whether its piece is full counts only when it knows the epoch
def Full(+bs: Mm.Buffers, +two: Nat, +l: Nat, +e: U32) -> Data:
  Gc.Alt({U32.is_ne(e, Ls.Get(bs, two, l, 1n, 47)) == True{} : Bool}, Gc.Alt({Ls.Get(bs, two, l, 1n, 87) == 0 : U32}, {Ls.Get(bs, two, l, 1n, 87) == 1 : U32}))

def ne.sym(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_ne(b, a) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(b, a), False{}, Equal.trans(Bool, U32.is_eq(b, a), U32.is_eq(a, b), False{}, Or.eq.sym(b, a), No.lt.ne(a, b, h))) : {Bool.not(_) == True{} : Bool}
  {==}

def made.of(+x: U32, +e: U32, h: S.Yes(U32.is_lt(x, U32.inc(e)))) -> {U32.is_eq(x, U32.add(e, 1)) == False{} : Bool}:
  %Equal.sym(U32, U32.add(e, 1), U32.inc(e), Oi.u32.inc_eq(e)) : {U32.is_eq(x, _) == False{} : Bool}
  No.lt.ne(x, U32.inc(e), h)

def made(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +vw: S.View.of(bs, l, two, v), +e: U32, h: Ac.Made(v, two, e)) -> {U32.is_eq(Ls.Get(bs, two, l, 1n, 86), U32.add(e, 1)) == False{} : Bool}:
  match h:
    case Tuple{+x, Tuple{+k, +le}}:
      %Equal.sym(U32, Ls.Get(bs, two, l, 1n, 86), x, link(bs, two, l, v, f, vw, 86n, x, k)) : {U32.is_eq(_, U32.add(e, 1)) == False{} : Bool}
      made.of(x, e, le)

def full.if(+bs: Mm.Buffers, +two: Nat, +l: Nat, +e: U32, +ee: {e == Ls.Get(bs, two, l, 1n, 47) : U32}, h: Full(bs, two, l, e)) -> Gc.Alt({Ls.Get(bs, two, l, 1n, 87) == 0 : U32}, {Ls.Get(bs, two, l, 1n, 87) == 1 : U32}):
  match h:
    case Inl{ne}:
      K.ft((Gc.Alt({Ls.Get(bs, two, l, 1n, 87) == 0 : U32}, {Ls.Get(bs, two, l, 1n, 87) == 1 : U32})), Equal.trans(Bool, True{}, U32.is_ne(e, Ls.Get(bs, two, l, 1n, 47)), False{}, Equal.sym(Bool, U32.is_ne(e, Ls.Get(bs, two, l, 1n, 47)), True{}, ne), (%ee : {Bool.not(U32.is_eq(e, _)) == False{} : Bool}; %Equal.sym(Bool, U32.is_eq(e, e), True{}, No.eq.same(e)) : {Bool.not(_) == False{} : Bool}; {==})))
    case Inr{+x}:
      x

def rests.same(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +vw: S.View.of(bs, l, two, v), +e: U32, +hy: {U32.is_eq(Ls.Get(bs, two, l, 0n, 0), 6) == False{} : Bool}, +hf: Full(bs, two, l, e), +k47: S.Link.is(v, two, 47, e), h: Ac.Rests(v, two, e)) -> Rd.Rests(bs, two, l, e):
  match h:
    case Tuple{+k104, Tuple{Tuple{+k17, Tuple{+k44, +k45}}, +m}}:
      +ee = {Equal.sym(U32, Ls.Get(bs, two, l, 1n, 47), e, link(bs, two, l, v, f, vw, 47n, e, k47)) : {e == Ls.Get(bs, two, l, 1n, 47) : U32}}
      (hy, (made(bs, two, l, v, f, vw, e, m), Inr{(ee, (link(bs, two, l, v, f, vw, 45n, 0, k45), (link(bs, two, l, v, f, vw, 44n, 0, k44), (link(bs, two, l, v, f, vw, 17n, 0, k17), (link(bs, two, l, v, f, vw, 104n, 0, k104), full.if(bs, two, l, e, ee, hf))))))}))

def rests.old(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +vw: S.View.of(bs, l, two, v), +e: U32, +hy: {U32.is_eq(Ls.Get(bs, two, l, 0n, 0), 6) == False{} : Bool}, +m: Ac.Made(v, two, e), h: Sigma<&2, &2, U32, x => Gc.And(S.Link.is(v, two, G.At.epoch(), x), S.Yes(U32.is_lt(x, e)))>) -> Rd.Rests(bs, two, l, e):
  match h:
    case Tuple{+x, Tuple{+k, +le}}:
      (hy, (made(bs, two, l, v, f, vw, e, m), Inl{(%Equal.sym(U32, Ls.Get(bs, two, l, 1n, 47), x, link(bs, two, l, v, f, vw, 47n, x, k)) : {U32.is_ne(e, _) == True{} : Bool}; ne.sym(x, e, le))}))

def right(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +vw: S.View.of(bs, l, two, v), h: N.Status.right(v)) -> {U32.is_eq(Ls.Get(bs, two, l, 0n, 0), 6) == False{} : Bool}:
  match h:
    case Tuple{+x, Tuple{+k, +n}}:
      %Equal.sym(U32, Ls.Get(bs, two, l, 0n, 0), x, status(bs, two, l, v, f, vw, x, k)) : {U32.is_eq(_, 6) == False{} : Bool}
      n

# LEMMA. A lane without work, or with an older epoch
def rests(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +vw: S.View.of(bs, l, two, v), +e: U32, +hr: N.Status.right(v), +hf: Full(bs, two, l, e), h: Ac.Ages(v, two, e)) -> Rd.Rests(bs, two, l, e):
  match h:
    case Inl{Tuple{+old, +m}}:
      rests.old(bs, two, l, v, f, vw, e, right(bs, two, l, v, f, vw, hr), m, old)
    case Inr{Tuple{+k, +r}}:
      rests.same(bs, two, l, v, f, vw, e, right(bs, two, l, v, f, vw, hr), hf, k, r)

def other.at(z: Bool, +r: U32, e: {Me.Bit(z) == r : U32}) -> {N.Other(r) == Me.Bit(Bool.not(z)) : U32}:
  match z e:
    case True{} e:
      (%e : {N.Other(_) == Me.Bit(False{}) : U32}; {==})
    case False{} e:
      (%e : {N.Other(_) == Me.Bit(True{}) : U32}; {==})

def lt.self(l: Nat) -> {Nat.is_lt(l, l) == False{} : Bool}:
  match l:
    case 0n:
      {==}
    case 1n+(+p):
      lt.self(p)

def not.le(w: Nat, l: Nat, h: Li.Le(1n+l, w)) -> {Nat.is_le(w, l) == False{} : Bool}:
  match w l h:
    case 0n +l0 h:
      K.ff({Nat.is_le(0n, l0) == False{} : Bool}, h)
    case 1n+(+p) 0n _:
      {==}
    case 1n+(+p) 1n+(+q) h:
      not.le(p, q, h)

def both.no(z: Bool, +r: U32) -> {Bool.pick(U32, z && (False{} || False{}), r, N.Other(r)) == N.Other(r) : U32}:
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

# The bank
# --------

def other.bit(+r: U32, +h: S.Yes(U32.is_lt(r, 2))) -> {N.Other(r) == Me.Bit(Bool.not(U32.is_eq(r, 1))) : U32}:
  other.at(U32.is_eq(r, 1), r, Br.bit.of(r, h))

def bank.pick(z: Bool, +p: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +o: Nat, +w: Nat, +e: {Nat.is_eq(l, 1n+p) == z : Bool}, a: S.Bank.of(bs, two, N.Bank.next(r, o, w, 1n+p), 1n+p), h: Li.Le(l, 1n+p), next: Li.Le(l, p) -> S.Bank.of(bs, two, N.Bank.next(r, o, w, l), l)) -> S.Bank.of(bs, two, N.Bank.next(r, o, w, l), l):
  match z:
    case True{}:
      %Equal.sym(Nat, l, 1n+p, K.eq.nat(l, 1n+p, e)) : S.Bank.of(bs, two, N.Bank.next(r, o, w, _), _)
      a
    case False{}:
      next(Bu.less.next(l, p, h, e))

def bank.at(k: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +o: Nat, +w: Nat, +l1: Li.Le(1n, l), b: N.Banks.next(k, bs, two, r, o, w), h: Li.Le(l, k)) -> S.Bank.of(bs, two, N.Bank.next(r, o, w, l), l):
  match k b:
    case 0n _:
      K.ff(S.Bank.of(bs, two, N.Bank.next(r, o, w, l), l), K.le.trans(1n, l, 0n, l1, h))
    case 1n+(+p) Tuple{a, +more}:
      bank.pick(Nat.is_eq(l, 1n+p), p, l, bs, two, r, o, w, {==}, a, h, g => bank.at(p, l, bs, two, r, o, w, l1, more, g))

def next.own(+r: U32, +w: Nat, +l: Nat, +hw: Li.Le(1n+l, w)) -> {N.Bank.next(r, l, w, l) == N.Other(r) : U32}:
  %Equal.sym(Bool, Nat.is_lt(l, l), False{}, lt.self(l)) : {Bool.pick(U32, Nat.is_le(1n, l) && (_ || Nat.is_le(w, l)), r, N.Other(r)) == N.Other(r) : U32}
  %Equal.sym(Bool, Nat.is_le(w, l), False{}, not.le(w, l, hw)) : {Bool.pick(U32, Nat.is_le(1n, l) && _, r, N.Other(r)) == N.Other(r) : U32}
  both.no(Nat.is_le(1n, l), r)

# the lane that has its turn now reads the other bank
def bank(+bs: Mm.Buffers, +two: Nat, +l: Nat, +r: U32, +w: Nat, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +hw: Li.Le(1n+l, w), h: N.Banks.now(bs, two, r, l, w)) -> Bn.Bank.of(bs, two, Bool.not(U32.is_eq(r, 1)), l):
  match h:
    case Tuple{+hr, Tuple{_, +more}}:
      Br.bank.slot(bs, two, Bool.not(U32.is_eq(r, 1)), l, f, (%Equal.trans(U32, N.Bank.next(r, l, w, l), N.Other(r), Me.Bit(Bool.not(U32.is_eq(r, 1))), next.own(r, w, l, hw), other.bit(r, hr)) : S.Bank.of(bs, two, _, l); bank.at(63n, l, bs, two, r, l, w, l1, more, lt)))

# The words of the first lane
# ---------------------------

def of.link(+bs: Mm.Buffers, +two: Nat, +r: U32, +b: Bool, +c: Nat, +i: U32, +x: U32, +er: {r == Me.Bit(b) : U32}, +e: {U32.add(i, Me.Bit(b)) == Gr.U(Nat.add(c, A.One(b))) : U32}, h: S.Link.is(bs, two, U32.add(i, r), x)) -> Bt.Slot.is(bs, two, 0n, Nat.add(c, A.One(b)), x):
  Sw.first.slot(bs, two, Nat.add(c, A.One(b)), x, (%e : S.Link.is(bs, two, _, x); %er : S.Link.is(bs, two, U32.add(i, _), x); h))

def at.width(b: Bool) -> {U32.add(G.At.width(), Me.Bit(b)) == Gr.U(Nat.add(82n, A.One(b))) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Width(+bs: Mm.Buffers, +two: Nat, +b: Bool, +w: Nat) -> Data:
  Sigma<&2, &2, Nat, u => K.P2(Li.Le(u, w), Bt.Slot.is(bs, two, 0n, Nat.add(82n, A.One(b)), Gr.U(u)))>

def back(+x: U32) -> {Gr.U(U32.to_nat(x)) == x : U32}:
  Ar.as.nat(x)

def width(+bs: Mm.Buffers, +two: Nat, +r: U32, +b: Bool, +w: Nat, +er: {r == Me.Bit(b) : U32},
  h: Gc.Alt(Gc.And({U32.is_eq(0, G.Mode.many()) == False{} : Bool}, Hp.Ex(U32, x => Gc.And(S.Link.is(bs, two, U32.add(G.At.width(), r), x), Gc.Le(U32.to_nat(x), w)))), S.Link.is(bs, two, U32.add(G.At.width(), r), Gr.U(w)))) -> Width(bs, two, b, w):
  match h:
    case Inl{Tuple{_, Tuple{+x, Tuple{+k, +le}}}}:
      (U32.to_nat(x), (le, (%Equal.sym(U32, Gr.U(U32.to_nat(x)), x, back(x)) : Bt.Slot.is(bs, two, 0n, Nat.add(82n, A.One(b)), _); of.link(bs, two, r, b, 82n, G.At.width(), x, er, at.width(b), k))))
    case Inr{+k}:
      (w, (K.le.refl(w), of.link(bs, two, r, b, 82n, G.At.width(), Gr.U(w), er, at.width(b), k)))

def Told(+bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +w: Nat) -> Data:
  Sigma<&2, &2, Nat, u => K.P2(Li.Le(u, w), Rd.Told(bs, two, b, e, u))>

def told.of(+bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +w: Nat, +a: Bt.Slot.is(bs, two, 0n, Nat.add(50n, A.One(b)), e), +c: Bt.Slot.is(bs, two, 0n, Nat.add(52n, A.One(b)), 0), h: Width(bs, two, b, w)) -> Told(bs, two, b, e, w):
  match h:
    case Tuple{+u, Tuple{+le, +k}}:
      (u, (le, (a, (c, k))))

def told(+bs: Mm.Buffers, +two: Nat, +r: U32, +b: Bool, +e: U32, +w: Nat, +er: {r == Me.Bit(b) : U32}, h: N.Firsts(bs, two, r, e, w, 0, 0, 0, 0)) -> Told(bs, two, b, e, w):
  match h:
    case Tuple{+k1, Tuple{+k2, +k3}}:
      told.of(bs, two, b, e, w, of.link(bs, two, r, b, 50n, G.At.epochs(), e, er, Wd.at.epochs(b), k1), of.link(bs, two, r, b, 52n, G.At.pieces(), 0, er, Wd.at.pieces(b), k3), width(bs, two, r, b, w, er, k2))

# The boards
# ----------

# what the lane l shows: nothing
def Shows(+bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +l: Nat) -> Data:
  Sigma<&2, &2, U32, x => K.P2({U32.and(x, 29) == 0 : U32}, Sigma<&2, &2, U32, w => K.P2(Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w), {x == Bt.Counted(w, e) : U32})>)>

def shows.alt(+bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +l: Nat, +w: U32, +sl: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w), h: Gc.Alt(Gc.And(N.Board.epoch(w, U32.sub(e, 1)), S.Yes(U32.is_lt(0, e))), Gc.And(N.Board.epoch(w, e), {U32.and(w, 29) == 0 : U32}))) -> Shows(bs, two, b, e, l):
  match h:
    case Inl{Tuple{+q, _}}:
      (0, ({==}, (w, (sl, Bo.counted.no(w, e, q)))))
    case Inr{Tuple{+q, +z}}:
      (w, (z, (w, (sl, Bo.counted.yes(w, e, q)))))

def shows(+bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +l: Nat, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), h: N.Board.quiet(bs, two, Me.Bit(b), e, l)) -> Shows(bs, two, b, e, l):
  match h:
    case Tuple{+v, Tuple{+vw, Tuple{+w, Tuple{+k, +a}}}}:
      shows.alt(bs, two, b, e, l, w, Sw.link.slot(bs, l, two, v, Bt.Place(b, 0n), w, f, vw, (%Bo.place.zero(b) : S.Link.is(v, two, _, w); k)), a)

def quiet.if(z: Bool, +p: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +ez: {Nat.is_eq(l, p) == z : Bool}, a: N.Board.quiet(bs, two, r, e, p), h: Li.Le(1n+l, 1n+p), next: Li.Le(1n+l, p) -> N.Board.quiet(bs, two, r, e, l)) -> N.Board.quiet(bs, two, r, e, l):
  match z:
    case True{}:
      %Equal.sym(Nat, l, p, K.eq.nat(l, p, ez)) : N.Board.quiet(bs, two, r, e, _)
      a
    case False{}:
      next(K.lt.le(l, p, K.lt.before(l, p, K.le.lt(l, 1n+p, h), ez)))

def quiet.at(k: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, a: N.Boards.quiet(k, bs, two, r, e), h: Li.Le(1n+l, k)) -> N.Board.quiet(bs, two, r, e, l):
  match k a:
    case 0n _:
      K.ff(N.Board.quiet(bs, two, r, e, l), h)
    case 1n+(+p) Tuple{b, +more}:
      quiet.if(Nat.is_eq(l, p), p, l, bs, two, r, e, {==}, b, h, g => quiet.at(p, l, bs, two, r, e, more, g))

def Listed(+n: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32) -> Data:
  Sigma<&2, &2, Xs(), xs => K.P2({List.length(&2, U32, xs) == n : Nat}, K.P2(If.Calm(xs), Bt.Shown(xs, l, bs, two, b, e)))>

def listed.next(+n: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, a: Shows(bs, two, b, e, l), r: Listed(n, 1n+l, bs, two, b, e)) -> Listed(1n+n, l, bs, two, b, e):
  match a r:
    case Tuple{+x, Tuple{+z, s}} Tuple{+xs, Tuple{+len, Tuple{+ca, sh}}}:
      (Con{x, xs}, (Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, U32, xs), n, len), ((z, ca), (s, sh))))

# LEMMA. The boards of n lanes from the lane l on
def listed(n: Nat, +l: Nat, +k: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +a: N.Boards.quiet(k, bs, two, Me.Bit(b), e), +h: Li.Le(Nat.add(n, l), k)) -> Listed(n, l, bs, two, b, e):
  match n:
    case 0n:
      (Nil{}, ({==}, (Unit{}, Unit{})))
    case 1n+(+p):
      +g = {(%Equal.sym(Nat, Nat.add(p, 1n+l), 1n+Nat.add(p, l), K.add.succ(p, l)) : Li.Le(_, k); h) : Li.Le(Nat.add(p, 1n+l), k)}
      listed.next(p, l, bs, two, b, e, shows(bs, two, b, e, l, f, quiet.at(k, l, bs, two, Me.Bit(b), e, a, K.le.trans(1n+l, Nat.add(p, 1n+l), k, K.le.right(p, 1n+l), g))), listed(p, 1n+l, k, bs, two, b, e, f, a, g))
