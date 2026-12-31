import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/banks.bend as Bk
import ../../Machine/proofs/banks_steps_text.bend as X
import ../../Machine/proofs/banks_steps.bend as St
import ../../Machine/proofs/width.bend as Wi
import ../../Machine/proofs/width_text.bend as Wt
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M

# The words of control that ../../Machine/proofs speaks of, in the words of the state
# ===================================================================================
#
# There, Slot(bs, two, l, i) is the word i behind the machine of the lane l, and a bank is a Bool. Here, that word is a Link of a View, and a bank is a word.

# The banks
# ---------

def class.word(+c: Nat) -> {U32.add(90, U32.from_nat(c)) == Gr.U(Nat.add(90n, c)) : U32}:
  %Equal.sym(U32, U32.from_nat(c), Gr.U(c), Nu.u32.from(c)) : {U32.add(90, _) == Gr.U(Nat.add(90n, c)) : U32}
  Equal.sym(U32, Gr.U(Nat.add(90n, c)), U32.add(90, Gr.U(c)), Gr.nat(90n, c))

def bank.slot(+bs: Mm.Buffers, +two: Nat, +b: Bool, +l: Nat, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), h: S.Bank.of(bs, two, Me.Bit(b), l)) -> Bn.Bank.of(bs, two, b, l):
  match h:
    case (+v, (vw, (+x, (+y, (a, (c, e)))))):
      (x, (y, (Sw.link.slot(bs, l, two, v, 48n, x, f, vw, a), (Sw.first.slot(bs, two, Nat.add(90n, Bn.Class(l)), y, (%class.word(Bn.Class(l)) : S.Link.is(bs, two, _, y); c)), e))))

def bank.link(+bs: Mm.Buffers, +two: Nat, +b: Bool, +l: Nat, +v: Mm.Buffers, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +vw: S.View.of(bs, l, two, v), h: Bn.Bank.of(bs, two, b, l)) -> S.Bank.of(bs, two, Me.Bit(b), l):
  match h:
    case (+x, (+y, (a, (c, e)))):
      (v, (vw, (x, (y, (Sw.slot.link(bs, l, two, v, 48n, x, f, {==}, vw, a), ((%Equal.sym(U32, U32.add(90, U32.from_nat(Bn.Class(l))), Gr.U(Nat.add(90n, Bn.Class(l))), class.word(Bn.Class(l))) : S.Link.is(bs, two, _, y); Sw.first.link(bs, two, Nat.add(90n, Bn.Class(l)), y, c)), e))))))

def next.pick(q: Bool, +r: Bool) -> {Me.Bit(Bool.pick(Bool, q, r, Bool.not(r))) == Bool.pick(U32, q, Me.Bit(r), N.Other(Me.Bit(r))) : U32}:
  match q:
    case True{}:
      {==}
    case False{}:
      Equal.sym(U32, N.Other(Me.Bit(r)), Me.Bit(Bool.not(r)), Bk.other(r))

def next.word(+r: Bool, +o: Nat, +w: Nat, +l: Nat) -> {Me.Bit(X.Next(r, o, w, l)) == N.Bank.next(Me.Bit(r), o, w, l) : U32}:
  next.pick(Nat.is_le(1n, o) && (Nat.is_lt(l, o) || Nat.is_le(w, l)), r)

def nexts.slot(k: Nat, +bs: Mm.Buffers, +two: Nat, +r: Bool, +o: Nat, +w: Nat, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), h: N.Banks.next(k, bs, two, Me.Bit(r), o, w)) -> X.Nexts(k, bs, two, r, o, w):
  match k h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{a, more}:
      (bank.slot(bs, two, X.Next(r, o, w, 1n+p), 1n+p, f, (%Equal.sym(U32, Me.Bit(X.Next(r, o, w, 1n+p)), N.Bank.next(Me.Bit(r), o, w, 1n+p), next.word(r, o, w, 1n+p)) : S.Bank.of(bs, two, _, 1n+p); a)), nexts.slot(p, bs, two, r, o, w, f, more))

def next.view.of(+two: Nat, +b: Bool, +l: Nat, +cs: Mm.Buffers, sm: Sw.Small(two), u: Sigma<&2, &2, Mm.Buffers, u => S.View.of(cs, l, two, u)>, new: Bn.Bank.of(cs, two, b, l)) -> S.Bank.of(cs, two, Me.Bit(b), l):
  match sm u:
    case Tuple{+f, _} Tuple{+u, +vw}:
      bank.link(cs, two, b, l, u, f, vw, new)

def next.view(+two: Nat, +b: Bool, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +c: U32, +sm: Sw.Small(two), +e: {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, old: S.Bank.of(bs, two, c, l), new: Bn.Bank.of(cs, two, b, l)) -> S.Bank.of(cs, two, Me.Bit(b), l):
  match old:
    case (+v, (vw, _)):
      next.view.of(two, b, l, cs, sm, Sw.view.move(l, two, v, bs, cs, sm, vw, e), new)

# the views of bs, and the words of cs
def nexts.link(k: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +r: Bool, +o: Nat, +w: Nat, +sm: Sw.Small(two), +e: {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, h: N.Banks.next(k, bs, two, Me.Bit(r), o, w), g: X.Nexts(k, cs, two, r, 1n+o, w)) -> N.Banks.next(k, cs, two, Me.Bit(r), 1n+o, w):
  match k h g:
    case 0n _ _:
      Unit{}
    case 1n+(+p) Tuple{a, more} Tuple{b, rest}:
      ((%next.word(r, 1n+o, w, 1n+p) : S.Bank.of(cs, two, _, 1n+p); next.view(two, X.Next(r, 1n+o, w, 1n+p), 1n+p, bs, cs, N.Bank.next(Me.Bit(r), o, w, 1n+p), sm, e, a, b)), nexts.link(p, bs, cs, two, r, o, w, sm, e, more, rest))

def bit.nat(n: Nat, h: {Nat.is_lt(n, 2n) == True{} : Bool}) -> {Me.Bit(U32.is_eq(U32.from_nat(n), 1)) == U32.from_nat(n) : U32}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+p):
      K.lt.zero(({Me.Bit(U32.is_eq(U32.from_nat(2n+p), 1)) == U32.from_nat(2n+p) : U32}), p, h)

def bit.of(+r: U32, h: {U32.is_lt(r, 2) == True{} : Bool}) -> {Me.Bit(U32.is_eq(r, 1)) == r : U32}:
  %Nt.from.to(r) : {Me.Bit(U32.is_eq(_, 1)) == _ : U32}
  bit.nat(U32.to_nat(r), (%Nt.lt.to(r, 2) : {_ == True{} : Bool}; h))

def step.of(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +r: Bool, +o: Nat, +w: Nat, +sm: Sw.Small(two), +e: {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, hr: S.Yes(U32.is_lt(Me.Bit(r), 2)), old: N.Banks.next(63n, bs, two, Me.Bit(r), o, w), n: X.Now(cs, two, r, 1n+o, w)) -> N.Banks.now(cs, two, Me.Bit(r), 1n+o, w):
  match n:
    case (a, more):
      (hr, ((%next.word(r, 1n+o, w, 0n) : S.Link.is(cs, two, G.At.parity(), _); Sw.first.link(cs, two, 48n, Me.Bit(X.Next(r, 1n+o, w, 0n)), a)), nexts.link(63n, bs, cs, two, r, o, w, sm, e, old, more)))

def step.bool(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +c: Nat, +r: Bool, +o: Nat, sm: Sw.Small(two), +e: {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, +hc: Li.Le(c, 6n), +ho: {Nat.is_lt(o, Bn.Pow(c)) == True{} : Bool}, h: N.Banks.now(bs, two, Me.Bit(r), o, Bn.Pow(c)), t: X.Took(bs, cs, two, o, Bn.Pow(c))) -> N.Banks.now(cs, two, Me.Bit(r), 1n+o, Bn.Pow(c)):
  match sm h:
    case Tuple{+f, +g} Tuple{hr, (a, +more)}:
      +w = Bn.Pow(c)
      step.of(bs, cs, two, r, o, w, (f, g), e, hr, more, St.steps()(bs)(cs)(two)(c)(r)(o)(hc)(ho)((Sw.first.slot(bs, two, 48n, Me.Bit(X.Next(r, o, w, 0n)), (%Equal.sym(U32, Me.Bit(X.Next(r, o, w, 0n)), N.Bank.next(Me.Bit(r), o, w, 0n), next.word(r, o, w, 0n)) : S.Link.is(bs, two, G.At.parity(), _); a)), nexts.slot(63n, bs, two, r, o, w, f, more)))(t))

def now.low(+bs: Mm.Buffers, +two: Nat, +r: U32, +o: Nat, +w: Nat, h: N.Banks.now(bs, two, r, o, w)) -> S.Yes(U32.is_lt(r, 2)):
  match h:
    case (a, _):
      a

# THE TURN OF THE LANE o KEEPS THE BANKS. Took: what it does to the words 48 of the lanes and to the words 90 to 95 of the first one
def Banks.step() -> Type:
  @+bs: Mm.Buffers -> @+cs: Mm.Buffers -> @+two: Nat -> @+c: Nat -> @+r: U32 -> @+o: Nat -> Sw.Small(two) -> {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>} -> Gc.Le(c, 6n) -> Gc.Lt(o, Bn.Pow(c)) -> N.Banks.now(bs, two, r, o, Bn.Pow(c)) -> X.Took(bs, cs, two, o, Bn.Pow(c)) ->
    N.Banks.now(cs, two, r, 1n+o, Bn.Pow(c))

def banks.step() -> Banks.step():
  +bs => +cs => +two => +c => +r => +o => +sm => +e => +hc => +ho => +h => t =>
    (%bit.of(r, now.low(bs, two, r, o, Bn.Pow(c), h)) : N.Banks.now(cs, two, _, 1n+o, Bn.Pow(c));
     step.bool(bs, cs, two, c, U32.is_eq(r, 1), o, sm, e, hc, ho, (%Equal.sym(U32, Me.Bit(U32.is_eq(r, 1)), r, bit.of(r, now.low(bs, two, r, o, Bn.Pow(c), h))) : N.Banks.now(bs, two, _, o, Bn.Pow(c)); h), t))

# REST.LAW
def rest.of(+n: Nat, +size: U32, +k: Nat, +two: Nat, +w: Nat, +l: Nat, +bs: Mm.Buffers, +hw: Gc.Le(w, l), +hl: Gc.Le(1n+l, n), f: M.Fits(M.Disp{n, size, k}, two, w, bs)) ->
    Sigma<&2, &2, Me.St, x => K.P2({M.Run(M.Disp{n, size, k}, l, bs) == Some{x} : Maybe<&2, Me.St>}, {T.St.buffers(x) == bs : Mm.Buffers})>:
  match f:
    case (e, ((p1, (_, fn)), (_, (room, (code, _))))):
      (Me.St{Wt.Began(n, size), bs}, (Wi.rests()(n)(size)(two)(bs)(l)(k)((%e : Li.Le(_, l); hw))(hl)((K.le.trans(1n, 1n+l, n, K.le.of_zero(l), hl), (fn, (room, code)))), {==}))

def rest.all(+t: N.Turn, d: M.Disp, +l: Nat, +bs: Mm.Buffers, +hw: Gc.Le(M.Turn.w(t), l), hl: Gc.Le(1n+l, M.Disp.n(d)), f: M.Fits(d, M.Turn.two(t), M.Turn.w(t), bs)) -> Sigma<&2, &2, Me.St, x => K.P2({M.Run(d, l, bs) == Some{x} : Maybe<&2, Me.St>}, {T.St.buffers(x) == bs : Mm.Buffers})>:
  match d hl f:
    case M.Disp{+n, +size, +k} +hl +f:
      rest.of(n, size, k, M.Turn.two(t), M.Turn.w(t), l, bs, hw, hl, f)

def rest() -> M.Rest.law():
  +t => +d => +l => +bs => +hw => +hl => f => rest.all(t, d, l, bs, hw, hl, f)
