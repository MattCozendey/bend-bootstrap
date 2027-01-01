# The state of the last dispatch, when the first lane has saved its words
# ======================================================================
#
# bs: the buffers before the dispatch, ds: those when the first lane came to the call, us: those after L.Save.code of ./lanes_lane.bend. The save writes six links only. So of the first slice the links of the last dispatch stay, and of the
# other slices all. Here: the lanes that rest, both banks and the boards are in us as they were in bs (Before of ./lanes_boots_mids.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/u32.bend as U3
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_idle_after.bend as Af
import ./lanes_boots_near.bend as Ne
import ./lanes_boots_loop.bend as Bl
import ./lanes_boots_act.bend as Ac
import ./lanes_boots_close.bend as Cl
import ./lanes_boots_first.bend as Bf
import ./lanes_boots_halt.bend as Hl
import ./lanes_boots_mid.bend as Md
import ./lanes_still.bend as Q2
import ./lanes_save_sees.bend as Sv
import ./lanes_saves_on.bend as So
import ./lanes_start_saved.bend as Sa

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# The links that stay
# -------------------

def Links() -> List<&2, Nat>:
  [17n, 47n, 48n, 50n, 51n, 52n, 53n, 57n, 80n, 82n, 83n, 84n, 90n, 91n, 92n, 93n, 94n, 95n, 100n, 104n, 109n, 114n, 119n, 124n, 125n, 127n]

def Fine(xs: List<&2, Nat>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Gc.And(K.P2(Gc.Le(1n+x, 128n), K.P2(Sv.Other(Gr.U(x)), {Q2.Has(Hl.Asked.links(), x) == True{} : Bool})), Fine(rest))

# of one link, in the view
def same(+two: Nat, +vs: Vs(), +w: Mm.Buffers, +i: Nat, +sz: So.Sized(two, w), +hi: Gc.Le(1n+i, 128n), o: Sv.Other(Gr.U(i))) -> Hl.Link.same(two, w, So.Out(two, vs, w), i):
  %Gr.add.nat(Sl.Slice.links(two), i) : {Me.Read(w, 0, _) == Me.Read(So.Out(two, vs, w), 0, _) : Mu()}
  Equal.sym(Mu(), S.Link(So.Out(two, vs, w), two, Gr.U(i)), S.Link(w, two, Gr.U(i)), Sa.stays(two, vs, w, i, sz, hi, o))

def carried.of(xs: List<&2, Nat>, +two: Nat, +vs: Vs(), +w: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +us: Mm.Buffers, +sz: So.Sized(two, w), +vw: S.View.of(ds, 0n, two, w), +uw: S.View.of(us, 0n, two, So.Out(two, vs, w)), +ca: Hl.Carried(Hl.Asked.links(), two, bs, ds), f: Fine(xs)) ->
  Hl.Carried(xs, two, bs, us):
  match xs f:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{Tuple{+hi, Tuple{+o, +h}}, more}:
      +j = {Gr.U(Nat.add(Sl.Slice.links(two), x)) : U32}
      (Equal.trans(Mu(), Me.Read(bs, 0, j), Me.Read(ds, 0, j), Me.Read(us, 0, j), Hl.carry.of(Hl.Asked.links(), x, two, bs, ds, ca, h), Hl.all(two, ds, w, w, So.Out(two, vs, w), us, x, hi, vw, uw, {==}, same(two, vs, w, x, sz, hi, o))),
        carried.of(rest, two, vs, w, bs, ds, us, sz, vw, uw, ca, more))

# LEMMA
def carried(+two: Nat, +vs: Vs(), +w: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +us: Mm.Buffers, +sz: So.Sized(two, w), +vw: S.View.of(ds, 0n, two, w), +uw: S.View.of(us, 0n, two, So.Out(two, vs, w)), +ca: Hl.Carried(Hl.Asked.links(), two, bs, ds)) -> Hl.Carried(Links(), two, bs, us):
  carried.of(Links(), two, vs, w, bs, ds, us, sz, vw, uw, ca,
    (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), (({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), {==})), Unit{})))))))))))))))))))))))))))

def carry(+two: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +i: Nat, +x: U32, +o: {Q2.Has(Links(), i) == True{} : Bool}, +h: Hl.Carried(Links(), two, bs, us), a: S.Link.is(bs, two, Gr.U(i), x)) -> S.Link.is(us, two, Gr.U(i), x):
  Ne.control.link(two, us, i, x, (%Hl.carry.of(Links(), i, two, bs, us, h, o) : {_ == Some{x} : Mu()}; Ne.link.control(two, bs, i, x, a)))

def num.back(+i: U32) -> {Gr.U(U32.to_nat(i)) == i : U32}:
  Equal.trans(U32, Gr.U(U32.to_nat(i)), U32.from_nat(U32.to_nat(i)), i, Equal.sym(U32, U32.from_nat(U32.to_nat(i)), Gr.U(U32.to_nat(i)), Nm.u32.from(U32.to_nat(i))), U3.back(i))

# for a link that is a number of 32 bits
def carry.num(+two: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +i: U32, +x: U32, +o: {Q2.Has(Links(), U32.to_nat(i)) == True{} : Bool}, +h: Hl.Carried(Links(), two, bs, us), +a: S.Link.is(bs, two, i, x)) -> S.Link.is(us, two, i, x):
  +e = num.back(i)
  %e : S.Link.is(us, two, _, x)
  carry(two, bs, us, U32.to_nat(i), x, o, h, (%Equal.sym(U32, Gr.U(U32.to_nat(i)), i, e) : S.Link.is(bs, two, _, x); a))

# The banks
# ---------

def width(+two: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +i: Nat, +w0: Nat, +o: {Q2.Has(Links(), i) == True{} : Bool}, +ca: Hl.Carried(Links(), two, bs, us), h: Cl.Width(bs, two, Gr.U(i), w0)) -> Cl.Width(us, two, Gr.U(i), w0):
  match h:
    case Inl{Tuple{+n, Tuple{+x, Tuple{+a, +l}}}}:
      Inl{(n, (x, (carry(two, bs, us, i, x, o, ca, a), l)))}
    case Inr{+a}:
      Inr{carry(two, bs, us, i, Gr.U(w0), o, ca, a)}

def firsts(b: Bool, +two: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +e: U32, +w0: Nat, +ca: Hl.Carried(Links(), two, bs, us), f: N.Firsts(bs, two, Me.Bit(b), e, w0, 0, 0, 0, 0)) -> N.Firsts(us, two, Me.Bit(b), e, w0, 0, 0, 0, 0):
  match b f:
    case True{} Tuple{+f1, Tuple{+f2, +f3}}:
      (carry(two, bs, us, 51n, e, {==}, ca, f1), (width(two, bs, us, 83n, w0, {==}, ca, f2), carry(two, bs, us, 53n, N.Pieces.word(0, 0, 0, 0), {==}, ca, f3)))
    case False{} Tuple{+f1, Tuple{+f2, +f3}}:
      (carry(two, bs, us, 50n, e, {==}, ca, f1), (width(two, bs, us, 82n, w0, {==}, ca, f2), carry(two, bs, us, 52n, N.Pieces.word(0, 0, 0, 0), {==}, ca, f3)))

def board(b: Bool, +two: Nat, +e: U32, +bs: Mm.Buffers, +us: Mm.Buffers, +v: Mm.Buffers, +uw: S.View.of(us, 0n, two, v), +ca: Hl.Carried(Links(), two, bs, us), x: N.Board.quiet(bs, two, Me.Bit(b), e, 0n)) -> N.Board.quiet(us, two, Me.Bit(b), e, 0n):
  match b x:
    case True{} Tuple{+v0, Tuple{+vw, Tuple{+x, Tuple{+l, +a}}}}:
      (v, (uw, (x, (Bf.in.u(two, v, us, 114n, x, {==}, uw, carry(two, bs, us, 114n, x, {==}, ca, Hl.of.view(two, v0, bs, 114n, x, {==}, vw, l))), a))))
    case False{} Tuple{+v0, Tuple{+vw, Tuple{+x, Tuple{+l, +a}}}}:
      (v, (uw, (x, (Bf.in.u(two, v, us, 109n, x, {==}, uw, carry(two, bs, us, 109n, x, {==}, ca, Hl.of.view(two, v0, bs, 109n, x, {==}, vw, l))), a))))

# the link of the first lane for the class of a lane stays
def Classes(k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++p:
      Q2.Has(Links(), U32.to_nat(U32.add(G.At.away(), S.Class(1n+p)))) && Classes(p)

def bank(+p: Nat, +two: Nat, +b: U32, +bs: Mm.Buffers, +us: Mm.Buffers, +d1: Mm.Buffer, +d2: Mm.Buffer, +d3: Mm.Buffer, +hp: Li.Le(2n+p, 64n), +s: Af.Slices.kept(64n, 0n, two, bs, us), +t: Md.Three(us, d1, d2, d3), +ca: Hl.Carried(Links(), two, bs, us),
  +o: {Q2.Has(Links(), U32.to_nat(U32.add(G.At.away(), S.Class(1n+p)))) == True{} : Bool}, h: S.Bank.of(bs, two, b, 1n+p)) -> S.Bank.of(us, two, b, 1n+p):
  match h:
    case Tuple{+v, Tuple{+vw, Tuple{+x, Tuple{+y, Tuple{+a, Tuple{+c, +e}}}}}}:
      +v2 = Md.Swap(v, d1, d2, d3)
      (v2, (Md.view.of(1n+p, two, v, bs, us, d1, d2, d3, hp, {==}, s, t, vw), (x, (y, (Ac.link.at(v, v2, two, G.At.parity(), x, Md.swap.zero(v, d1, d2, d3), a), (carry.num(two, bs, us, U32.add(G.At.away(), S.Class(1n+p)), y, o, ca, c), e))))))

def banks.next(k: Nat, +two: Nat, +r: U32, +o: Nat, +n: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +d1: Mm.Buffer, +d2: Mm.Buffer, +d3: Mm.Buffer, +hk: Li.Le(1n+k, 64n), +hc: S.Yes(Classes(k)), +s: Af.Slices.kept(64n, 0n, two, bs, us), +t: Md.Three(us, d1, d2, d3), +ca: Hl.Carried(Links(), two, bs, us),
  h: N.Banks.next(k, bs, two, r, o, n)) -> N.Banks.next(k, us, two, r, o, n):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+x, rest}:
      +q = Q2.Has(Links(), U32.to_nat(U32.add(G.At.away(), S.Class(1n+p))))
      (bank(p, two, N.Bank.next(r, o, n, 1n+p), bs, us, d1, d2, d3, hk, s, t, ca, K.and.l(q, Classes(p), hc), x), banks.next(p, two, r, o, n, bs, us, d1, d2, d3, K.le.trans(1n+p, 2n+p, 64n, K.le.succ(1n+p, 1n+p, K.le.refl(1n+p)), hk), K.and.r(q, Classes(p), hc), s, t, ca, rest))

def banks(+two: Nat, +r: U32, +o: Nat, +n: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +d1: Mm.Buffer, +d2: Mm.Buffer, +d3: Mm.Buffer, +s: Af.Slices.kept(64n, 0n, two, bs, us), +t: Md.Three(us, d1, d2, d3), +ca: Hl.Carried(Links(), two, bs, us), h: N.Banks.now(bs, two, r, o, n)) -> N.Banks.now(us, two, r, o, n):
  match h:
    case Tuple{+lt, Tuple{+a, rest}}:
      (lt, (carry(two, bs, us, 48n, N.Bank.next(r, o, n, 0n), {==}, ca, a), banks.next(63n, two, r, o, n, bs, us, d1, d2, d3, {==}, {==}, s, t, ca, rest)))
