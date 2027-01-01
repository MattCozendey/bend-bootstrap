# What the writes of a turn leave
# ===============================
#
# A turn of the start writes some low words of control, and nothing else. Then the other words, the buffers and the words behind the machine are as before, and with them most of a place of ./lanes_boot_steps.bend.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ./lanes_control_zero.bend as Ze
import ./lanes_first_turn.bend as Ft
import ./lanes_grow_break.bend as Gb
import ./lanes_solo.bend as So
import ./lanes_state.bend as S

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Mu() -> Data:
  Maybe<&2, U32>

# w is v after writes to the words js of control
def Puts(js: List<&2, U32>, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match js:
    case Nil{}:
      {v == w : Mm.Buffers}
    case Con{+j, rest}:
      Hp.Ex(U32, x => Hp.Ex(Mm.Buffers, d => Gc.And(S.Yes(U32.is_lt(j, 127)), Gc.And({Me.Write(v, 0, j, x) == Some{d} : Maybe<&2, Mm.Buffers>}, Puts(rest, d, w)))))

def Away(js: List<&2, U32>, +i: U32) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{j, rest}:
      Bool.not(U32.is_eq(i, j)) && Away(rest, i)

def apart(+i: U32, +j: U32, h: S.Yes(Bool.not(U32.is_eq(i, j)))) -> {W.Apart(0, j, 0, i) == True{} : Bool}:
  h

def word(js: List<&2, U32>, +v: Mm.Buffers, +w: Mm.Buffers, +i: U32, h: Puts(js, v, w), +a: S.Yes(Away(js, i))) -> {Me.Read(v, 0, i) == Me.Read(w, 0, i) : Mu()}:
  match js:
    case Nil{}:
      Equal.cong(Mm.Buffers, Mu(), d => Me.Read(d, 0, i), v, w, h)
    case Con{+j, +rest}:
      (+x, (+d, (_, (e, r)))) = h
      Equal.trans(Mu(), Me.Read(v, 0, i), Me.Read(d, 0, i), Me.Read(w, 0, i), Equal.sym(Mu(), Me.Read(d, 0, i), Me.Read(v, 0, i), W.other(v, 0, j, x, d, 0, i, e, apart(i, j, K.and.l(Bool.not(U32.is_eq(i, j)), Away(rest, i), a)))),
        word(rest, d, w, i, r, K.and.r(Bool.not(U32.is_eq(i, j)), Away(rest, i), a)))

# a word behind them
def high.one(+i: U32, +j: U32, +l: S.Yes(U32.is_lt(j, 127)), +n: {U32.is_lt(i, 127) == False{} : Bool}, b: Bool, e: {U32.is_eq(i, j) == b : Bool}) -> S.Yes(Bool.not(b)):
  match b e:
    case False{} _:
      {==}
    case True{} e:
      K.ft(S.Yes(False{}), Equal.trans(Bool, True{}, U32.is_lt(i, 127), False{}, (%Equal.sym(U32, i, j, Q.eq.of(i, j, e)) : {True{} == U32.is_lt(_, 127) : Bool}; Equal.sym(Bool, U32.is_lt(j, 127), True{}, l)), n))

def high(js: List<&2, U32>, +v: Mm.Buffers, +w: Mm.Buffers, +i: U32, h: Puts(js, v, w), +n: {U32.is_lt(i, 127) == False{} : Bool}) -> S.Yes(Away(js, i)):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      (+x, (+d, (+l, (_, r)))) = h
      K.and.i(Bool.not(U32.is_eq(i, j)), Away(rest, i), high.one(i, j, l, n, U32.is_eq(i, j), {==}), high(rest, d, w, i, r, n))

def size(js: List<&2, U32>, +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, h: Puts(js, v, w)) -> {W.Size(v, b) == W.Size(w, b) : Mu()}:
  match js:
    case Nil{}:
      Equal.cong(Mm.Buffers, Mu(), d => W.Size(d, b), v, w, h)
    case Con{+j, +rest}:
      (+x, (+d, (_, (e, r)))) = h
      Equal.trans(Mu(), W.Size(v, b), W.Size(d, b), W.Size(w, b), Equal.sym(Mu(), W.Size(d, b), W.Size(v, b), W.size(v, 0, j, x, d, b, e)), size(rest, d, w, b, r))

# the other buffers
def beside.one(+v: Mm.Buffers, +j: U32, +x: U32, +d: Mm.Buffers, +b: U32, +n: {U32.is_eq(b, 0) == False{} : Bool}, h: W.Changed(v, 0, j, x, d)) -> {Mm.Buffers.at(v, b) == Mm.Buffers.at(d, b) : MB()}:
  (+c, (_, (_, e))) = h
  %e : {Mm.Buffers.at(v, b) == Mm.Buffers.at(_, b) : MB()}
  Equal.sym(MB(), Mm.Buffers.at(W.Written(v, 0, j, x, c), b), Mm.Buffers.at(v, b), W.with.other(v, 0, Mm.Buffer.with_word(c, j, Me.Word.of(x)), b, n))

def beside(js: List<&2, U32>, +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +n: {U32.is_eq(b, 0) == False{} : Bool}, h: Puts(js, v, w)) -> {Mm.Buffers.at(v, b) == Mm.Buffers.at(w, b) : MB()}:
  match js:
    case Nil{}:
      Equal.cong(Mm.Buffers, MB(), d => Mm.Buffers.at(d, b), v, w, h)
    case Con{+j, +rest}:
      (+x, (+d, (_, (e, r)))) = h
      Equal.trans(MB(), Mm.Buffers.at(v, b), Mm.Buffers.at(d, b), Mm.Buffers.at(w, b), beside.one(v, j, x, d, b, n, W.changed(v, 0, j, x, d, e)), beside(rest, d, w, b, n, r))

def zeros(js: List<&2, U32>, +v: Mm.Buffers, +w: Mm.Buffers, h: Puts(js, v, w), z: Ze.Zeros(v)) -> Ze.Zeros(w):
  match js:
    case Nil{}:
      (%h : Ze.Zeros(_); z)
    case Con{+j, +rest}:
      (+x, (+d, (_, (e, r)))) = h
      zeros(rest, d, w, r, Ze.write(v, 0, j, x, d, e, z))

# The words behind the machine
# ----------------------------

def both(n: Nat, +js: List<&2, U32>, +v: Mm.Buffers, +w: Mm.Buffers, +o: Nat, +m: U32, +lo: Gc.Le(127n, o), +h: Puts(js, v, w), +le: Gc.Le(n, Nat.sub(U32.to_nat(m), o))) -> S.Words.both(n, v, 0, o, w, 0, o):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +l1 = {As.sub.lt(o, p, U32.to_nat(m), le) : Gc.Le(1n+Nat.add(o, p), U32.to_nat(m))}
      +f = {Nm.fits.le(Nu.n32(), Nat.add(o, p), U32.to_nat(m), K.le.trans(Nat.add(o, p), 1n+Nat.add(o, p), U32.to_nat(m), K.le.succ(Nat.add(o, p), Nat.add(o, p), K.le.refl(Nat.add(o, p))), l1), Gb.small(m)) : S.Yes(Nm.fits(Nu.n32(), Nat.add(o, p)))}
      +n0 = {Ft.no.lt(Nat.add(o, p), 127n, f, {==}, K.le.trans(127n, o, Nat.add(o, p), lo, K.le.add(o, p))) : {U32.is_lt(Gr.U(Nat.add(o, p)), 127) == False{} : Bool}}
      (word(js, v, w, Gr.U(Nat.add(o, p)), h, high(js, v, w, Gr.U(Nat.add(o, p)), h, n0)),
        both(p, js, v, w, o, m, lo, h, K.le.trans(p, 1n+p, Nat.sub(U32.to_nat(m), o), K.le.succ(p, p, K.le.refl(p)), le)))

def links.low(+two: Nat) -> Gc.Le(127n, Sl.Slice.links(two)):
  K.le.trans(127n, 128n, Sl.Slice.links(two), {==}, K.le.add(128n, Nat.mul(32n, two)))

def behind(+js: List<&2, U32>, +v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +n: U32, +e: {W.Size(v, 0) == Some{n} : Mu()}, +h: Puts(js, v, w)) -> So.Behind.same(two, v, w):
  (n, (e, both(Nat.sub(U32.to_nat(n), Sl.Slice.links(two)), js, v, w, Sl.Slice.links(two), n, links.low(two), h, K.le.refl(Nat.sub(U32.to_nat(n), Sl.Slice.links(two))))))

# the word i of the links
def link(+js: List<&2, U32>, +v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +i: Nat, +f: S.Yes(Nm.fits(Nu.n32(), Nat.add(Sl.Slice.links(two), i))), +h: Puts(js, v, w)) -> {S.Link(v, two, Gr.U(i)) == S.Link(w, two, Gr.U(i)) : Mu()}:
  +o = Sl.Slice.links(two)
  %Gr.nat(o, i) : {Me.Read(v, 0, _) == Me.Read(w, 0, _) : Mu()}
  word(js, v, w, Gr.U(Nat.add(o, i)), h, high(js, v, w, Gr.U(Nat.add(o, i)), h, Ft.no.lt(Nat.add(o, i), 127n, f, {==}, K.le.trans(127n, o, Nat.add(o, i), links.low(two), K.le.add(o, i)))))
