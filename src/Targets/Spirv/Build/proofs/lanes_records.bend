# lanes: the records of all entries
# =================================
#
# Record of ./lanes_record_code.bend for each of the entries, one after the other. a: where the free memory of the lane starts, in words of the memory; each entry that waits gets the next six. The frames, and the
# words that say where they are, lie before that.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/rows.bend as Ro
import ./lanes_clean_code.bend as Cc
import ./lanes_steps_known.bend as Kn
import ./lanes_show_code.bend as Sc
import ./lanes_record_code.bend as Rc
import ./lanes_state.bend as S
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/refs.bend as Re
import ../../Machine/proofs/slice_view.bend as Vw
import ../../Link/proofs/frames.bend as Fr

# Words of the memory
# -------------------

# the buffer 1 has sz halves of words
def Big(+bs: Mm.Buffers, +sz: Nat) -> Data:
  K.P2({W.Size(bs, 1) == Some{Gr.U(sz)} : Maybe<&2, U32>}, {N.fits(Nu.n30(), sz) == True{} : Bool})

def fits.wide(+n: Nat, h: {N.fits(Nu.n30(), n) == True{} : Bool}) -> {N.fits(Nu.n32(), n) == True{} : Bool}:
  N.fits.le(Nu.n32(), n, Nat.double(Nat.double(n)), Li.le([n], [], Li.E.v{0n}, Li.E.d{Li.E.d{Li.E.v{0n}}}, Unit{}, {==}), No.fits.double(Nat.double(n), Nu.n31(), No.fits.double(n, Nu.n30(), h)))

def in.mem(+bs: Mm.Buffers, +sz: Nat, +n: Nat, h: Big(bs, sz), +le: Gc.Le(1n+n, sz)) -> W.In(bs, 1, Gr.U(n)):
  (e, +f) = h
  +fn = N.fits.le(Nu.n30(), n, sz, K.le.trans(n, 1n+n, sz, Li.le([n], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), le), f)
  (Gr.U(sz), (e, K.and.i(U32.is_lt(Gr.U(n), 1073741824), U32.is_lt(Gr.U(n), Gr.U(sz)), Fr.lt.pow30(n, fn), Vw.u.lt(n, sz, fits.wide(n, fn), fits.wide(sz, f), K.le.lt(n, sz, le)))))

def eight(+a: Nat) -> {Nat.double(Nat.double(Nat.double(a))) == Nat.mul(8n, a) : Nat}:
  +e = {Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}} : Li.E}
  %Li.ev.ex(e, [a]) : {_ == Nat.mul(8n, a) : Nat}
  Li.lineq([a], Li.E.ex(e), Li.Ex.mul{8n, Li.Ex.v{0n}}, {==})

# the address a has 32 bits
def fits.at(+a: Nat, +sz: Nat, +f: {N.fits(Nu.n30(), sz) == True{} : Bool}, +le: Gc.Le(Nat.double(a), sz)) -> {N.fits(Nu.n32(), Nat.mul(8n, a)) == True{} : Bool}:
  %eight(a) : {N.fits(Nu.n32(), _) == True{} : Bool}
  No.fits.double(Nat.double(Nat.double(a)), Nu.n31(), No.fits.double(Nat.double(a), Nu.n30(), N.fits.le(Nu.n30(), Nat.double(a), sz, le, f)))

def right(+a: Nat, +f: Pc.Fits(Nat.mul(8n, a))) -> {O.Right(S.Bytes(a), 2n) == Gr.U(Nat.double(a)) : U32}:
  +d = Nat.double(a)
  Equal.trans(U32, O.Right(S.Bytes(a), 2n), Gr.U(No.halved(2n, Nat.mul(8n, a))), Gr.U(d), Fn.right(2n, Nat.mul(8n, a), f),
    Equal.cong(Nat, U32, m => Gr.U(m), No.halved(2n, Nat.mul(8n, a)), d, (%eight(a) : {No.halved(2n, _) == d : Nat}; Equal.trans(Nat, No.half(No.half(Nat.double(Nat.double(d)))), No.half(Nat.double(d)), d,
      Equal.cong(Nat, Nat, m => No.half(m), No.half(Nat.double(Nat.double(d))), Nat.double(d), Re.half.double(Nat.double(d))), Re.half.double(d)))))

# the word k of the record at a
def spot(+a: Nat, +k: Nat, +f: Pc.Fits(Nat.mul(8n, a))) -> {Rc.Spot(S.Bytes(a), Gr.U(k)) == Gr.U(Nat.add(Nat.double(a), k)) : U32}:
  %Equal.sym(U32, Gr.U(Nat.add(Nat.double(a), k)), U32.add(Gr.U(Nat.double(a)), Gr.U(k)), Gr.nat(Nat.double(a), k)) : {Rc.Spot(S.Bytes(a), Gr.U(k)) == _ : U32}
  Equal.cong(U32, U32, x => U32.add(x, Gr.U(k)), O.Right(S.Bytes(a), 2n), Gr.U(Nat.double(a)), right(a, f))

# The record is apart from the words before it
# --------------------------------------------

def spot.ne(+a: Nat, +k: Nat, +m: Nat, +f: Pc.Fits(Nat.mul(8n, a)), +fk: Pc.Fits(Nat.add(Nat.double(a), k)), +le: Gc.Le(1n+m, Nat.double(a))) -> {U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(k)), Gr.U(m)) == False{} : Bool}:
  +p = Nat.add(Nat.double(a), k)
  +lt = {K.le.trans(1n+m, Nat.double(a), p, le, K.le.add(Nat.double(a), k)) : Gc.Le(1n+m, p)}
  %Equal.sym(U32, Rc.Spot(S.Bytes(a), Gr.U(k)), Gr.U(p), spot(a, k, f)) : {U32.is_eq(_, Gr.U(m)) == False{} : Bool}
  No.eq.sym(Gr.U(m), Gr.U(p), False{}, Vw.u.ne.if(U32.is_eq(Gr.U(m), Gr.U(p)), m, p, N.fits.le(Nu.n32(), m, p, K.le.trans(m, 1n+m, p, Li.le([m], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), lt), fk), fk, K.le.lt(m, p, lt), {==}))

# the record at a has room, and all its numbers have 32 bits
def Room(+a: Nat, +sz: Nat) -> Data:
  Gc.Le(Nat.add(Nat.double(a), 12n), sz)

def room.le(+a: Nat, +k: Nat, +sz: Nat, +h: Room(a, sz), +l: Gc.Le(1n+k, 12n)) -> Gc.Le(1n+Nat.add(Nat.double(a), k), sz):
  Li.le([Nat.double(a), k, sz], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{12n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{12n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}, (h, (l, Unit{})), {==})

def room.start(+a: Nat, +sz: Nat, +h: Room(a, sz)) -> Gc.Le(Nat.double(a), sz):
  K.le.trans(Nat.double(a), Nat.add(Nat.double(a), 12n), sz, K.le.add(Nat.double(a), 12n), h)

# the word m is before the record, or behind it
def Sd(+m: Nat, +a: Nat) -> Data:
  Gc.Alt(Gc.Le(1n+m, Nat.double(a)), Gc.And(Gc.Le(Nat.double(Nat.add(6n, a)), m), Pc.Fits(m)))

def room.ne.low(+a: Nat, +k: Nat, +m: Nat, +sz: Nat, +f: {N.fits(Nu.n30(), sz) == True{} : Bool}, +h: Room(a, sz), +l: Gc.Le(1n+k, 12n), le: Gc.Le(1n+m, Nat.double(a))) -> {Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(k)), Gr.U(m))) == True{} : Bool}:
  +p = Nat.add(Nat.double(a), k)
  %Equal.sym(Bool, U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(k)), Gr.U(m)), False{}, spot.ne(a, k, m, fits.at(a, sz, f, room.start(a, sz, h)), fits.wide(p, N.fits.le(Nu.n30(), p, sz, K.le.trans(p, 1n+p, sz, Li.le([p], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), room.le(a, k, sz, h, l)), f)), le)) : {Bool.not(_) == True{} : Bool}
  {==}

def room.ne.up(+a: Nat, +k: Nat, +m: Nat, +sz: Nat, +f: {N.fits(Nu.n30(), sz) == True{} : Bool}, +h: Room(a, sz), +l: Gc.Le(1n+k, 12n), +le: Gc.Le(Nat.double(Nat.add(6n, a)), m), +fm: Pc.Fits(m)) -> {Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(k)), Gr.U(m))) == True{} : Bool}:
  +p = Nat.add(Nat.double(a), k)
  %Equal.sym(U32, Rc.Spot(S.Bytes(a), Gr.U(k)), Gr.U(p), spot(a, k, fits.at(a, sz, f, room.start(a, sz, h)))) : {Bool.not(U32.is_eq(_, Gr.U(m))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Gr.U(p), Gr.U(m)), False{}, Vw.u.ne.if(U32.is_eq(Gr.U(p), Gr.U(m)), p, m, fits.wide(p, N.fits.le(Nu.n30(), p, sz, K.le.trans(p, 1n+p, sz, Li.le([p], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), room.le(a, k, sz, h, l)), f)), fm,
    K.le.lt(p, m, Li.le([a, k, m], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{12n}}, Li.Two{Li.E.d{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}}, Li.E.v{2n}, (l, (le, Unit{})), {==})), {==})) : {Bool.not(_) == True{} : Bool}
  {==}

def room.ne(+a: Nat, +k: Nat, +m: Nat, +sz: Nat, +f: {N.fits(Nu.n30(), sz) == True{} : Bool}, +h: Room(a, sz), +l: Gc.Le(1n+k, 12n), o: Sd(m, a)) -> {Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(k)), Gr.U(m))) == True{} : Bool}:
  match o:
    case Inl{le}:
      room.ne.low(a, k, m, sz, f, h, l, le)
    case Inr{Tuple{+le, +fm}}:
      room.ne.up(a, k, m, sz, f, h, l, le, fm)

def room.in(+bs: Mm.Buffers, +a: Nat, +k: Nat, +sz: Nat, +g: Big(bs, sz), +f: {N.fits(Nu.n30(), sz) == True{} : Bool}, +h: Room(a, sz), +l: Gc.Le(1n+k, 12n)) -> W.In(bs, 1, Rc.Spot(S.Bytes(a), Gr.U(k))):
  %Equal.sym(U32, Rc.Spot(S.Bytes(a), Gr.U(k)), Gr.U(Nat.add(Nat.double(a), k)), spot(a, k, fits.at(a, sz, f, room.start(a, sz, h)))) : W.In(bs, 1, _)
  in.mem(bs, sz, Nat.add(Nat.double(a), k), g, room.le(a, k, sz, h, l))


def not.flags(+a: Nat, +m: Nat, +sz: Nat, +f: {N.fits(Nu.n30(), sz) == True{} : Bool}, +h: Room(a, sz), +le: Sd(m, a)) -> {St.Not(Rc.Flags0(S.Bytes(a)), 1, Gr.U(m)) == True{} : Bool}:
  K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(10n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(9n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(7n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(6n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(3n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{}))))), room.ne(a, 10n, m, sz, f, h, {==}, le), K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(9n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(7n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(6n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(3n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{})))), room.ne(a, 9n, m, sz, f, h, {==}, le), K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(7n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(6n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(3n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{}))), room.ne(a, 7n, m, sz, f, h, {==}, le), K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(6n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(3n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{})), room.ne(a, 6n, m, sz, f, h, {==}, le), K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(3n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{}), room.ne(a, 3n, m, sz, f, h, {==}, le), K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{}, room.ne(a, 2n, m, sz, f, h, {==}, le), {==}))))))

def not.name(+a: Nat, +m: Nat, +sz: Nat, +f: {N.fits(Nu.n30(), sz) == True{} : Bool}, +h: Room(a, sz), +le: Sd(m, a), +fl: U32) -> {St.Not(Con{St.Store{1, Rc.Spot(S.Bytes(a), 0), fl}, Rc.Flags0(S.Bytes(a))}, 1, Gr.U(m)) == True{} : Bool}:
  K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(0n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(10n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(9n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(7n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(6n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(3n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{})))))), room.ne(a, 0n, m, sz, f, h, {==}, le), K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(10n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(9n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(7n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(6n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(3n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{}))))), room.ne(a, 10n, m, sz, f, h, {==}, le), K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(9n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(7n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(6n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(3n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{})))), room.ne(a, 9n, m, sz, f, h, {==}, le), K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(7n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(6n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(3n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{}))), room.ne(a, 7n, m, sz, f, h, {==}, le), K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(6n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(3n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{})), room.ne(a, 6n, m, sz, f, h, {==}, le), K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(3n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{}), room.ne(a, 3n, m, sz, f, h, {==}, le), K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{}, room.ne(a, 2n, m, sz, f, h, {==}, le), {==})))))))

# the same, when there is a record
def Clear(r: Bool, k: Bool, +m: Nat, +a: Nat) -> Data:
  match r k:
    case True{} True{}:
      Sd(m, a)
    case False{} _:
      Unit
    case True{} False{}:
      Unit

# all writes of one record
def not.recs(r: Bool, k: Bool, +rel: U32, +i: U32, +fl: U32, +fh: U32, +a: Nat, +m: Nat, +sz: Nat, +f: {N.fits(Nu.n30(), sz) == True{} : Bool}, +h: Room(a, sz), o: Clear(r, k, m, a)) -> {St.Not(Rc.Recs(r, k, rel, i, S.Bytes(a), fl, fh), 1, Gr.U(m)) == True{} : Bool}:
  match r k o:
    case False{} _ _:
      {==}
    case True{} False{} _:
      {==}
    case True{} True{} +le:
      K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(1n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(0n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(10n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(9n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(7n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(6n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(3n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{}))))))), room.ne(a, 1n, m, sz, f, h, {==}, le), K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(0n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(10n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(9n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(7n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(6n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(3n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{})))))), room.ne(a, 0n, m, sz, f, h, {==}, le), K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(10n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(9n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(7n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(6n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(3n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{}))))), room.ne(a, 10n, m, sz, f, h, {==}, le), K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(9n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(7n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(6n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(3n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{})))), room.ne(a, 9n, m, sz, f, h, {==}, le), K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(7n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(6n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(3n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{}))), room.ne(a, 7n, m, sz, f, h, {==}, le), K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(6n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(3n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{})), room.ne(a, 6n, m, sz, f, h, {==}, le), K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(3n)), Gr.U(m))), Bool.and(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{}), room.ne(a, 3n, m, sz, f, h, {==}, le), K.and.i(Bool.not(U32.is_eq(Rc.Spot(S.Bytes(a), Gr.U(2n)), Gr.U(m))), True{}, room.ne(a, 2n, m, sz, f, h, {==}, le), {==}))))))))

# The entries
# -----------

# r: whether it was not offered yet; k: whether its frame waits; m: where the pointer to its frame is, and c: where the flags of that are, in halves of words; fl, fh: that pointer; fw: the flags
type One is Data:
  One{r: Bool, k: Bool, m: Nat, c: Nat, fl: U32, fh: U32, fw: U32}

def Ones() -> Data:
  List<&2, One>

# the free memory after the record
def Next(e: One, +a: Nat) -> Nat:
  match e:
    case One{r, k, _, _, _, _, _}:
      Bool.pick(Nat, Bool.and(r, k), Nat.add(6n, a), a)

def One.recs(e: One, +rel: U32, +i: U32, +a: Nat) -> St.Stores():
  match e:
    case One{r, k, _, _, +fl, +fh, _}:
      Rc.Recs(r, k, rel, i, S.Bytes(a), fl, fh)

def One.vars(e: One, +ba: U32, +i: U32, us: Le.Sets()) -> Le.Sets():
  match e:
    case One{r, _, _, _, _, _, _}:
      Rc.Recs.vars(r, Rc.Root(ba, i), us)

def All(es: Ones(), +rel: U32, +i: U32, +a: Nat, cs: St.Stores()) -> St.Stores():
  match es:
    case Nil{}:
      cs
    case Con{+e, rest}:
      All(rest, rel, U32.inc(i), Next(e, a), Kn.Over(One.recs(e, rel, i, a), cs))

def All.vars(es: Ones(), +ba: U32, +i: U32, us: Le.Sets()) -> Le.Sets():
  match es:
    case Nil{}:
      us
    case Con{+e, rest}:
      All.vars(rest, ba, U32.inc(i), One.vars(e, ba, i, us))

def All.end(es: Ones(), +a: Nat) -> Nat:
  match es:
    case Nil{}:
      a
    case Con{e, rest}:
      All.end(rest, Next(e, a))

def Code(es: Ones(), +i: U32) -> Sh.Code:
  match es:
    case Nil{}:
      Ma.End()
    case Con{_, rest}:
      G.Seq(G.Record(i), Code(rest, U32.inc(i)))

# What the lane finds. The frames lie before a0
# ---------------------------------------------

def Word.is(+cs: St.Stores(), +bs: Mm.Buffers, +m: Nat, +x: U32) -> Data:
  {St.Get(cs, bs, 1, Gr.U(m)) == Some{x} : Maybe<&2, U32>}

# the word c lies before a0, or behind all records: they have 48 words at most
def Aside(+c: Nat, +a0: Nat) -> Data:
  Gc.Alt(Gc.Le(1n+c, Nat.double(a0)), Gc.And(Gc.Le(Nat.double(Nat.add(48n, a0)), c), Pc.Fits(c)))

def Finds(e: One, +i: U32, +ba: U32, +cs: St.Stores(), +bs: Mm.Buffers, +a0: Nat) -> Data:
  match e:
    case One{False{}, _, _, _, _, _, _}:
      Unit
    case One{True{}, +k, +m, +c, +fl, +fh, +fw}:
      K.P2(K.P2({Rc.Root(ba, i) == Gr.U(m) : U32}, K.P2({U32.add(O.Right(fl, 2n), 1) == Gr.U(c) : U32}, {Rc.Waits(fw) == k : Bool})),
        K.P2(K.P2(Gc.Le(1n+Nat.add(m, 1n), Nat.double(a0)), Aside(c, a0)), K.P2(Word.is(cs, bs, m, fl), K.P2(Word.is(cs, bs, Nat.add(m, 1n), fh), Word.is(cs, bs, c, fw)))))

def One.r(e: One) -> Bool:
  match e:
    case One{r, _, _, _, _, _, _}:
      r

def Found(es: Ones(), +i: U32, +ri: U32, +en: U32, +ba: U32, +cs: St.Stores(), +bs: Mm.Buffers, +a0: Nat) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{+e, rest}:
      K.P2(K.P2({Rc.Range(i, ri, en) == One.r(e) : Bool}, Finds(e, i, ba, cs, bs, a0)), Found(rest, U32.inc(i), ri, en, ba, cs, bs, a0))

# the links of the entries, and room for the records
def Slots(es: Ones(), +i: U32, +rel: U32, +bs: Mm.Buffers, +a: Nat, +sz: Nat) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{+e, rest}:
      K.P2(K.P2(Rc.Off(rel, i), K.P2(K.P2(W.In(bs, 0, Rc.Rec.at(rel, i)), W.In(bs, 0, Rc.Phase.at(rel, i))), Room(a, sz))), Slots(rest, U32.inc(i), rel, bs, Next(e, a), sz))

def before(+m: Nat, +a0: Nat, +a: Nat, +l0: Gc.Le(a0, a), +le: Gc.Le(1n+m, Nat.double(a0))) -> Gc.Le(1n+m, Nat.double(a)):
  Li.le([m, a0, a], [Li.Two{Li.E.v{1n}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.d{Li.E.v{1n}}}, Li.Two{Li.E.v{1n}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.d{Li.E.v{2n}}, (l0, (le, (l0, Unit{}))), {==})

def le.one(+m: Nat, +a0: Nat, +le: Gc.Le(1n+Nat.add(m, 1n), Nat.double(a0))) -> Gc.Le(1n+m, Nat.double(a0)):
  Li.le([m, Nat.double(a0)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{1n}}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (le, Unit{}), {==})

# What a record keeps
# -------------------

def clear(r: Bool, k: Bool, +c: Nat, +a: Nat, +a0: Nat, +l0: Gc.Le(a0, a), +l3: Gc.Le(Bool.pick(Nat, Bool.and(r, k), Nat.add(6n, a), a), Nat.add(48n, a0)), o: Aside(c, a0)) -> Clear(r, k, c, a):
  match r k o:
    case False{} _ _:
      Unit{}
    case True{} False{} _:
      Unit{}
    case True{} True{} Inl{+le}:
      Inl{before(c, a0, a, l0, le)}
    case True{} True{} Inr{Tuple{+le, +fc}}:
      Inr{(Li.le([a, a0, c], [Li.Two{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.k{48n}, Li.E.v{1n}}}, Li.Two{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.k{48n}, Li.E.v{1n}}}, Li.Two{Li.E.d{Li.E.a{Li.E.k{48n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.d{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}}, Li.E.v{2n}, (l3, (l3, (le, Unit{}))), {==}), fc)}

def word.kept(+e: One, +rel: U32, +i: U32, +a: Nat, +a0: Nat, +sz: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +m: Nat, +x: U32, +f: {N.fits(Nu.n30(), sz) == True{} : Bool}, +h: Room(a, sz), +l0: Gc.Le(a0, a), +l3: Gc.Le(Next(e, a), Nat.add(48n, a0)), +le: Aside(m, a0), w: Word.is(cs, bs, m, x)) ->
  Word.is(Kn.Over(One.recs(e, rel, i, a), cs), bs, m, x):
  match e:
    case One{+r, +k, _, _, +fl, +fh, _}:
      Equal.trans(Maybe<&2, U32>, St.Get(Kn.Over(Rc.Recs(r, k, rel, i, S.Bytes(a), fl, fh), cs), bs, 1, Gr.U(m)), St.Get(cs, bs, 1, Gr.U(m)), Some{x},
        Kn.not.over(Rc.Recs(r, k, rel, i, S.Bytes(a), fl, fh), cs, bs, 1, Gr.U(m), not.recs(r, k, rel, i, fl, fh, a, m, sz, f, h, clear(r, k, m, a, a0, l0, l3, le))), w)

def finds.kept(d: One, +e: One, +rel: U32, +i: U32, +j: U32, +a: Nat, +a0: Nat, +sz: Nat, +ba: U32, +cs: St.Stores(), +bs: Mm.Buffers, +f: {N.fits(Nu.n30(), sz) == True{} : Bool}, +h: Room(a, sz), +l0: Gc.Le(a0, a), +l3: Gc.Le(Next(e, a), Nat.add(48n, a0)), w: Finds(d, j, ba, cs, bs, a0)) ->
  Finds(d, j, ba, Kn.Over(One.recs(e, rel, i, a), cs), bs, a0):
  match d w:
    case One{False{}, _, _, _, _, _, _} _:
      Unit{}
    case One{True{}, _, +m, +c, +fl, +fh, +fw} Tuple{q, Tuple{Tuple{+l1, +l2}, Tuple{x, Tuple{y, z}}}}:
      (q, ((l1, l2), (word.kept(e, rel, i, a, a0, sz, cs, bs, m, fl, f, h, l0, l3, Inl{le.one(m, a0, l1)}, x), (word.kept(e, rel, i, a, a0, sz, cs, bs, Nat.add(m, 1n), fh, f, h, l0, l3, Inl{l1}, y), word.kept(e, rel, i, a, a0, sz, cs, bs, c, fw, f, h, l0, l3, l2, z)))))

def found.kept(ds: Ones(), +e: One, +rel: U32, +i: U32, +j: U32, +a: Nat, +a0: Nat, +sz: Nat, +ri: U32, +en: U32, +ba: U32, +cs: St.Stores(), +bs: Mm.Buffers, +f: {N.fits(Nu.n30(), sz) == True{} : Bool}, +h: Room(a, sz), +l0: Gc.Le(a0, a), +l3: Gc.Le(Next(e, a), Nat.add(48n, a0)), w: Found(ds, j, ri, en, ba, cs, bs, a0)) ->
  Found(ds, j, ri, en, ba, Kn.Over(One.recs(e, rel, i, a), cs), bs, a0):
  match ds w:
    case Nil{} _:
      Unit{}
    case Con{+d, rest} Tuple{Tuple{g, x}, t}:
      ((g, finds.kept(d, e, rel, i, j, a, a0, sz, ba, cs, bs, f, h, l0, l3, x)), found.kept(rest, e, rel, i, U32.inc(j), a, a0, sz, ri, en, ba, cs, bs, f, h, l0, l3, t))

def six(+a: Nat) -> {Nat.mul(8n, Nat.add(6n, a)) == Nat.add(Nat.mul(8n, a), 48n) : Nat}:
  %K.add.comm(48n, Nat.mul(8n, a)) : {Nat.mul(8n, Nat.add(6n, a)) == _ : Nat}
  Li.mul.add.r(8n, 6n, a)

# the free memory starts six words later
def hp.next(+a: Nat) -> {U32.add(S.Bytes(a), 48) == S.Bytes(Nat.add(6n, a)) : U32}:
  %Equal.sym(Nat, Nat.mul(8n, Nat.add(6n, a)), Nat.add(Nat.mul(8n, a), 48n), six(a)) : {U32.add(S.Bytes(a), 48) == Gr.U(_) : U32}
  Equal.sym(U32, Gr.U(Nat.add(Nat.mul(8n, a), 48n)), U32.add(S.Bytes(a), 48), Gr.nat(Nat.mul(8n, a), 48n))

def reg.kept(e: One, +rel: U32, +i: U32, +a: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +x: U32, +o: Rc.Off(rel, i), h: {St.Get(cs, bs, 0, 54) == Some{x} : Maybe<&2, U32>}) -> {St.Get(Kn.Over(One.recs(e, rel, i, a), cs), bs, 0, 54) == Some{x} : Maybe<&2, U32>}:
  match e:
    case One{False{}, _, _, _, _, _, _}:
      h
    case One{True{}, False{}, _, _, _, _, _}:
      Rc.past.links0(rel, i, 54, cs, bs, x, o, {==}, h)
    case One{True{}, True{}, _, _, _, _, _}:
      Rc.past.links1(rel, i, S.Bytes(a), 54, cs, bs, x, o, {==}, h)

def hp.kept(e: One, +rel: U32, +i: U32, +a: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +o: Rc.Off(rel, i), h: {St.Get(cs, bs, 0, 16) == Some{S.Bytes(a)} : Maybe<&2, U32>}) -> {St.Get(Kn.Over(One.recs(e, rel, i, a), cs), bs, 0, 16) == Some{S.Bytes(Next(e, a))} : Maybe<&2, U32>}:
  match e:
    case One{False{}, _, _, _, _, _, _}:
      h
    case One{True{}, False{}, _, _, _, _, _}:
      Rc.past.links0(rel, i, 16, cs, bs, S.Bytes(a), o, {==}, h)
    case One{True{}, True{}, _, _, _, _, _}:
      Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.add(S.Bytes(a), 48), S.Bytes(Nat.add(6n, a)), hp.next(a))

def var.kept(e: One, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +ds: St.Stores(), +bs: Mm.Buffers, +ba: U32, +i: U32, +j: U32, +x: U32, +ne: {U32.is_eq(G.U0(), j) == False{} : Bool}, h: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(j), x)) -> Kn.Ev(Kn.At{n, One.vars(e, ba, i, us), vs, ds, bs}, G.V(j), x):
  match e:
    case One{False{}, _, _, _, _, _, _}:
      h
    case One{True{}, _, _, _, _, _, _}:
      %Equal.sym(Bool, U32.is_eq(G.U0(), j), False{}, ne) : {Bool.pick(Maybe<&2, U32>, _, Some{Rc.Root(ba, i)}, Le.Look(us, vs, j)) == Some{x} : Maybe<&2, U32>}
      h

def next.up(e: One, +a: Nat, +a0: Nat, +h: Gc.Le(a0, a)) -> Gc.Le(a0, Next(e, a)):
  match e:
    case One{False{}, _, _, _, _, _, _}:
      h
    case One{True{}, False{}, _, _, _, _, _}:
      h
    case One{True{}, True{}, _, _, _, _, _}:
      K.le.trans(a0, a, Nat.add(6n, a), h, K.le.right(6n, a))

def rooms(+bs: Mm.Buffers, +rel: U32, +i: U32, +a: Nat, +sz: Nat, +g: Big(bs, sz), +f: {N.fits(Nu.n30(), sz) == True{} : Bool}, +i16: W.In(bs, 0, 16), +ia: W.In(bs, 0, Rc.Rec.at(rel, i)), +ib: W.In(bs, 0, Rc.Phase.at(rel, i)), +h: Room(a, sz)) -> Rc.Rooms(bs, rel, i, S.Bytes(a)):
  ((i16, (ia, ib)), ((room.in(bs, a, 0n, sz, g, f, h, {==}), (room.in(bs, a, 1n, sz, g, f, h, {==}), (room.in(bs, a, 2n, sz, g, f, h, {==}), room.in(bs, a, 3n, sz, g, f, h, {==})))),
    ((room.in(bs, a, 6n, sz, g, f, h, {==}), room.in(bs, a, 7n, sz, g, f, h, {==})), (room.in(bs, a, 9n, sz, g, f, h, {==}), room.in(bs, a, 10n, sz, g, f, h, {==})))))

def recs.there(r: Bool, k: Bool, +bs: Mm.Buffers, +rel: U32, +i: U32, +hp: U32, +fl: U32, +fh: U32, h: Rc.Rooms(bs, rel, i, hp)) -> St.There(Rc.Recs(r, k, rel, i, hp, fl, fh), bs):
  match r k h:
    case False{} _ _:
      Unit{}
    case True{} False{} Tuple{Tuple{_, Tuple{a, b}}, _}:
      (b, (a, Unit{}))
    case True{} True{} Tuple{Tuple{x, Tuple{+a, +b}}, Tuple{Tuple{i0, Tuple{i1, Tuple{i2, i3}}}, Tuple{Tuple{i6, i7}, Tuple{i9, i10}}}}:
      (x, (i1, (i0, (i10, (i9, (i7, (i6, (i3, (i2, (b, (a, (b, (a, Unit{})))))))))))))

def one.there(e: One, +bs: Mm.Buffers, +rel: U32, +i: U32, +a: Nat, h: Rc.Rooms(bs, rel, i, S.Bytes(a))) -> St.There(One.recs(e, rel, i, a), bs):
  match e:
    case One{r, k, _, _, +fl, +fh, _}:
      recs.there(r, k, bs, rel, i, S.Bytes(a), fl, fh, h)

def one.ok(e: One, +ba: U32, +i: U32, +us: Le.Sets(), h: Le.Yes(Le.Sets.ok(us))) -> Le.Yes(Le.Sets.ok(One.vars(e, ba, i, us))):
  match e:
    case One{False{}, _, _, _, _, _, _}:
      h
    case One{True{}, _, _, _, _, _, _}:
      h

def named(r: Bool, +k: Bool, +i: U32, +ba: U32, +cs: St.Stores(), +bs: Mm.Buffers, +a: Nat, +a0: Nat, +sz: Nat, +m: Nat, +c: Nat, +fl: U32, +fh: U32, +fw: U32, +f: {N.fits(Nu.n30(), sz) == True{} : Bool}, +h: Room(a, sz), +l0: Gc.Le(a0, a), w: Finds(One{r, k, m, c, fl, fh, fw}, i, ba, cs, bs, a0)) ->
  Rc.Named(r, k, cs, bs, S.Bytes(a), Rc.Root(ba, i), fl, fh, fw):
  match r w:
    case False{} _:
      Unit{}
    case True{} Tuple{Tuple{+e1, Tuple{+e2, e3}}, Tuple{Tuple{+l1, _}, Tuple{x, Tuple{y, z}}}}:
      +up = Gr.nat(m, 1n)
      %Equal.sym(U32, Rc.Root(ba, i), Gr.U(m), e1) : Rc.Named(True{}, k, cs, bs, S.Bytes(a), _, fl, fh, fw)
      ((x, ((%up : {St.Get(cs, bs, 1, _) == Some{fh} : Maybe<&2, U32>}; y), (%Equal.sym(U32, U32.add(O.Right(fl, 2n), 1), Gr.U(c), e2) : {St.Get(cs, bs, 1, _) == Some{fw} : Maybe<&2, U32>}; z))),
        ((not.flags(a, m, sz, f, h, Inl{before(m, a0, a, l0, le.one(m, a0, l1))}), (%up : {St.Not(Con{St.Store{1, Rc.Spot(S.Bytes(a), 0), fl}, Rc.Flags0(S.Bytes(a))}, 1, _) == True{} : Bool}; not.name(a, Nat.add(m, 1n), sz, f, h, Inl{before(Nat.add(m, 1n), a0, a, l0, l1)}, fl))), e3))

def one(+e: One, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +rel: U32, +i: U32, +ri: U32, +en: U32, +ba: U32, +a: Nat, +a0: Nat, +sz: Nat, +fi: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +ro: Rc.Rooms(bs, rel, i, S.Bytes(a)), +o: Rc.Off(rel, i),
  +er: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Rel()), rel), +e1: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Ripe()), ri), +e2: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Ent()), en), +h16: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 16, S.Bytes(a)), +h54: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 54, ba), +g: {Rc.Range(i, ri, en) == One.r(e) : Bool},
  +f: {N.fits(Nu.n30(), sz) == True{} : Bool}, +h: Room(a, sz), +l0: Gc.Le(a0, a), +w: Finds(e, i, ba, cs, bs, a0)) -> Kn.Does(G.Record(i), Kn.At{n, us, vs, cs, bs}, Kn.At{n, One.vars(e, ba, i, us), vs, Kn.Over(One.recs(e, rel, i, a), cs), bs}):
  match e:
    case One{+r, +k, +m, +c, +fl, +fh, +fw}:
      Rc.record(r, k, n, us, vs, cs, bs, rel, i, ri, en, ba, S.Bytes(a), fl, fh, fw, fi, ro, o, er, e1, e2, h16, h54, g, named(r, k, i, ba, cs, bs, a, a0, sz, m, c, fl, fh, fw, f, h, l0, w))

def end.up(es: Ones(), +a: Nat, +a0: Nat, +h: Gc.Le(a0, a)) -> Gc.Le(a0, All.end(es, a)):
  match es:
    case Nil{}:
      h
    case Con{+e, +rest}:
      end.up(rest, Next(e, a), a0, next.up(e, a, a0, h))

# LAW: the records of all entries
def all(es: Ones(), +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +rel: U32, +i: U32, +ri: U32, +en: U32, +ba: U32, +a: Nat, +a0: Nat, +sz: Nat, +g: Big(bs, sz), +f: {N.fits(Nu.n30(), sz) == True{} : Bool}, +i16: W.In(bs, 0, 16), +l0: Gc.Le(a0, a), +l3: Gc.Le(All.end(es, a), Nat.add(48n, a0)), +fi: Kn.Fine(Kn.At{n, us, vs, cs, bs}),
  +er: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Rel()), rel), +e1: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Ripe()), ri), +e2: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Ent()), en), +h16: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 16, S.Bytes(a)), +h54: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 54, ba),
  sl: Slots(es, i, rel, bs, a, sz), fo: Found(es, i, ri, en, ba, cs, bs, a0)) -> Kn.Does(Code(es, i), Kn.At{n, us, vs, cs, bs}, Kn.At{n, All.vars(es, ba, i, us), vs, All(es, rel, i, a, cs), bs}):
  match es fi sl fo:
    case Nil{} _ _ _:
      Kn.end(Kn.At{n, us, vs, cs, bs})
    case Con{+e, +rest} Tuple{+r, Tuple{+ok, +t}} Tuple{Tuple{+o, Tuple{Tuple{+ia, +ib}, +h}}, sr} Tuple{Tuple{+q, +w}, wr}:
      +ro = rooms(bs, rel, i, a, sz, g, f, i16, ia, ib, h)
      +cs1 = Kn.Over(One.recs(e, rel, i, a), cs)
      +us1 = One.vars(e, ba, i, us)
      Kn.seq(G.Record(i), Code(rest, U32.inc(i)), n, vs, bs, us, cs, us1, cs1, Kn.At{n, All.vars(rest, ba, U32.inc(i), us1), vs, All(rest, rel, U32.inc(i), Next(e, a), cs1), bs},
        one(e, n, us, vs, cs, bs, rel, i, ri, en, ba, a, a0, sz, (r, (ok, t)), ro, o, er, e1, e2, h16, h54, q, f, h, l0, w),
        all(rest, n, us1, vs, cs1, bs, rel, U32.inc(i), ri, en, ba, Next(e, a), a0, sz, g, f, i16, next.up(e, a, a0, l0), l3, (r, (one.ok(e, ba, i, us, ok), Sc.there.over(One.recs(e, rel, i, a), cs, bs, one.there(e, bs, rel, i, a, ro), t))),
          var.kept(e, n, us, vs, cs, cs1, bs, ba, i, G.Rel(), rel, {==}, er), var.kept(e, n, us, vs, cs, cs1, bs, ba, i, G.Ripe(), ri, {==}, e1), var.kept(e, n, us, vs, cs, cs1, bs, ba, i, G.Ent(), en, {==}, e2), hp.kept(e, rel, i, a, cs, bs, o, h16), reg.kept(e, rel, i, a, cs, bs, ba, o, h54),
          sr, found.kept(rest, e, rel, i, U32.inc(i), a, a0, sz, ri, en, ba, cs, bs, f, h, l0, K.le.trans(Next(e, a), All.end(rest, Next(e, a)), Nat.add(48n, a0), end.up(rest, Next(e, a), Next(e, a), K.le.refl(Next(e, a))), l3), wr)))

# eight of them are the row of records that Jumps runs
def eight.is(+e0: One, +e1: One, +e2: One, +e3: One, +e4: One, +e5: One, +e6: One, +e7: One) -> {G.Each(~(i => G.Record(i)), G.Entries(), 0) == Code([e0, e1, e2, e3, e4, e5, e6, e7], 0) : Sh.Code}:
  {==}
