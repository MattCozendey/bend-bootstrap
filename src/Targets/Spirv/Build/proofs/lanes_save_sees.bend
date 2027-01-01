# lanes: what a lane sees after it saved its words
# ================================================
#
# u: the buffers before L.Save.code, v: after it (./lanes_save_plain.bend). The memory, the arrays and the program are the same buffers; of its slice the lane sees the same words from the registers up to the links, and all links
# but the six that it writes. These have the values of its variables, and the words 6 to 10 its machine.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/slice_view.bend as Vw
import ./lanes_state.bend as S
import ./lanes_now.bend as Nw
import ./lanes_steps_known.bend as Kn
import ./lanes_records_links.bend as Rl
import ./lanes_save_plain.bend as Sp
import ./lanes_shows_words.bend as Sw
import ./lanes_shows_arrays.bend as Sa
import ./lanes_steps.bend as Ts

# Only the slice
# --------------

# all writes are to the buffer 0
def Zero(cs: St.Stores()) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{St.Store{b, _, _}, rest}:
      Bool.and(U32.is_eq(b, 0), Zero(rest))

def one(+v: Mm.Buffers, +b: U32, +i: U32, +x: U32, +u: Mm.Buffers, +o: U32, ne: {U32.is_eq(o, b) == False{} : Bool}, h: W.Changed(v, b, i, x, u)) -> Sc.Buffer.same(v, u, o):
  (+d, (_, (_, +e))) = h
  %e : {Mm.Buffers.at(v, o) == Mm.Buffers.at(_, o) : Maybe<&2, Mm.Buffer>}
  Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.with(v, b, Mm.Buffer.with_word(d, i, Me.Word.of(x))), o), Mm.Buffers.at(v, o), W.with.other(v, b, Mm.Buffer.with_word(d, i, Me.Word.of(x)), o, ne))

def buffer(ps: St.Stores(), +cs: St.Stores(), +bs: Mm.Buffers, +o: U32, +ne: {U32.is_eq(o, 0) == False{} : Bool}, t: St.There(Kn.Over(ps, cs), bs), +h: {Zero(ps) == True{} : Bool}) -> Sc.Buffer.same(St.After(cs, bs), St.After(Kn.Over(ps, cs), bs), o):
  match ps t:
    case Nil{} _:
      {==}
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{+p, +more}:
      +u = St.After(Kn.Over(rest, cs), bs)
      +w = St.After(Con{St.Store{b, i, x}, Kn.Over(rest, cs)}, bs)
      +e = Q.eq.of(b, 0, K.and.l(U32.is_eq(b, 0), Zero(rest), h))
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(St.After(cs, bs), o), Mm.Buffers.at(u, o), Mm.Buffers.at(w, o), buffer(rest, cs, bs, o, ne, more, K.and.r(U32.is_eq(b, 0), Zero(rest), h)),
        one(u, b, i, x, w, o, (%Equal.sym(U32, b, 0, e) : {U32.is_eq(o, _) == False{} : Bool}; ne), W.changed(u, b, i, x, w, St.write(Kn.Over(rest, cs), bs, b, i, x, more, p))))

# Words that stay
# ---------------

def low.fits(+lk: Nat, +i: Nat, +k: Rl.Links(lk), +l: Gc.Le(1n+i, lk)) -> Pc.Fits(i):
  (+f, _) = k
  N.fits.le(Nu.n32(), i, Nat.add(lk, 128n), K.le.trans(i, lk, Nat.add(lk, 128n), K.le.trans(i, 1n+i, lk, Li.le([i], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), l), K.le.add(lk, 128n)), f)

# a link is none of the words before the links
def clear(+lk: Nat, +q: Nat, +i: Nat, +k: Rl.Links(lk), +l: Gc.Le(1n+q, 128n), +h: Gc.Le(1n+i, lk)) -> {U32.is_eq(U32.add(Gr.U(lk), Gr.U(q)), Gr.U(i)) == False{} : Bool}:
  +j = Nat.add(lk, q)
  %Gr.nat(lk, q) : {U32.is_eq(_, Gr.U(i)) == False{} : Bool}
  Q.eq.sym(Gr.U(i), Gr.U(j), False{}, Vw.u.ne.if(U32.is_eq(Gr.U(i), Gr.U(j)), i, j, low.fits(lk, i, k, h), Rl.fits(lk, q, k, l), K.le.lt(i, j, K.le.trans(1n+i, lk, j, h, K.le.add(lk, q))), {==}))

# a word of the machine is before the registers
def before(+n: Nat, +i: Nat, +l: Gc.Le(1n+n, 16n), +h: Gc.Le(16n, i), +fi: Pc.Fits(i)) -> {U32.is_eq(Gr.U(n), Gr.U(i)) == False{} : Bool}:
  Vw.u.ne.if(U32.is_eq(Gr.U(n), Gr.U(i)), n, i, N.fits.le(Nu.n32(), n, 16n, K.le.trans(n, 1n+n, 16n, Li.le([n], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), l), {==}), fi, K.le.lt(n, i, K.le.trans(1n+n, 16n, i, l, h)), {==})

def not(+b: Bool, +c: Bool, h: {b == False{} : Bool}, g: {c == True{} : Bool}) -> {Bool.and(Bool.not(b), c) == True{} : Bool}:
  K.and.i(Bool.not(b), c, Rl.no(b, h), g)

def low.not(+pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +i: Nat, +h: Gc.Le(16n, i), +fi: Pc.Fits(i)) -> {St.Not(Sp.Low(pc, fp, alt, sp, acc), 0, Gr.U(i)) == True{} : Bool}:
  +x = Gr.U(i)
  +n6 = Bool.and(Bool.not(U32.is_eq(6, x)), True{})
  +n7 = Bool.and(Bool.not(U32.is_eq(7, x)), n6)
  +n8 = Bool.and(Bool.not(U32.is_eq(8, x)), n7)
  +n9 = Bool.and(Bool.not(U32.is_eq(9, x)), n8)
  not(U32.is_eq(10, x), n9, before(10n, i, {==}, h, fi), not(U32.is_eq(9, x), n8, before(9n, i, {==}, h, fi), not(U32.is_eq(8, x), n7, before(8n, i, {==}, h, fi), not(U32.is_eq(7, x), n6, before(7n, i, {==}, h, fi), not(U32.is_eq(6, x), True{}, before(6n, i, {==}, h, fi), {==})))))

# the six links that the save writes, as St.Not has them. x: where it is asked
def Six(+r: U32, +x: U32) -> Data:
  K.P2({U32.is_eq(U32.add(r, G.At.ready()), x) == False{} : Bool}, K.P2({U32.is_eq(U32.add(r, 44), x) == False{} : Bool}, K.P2({U32.is_eq(U32.add(r, 22), x) == False{} : Bool}, K.P2({U32.is_eq(U32.add(r, 21), x) == False{} : Bool}, K.P2({U32.is_eq(U32.add(r, 20), x) == False{} : Bool}, {U32.is_eq(U32.add(r, 45), x) == False{} : Bool})))))

def up.not(+r: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +x: U32, h: Six(r, x)) -> {St.Not(Sp.Up(r, ripe, ent, join, spec, fc, ready), 0, x) == True{} : Bool}:
  (a, (b, (c, (d, (e, f))))) = h
  +n45 = Bool.and(Bool.not(U32.is_eq(U32.add(r, 45), x)), True{})
  +n20 = Bool.and(Bool.not(U32.is_eq(U32.add(r, 20), x)), n45)
  +n21 = Bool.and(Bool.not(U32.is_eq(U32.add(r, 21), x)), n20)
  +n22 = Bool.and(Bool.not(U32.is_eq(U32.add(r, 22), x)), n21)
  +n44 = Bool.and(Bool.not(U32.is_eq(U32.add(r, 44), x)), n22)
  not(U32.is_eq(U32.add(r, G.At.ready()), x), n44, a, not(U32.is_eq(U32.add(r, 44), x), n22, b, not(U32.is_eq(U32.add(r, 22), x), n21, c, not(U32.is_eq(U32.add(r, 21), x), n20, d, not(U32.is_eq(U32.add(r, 20), x), n45, e, not(U32.is_eq(U32.add(r, 45), x), True{}, f, {==}))))))

def six.low(+lk: Nat, +i: Nat, +k: Rl.Links(lk), +h: Gc.Le(1n+i, lk)) -> Six(Gr.U(lk), Gr.U(i)):
  (clear(lk, U32.to_nat(G.At.ready()), i, k, {==}, h), (clear(lk, 44n, i, k, {==}, h), (clear(lk, 22n, i, k, {==}, h), (clear(lk, 21n, i, k, {==}, h), (clear(lk, 20n, i, k, {==}, h), clear(lk, 45n, i, k, {==}, h))))))

# the writes of the save over cs
def Writes(+lk: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores()) -> St.Stores():
  Kn.Over(Sp.Up(Gr.U(lk), ripe, ent, join, spec, fc, ready), Kn.Over(Sp.Low(pc, fp, alt, sp, acc), cs))

def stays(+lk: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores(), +bs: Mm.Buffers, +x: U32, a: Six(Gr.U(lk), x), b: {St.Not(Sp.Low(pc, fp, alt, sp, acc), 0, x) == True{} : Bool}) ->
  {St.Get(Writes(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs, 0, x) == St.Get(cs, bs, 0, x) : Maybe<&2, U32>}:
  +c1 = Kn.Over(Sp.Low(pc, fp, alt, sp, acc), cs)
  Equal.trans(Maybe<&2, U32>, St.Get(Writes(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs, 0, x), St.Get(c1, bs, 0, x), St.Get(cs, bs, 0, x), Kn.not.over(Sp.Up(Gr.U(lk), ripe, ent, join, spec, fc, ready), c1, bs, 0, x, up.not(Gr.U(lk), ripe, ent, join, spec, fc, ready, x, a)),
    Kn.not.over(Sp.Low(pc, fp, alt, sp, acc), cs, bs, 0, x, b))

# LEMMA: from the registers up to the links
def words(n: Nat, +lk: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores(), +bs: Mm.Buffers, +k: Rl.Links(lk), +le: Gc.Le(Nat.add(16n, n), lk), +t0: St.There(cs, bs), +t1: St.There(Writes(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs)) ->
  S.Words.both(n, St.After(cs, bs), 0, 16n, St.After(Writes(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs), 0, 16n):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      +i = Nat.add(16n, p)
      +ds = Writes(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs)
      +hi = K.le.trans(1n+i, Nat.add(16n, 1n+p), lk, Li.le([p], [], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{16n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{16n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Unit{}, {==}), le)
      (Equal.sym(Maybe<&2, U32>, Me.Read(St.After(ds, bs), 0, Gr.U(i)), Me.Read(St.After(cs, bs), 0, Gr.U(i)), Sw.read(ds, cs, bs, Gr.U(i), t0, t1, stays(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs, bs, Gr.U(i), six.low(lk, i, k, hi), low.not(pc, fp, alt, sp, acc, i, K.le.add(16n, p), low.fits(lk, i, k, hi))))),
        words(p, lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs, bs, k, K.le.trans(Nat.add(16n, p), Nat.add(16n, 1n+p), lk, Li.le([p], [], Li.E.a{Li.E.k{16n}, Li.E.v{0n}}, Li.E.a{Li.E.k{16n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Unit{}, {==}), le), t0, t1))

# Links
# -----

# the number q is none of the six
def Other(+q: U32) -> Data:
  K.P2({U32.is_eq(G.At.ready(), q) == False{} : Bool}, K.P2({U32.is_eq(44, q) == False{} : Bool}, K.P2({U32.is_eq(22, q) == False{} : Bool}, K.P2({U32.is_eq(21, q) == False{} : Bool}, K.P2({U32.is_eq(20, q) == False{} : Bool}, {U32.is_eq(45, q) == False{} : Bool})))))

def six.other(+r: U32, +q: U32, h: Other(q)) -> Six(r, U32.add(r, q)):
  (a, (b, (c, (d, (e, f))))) = h
  (Ts.far(r, G.At.ready(), q, a), (Ts.far(r, 44, q, b), (Ts.far(r, 22, q, c), (Ts.far(r, 21, q, d), (Ts.far(r, 20, q, e), Ts.far(r, 45, q, f))))))

# LEMMA: another link is as it was
def link(+lk: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores(), +bs: Mm.Buffers, +q: Nat, +k: Rl.Links(lk), +l: Gc.Le(1n+q, 128n), o: Other(Gr.U(q)), +t0: St.There(cs, bs),
  +t1: St.There(Writes(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs)) -> Sw.Same(St.After(Writes(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs), St.After(cs, bs), U32.add(Gr.U(lk), Gr.U(q))):
  (_, +lo) = k
  +r = Gr.U(lk)
  +i = Nat.add(lk, q)
  +ds = Writes(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs)
  Sw.read(ds, cs, bs, U32.add(r, Gr.U(q)), t0, t1, stays(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs, bs, U32.add(r, Gr.U(q)), six.other(r, Gr.U(q), o),
    (%Gr.nat(lk, q) : {St.Not(Sp.Low(pc, fp, alt, sp, acc), 0, _) == True{} : Bool}; low.not(pc, fp, alt, sp, acc, i, K.le.trans(16n, 64n, i, {==}, K.le.trans(64n, lk, i, lo, K.le.add(lk, q))), Rl.fits(lk, q, k, l)))))

def is.at(+ds: St.Stores(), +bs: Mm.Buffers, +i: U32, +x: U32, +t: St.There(ds, bs), h: {St.Get(ds, bs, 0, i) == Some{x} : Maybe<&2, U32>}) -> S.Control.is(St.After(ds, bs), i, x):
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(ds, bs), 0, i), St.Get(ds, bs, 0, i), Some{x}, St.get(ds, bs, 0, i, t), h)

# the values of the six
def Six.are(+v: Mm.Buffers, +r: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32) -> Data:
  K.P2(S.Control.is(v, U32.add(r, G.At.ready()), ready), K.P2(S.Control.is(v, U32.add(r, 44), fc), K.P2(S.Control.is(v, U32.add(r, 22), spec), K.P2(S.Control.is(v, U32.add(r, 21), join), K.P2(S.Control.is(v, U32.add(r, 20), ent), S.Control.is(v, U32.add(r, 45), ripe))))))

# LEMMA
def six(+r: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores(), +bs: Mm.Buffers, +t: St.There(Kn.Over(Sp.Up(r, ripe, ent, join, spec, fc, ready), cs), bs)) -> Six.are(St.After(Kn.Over(Sp.Up(r, ripe, ent, join, spec, fc, ready), cs), bs), r, ripe, ent, join, spec, fc, ready):
  +c1 = {Con{St.Store{0, U32.add(r, 45), ripe}, cs} : St.Stores()}
  +c2 = {Con{St.Store{0, U32.add(r, 20), ent}, c1} : St.Stores()}
  +c3 = {Con{St.Store{0, U32.add(r, 21), join}, c2} : St.Stores()}
  +c4 = {Con{St.Store{0, U32.add(r, 22), spec}, c3} : St.Stores()}
  +c5 = {Con{St.Store{0, U32.add(r, 44), fc}, c4} : St.Stores()}
  +ds = {Con{St.Store{0, U32.add(r, G.At.ready()), ready}, c5} : St.Stores()}
  +j45 = U32.add(r, 45)
  +j20 = U32.add(r, 20)
  +j21 = U32.add(r, 21)
  +j22 = U32.add(r, 22)
  +j44 = U32.add(r, 44)
  +j3 = U32.add(r, G.At.ready())
  (is.at(ds, bs, j3, ready, t, Rl.top(j3, ready, c5, bs)), (is.at(ds, bs, j44, fc, t, Rl.under(j3, ready, c5, bs, j44, fc, Ts.far(r, G.At.ready(), 44, {==}), Rl.top(j44, fc, c4, bs))),
    (is.at(ds, bs, j22, spec, t, Rl.under(j3, ready, c5, bs, j22, spec, Ts.far(r, G.At.ready(), 22, {==}), Rl.under(j44, fc, c4, bs, j22, spec, Ts.far(r, 44, 22, {==}), Rl.top(j22, spec, c3, bs)))),
      (is.at(ds, bs, j21, join, t, Rl.under(j3, ready, c5, bs, j21, join, Ts.far(r, G.At.ready(), 21, {==}), Rl.under(j44, fc, c4, bs, j21, join, Ts.far(r, 44, 21, {==}), Rl.under(j22, spec, c3, bs, j21, join, Ts.far(r, 22, 21, {==}), Rl.top(j21, join, c2, bs))))),
        (is.at(ds, bs, j20, ent, t, Rl.under(j3, ready, c5, bs, j20, ent, Ts.far(r, G.At.ready(), 20, {==}), Rl.under(j44, fc, c4, bs, j20, ent, Ts.far(r, 44, 20, {==}), Rl.under(j22, spec, c3, bs, j20, ent, Ts.far(r, 22, 20, {==}), Rl.under(j21, join, c2, bs, j20, ent, Ts.far(r, 21, 20, {==}), Rl.top(j20, ent, c1, bs)))))),
          is.at(ds, bs, j45, ripe, t, Rl.under(j3, ready, c5, bs, j45, ripe, Ts.far(r, G.At.ready(), 45, {==}), Rl.under(j44, fc, c4, bs, j45, ripe, Ts.far(r, 44, 45, {==}), Rl.under(j22, spec, c3, bs, j45, ripe, Ts.far(r, 22, 45, {==}), Rl.under(j21, join, c2, bs, j45, ripe, Ts.far(r, 21, 45, {==}),
            Rl.under(j20, ent, c1, bs, j45, ripe, Ts.far(r, 20, 45, {==}), Rl.top(j45, ripe, cs, bs))))))))))))

# The machine
# -----------

def reg(+lk: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores(), +bs: Mm.Buffers, +i: Nat, +x: U32, +k: Rl.Links(lk), +hi: Gc.Le(1n+i, 64n), +t1: St.There(Writes(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs),
  h: {St.Get(Kn.Over(Sp.Low(pc, fp, alt, sp, acc), cs), bs, 0, Gr.U(i)) == Some{x} : Maybe<&2, U32>}) -> S.Control.is(St.After(Writes(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs), Gr.U(i), x):
  (_, +lo) = k
  +c1 = Kn.Over(Sp.Low(pc, fp, alt, sp, acc), cs)
  +ds = Writes(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs)
  is.at(ds, bs, Gr.U(i), x, t1, Equal.trans(Maybe<&2, U32>, St.Get(ds, bs, 0, Gr.U(i)), St.Get(c1, bs, 0, Gr.U(i)), Some{x}, Kn.not.over(Sp.Up(Gr.U(lk), ripe, ent, join, spec, fc, ready), c1, bs, 0, Gr.U(i), up.not(Gr.U(lk), ripe, ent, join, spec, fc, ready, Gr.U(i), six.low(lk, i, k, K.le.trans(1n+i, 64n, lk, hi, lo)))), h))

# LEMMA
def cpu(+lk: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores(), +bs: Mm.Buffers, +k: Rl.Links(lk), +t1: St.There(Writes(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs)) ->
  S.Cpu.saved(S.Cpu{pc, fp, alt, sp, acc}, St.After(Writes(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs)):
  (reg(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs, bs, 6n, pc, k, {==}, t1, {==}), (reg(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs, bs, 7n, fp, k, {==}, t1, {==}), (reg(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs, bs, 8n, alt, k, {==}, t1, {==}),
    (reg(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs, bs, 9n, sp, k, {==}, t1, {==}), reg(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs, bs, 10n, acc, k, {==}, t1, {==})))))

def scan(+two: Nat, +p: Nat, +u: Mm.Buffers, +v: Mm.Buffers, h: Sw.Same(v, u, U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(Nat.add(96n, p))))) ->
  {Me.Read(u, 0, Gr.U(Nat.add(Nat.add(Sl.Slice.links(two), 96n), p))) == Me.Read(v, 0, Gr.U(Nat.add(Nat.add(Sl.Slice.links(two), 96n), p))) : Maybe<&2, U32>}:
  +lk = Sl.Slice.links(two)
  +q = Nat.add(96n, p)
  %Equal.sym(Nat, Nat.add(Nat.add(lk, 96n), p), Nat.add(lk, q), K.add.assoc(lk, 96n, p)) : {Me.Read(u, 0, Gr.U(_)) == Me.Read(v, 0, Gr.U(_)) : Maybe<&2, U32>}
  %Equal.sym(U32, Gr.U(Nat.add(lk, q)), U32.add(Gr.U(lk), Gr.U(q)), Gr.nat(lk, q)) : {Me.Read(u, 0, _) == Me.Read(v, 0, _) : Maybe<&2, U32>}
  Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, U32.add(Gr.U(lk), Gr.U(q))), Me.Read(u, 0, U32.add(Gr.U(lk), Gr.U(q))), h)

# the status is no word of the save
def status(+lk: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores(), +bs: Mm.Buffers, +k: Rl.Links(lk), +t0: St.There(cs, bs), +t1: St.There(Writes(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs)) -> Sw.Same(St.After(Writes(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs), St.After(cs, bs), 0):
  (_, +lo) = k
  Sw.read(Writes(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), cs, bs, 0, t0, t1, stays(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs, bs, 0, six.low(lk, 0n, k, K.le.trans(1n, 64n, lk, {==}, lo)), {==}))

# LAW: what the lane sees, with the four words that are for a scan
def sees(+two: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores(), +bs: Mm.Buffers, +k: Rl.Links(Sl.Slice.links(two)), +t0: St.There(cs, bs),
  +t1: St.There(Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs)) ->
  Gc.And(Gc.And(Sc.Buffer.same(St.After(cs, bs), St.After(Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs), 1), Gc.And(Sc.Buffer.same(St.After(cs, bs), St.After(Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs), 2),
    Sc.Buffer.same(St.After(cs, bs), St.After(Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs), 3))), Gc.And(S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), St.After(cs, bs), 0, 16n, St.After(Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs), 0, 16n),
      Gc.And(Nw.Scan.same(St.After(cs, bs), St.After(Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs), two), {Me.Read(St.After(Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs), 0, 0) == Me.Read(St.After(cs, bs), 0, 0) : Maybe<&2, U32>}))):
  (_, +lo) = k
  +lk = Sl.Slice.links(two)
  +c1 = Kn.Over(Sp.Low(pc, fp, alt, sp, acc), cs)
  +ups = Sp.Up(Gr.U(lk), ripe, ent, join, spec, fc, ready)
  +u = St.After(cs, bs)
  +v = St.After(Kn.Over(ups, c1), bs)
  +m = St.After(c1, bs)
  +tm = Sa.rest(ups, c1, bs, t1)
  +le = {(%Equal.sym(Nat, Nat.add(16n, Nat.sub(lk, 16n)), lk, K.le.sub(16n, lk, K.le.trans(16n, 64n, lk, {==}, lo))) : Gc.Le(_, lk); K.le.refl(lk)) : Gc.Le(Nat.add(16n, Nat.sub(lk, 16n)), lk)}
  ((Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 1), Mm.Buffers.at(m, 1), Mm.Buffers.at(v, 1), buffer(Sp.Low(pc, fp, alt, sp, acc), cs, bs, 1, {==}, tm, {==}), buffer(ups, c1, bs, 1, {==}, t1, {==})),
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 2), Mm.Buffers.at(m, 2), Mm.Buffers.at(v, 2), buffer(Sp.Low(pc, fp, alt, sp, acc), cs, bs, 2, {==}, tm, {==}), buffer(ups, c1, bs, 2, {==}, t1, {==})),
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 3), Mm.Buffers.at(m, 3), Mm.Buffers.at(v, 3), buffer(Sp.Low(pc, fp, alt, sp, acc), cs, bs, 3, {==}, tm, {==}), buffer(ups, c1, bs, 3, {==}, t1, {==})))),
    (words(Nat.sub(lk, 16n), lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs, bs, k, le, t0, t1),
      ((scan(two, 3n, u, v, link(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs, bs, 99n, k, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), t0, t1)), (scan(two, 2n, u, v, link(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs, bs, 98n, k, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), t0, t1)),
        (scan(two, 1n, u, v, link(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs, bs, 97n, k, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), t0, t1)), (scan(two, 0n, u, v, link(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs, bs, 96n, k, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), t0, t1)), Unit{})))), status(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs, bs, k, t0, t1))))
