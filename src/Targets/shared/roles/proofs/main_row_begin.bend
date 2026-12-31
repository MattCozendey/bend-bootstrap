# roles: the first command of a main
# ==================================
#
# "begin" sets the low words that steer the main and writes the bottom frame, and then it reads the input. The bottom frame is below
# the cells, but Ah.Keeps does not know so: the values of the slots stay, since none of them has a frame (turn_free.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Pr
import ../names.bend as Nm
import ../codec.bend as Cd
import ../slots.bend as Ss
import ../commands.bend as Cm
import ../pays.bend as Py
import ../main.bend as Ma
import ./names_spec.bend as Ns
import ./field_spec.bend as S
import ./row_bytes.bend as Rb
import ./says_row.bend as Sr
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./slots_number.bend as Nu
import ./commands_evict.bend as Ev
import ./read_words.bend as Rw
import ./read_held.bend as Rh
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./commands_held.bend as C
import ./commands_state.bend as V
import ./commands_read.bend as Rd
import ./commands_handle_spec.bend as Hs
import ./commands_handle.bend as Ha
import ./main_row_spec.bend as Ms
import ./main_talk.bend as Mt
import ./main_row_state.bend as St
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Select/proofs/turn_spec.bend as Tt
import ../../../../Compiler/Select/proofs/turn_input.bend as Ti
import ../../../../Compiler/Select/proofs/turn_begin.bend as Be
import ../../../../Compiler/Select/proofs/turn_free.bend as Fr
import ./read_state.bend as Rs
import ./main_row_cmd.bend as Mc
import ./main_row_input.bend as Mi

# The bottom frame
# ----------------

def table.low(+ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat, +b: Nat, +w: Nt.Wd, +lt: Gc.Le(1n+b, a), +ne: {Nat.is_eq(31n, b) == False{} : Bool}, h: Gc.And(T.Table(xs, m, a, c), H.Gaps(xs, m, Nat.add(a, c)))) -> Gc.And(T.Table(xs, Nt.Wds.set(m, b, w), a, c), H.Gaps(xs, Nt.Wds.set(m, b, w), Nat.add(a, c))):
  match h:
    case Tuple{Tuple{hu, Tuple{+hc, hs}}, g}:
      +n = T.Len(xs)
      +oa = {Inl{lt} : T.Apart(b, n, a)}
      +ov = {Inl{K.le.trans(1n+b, a, Nat.add(a, c), lt, K.le.add(a, c))} : T.Apart(b, n, Nat.add(a, c))}
      ((Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, b, w), 31n), Nt.Mem.get(m, 31n), Nt.Wd.num{n}, Me.get.other(m, b, 31n, w, (%Me.eq.flip(31n, b) : {_ == False{} : Bool}; ne)), hu),
        (hc, T.has.keep(xs, m, b, w, a, Nat.add(a, c), oa, ov, hs))), Ts.gaps.keep(xs, m, b, w, Nat.add(a, c), ov, g))

def seen.stay(s: Maybe<&2, H.Seen>, x: T.Slot(), +m: T.Mem(), +n: T.Mem(), +new: C.Spots(), +old: C.Spots(), +stay: Fr.Stay(new, old, m, n), +flat: {Nt.Mem.get(n, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}, h: H.Seen.held(s, x, m, new, old)) -> H.Seen.held(s, x, n, new, old):
  match s x h:
    case None{} None{} _: Unit{}
    case Some{H.Seen{+t, +v}} Some{T.Full{+u, +w}} Tuple{e, Tuple{g, h}}: (e, (g, Fr.stays(Re.Tree.of(v), new, old, m, n, stay, flat, Fr.free(v, False{}), w, h)))
    case None{} Some{_} h: h
    case Some{H.Seen{_, _}} None{} h: h

def seens.stay(ss: H.Seens(), xs: T.Slots(), +m: T.Mem(), +n: T.Mem(), +new: C.Spots(), +old: C.Spots(), +stay: Fr.Stay(new, old, m, n), +flat: {Nt.Mem.get(n, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}, h: H.Seens.held(ss, xs, m, new, old)) -> H.Seens.held(ss, xs, n, new, old):
  match ss xs h:
    case Nil{} Nil{} _: Unit{}
    case Con{+s, +rest} Con{+x, +more} Tuple{a, b}: (seen.stay(s, x, m, n, new, old, stay, flat, a), seens.stay(rest, more, m, n, new, old, stay, flat, b))
    case Nil{} Con{_, _} h: h
    case Con{_, _} Nil{} h: h

def bottom.stay(+v: V.Env, +ok: V.Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: St.Core(v, got, h, m, new, old, ss, xs)) -> Fr.Stay(new, old, m, Be.Bottom.put(m)):
  +y = V.E.y(v)
  +ls = {Be.low.of(y, V.ok.fine(v, ok)) : Gc.And(Gc.Le(4n, Rt.Layout.start(y)), Gc.Le(4n, Rt.Layout.old(y)))}
  Be.stay.of(new, old, m, Be.past.of(y, V.E.at(v, h), new, old, Wr.live.fit(y, V.E.q(v), V.E.max(v), V.E.at(v, h), V.E.g(v), new, old, V.held.live(St.En(v, 0n, m, new, old, ss), got, h, m, new, old, ss, xs, t)),
    L.fst(Gc.Le(4n, Rt.Layout.start(y)), Gc.Le(4n, Rt.Layout.old(y)), ls), L.snd(Gc.Le(4n, Rt.Layout.start(y)), Gc.Le(4n, Rt.Layout.old(y)), ls)))

def table.join(+ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +a: Nat, +c: Nat, h: Gc.And(T.Table(xs, m, a, c), H.Gaps(xs, m, Nat.add(a, c))), d: H.Seens.held(ss, xs, m, new, old)) -> H.Table(ss, xs, m, new, old, a, c):
  match h:
    case Tuple{t, g}: (t, (g, d))

def table.bottom(+ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +a: Nat, +c: Nat, +lo: Gc.Le(4n, a), +stay: Fr.Stay(new, old, m, Be.Bottom.put(m)), h: H.Table(ss, xs, m, new, old, a, c)) -> H.Table(ss, xs, Be.Bottom.put(m), new, old, a, c):
  match h:
    case Tuple{t, Tuple{g, d}}:
      +hdr = {Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}} : Nt.Wd}
      +m1 = {Nt.Wds.set(m, 2n, hdr) : T.Mem()}
      table.join(ss, xs, Be.Bottom.put(m), new, old, a, c, table.low(ss, xs, m1, a, c, 3n, Nt.Wd.none{}, lo, {==}, table.low(ss, xs, m, a, c, 2n, hdr, K.le.trans(3n, 4n, a, {==}, lo), {==}, (t, g))), seens.stay(ss, xs, m, Be.Bottom.put(m), new, old, stay, Be.bottom.flat(m), d))

# FACT: the slots are as they were
def core.bottom(+v: V.Env, +ok: V.Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +stay: Fr.Stay(new, old, m, Be.Bottom.put(m)), t: St.Core(v, got, h, m, new, old, ss, xs)) -> St.Core(v, got, h, Be.Bottom.put(m), new, old, ss, xs):
  match t:
    case Tuple{live, Tuple{_, Tuple{table, Tuple{seen, Tuple{_, Tuple{_, Tuple{words, up}}}}}}}:
      +n = {Be.Bottom.put(m) : T.Mem()}
      +la = {K.le.trans(4n, 32n, V.E.a(v), {==}, V.ok.lo(v, ok)) : Gc.Le(4n, V.E.a(v))}
      (live, (Ah.keeps.refl(n, new, old), (table.bottom(ss, xs, m, new, old, V.E.a(v), V.E.c(v), la, stay, table), (seen, (Unit{}, (C.lows.refl(V.E.a(v), n),
        (Equal.trans(T.Mem(), Hp.Mem.words(V.E.words(v), n, V.E.e(v)), Hp.Mem.words(V.E.words(v), m, V.E.e(v)), Nt.Bytes.words(V.E.all(v)), Me.put.high(Be.Bottom.words(), V.E.words(v), m, Rt.Bottom.frame(), V.E.e(v), K.le.trans(4n, 32n, V.E.e(v), {==}, V.ok.low.e(v, ok))), words), up)))))))

# The low words
# -------------

# the slots, and the word nw that is no cell
def Two(+v: V.Env, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +nw: Nt.Wd) -> Data:
  Gc.And(St.Core(v, got, h, m, new, old, ss, xs), Ah.Holds(Gc.Tree.leaf{Nt.Wd.nil{}}, m, new, old, nw))

def two.core(+v: V.Env, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +nw: Nt.Wd, t: Two(v, got, h, m, new, old, ss, xs, nw)) -> St.Core(v, got, h, m, new, old, ss, xs):
  match t:
    case Tuple{a, _}: a

def two.nil(+v: V.Env, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +nw: Nt.Wd, t: Two(v, got, h, m, new, old, ss, xs, nw)) -> Ah.Holds(Gc.Tree.leaf{Nt.Wd.nil{}}, m, new, old, nw):
  match t:
    case Tuple{_, b}: b

def two.set(+v: V.Env, +ok: V.Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +nw: Nt.Wd, +b: Nat, +w: Nt.Wd, +low: Gc.Le(4n, b), +lt: Gc.Le(1n+b, V.E.a(v)), +ne: {Nat.is_eq(31n, b) == False{} : Bool}, +t: Two(v, got, h, m, new, old, ss, xs, nw)) -> Two(v, got, h, Nt.Wds.set(m, b, w), new, old, ss, xs, nw):
  +t0 = {two.core(v, got, h, m, new, old, ss, xs, nw, t) : St.Core(v, got, h, m, new, old, ss, xs)}
  +k = {St.set.keeps(v, ok, got, h, m, new, old, ss, xs, b, w, low, lt, t0) : Ah.Keeps(m, new, old, Nt.Wds.set(m, b, w), new, old)}
  (St.core.set(v, ok, got, h, m, new, old, ss, xs, b, w, lt, ne, k, t0), Ah.keep(Gc.Tree.leaf{Nt.Wd.nil{}}, m, new, old, Nt.Wds.set(m, b, w), new, old, k, nw, two.nil(v, got, h, m, new, old, ss, xs, nw, t)))

def two.bottom(+v: V.Env, +ok: V.Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +nw: Nt.Wd, +t: Two(v, got, h, m, new, old, ss, xs, nw)) -> Two(v, got, h, Be.Bottom.put(m), new, old, ss, xs, nw):
  +t0 = {two.core(v, got, h, m, new, old, ss, xs, nw, t) : St.Core(v, got, h, m, new, old, ss, xs)}
  +stay = {bottom.stay(v, ok, got, h, m, new, old, ss, xs, t0) : Fr.Stay(new, old, m, Be.Bottom.put(m))}
  (core.bottom(v, ok, got, h, m, new, old, ss, xs, stay, t0), Fr.stays(Gc.Tree.leaf{Nt.Wd.nil{}}, new, old, m, Be.Bottom.put(m), stay, Be.bottom.flat(m), {==}, nw, two.nil(v, got, h, m, new, old, ss, xs, nw, t)))

# d, l: the words up to the next offer, and the most words of an offer
def Low4(+m: T.Mem(), +d: Nat, +l: Nat) -> T.Mem():
  Nt.Wds.set(Nt.Wds.set(Nt.Wds.set(Nt.Wds.set(m, 25n, Nt.Wd.num{d}), 38n, Nt.Wd.num{l}), 26n, Nt.Wd.num{1n}), 30n, Nt.Wd.num{0n})

def Begin.mem(+m: T.Mem(), +d: Nat, +l: Nat) -> T.Mem():
  Be.Bottom.put(Low4(m, d, l))

def far.two(+m: T.Mem(), +b: Nat, +w: Nt.Wd, +c: Nat, +u: Nt.Wd, +i: Nat, +x: Nt.Wd, +eb: {Nat.is_eq(b, i) == False{} : Bool}, +ec: {Nat.is_eq(c, i) == False{} : Bool}, +e: {Nt.Mem.get(m, i) == x : Nt.Wd}) -> {Nt.Mem.get(Nt.Wds.set(Nt.Wds.set(m, b, w), c, u), i) == x : Nt.Wd}:
  +m1 = {Nt.Wds.set(m, b, w) : T.Mem()}
  Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m1, c, u), i), Nt.Mem.get(m1, i), x, Me.get.other(m1, c, i, u, ec), Equal.trans(Nt.Wd, Nt.Mem.get(m1, i), Nt.Mem.get(m, i), x, Me.get.other(m, b, i, w, eb), e))

def far.bottom(+m: T.Mem(), +i: Nat, +x: Nt.Wd, +e2: {Nat.is_eq(2n, i) == False{} : Bool}, +e3: {Nat.is_eq(3n, i) == False{} : Bool}, +e: {Nt.Mem.get(m, i) == x : Nt.Wd}) -> {Nt.Mem.get(Be.Bottom.put(m), i) == x : Nt.Wd}:
  far.two(m, 2n, Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}, 3n, Nt.Wd.none{}, i, x, e2, e3, e)

def Words5(+o: T.Mem(), +m: T.Mem(), +d: Nat, +l: Nat) -> Data:
  Gc.And({Nt.Mem.get(o, 1n) == Nt.Mem.get(m, 1n) : Nt.Wd}, Gc.And({Nt.Mem.get(o, 25n) == Nt.Wd.num{d} : Nt.Wd}, Gc.And({Nt.Mem.get(o, 38n) == Nt.Wd.num{l} : Nt.Wd}, Gc.And({Nt.Mem.get(o, 26n) == Nt.Wd.num{1n} : Nt.Wd}, {Nt.Mem.get(o, 30n) == Nt.Wd.num{0n} : Nt.Wd}))))

# what the low words are then
def Begun(+m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +nw: Nt.Wd, +d: Nat, +l: Nat, +o: T.Mem()) -> Data:
  Gc.And(Gc.And({Nt.Mem.get(o, 1n) == Nt.Mem.get(m, 1n) : Nt.Wd}, Gc.And({Nt.Mem.get(o, 25n) == Nt.Wd.num{d} : Nt.Wd}, Gc.And({Nt.Mem.get(o, 38n) == Nt.Wd.num{l} : Nt.Wd}, Gc.And({Nt.Mem.get(o, 26n) == Nt.Wd.num{1n} : Nt.Wd}, {Nt.Mem.get(o, 30n) == Nt.Wd.num{0n} : Nt.Wd})))),
    Gc.And(Ah.Holds(Re.Frames.tree(Nil{}), o, new, old, Tt.Turn.frame()), Ah.Holds(Gc.Tree.leaf{Nt.Wd.nil{}}, o, new, old, nw)))

def begun.words(+m: T.Mem(), +d: Nat, +l: Nat) ->
  Gc.And({Nt.Mem.get(Begin.mem(m, d, l), 1n) == Nt.Mem.get(m, 1n) : Nt.Wd}, Gc.And({Nt.Mem.get(Begin.mem(m, d, l), 25n) == Nt.Wd.num{d} : Nt.Wd}, Gc.And({Nt.Mem.get(Begin.mem(m, d, l), 38n) == Nt.Wd.num{l} : Nt.Wd}, Gc.And({Nt.Mem.get(Begin.mem(m, d, l), 26n) == Nt.Wd.num{1n} : Nt.Wd}, {Nt.Mem.get(Begin.mem(m, d, l), 30n) == Nt.Wd.num{0n} : Nt.Wd})))):
  +wd = {Nt.Wd.num{d} : Nt.Wd}
  +wl = {Nt.Wd.num{l} : Nt.Wd}
  +w1 = {Nt.Wd.num{1n} : Nt.Wd}
  +w0 = {Nt.Wd.num{0n} : Nt.Wd}
  +a = {Nt.Wds.set(m, 25n, wd) : T.Mem()}
  +b = {Nt.Wds.set(a, 38n, wl) : T.Mem()}
  +c = {Nt.Wds.set(b, 26n, w1) : T.Mem()}
  +e = {Nt.Wds.set(c, 30n, w0) : T.Mem()}
  (far.bottom(e, 1n, Nt.Mem.get(m, 1n), {==}, {==}, far.two(b, 26n, w1, 30n, w0, 1n, Nt.Mem.get(m, 1n), {==}, {==}, far.two(m, 25n, wd, 38n, wl, 1n, Nt.Mem.get(m, 1n), {==}, {==}, {==}))),
    (far.bottom(e, 25n, wd, {==}, {==}, far.two(b, 26n, w1, 30n, w0, 25n, wd, {==}, {==}, Equal.trans(Nt.Wd, Nt.Mem.get(b, 25n), Nt.Mem.get(a, 25n), wd, Me.get.other(a, 38n, 25n, wl, {==}), Me.get.same(m, 25n, wd)))),
      (far.bottom(e, 38n, wl, {==}, {==}, far.two(b, 26n, w1, 30n, w0, 38n, wl, {==}, {==}, Me.get.same(a, 38n, wl))),
        (far.bottom(e, 26n, w1, {==}, {==}, Equal.trans(Nt.Wd, Nt.Mem.get(e, 26n), Nt.Mem.get(c, 26n), w1, Me.get.other(c, 30n, 26n, w0, {==}), Me.get.same(b, 26n, w1))), far.bottom(e, 30n, w0, {==}, {==}, Me.get.same(c, 30n, w0))))))

def two.begin(+v: V.Env, +ok: V.Ok(v), +lo: Gc.Le(39n, V.E.a(v)), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +nw: Nt.Wd, +d: Nat, +l: Nat, +t: Two(v, got, h, m, new, old, ss, xs, nw)) -> Two(v, got, h, Begin.mem(m, d, l), new, old, ss, xs, nw):
  +a = V.E.a(v)
  +wd = {Nt.Wd.num{d} : Nt.Wd}
  +wl = {Nt.Wd.num{l} : Nt.Wd}
  +w1 = {Nt.Wd.num{1n} : Nt.Wd}
  +m1 = {Nt.Wds.set(m, 25n, wd) : T.Mem()}
  +m2 = {Nt.Wds.set(m1, 38n, wl) : T.Mem()}
  +m3 = {Nt.Wds.set(m2, 26n, w1) : T.Mem()}
  two.bottom(v, ok, got, h, Low4(m, d, l), new, old, ss, xs, nw,
    two.set(v, ok, got, h, m3, new, old, ss, xs, nw, 30n, Nt.Wd.num{0n}, {==}, K.le.trans(31n, 39n, a, {==}, lo), {==},
      two.set(v, ok, got, h, m2, new, old, ss, xs, nw, 26n, w1, {==}, K.le.trans(27n, 39n, a, {==}, lo), {==},
        two.set(v, ok, got, h, m1, new, old, ss, xs, nw, 38n, wl, {==}, lo, {==},
          two.set(v, ok, got, h, m, new, old, ss, xs, nw, 25n, wd, {==}, K.le.trans(26n, 39n, a, {==}, lo), {==}, t)))))

# The code
# --------

def low.end(+v: V.Env, +ok: V.Ok(v), +lo: Gc.Le(39n, V.E.a(v)), +h: Nat, f: Ha.Fits(v, h)) -> Gc.Le(39n, V.E.end(v)):
  match f:
    case Tuple{+a, +b}:
      +e = V.E.e(v)
      K.le.trans(39n, e, V.E.end(v), K.le.trans(39n, V.E.a(v), e, lo, K.le.trans(V.E.a(v), V.E.top(v), e, V.ok.a(v, ok), V.ok.row(v, ok))),
        K.le.trans(e, h, V.E.end(v), K.le.trans(e, V.E.last(v), h, L.le.up(V.E.words(v), e), a), K.le.trans(h, V.E.most(v), V.E.end(v), b, V.ok.most(v, ok))))

# a write to the low word a
def put.does(+a: Nat, +x: Nt.Exp, +w: Nt.Wd, +c: Nt.Ins, +u: Nat, +ls: T.Mem(), +v: V.Env, +ok: V.Ok(v), +h: Nat, +m: T.Mem(), +fs: R.Funs(), +z: Nt.Res, +two: Gc.Le(2n, a), +hi: Gc.Le(1n+a, V.E.end(v)), +ex: {Nt.State.exp(Hs.At(v, h, m), x, ls) == Some{w} : Maybe<&2, Nt.Wd>}, d: Do.Does(c, u, ls, Hs.At(v, h, Nt.Wds.set(m, a, w)), fs, z)) ->
  Do.Does(Ma.Low.put(a, x, c), u, ls, Hs.At(v, h, m), fs, z):
  (a, (w, (Hs.At(v, h, Nt.Wds.set(m, a, w)), ({==}, (ex, (O.store(m, V.E.at(v, h), V.E.g(v), V.E.end(v), a, w, Ha.ok.end(v, ok), hi, two), d))))))

def begin.does(+p: Mc.Prog, +v: V.Env, +ok: V.Ok(v), +u: Nat, +ls: T.Mem(), +h: Nat, +m: T.Mem(), +end: Gc.Le(39n, V.E.end(v)), +z: Nt.Res, d: Do.Does(Mc.Bytes(Mc.P.b(p)), u, ls, Hs.At(v, h, Begin.mem(m, Py.Pays.work(Mc.P.pays(p)), Py.Pays.least(Mc.P.pays(p)))), Mc.P.fs(p), z)) ->
  Do.Does(Mc.Begin(Mc.P.b(p), Mc.P.pays(p)), u, ls, Hs.At(v, h, m), Mc.P.fs(p), z):
  +b = Mc.P.b(p)
  +fs = Mc.P.fs(p)
  +e = V.E.end(v)
  +hdr = {Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}} : Nt.Wd}
  +wd = {Nt.Wd.num{Py.Pays.work(Mc.P.pays(p))} : Nt.Wd}
  +wl = {Nt.Wd.num{Py.Pays.least(Mc.P.pays(p))} : Nt.Wd}
  +w1 = {Nt.Wd.num{1n} : Nt.Wd}
  +w0 = {Nt.Wd.num{0n} : Nt.Wd}
  +m1 = {Nt.Wds.set(m, 25n, wd) : T.Mem()}
  +m2 = {Nt.Wds.set(m1, 38n, wl) : T.Mem()}
  +m3 = {Nt.Wds.set(m2, 26n, w1) : T.Mem()}
  +m4 = {Nt.Wds.set(m3, 30n, w0) : T.Mem()}
  +m5 = {Nt.Wds.set(m4, 2n, hdr) : T.Mem()}
  +c6 = {Nt.Ins.store{Rt.A(Rt.Bottom.frame()), 1n, Rt.W(Nt.Wd.none{}), Mc.Bytes(b)} : Nt.Ins}
  +c5 = {Nt.Ins.store{Rt.A(Rt.Bottom.frame()), 0n, Rt.W(hdr), c6} : Nt.Ins}
  +c4 = {Ma.Low.put(Ma.Rest.at(), Rt.N(0n), c5) : Nt.Ins}
  +c3 = {Ma.Low.put(Ma.Ticket.at(), Rt.N(1n), c4) : Nt.Ins}
  +c2 = {Ma.Low.put(Ma.Most.at(), Rt.N(Py.Pays.least(Mc.P.pays(p))), c3) : Nt.Ins}
  put.does(25n, Rt.N(Py.Pays.work(Mc.P.pays(p))), wd, c2, u, ls, v, ok, h, m, fs, z, {==}, K.le.trans(26n, 39n, e, {==}, end), {==},
    put.does(38n, Rt.N(Py.Pays.least(Mc.P.pays(p))), wl, c3, u, ls, v, ok, h, m1, fs, z, {==}, end, {==},
      put.does(26n, Rt.N(1n), w1, c4, u, ls, v, ok, h, m2, fs, z, {==}, K.le.trans(27n, 39n, e, {==}, end), {==},
        put.does(30n, Rt.N(0n), w0, c5, u, ls, v, ok, h, m3, fs, z, {==}, K.le.trans(31n, 39n, e, {==}, end), {==},
          put.does(2n, Rt.W(hdr), hdr, c6, u, ls, v, ok, h, m4, fs, z, {==}, K.le.trans(3n, 39n, e, {==}, end), {==},
            (3n, (Nt.Wd.none{}, (Hs.At(v, h, Be.Bottom.put(m4)), ({==}, ({==}, (O.store(m5, V.E.at(v, h), V.E.g(v), e, 3n, Nt.Wd.none{}, Ha.ok.end(v, ok), K.le.trans(4n, 39n, e, {==}, end), {==}), d)))))))))))

# the run z, and the memory where the talk of the new main starts
def Starts(+p: Mc.Prog, +v: V.Env, +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +j: Mi.Bs(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +nw: Nt.Wd, +z: Nt.Res) -> Data:
  Hp.Ex(T.Mem(), o => Gc.And(Begun(m, new, old, nw, Py.Pays.work(Mc.P.pays(p)), Py.Pays.least(Mc.P.pays(p)), o), Mi.Brings(p, v, u, got, ms, open, j, cs, h, top, o, new, old, z)))

def begin.of(+p: Mc.Prog, +v: V.Env, +ok: V.Ok(v), +fd: Mc.Linked(p, v), +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +j: Mi.Bs(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Ha.Fits(v, h), +t: St.Core(v, got, h, m, new, old, ss, xs), +bs: S.Bytes(), +e: Ha.Cuts(v, bs, Rb.Name(1, Sr.Bytes.row(j, cs))), +steps: Gc.Le(5n, u), +end: Gc.Le(39n, V.E.end(v)), +o: T.Mem(), +eo: {o == Begin.mem(Ev.Read.mem(1, bs, m), Py.Pays.work(Mc.P.pays(p)), Py.Pays.least(Mc.P.pays(p))) : T.Mem()},
  g: Mi.Part(Mc.Bytes(Mc.P.b(p)), Mc.Tagged(v, bs, 1), h, o, p, v, u, got, ms, open, j, cs, h, top, o, new, old)) -> Mi.Brings(p, v, u, got, ms, open, j, cs, h, top, o, new, old, Mc.Run(p, v, 1n+u, By.len(bs), h, m)):
  match g:
    case Tuple{+z, Tuple{+d, r}}: Mi.brings.eq(p, v, u, got, ms, open, j, cs, h, top, o, new, old, Mc.Run(p, v, 1n+u, By.len(bs), h, m), z,
      Mc.tag.run(p, St.En(v, 0n, m, new, old, ss), ok, fd, u, got, h, m, new, old, ss, xs, f, t, bs, 1, Sr.Bytes.row(j, cs), e, steps, z, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==},
        begin.does(p, v, ok, u, Mc.Tagged(v, bs, 1), h, Ev.Read.mem(1, bs, m), end, z, (%eo : Do.Does(Mc.Bytes(Mc.P.b(p)), u, Mc.Tagged(v, bs, 1), Hs.At(v, h, _), Mc.P.fs(p), z); d)))})})})})})})})}), r)

def begun.first(+o: T.Mem(), +m: T.Mem(), +m0: T.Mem(), +d: Nat, +l: Nat, +e: {Nt.Mem.get(m, 1n) == Nt.Mem.get(m0, 1n) : Nt.Wd}, h: Words5(o, m, d, l)) -> Words5(o, m0, d, l):
  match h:
    case Tuple{+a, r}: (Equal.trans(Nt.Wd, Nt.Mem.get(o, 1n), Nt.Mem.get(m, 1n), Nt.Mem.get(m0, 1n), a, e), r)

def begun.from(+m0: T.Mem(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +nw: Nt.Wd, +d: Nat, +l: Nat, +e: {Nt.Mem.get(m, 1n) == Nt.Mem.get(m0, 1n) : Nt.Wd}, +hn: Ah.Holds(Gc.Tree.leaf{Nt.Wd.nil{}}, Begin.mem(m, d, l), new, old, nw)) -> Begun(m0, new, old, nw, d, l, Begin.mem(m, d, l)):
  (begun.first(Begin.mem(m, d, l), m, m0, d, l, e, begun.words(m, d, l)), (Be.bottom.holds(Low4(m, d, l), new, old), hn))

# FACT: the first command sets the low words of a main, and gives it its input
def begin.run(+p: Mc.Prog, +v: V.Env, +ok: V.Ok(v), +lo: Gc.Le(39n, V.E.a(v)), +fd: Mc.Linked(p, v), +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +j: Mi.Bs(), +cs: S.Bytes(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Ha.Fits(v, h), +t: St.Core(v, got, h, m, new, old, ss, xs), +bs: S.Bytes(),
  +e: Ha.Cuts(v, bs, Rb.Name(1, Sr.Bytes.row(j, cs))), +room: Mi.Room(v, j, h), +steps: Gc.Le(5n+By.len(j), u), +g: H.Mines.seen(ms, open, ss), +nw: Nt.Wd, +hn: Ah.Holds(Gc.Tree.leaf{Nt.Wd.nil{}}, m, new, old, nw)) ->
  Starts(p, v, u, got, ms, open, j, cs, h, Nat.add(Nat.add(By.len(j), By.len(j)), h), m, new, old, nw, Mc.Run(p, v, 1n+u, By.len(bs), h, m)):
  +v1 = {St.En(v, 0n, m, new, old, ss) : V.Env}
  +top = Nat.add(Nat.add(By.len(j), By.len(j)), h)
  +d = Py.Pays.work(Mc.P.pays(p))
  +l = Py.Pays.least(Mc.P.pays(p))
  +m1 = {Ev.Read.mem(1, bs, m) : T.Mem()}
  +o = {Begin.mem(m1, d, l) : T.Mem()}
  +e1 = {Ha.cuts.name(v, bs, 1, Sr.Bytes.row(j, cs), e) : Ha.Cuts(v, S.Plus(bs, S.Field(1)), Sr.Bytes.row(j, cs))}
  +t1 = {Ha.held.field(v1, ok, got, h, m, new, old, ss, xs, t, bs, 1) : V.Held(v1, got, h, m1, new, old, ss, xs)}
  +mv = {St.held.moves(v, lo, 0n, m, new, old, ss, got, h, m1, new, old, ss, xs, t1) : St.Moves(m, new, old, m1, new, old)}
  +t2 = {two.begin(v, ok, lo, got, h, m1, new, old, ss, xs, nw, d, l, (St.core.of(v, 0n, m, new, old, ss, got, h, m1, new, old, ss, xs, t1), Ah.keep(Gc.Tree.leaf{Nt.Wd.nil{}}, m, new, old, m1, new, old, L.fst(Ah.Keeps(m, new, old, m1, new, old), St.Same(m, m1), mv), nw, hn))) : Two(v, got, h, o, new, old, ss, xs, nw)}
  (o, (begun.from(m, m1, new, old, nw, d, l, St.held.low.at(v, 0n, m, new, old, ss, got, h, m1, new, old, ss, xs, 1n, K.le.trans(2n, 39n, V.E.a(v), {==}, lo), {==}, t1), two.nil(v, got, h, o, new, old, ss, xs, nw, t2)),
    begin.of(p, v, ok, fd, u, got, ms, open, j, cs, h, top, m, new, old, ss, xs, f, t, bs, e, K.le.trans(5n, 5n+By.len(j), u, K.le.of_zero(By.len(j)), steps), low.end(v, ok, lo, h, f), o, {==},
      Mi.bytes.part(p, v, ok, lo, fd, u, got, ms, open, j, cs, h, o, new, old, o, new, old, ss, xs, f, two.core(v, got, h, o, new, old, ss, xs, nw, t2), bs, 1, e1, room, steps, g))))
