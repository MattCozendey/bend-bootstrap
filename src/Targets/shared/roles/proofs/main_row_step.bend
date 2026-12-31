# roles: the state of a main before each command of a row
# =======================================================
#
# Cx is what stays in the whole row, and Sx what a command changes. Inv is what holds of both before the commands sy, with q steps
# left. Each command goes from Inv to Inv: main_row_say.bend.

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
import ../../../Pair/role.bend as Ro
import ../names.bend as Nm
import ../codec.bend as Cd
import ../slots.bend as Ss
import ../commands.bend as Cm
import ../pays.bend as Py
import ../cut.bend as Cu
import ./state.bend as Sa
import ../../../Pair/partner.bend as Pa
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
import ./main_row_begin.bend as Mb
import ../../target.bend as T8
import ./main_row_rows.bend as Mr
import ../../../../Compiler/Runtime/proofs/gc_layout.bend as La

# Lengths
# -------

def Len(+bs: S.Bytes()) -> Nat:
  By.len(bs)

# steps for a row of n bytes
def W(n: Nat) -> Nat:
  Nat.mul(n, 16n)

def Nest(k: Nat, +e: L.E) -> L.E:
  match k:
    case 0n: L.C{0n}
    case 1n+p: L.P{e, Nest(p, e)}

def mul.low(x: Nat) -> Gc.Le(W(x), Nat.mul(16n, x)):
  match x:
    case 0n: {==}
    case 1n+(+p): L.lin([p, W(p)], L.P{L.C{16n}, L.V{1n}}, Nest(16n, L.P{L.C{1n}, L.V{0n}}), [L.F{L.V{1n}, Nest(16n, L.V{0n})}], (mul.low(p), Unit{}), {==})

def mul.high(x: Nat) -> Gc.Le(Nat.mul(16n, x), W(x)):
  match x:
    case 0n: {==}
    case 1n+(+p): L.lin([p, W(p)], Nest(16n, L.P{L.C{1n}, L.V{0n}}), L.P{L.C{16n}, L.V{1n}}, [L.F{Nest(16n, L.V{0n}), L.V{1n}}], (mul.high(p), Unit{}), {==})

def mul.own(x: Nat) -> Gc.Le(x, W(x)):
  match x:
    case 0n: {==}
    case 1n+(+p): L.lin([p, W(p)], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{16n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (mul.own(p), Unit{}), {==})

def name.len(+w: U32, +tail: S.Bytes()) -> Gc.Le(1n+Len(tail), Len(Rb.Name(w, tail))):
  Sr.put.some(U32.to_nat(w), tail)

def name.some(+w: U32, +tail: S.Bytes()) -> Gc.Le(1n, Len(Rb.Name(w, tail))):
  K.le.trans(1n, 1n+Len(tail), Len(Rb.Name(w, tail)), K.le.of_zero(Len(tail)), name.len(w, tail))

def say.some(s: Ro.Say<T8.Bytes()>, +tail: S.Bytes()) -> Gc.Le(1n, Len(Sr.Say.row(s, tail))):
  match s:
    case Ro.Say.begin{+i}: name.some(1, Sr.Bytes.row(i, tail))
    case Ro.Say.response{+i}: name.some(2, Sr.Bytes.row(i, tail))
    case Ro.Say.submit{+t, +h}: name.some(3, Rb.Name(t, Sr.Handle.row(h, tail)))
    case Ro.Say.cancel{+t}: name.some(4, Rb.Name(t, tail))
    case Ro.Say.local{+t}: name.some(6, Rb.Name(t, tail))
    case Ro.Say.value{+t, +h}: name.some(7, Rb.Name(t, Sr.Handle.row(h, tail)))
    case Ro.Say.evict{+cells}: name.some(9, Sr.List.row(cells, tail))
    case Ro.Say.welcome{True{}}: name.some(11, tail)
    case Ro.Say.welcome{False{}}: name.some(12, tail)

# a row has the byte of its end
def row.some(sy: Sr.Says()) -> Gc.Le(1n, Len(Sr.Says.row(sy))):
  match sy:
    case Nil{}: name.some(0, Nil{})
    case Con{+s, +rest}: say.some(s, Sr.Says.row(rest))

# the input after its length
def bytes.len(+w: U32, +j: S.Bytes(), +tail: S.Bytes()) -> Gc.Le(2n+Nat.add(Len(j), Len(tail)), Len(Rb.Name(w, Sr.Bytes.row(j, tail)))):
  +x = Sr.Count(Len(j))
  +a = {name.len(x, S.Plus(j, tail)) : Gc.Le(1n+Len(S.Plus(j, tail)), Len(Sr.Bytes.row(j, tail)))}
  +b = {name.len(w, Sr.Bytes.row(j, tail)) : Gc.Le(1n+Len(Sr.Bytes.row(j, tail)), Len(Rb.Name(w, Sr.Bytes.row(j, tail))))}
  %K.len.app(Word(8n), j, tail) : Gc.Le(2n+_, Len(Rb.Name(w, Sr.Bytes.row(j, tail))))
  K.le.trans(2n+Len(S.Plus(j, tail)), 1n+Len(Sr.Bytes.row(j, tail)), Len(Rb.Name(w, Sr.Bytes.row(j, tail))), a, b)

def list.len(+ns: Rb.Us(), +tail: S.Bytes()) -> Gc.Le(1n+Nat.add(List.length(&2, U32, ns), Len(tail)), Len(Sr.List.row(ns, tail))):
  K.le.trans(1n+Nat.add(List.length(&2, U32, ns), Len(tail)), 1n+Len(Rb.Names(ns, tail)), Len(Sr.List.row(ns, tail)), Sr.names.le(ns, tail), name.len(Sr.Count(List.length(&2, U32, ns)), Rb.Names(ns, tail)))

# a slice, and what comes after it
def slice.len(+cell: U32, +kids: Rb.Us(), +body: S.Bytes(), +tail: S.Bytes()) -> Gc.Le(1n+Nat.add(List.length(&2, U32, kids), Nat.add(Rd.Count(body), Len(tail))), Len(Rb.Name(cell, Sr.List.row(kids, Sr.Bytes.row(body, tail))))):
  +n = List.length(&2, U32, kids)
  +c = Rd.Count(body)
  +r1 = Sr.Bytes.row(body, tail)
  +r2 = Sr.List.row(kids, r1)
  +r3 = Rb.Name(cell, r2)
  +a = {La.bytes.le(Len(body)) : Gc.Le(c, Len(body))}
  +b = {(%K.len.app(Word(8n), body, tail) : Gc.Le(1n+_, Len(r1)); name.len(Sr.Count(Len(body)), S.Plus(body, tail))) : Gc.Le(1n+Nat.add(Len(body), Len(tail)), Len(r1))}
  L.lin([n, c, Len(body), Len(tail), Len(r1), Len(r2), Len(r3)], L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{3n}}}}, L.V{6n},
    [L.F{L.V{1n}, L.V{2n}}, L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{3n}}}, L.V{4n}}, L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{4n}}}, L.V{5n}}, L.F{L.P{L.C{1n}, L.V{5n}}, L.V{6n}}], (a, (b, (list.len(kids, r1), (name.len(cell, r2), Unit{})))), {==})

# FACT: the words that a handle takes are not more than two for each of its bytes
def need.le(sl: Sr.Slices(), +tail: S.Bytes()) -> Gc.Le(Nat.add(Hs.Need(sl), Nat.add(Len(tail), Len(tail))), Nat.add(Len(Sr.Slices.row(sl, tail)), Len(Sr.Slices.row(sl, tail)))):
  match sl:
    case Nil{}: K.le.refl(Nat.add(Len(tail), Len(tail)))
    case Con{Ro.Slice{+cell, +kids, +body}, +rest}:
      +r0 = Sr.Slices.row(rest, tail)
      +r3 = Rb.Name(cell, Sr.List.row(kids, Sr.Bytes.row(body, r0)))
      +f = {L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{4n}}}}, L.V{5n}} : L.F}
      +s = {slice.len(cell, kids, body, r0) : Gc.Le(1n+Nat.add(List.length(&2, U32, kids), Nat.add(Rd.Count(body), Len(r0))), Len(r3))}
      L.lin([List.length(&2, U32, kids), Rd.Count(body), Hs.Need(rest), Len(tail), Len(r0), Len(r3)], L.P{L.P{L.P{L.V{0n}, Nest(2n, L.V{1n})}, L.V{2n}}, L.P{L.V{3n}, L.V{3n}}}, L.P{L.V{5n}, L.V{5n}},
        [f, f, L.F{L.P{L.V{2n}, L.P{L.V{3n}, L.V{3n}}}, L.P{L.V{4n}, L.V{4n}}}], (s, (s, (need.le(rest, tail), Unit{}))), {==})

def w.slice(+n: Nat, +c: Nat, +r: Nat, +s: Nat, h: Gc.Le(1n+Nat.add(n, Nat.add(c, r)), s)) -> Gc.Le(16n+Nat.add(W(n), Nat.add(W(c), W(r))), W(s)):
  %L.mul.add(c, r, 16n) : Gc.Le(16n+Nat.add(W(n), _), W(s))
  %L.mul.add(n, Nat.add(c, r), 16n) : Gc.Le(16n+_, W(s))
  L.le.mul(1n+Nat.add(n, Nat.add(c, r)), s, 16n, h)

# FACT: and its steps are not more than sixteen
def steps.le(sl: Sr.Slices(), +c: Nat, +tail: S.Bytes()) -> Gc.Le(Hs.Steps(sl, c), Nat.add(W(Len(Sr.Slices.row(sl, tail))), 40n+c)):
  match sl:
    case Nil{}: L.le.up(W(Len(tail)), 40n+c)
    case Con{Ro.Slice{+cell, +kids, +body}, +rest}:
      +n = List.length(&2, U32, kids)
      +k = Rd.Count(body)
      +r0 = Sr.Slices.row(rest, tail)
      +r3 = Rb.Name(cell, Sr.List.row(kids, Sr.Bytes.row(body, r0)))
      L.lin([n, W(n), k, W(k), Hs.Steps(rest, c), W(Len(r0)), W(Len(r3)), c], L.P{L.C{1n}, L.P{L.P{L.V{0n}, Nest(16n, L.V{2n})}, L.V{4n}}}, L.P{L.V{6n}, L.P{L.C{40n}, L.V{7n}}},
        [L.F{L.V{0n}, L.V{1n}}, L.F{Nest(16n, L.V{2n}), L.V{3n}}, L.F{L.V{4n}, L.P{L.V{5n}, L.P{L.C{40n}, L.V{7n}}}}, L.F{L.P{L.C{16n}, L.P{L.V{1n}, L.P{L.V{3n}, L.V{5n}}}}, L.V{6n}}],
        (mul.own(n), (mul.high(k), (steps.le(rest, c, tail), (w.slice(n, k, Len(r0), Len(r3), slice.len(cell, kids, body, r0)), Unit{})))), {==})

# what a command leaves. r: the bytes of the row, l: those after the command
def next.room(+r: Nat, +l: Nat, +h: Nat, +lim: Nat, +a: Gc.Le(1n+l, r), b: Gc.Le(Nat.add(Nat.add(r, r), h), lim)) -> Gc.Le(2n+Nat.add(Nat.add(l, l), h), lim):
  +f = {L.F{L.P{L.C{1n}, L.V{1n}}, L.V{0n}} : L.F}
  L.lin([r, l, h, lim], L.P{L.C{2n}, L.P{L.P{L.V{1n}, L.V{1n}}, L.V{2n}}}, L.V{3n}, [f, f, L.F{L.P{L.P{L.V{0n}, L.V{0n}}, L.V{2n}}, L.V{3n}}], (a, (a, (b, Unit{}))), {==})

def next.steps(+r: Nat, +l: Nat, +c: Nat, +u: Nat, a: Gc.Le(1n+l, r), b: Gc.Le(Nat.add(W(r), 48n+c), 1n+u)) -> Gc.Le(Nat.add(W(l), 48n+c), u):
  L.lin([W(r), W(l), c, u], L.P{L.V{1n}, L.P{L.C{48n}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.C{16n}, L.V{1n}}, L.V{0n}}, L.F{L.P{L.V{0n}, L.P{L.C{48n}, L.V{2n}}}, L.P{L.C{1n}, L.V{3n}}}], (L.le.mul(1n+l, r, 16n, a), (b, Unit{})), {==})

def some.steps(+r: Nat, +n: Nat, +c: Nat, +u: Nat, a: Gc.Le(n, r), b: Gc.Le(Nat.add(W(r), 48n+c), 1n+u)) -> Gc.Le(Nat.add(n, 8n+c), u):
  L.lin([r, n, W(r), c, u], L.P{L.V{1n}, L.P{L.C{8n}, L.V{3n}}}, L.V{4n}, [L.F{L.V{1n}, L.V{0n}}, L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.V{2n}, L.P{L.C{48n}, L.V{3n}}}, L.P{L.C{1n}, L.V{4n}}}], (a, (mul.own(r), (b, Unit{}))), {==})

# The state
# ---------

# v: the memory at the start of the row. cuts: those of the role. i: the input that the row brings
type Cx is Data:
  Cx{p: Mc.Prog, v: V.Env, s: Sa.Rest, cuts: List<&2, Cu.Cut>, run: Ro.Run, pl: Sa.Place, rs0: Mt.Rows(), m0: T.Mem(), i: Maybe<&2, T8.Bytes()>}

def Cx.p(c: Cx) -> Mc.Prog:
  match c:
    case Cx{p, _, _, _, _, _, _, _, _}: p

def Cx.v(c: Cx) -> V.Env:
  match c:
    case Cx{_, v, _, _, _, _, _, _, _}: v

def Cx.s(c: Cx) -> Sa.Rest:
  match c:
    case Cx{_, _, s, _, _, _, _, _, _}: s

def Cx.cuts(c: Cx) -> List<&2, Cu.Cut>:
  match c:
    case Cx{_, _, _, cuts, _, _, _, _, _}: cuts

def Cx.run(c: Cx) -> Ro.Run:
  match c:
    case Cx{_, _, _, _, run, _, _, _, _}: run

def Cx.pl(c: Cx) -> Sa.Place:
  match c:
    case Cx{_, _, _, _, _, pl, _, _, _}: pl

def Cx.rs0(c: Cx) -> Mt.Rows():
  match c:
    case Cx{_, _, _, _, _, _, rs0, _, _}: rs0

def Cx.m0(c: Cx) -> T.Mem():
  match c:
    case Cx{_, _, _, _, _, _, _, m0, _}: m0

def Cx.i(c: Cx) -> Maybe<&2, T8.Bytes()>:
  match c:
    case Cx{_, _, _, _, _, _, _, _, i}: i

def Cx.b(+c: Cx) -> Nat:
  Mc.P.b(Cx.p(c))

def Cx.lim(+c: Cx) -> Nat:
  Hp.Regs.lim(V.E.r(Cx.v(c)))

def Cx.names(+c: Cx) -> B.Names:
  Ns.Names.of(Mc.P.ns(Cx.p(c)), Mc.P.us(Cx.p(c)))

# what is right of it
def Right(+c: Cx) -> Data:
  Gc.And(V.Ok(Cx.v(c)), Gc.And(Gc.Le(39n, V.E.a(Cx.v(c))), Mc.Linked(Cx.p(c), Cx.v(c))))

def right.ok(+c: Cx, k: Right(c)) -> V.Ok(Cx.v(c)):
  (x, _) = k
  x

def right.lo(+c: Cx, k: Right(c)) -> Gc.Le(39n, V.E.a(Cx.v(c))):
  (_, (x, _)) = k
  x

def right.fd(+c: Cx, k: Right(c)) -> Mc.Linked(Cx.p(c), Cx.v(c)):
  (_, (_, x)) = k
  x

# acc: the input that came. The talk, the rows, the bytes before the place, and the memory with its slots
type Sx is Data:
  Sx{acc: Maybe<&2, T8.Bytes()>, got: Ro.Blocks(), sent: Ro.Blocks(), lent: List<&2, Ro.Spot>, wait: Ro.Wait, open: Mt.Opens(), work: Ro.Table(Pa.Offer), rest: Mr.Bl(), asked: Mr.Bl(), rs: Mt.Rows(), bs: S.Bytes(), h: Nat, m: T.Mem(), new: C.Spots(), old: C.Spots(), ss: H.Seens(), xs: T.Slots()}

def X.acc(z: Sx) -> Maybe<&2, T8.Bytes()>:
  match z:
    case Sx{x, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: x

def X.got(z: Sx) -> Ro.Blocks():
  match z:
    case Sx{_, x, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: x

def X.sent(z: Sx) -> Ro.Blocks():
  match z:
    case Sx{_, _, x, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: x

def X.lent(z: Sx) -> List<&2, Ro.Spot>:
  match z:
    case Sx{_, _, _, x, _, _, _, _, _, _, _, _, _, _, _, _, _}: x

def X.wait(z: Sx) -> Ro.Wait:
  match z:
    case Sx{_, _, _, _, x, _, _, _, _, _, _, _, _, _, _, _, _}: x

def X.open(z: Sx) -> Mt.Opens():
  match z:
    case Sx{_, _, _, _, _, x, _, _, _, _, _, _, _, _, _, _, _}: x

def X.work(z: Sx) -> Ro.Table(Pa.Offer):
  match z:
    case Sx{_, _, _, _, _, _, x, _, _, _, _, _, _, _, _, _, _}: x

def X.rest(z: Sx) -> Mr.Bl():
  match z:
    case Sx{_, _, _, _, _, _, _, x, _, _, _, _, _, _, _, _, _}: x

def X.asked(z: Sx) -> Mr.Bl():
  match z:
    case Sx{_, _, _, _, _, _, _, _, x, _, _, _, _, _, _, _, _}: x

def X.rs(z: Sx) -> Mt.Rows():
  match z:
    case Sx{_, _, _, _, _, _, _, _, _, x, _, _, _, _, _, _, _}: x

def X.bs(z: Sx) -> S.Bytes():
  match z:
    case Sx{_, _, _, _, _, _, _, _, _, _, x, _, _, _, _, _, _}: x

def X.h(z: Sx) -> Nat:
  match z:
    case Sx{_, _, _, _, _, _, _, _, _, _, _, x, _, _, _, _, _}: x

def X.m(z: Sx) -> T.Mem():
  match z:
    case Sx{_, _, _, _, _, _, _, _, _, _, _, _, x, _, _, _, _}: x

def X.new(z: Sx) -> C.Spots():
  match z:
    case Sx{_, _, _, _, _, _, _, _, _, _, _, _, _, x, _, _, _}: x

def X.old(z: Sx) -> C.Spots():
  match z:
    case Sx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, x, _, _}: x

def X.ss(z: Sx) -> H.Seens():
  match z:
    case Sx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, x, _}: x

def X.xs(z: Sx) -> T.Slots():
  match z:
    case Sx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, x}: x

def X.talk(+z: Sx) -> Ro.Talk:
  Mr.Talk1(X.got(z), X.sent(z), X.lent(z), X.wait(z), X.open(z), X.work(z), X.rest(z), X.asked(z))

def X.ms(+z: Sx) -> Mt.Mines():
  Sa.Rows.mines(X.rs(z))

# The parts of what holds
# -----------------------

def Offers(+rs: Mt.Rows(), +open: Mt.Opens(), +ss: H.Seens()) -> Data:
  Gc.And(H.Mines.seen(Sa.Rows.mines(rs), open, ss), Gc.And(Gc.Le(Mt.Len(Sa.Rows.mines(rs)), Ma.Open.most()), H.Opens.below(open, Mt.Len(Sa.Rows.mines(rs)))))

# the numbers that steer main
def Steer(s: Sa.Rest, +pays: Py.Pays, +m0: T.Mem(), +m: T.Mem()) -> Data:
  match s:
    case Sa.Rest.new{}: Gc.And({Nt.Mem.get(m, 25n) == Nt.Wd.num{Py.Pays.work(pays)} : Nt.Wd}, {Nt.Mem.get(m, 38n) == Nt.Wd.num{Py.Pays.least(pays)} : Nt.Wd})
    case Sa.Rest.offered{_}: Gc.And({Nt.Mem.get(m, 25n) == Nt.Mem.get(m0, 25n) : Nt.Wd}, Gc.And({Nt.Mem.get(m, 28n) == Nt.Mem.get(m0, 28n) : Nt.Wd}, {Nt.Mem.get(m, 38n) == Nt.Mem.get(m0, 38n) : Nt.Wd}))
    case Sa.Rest.waits{_}: Gc.And({Nt.Mem.get(m, 25n) == Nt.Mem.get(m0, 25n) : Nt.Wd}, Gc.And({Nt.Mem.get(m, 28n) == Nt.Mem.get(m0, 28n) : Nt.Wd}, {Nt.Mem.get(m, 38n) == Nt.Mem.get(m0, 38n) : Nt.Wd}))
    case Sa.Rest.asked{_}: Gc.And({Nt.Mem.get(m, 25n) == Nt.Mem.get(m0, 25n) : Nt.Wd}, Gc.And({Nt.Mem.get(m, 28n) == Nt.Mem.get(m0, 28n) : Nt.Wd}, {Nt.Mem.get(m, 38n) == Nt.Mem.get(m0, 38n) : Nt.Wd}))

# the low words of a main that has begun. n: how many offers wait
def Lows(+c: Cx, +n: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots()) -> Data:
  Gc.And({Nt.Mem.get(m, 26n) == Nt.Wd.num{1n+n} : Nt.Wd}, Gc.And({Nt.Mem.get(m, 30n) == Nt.Wd.num{Sa.Rest.number(Cx.s(c))} : Nt.Wd}, Gc.And(Steer(Cx.s(c), Mc.P.pays(Cx.p(c)), Cx.m0(c), m), Ah.Holds(Re.Frames.tree(Nil{}), m, new, old, Tt.Turn.frame()))))

# a new main has begun with its input
def Opened(s: Sa.Rest, acc: Maybe<&2, T8.Bytes()>, +c: Cx, +n: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots()) -> Data:
  match s acc:
    case Sa.Rest.new{} None{}: Unit
    case Sa.Rest.new{} Some{_}: Lows(c, n, m, new, old)
    case Sa.Rest.offered{_} _: Lows(c, n, m, new, old)
    case Sa.Rest.waits{_} _: Lows(c, n, m, new, old)
    case Sa.Rest.asked{_} _: Lows(c, n, m, new, old)

def In(acc: Maybe<&2, T8.Bytes()>, +m: T.Mem(), +new: C.Spots(), +old: C.Spots()) -> Data:
  match acc:
    case Some{+j}: Ah.Holds(Re.Tree.of(Fs.Bytes.val(j)), m, new, old, Nt.Mem.get(m, 27n))
    case None{}: Unit

def Next(+c: Cx, +rs: Mt.Rows(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots()) -> Data:
  Ah.Holds(Sa.Rest.tree(Cx.b(c), Cx.s(c), rs), m, new, old, Gc.Regs.next(V.E.r(Cx.v(c))))

def Mem(+c: Cx, +acc: Maybe<&2, T8.Bytes()>, +rs: Mt.Rows(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots()) -> Data:
  Gc.And({Nt.Mem.get(m, 1n) == Nt.Mem.get(Cx.m0(c), 1n) : Nt.Wd}, Gc.And(Next(c, rs, m, new, old), Gc.And(Opened(Cx.s(c), acc, c, Mt.Len(Sa.Rows.mines(rs)), m, new, old), In(acc, m, new, old))))

def Join(acc: Maybe<&2, T8.Bytes()>, more: Maybe<&2, T8.Bytes()>) -> Maybe<&2, T8.Bytes()>:
  match acc:
    case Some{j}: Some{j}
    case None{}: more

# room for two words for each byte that is left, and for the frame of a join
def Room(+c: Cx, +r: Nat, +h: Nat) -> Data:
  Gc.And(Gc.Le(Nat.add(Nat.add(r, r), h), Cx.lim(c)), Gc.Le(3n+h, Cx.lim(c)))

# WHAT HOLDS BEFORE THE BYTES cs, which bring the input more
def Holds(+c: Cx, +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +q: Nat, +z: Sx) -> Data:
  Gc.And(Ha.Cuts(Cx.v(c), X.bs(z), cs), Gc.And(St.Core(Cx.v(c), X.got(z), X.h(z), X.m(z), X.new(z), X.old(z), X.ss(z), X.xs(z)), Gc.And(Room(c, Len(cs), X.h(z)), Gc.And(Gc.Le(Nat.add(W(Len(cs)), 48n+V.E.c(Cx.v(c))), q),
    Gc.And(Offers(X.rs(z), X.open(z), X.ss(z)), Gc.And(Mr.Speaks(X.talk(z), Cx.s(c), Mt.Len(X.ms(z)), X.acc(z), Cx.pl(c)), Gc.And(Mr.Stands(Cx.s(c), Cx.b(c), Cx.cuts(c), Cx.run(c), Cx.pl(c), X.rs(z)), Gc.And(Ms.Rows.same(Cx.rs0(c), X.rs(z)),
      Gc.And(Mem(c, X.acc(z), X.rs(z), X.m(z), X.new(z), X.old(z)), {Join(X.acc(z), more) == Cx.i(c) : Maybe<&2, T8.Bytes()>})))))))))

def holds.cuts(+c: Cx, +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +q: Nat, +z: Sx, t: Holds(c, cs, more, q, z)) -> Ha.Cuts(Cx.v(c), X.bs(z), cs):
  (x, _) = t
  x

def holds.core(+c: Cx, +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +q: Nat, +z: Sx, t: Holds(c, cs, more, q, z)) -> St.Core(Cx.v(c), X.got(z), X.h(z), X.m(z), X.new(z), X.old(z), X.ss(z), X.xs(z)):
  (_, (x, _)) = t
  x

def holds.room(+c: Cx, +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +q: Nat, +z: Sx, t: Holds(c, cs, more, q, z)) -> Room(c, Len(cs), X.h(z)):
  (_, (_, (x, _))) = t
  x

def holds.steps(+c: Cx, +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +q: Nat, +z: Sx, t: Holds(c, cs, more, q, z)) -> Gc.Le(Nat.add(W(Len(cs)), 48n+V.E.c(Cx.v(c))), q):
  (_, (_, (_, (x, _)))) = t
  x

def holds.offers(+c: Cx, +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +q: Nat, +z: Sx, t: Holds(c, cs, more, q, z)) -> Offers(X.rs(z), X.open(z), X.ss(z)):
  (_, (_, (_, (_, (x, _))))) = t
  x

def holds.speaks(+c: Cx, +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +q: Nat, +z: Sx, t: Holds(c, cs, more, q, z)) -> Mr.Speaks(X.talk(z), Cx.s(c), Mt.Len(X.ms(z)), X.acc(z), Cx.pl(c)):
  (_, (_, (_, (_, (_, (x, _)))))) = t
  x

def holds.stands(+c: Cx, +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +q: Nat, +z: Sx, t: Holds(c, cs, more, q, z)) -> Mr.Stands(Cx.s(c), Cx.b(c), Cx.cuts(c), Cx.run(c), Cx.pl(c), X.rs(z)):
  (_, (_, (_, (_, (_, (_, (x, _))))))) = t
  x

def holds.same(+c: Cx, +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +q: Nat, +z: Sx, t: Holds(c, cs, more, q, z)) -> Ms.Rows.same(Cx.rs0(c), X.rs(z)):
  (_, (_, (_, (_, (_, (_, (_, (x, _)))))))) = t
  x

def holds.mem(+c: Cx, +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +q: Nat, +z: Sx, t: Holds(c, cs, more, q, z)) -> Mem(c, X.acc(z), X.rs(z), X.m(z), X.new(z), X.old(z)):
  (_, (_, (_, (_, (_, (_, (_, (_, (x, _))))))))) = t
  x

def holds.input(+c: Cx, +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +q: Nat, +z: Sx, t: Holds(c, cs, more, q, z)) -> {Join(X.acc(z), more) == Cx.i(c) : Maybe<&2, T8.Bytes()>}:
  (_, (_, (_, (_, (_, (_, (_, (_, (_, x))))))))) = t
  x

def lim.most(+c: Cx, +h: Nat, a: Gc.Le(h, Cx.lim(c))) -> Gc.Le(h, V.E.most(Cx.v(c))):
  K.le.trans(h, Cx.lim(c), V.E.most(Cx.v(c)), a, L.le.up(Rt.Layout.spare(V.E.y(Cx.v(c))), Cx.lim(c)))

def holds.fits(+c: Cx, +k: Right(c), +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +q: Nat, +z: Sx, +t: Holds(c, cs, more, q, z)) -> Ha.Fits(Cx.v(c), X.h(z)):
  +v = Cx.v(c)
  +h = X.h(z)
  (V.held.past(St.En(v, 0n, X.m(z), X.new(z), X.old(z), X.ss(z)), right.ok(c, k), X.got(z), h, X.m(z), X.new(z), X.old(z), X.ss(z), X.xs(z), holds.core(c, cs, more, q, z, t)), lim.most(c, h, K.le.trans(h, 3n+h, Cx.lim(c), L.le.up(3n, h), L.snd(Gc.Le(Nat.add(Nat.add(Len(cs), Len(cs)), h), Cx.lim(c)), Gc.Le(3n+h, Cx.lim(c)), holds.room(c, cs, more, q, z, t)))))

# What stays
# ----------

def same.flat(+m: T.Mem(), +n: T.Mem(), h: St.Same(m, n)) -> {Nt.Mem.get(n, 1n) == Nt.Mem.get(m, 1n) : Nt.Wd}:
  (x, _) = h
  x

def same.ticket(+m: T.Mem(), +n: T.Mem(), h: St.Same(m, n)) -> {Nt.Mem.get(n, 26n) == Nt.Mem.get(m, 26n) : Nt.Wd}:
  (_, (_, (x, _))) = h
  x

def same.rest(+m: T.Mem(), +n: T.Mem(), h: St.Same(m, n)) -> {Nt.Mem.get(n, 30n) == Nt.Mem.get(m, 30n) : Nt.Wd}:
  (_, (_, (_, (_, (x, _))))) = h
  x

def steer.with(s: Sa.Rest, +pays: Py.Pays, +m0: T.Mem(), +m: T.Mem(), +n: T.Mem(), +a: {Nt.Mem.get(n, 25n) == Nt.Mem.get(m, 25n) : Nt.Wd}, +b: {Nt.Mem.get(n, 28n) == Nt.Mem.get(m, 28n) : Nt.Wd}, +d: {Nt.Mem.get(n, 38n) == Nt.Mem.get(m, 38n) : Nt.Wd}, h: Steer(s, pays, m0, m)) -> Steer(s, pays, m0, n):
  match s h:
    case Sa.Rest.new{} Tuple{+x, +y}: (Equal.trans(Nt.Wd, Nt.Mem.get(n, 25n), Nt.Mem.get(m, 25n), Nt.Wd.num{Py.Pays.work(pays)}, a, x), Equal.trans(Nt.Wd, Nt.Mem.get(n, 38n), Nt.Mem.get(m, 38n), Nt.Wd.num{Py.Pays.least(pays)}, d, y))
    case Sa.Rest.offered{_} Tuple{+x, Tuple{+y, +w}}: (Equal.trans(Nt.Wd, Nt.Mem.get(n, 25n), Nt.Mem.get(m, 25n), Nt.Mem.get(m0, 25n), a, x), (Equal.trans(Nt.Wd, Nt.Mem.get(n, 28n), Nt.Mem.get(m, 28n), Nt.Mem.get(m0, 28n), b, y), Equal.trans(Nt.Wd, Nt.Mem.get(n, 38n), Nt.Mem.get(m, 38n), Nt.Mem.get(m0, 38n), d, w)))
    case Sa.Rest.waits{_} Tuple{+x, Tuple{+y, +w}}: (Equal.trans(Nt.Wd, Nt.Mem.get(n, 25n), Nt.Mem.get(m, 25n), Nt.Mem.get(m0, 25n), a, x), (Equal.trans(Nt.Wd, Nt.Mem.get(n, 28n), Nt.Mem.get(m, 28n), Nt.Mem.get(m0, 28n), b, y), Equal.trans(Nt.Wd, Nt.Mem.get(n, 38n), Nt.Mem.get(m, 38n), Nt.Mem.get(m0, 38n), d, w)))
    case Sa.Rest.asked{_} Tuple{+x, Tuple{+y, +w}}: (Equal.trans(Nt.Wd, Nt.Mem.get(n, 25n), Nt.Mem.get(m, 25n), Nt.Mem.get(m0, 25n), a, x), (Equal.trans(Nt.Wd, Nt.Mem.get(n, 28n), Nt.Mem.get(m, 28n), Nt.Mem.get(m0, 28n), b, y), Equal.trans(Nt.Wd, Nt.Mem.get(n, 38n), Nt.Mem.get(m, 38n), Nt.Mem.get(m0, 38n), d, w)))

def steer.moves(s: Sa.Rest, +pays: Py.Pays, +m0: T.Mem(), +m: T.Mem(), +n: T.Mem(), e: St.Same(m, n), h: Steer(s, pays, m0, m)) -> Steer(s, pays, m0, n):
  match e:
    case Tuple{_, Tuple{+a, Tuple{_, Tuple{+b, Tuple{_, +d}}}}}: steer.with(s, pays, m0, m, n, a, b, d, h)

def lows.moves(+c: Cx, +k: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +n: T.Mem(), +new2: C.Spots(), +old2: C.Spots(), mv: St.Moves(m, new, old, n, new2, old2), h: Lows(c, k, m, new, old)) -> Lows(c, k, n, new2, old2):
  match mv h:
    case Tuple{+ke, +sa} Tuple{+a, Tuple{+b, Tuple{s, f}}}:
      (Equal.trans(Nt.Wd, Nt.Mem.get(n, 26n), Nt.Mem.get(m, 26n), Nt.Wd.num{1n+k}, same.ticket(m, n, sa), a), (Equal.trans(Nt.Wd, Nt.Mem.get(n, 30n), Nt.Mem.get(m, 30n), Nt.Wd.num{Sa.Rest.number(Cx.s(c))}, same.rest(m, n, sa), b),
        (steer.moves(Cx.s(c), Mc.P.pays(Cx.p(c)), Cx.m0(c), m, n, sa, s), Ah.keep(Re.Frames.tree(Nil{}), m, new, old, n, new2, old2, ke, Tt.Turn.frame(), f))))

def opened.moves(s: Sa.Rest, acc: Maybe<&2, T8.Bytes()>, +c: Cx, +n: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +o: T.Mem(), +new2: C.Spots(), +old2: C.Spots(), +mv: St.Moves(m, new, old, o, new2, old2), h: Opened(s, acc, c, n, m, new, old)) -> Opened(s, acc, c, n, o, new2, old2):
  match s acc h:
    case Sa.Rest.new{} None{} h: h
    case Sa.Rest.new{} Some{_} h: lows.moves(c, n, m, new, old, o, new2, old2, mv, h)
    case Sa.Rest.offered{_} _ h: lows.moves(c, n, m, new, old, o, new2, old2, mv, h)
    case Sa.Rest.waits{_} _ h: lows.moves(c, n, m, new, old, o, new2, old2, mv, h)
    case Sa.Rest.asked{_} _ h: lows.moves(c, n, m, new, old, o, new2, old2, mv, h)

def opened.some(s: Sa.Rest, +j: T8.Bytes(), +c: Cx, +n: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), h: Lows(c, n, m, new, old)) -> Opened(s, Some{j}, c, n, m, new, old):
  match s:
    case Sa.Rest.new{}: h
    case Sa.Rest.offered{_}: h
    case Sa.Rest.waits{_}: h
    case Sa.Rest.asked{_}: h

def in.near(acc: Maybe<&2, T8.Bytes()>, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +n: T.Mem(), +new2: C.Spots(), +old2: C.Spots(), +ke: Ah.Keeps(m, new, old, n, new2, old2), +e: {Nt.Mem.get(n, 27n) == Nt.Mem.get(m, 27n) : Nt.Wd}, h: In(acc, m, new, old)) -> In(acc, n, new2, old2):
  match acc h:
    case None{} _: Unit{}
    case Some{+j} h:
      %Equal.sym(Nt.Wd, Nt.Mem.get(n, 27n), Nt.Mem.get(m, 27n), e) : Ah.Holds(Re.Tree.of(Fs.Bytes.val(j)), n, new2, old2, _)
      Ah.keep(Re.Tree.of(Fs.Bytes.val(j)), m, new, old, n, new2, old2, ke, Nt.Mem.get(m, 27n), h)

# FACT: the memory after a command without an input
def mem.near(+c: Cx, +acc: Maybe<&2, T8.Bytes()>, +rs: Mt.Rows(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +n: T.Mem(), +new2: C.Spots(), +old2: C.Spots(), ne: Mc.Near(m, new, old, n, new2, old2), h: Mem(c, acc, rs, m, new, old)) -> Mem(c, acc, rs, n, new2, old2):
  match ne h:
    case Tuple{Tuple{+ke, +sa}, +e} Tuple{+f, Tuple{nx, Tuple{o, i}}}:
      +k = Mt.Len(Sa.Rows.mines(rs))
      (Equal.trans(Nt.Wd, Nt.Mem.get(n, 1n), Nt.Mem.get(m, 1n), Nt.Mem.get(Cx.m0(c), 1n), same.flat(m, n, sa), f), (Ah.keep(Sa.Rest.tree(Cx.b(c), Cx.s(c), rs), m, new, old, n, new2, old2, ke, Gc.Regs.next(V.E.r(Cx.v(c))), nx),
        (opened.moves(Cx.s(c), acc, c, k, m, new, old, n, new2, old2, (ke, sa), o), in.near(acc, m, new, old, n, new2, old2, ke, e, i))))

# FACT: and after an answer
def mem.rows(+c: Cx, +acc: Maybe<&2, T8.Bytes()>, +rs: Mt.Rows(), +t: Nat, +x: H.Now, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), h: Mem(c, acc, rs, m, new, old)) -> Mem(c, acc, Mt.Rows.now(rs, t, x), m, new, old):
  match h:
    case Tuple{f, Tuple{nx, Tuple{o, i}}}:
      +rs2 = {Mt.Rows.now(rs, t, x) : Mt.Rows()}
      (f, ((%Equal.sym(Gc.Tree, Sa.Rest.tree(Cx.b(c), Cx.s(c), rs2), Sa.Rest.tree(Cx.b(c), Cx.s(c), rs), Mr.tree.now(Cx.s(c), rs, Cx.b(c), t, x)) : Ah.Holds(_, m, new, old, Gc.Regs.next(V.E.r(Cx.v(c)))); nx),
        ((%Equal.sym(Nat, Mt.Len(Sa.Rows.mines(rs2)), Mt.Len(Sa.Rows.mines(rs)), Mr.now.len(rs, t, x)) : Opened(Cx.s(c), acc, c, _, m, new, old); o), i)))

# The end
# -------

def Slots(+c: Cx, u: Ro.Talk, +qs: Mt.Rows(), +i: Nat, +n: T.Mem(), +new: C.Spots(), +old: C.Spots()) -> Data:
  match u:
    case Ro.Talk{+got, _, _, _, +open, +work, _, _}: Hp.Ex(H.Seens(), ss => Hp.Ex(T.Slots(), xs => Gc.And(St.Core(Cx.v(c), got, i, n, new, old, ss, xs), Gc.And(Offers(qs, open, ss), {work == Nil{} : Ro.Table(Pa.Offer)}))))

# what Fun.act gets
def Fin(+c: Cx, +u: Ro.Talk, +qs: Mt.Rows(), +i: Nat, +n: T.Mem(), +new: C.Spots(), +old: C.Spots()) -> Data:
  Gc.And(Ms.Rows.same(Cx.rs0(c), qs), Gc.And(Gc.And(Ms.Talk.over(u, Cx.pl(c)), Gc.And(Ms.Rest.takes(Cx.s(c), Cx.i(c), Cx.pl(c), Ms.Talk.rest(u)), Ms.Rest.ended(Cx.s(c), qs))), Gc.And(Mr.Stands(Cx.s(c), Cx.b(c), Cx.cuts(c), Cx.run(c), Cx.pl(c), qs),
    Gc.And(Slots(c, u, qs, i, n, new, old), Gc.And(Gc.Le(3n+i, Cx.lim(c)), Gc.And({Nt.Mem.get(n, 1n) == Nt.Mem.get(Cx.m0(c), 1n) : Nt.Wd}, Gc.And(Next(c, qs, n, new, old), Gc.And(Lows(c, Mt.Len(Sa.Rows.mines(qs)), n, new, old), In(Cx.i(c), n, new, old)))))))))

def Goes.act(+c: Cx, +u: Ro.Talk, +l: Nat, +q: Nat, +z: Nt.Res, +qs: Mt.Rows()) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(T.Mem(), n => Hp.Ex(C.Spots(), new => Hp.Ex(C.Spots(), old => Hp.Ex(Nat, f =>
    Gc.And({q == 1n+Nat.add(l, f) : Nat}, Gc.And({z == Gc.Fn.run(f, Nt.Fn.rt{Ma.Code.act(Cx.b(c))}, Nil{}, Hs.At(Cx.v(c), i, n), Mc.P.fs(Cx.p(c))) : Nt.Res}, Fin(c, u, qs, i, n, new, old))))))))

# the run z, with q steps, of l commands and the end of the row
def Ends(+c: Cx, +u: Ro.Talk, +l: Nat, +q: Nat, +z: Nt.Res) -> Type:
  Either<Sigma<Nt.State, t => {z == Nt.Res.ret{Nt.Status.none(), t} : Nt.Res}>, Sigma<Mt.Rows(), qs => Goes.act(c, u, l, q, z, qs) & H.Mines.right(Cx.run(c), Sa.Rows.mines(qs))>>

def act.next(+c: Cx, +u: Ro.Talk, +l: Nat, +q: Nat, +y: Nt.Res, +z: Nt.Res, +e: {y == z : Nt.Res}, +qs: Mt.Rows(), g: Goes.act(c, u, l, q, z, qs)) -> Goes.act(c, u, 1n+l, 1n+q, y, qs):
  match g:
    case Tuple{+i, Tuple{+n, Tuple{+new, Tuple{+old, Tuple{+f, Tuple{+eq, Tuple{+ez, fin}}}}}}}:
      (i, (n, (new, (old, (f, (Equal.cong(Nat, Nat, x => 1n+x, q, 1n+Nat.add(l, f), eq), (Equal.trans(Nt.Res, y, z, Gc.Fn.run(f, Nt.Fn.rt{Ma.Code.act(Cx.b(c))}, Nil{}, Hs.At(Cx.v(c), i, n), Mc.P.fs(Cx.p(c))), e, ez), fin)))))))

# one command more
def ends.next(+c: Cx, +u: Ro.Talk, +l: Nat, +q: Nat, +y: Nt.Res, +z: Nt.Res, +e: {y == z : Nt.Res}, g: Ends(c, u, l, q, z)) -> Ends(c, u, 1n+l, 1n+q, y):
  match g:
    case Inl{Tuple{t, +ez}}: Inl{(t, Equal.trans(Nt.Res, y, z, Nt.Res.ret{Nt.Status.none(), t}, e, ez))}
    case Inr{Tuple{+qs, Tuple{a, r}}}: Inr{(qs, (act.next(c, u, l, q, y, z, e, qs, a), r))}

def X.run(+c: Cx, +q: Nat, +z: Sx) -> Nt.Res:
  Mc.Run(Cx.p(c), Cx.v(c), q, Len(X.bs(z)), X.h(z), X.m(z))

# THE LOOP: what the commands sy do with q steps, from each state where all of that holds
def Goal(+c: Cx, +sy: Sr.Says(), +q: Nat) -> Type:
  @+z: Sx -> Holds(c, Sr.Says.row(sy), Ms.Says.input(sy), q, z) -> H.Mines.right(Cx.run(c), X.ms(z)) -> @+u: Ro.Talk -> @+cl: Mr.Cl() -> {Ro.Says.hear(sy, True{}, Cx.names(c), X.talk(z)) == Some{Ro.Heard{u, cl}} : Mr.Hr()} -> Ro.Claims.hold(Cx.run(c), cl) ->
    Ends(c, u, List.length(&2, Ro.Say<T8.Bytes()>, sy), q, X.run(c, q, z))
