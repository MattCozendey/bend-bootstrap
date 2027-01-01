# roles: the bytes of a message that Tell.put leaves
# ==================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as Gb
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/role.bend as Ro
import ../slots.bend as Ss
import ../main.bend as Ma
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./row_bytes.bend as Rb
import ./message_put.bend as Mp
import ./message_bytes.bend as Mb
import ./commands_evict.bend as Ev
import ./said_base.bend as Sb

# Bytes
# -----

# the numbers that Tell.put puts for the message w: how long the head is, the head and the rest
def Nums(+w: Ro.Tell) -> Rb.Us():
  Con{U32.from_nat(Mp.Long(Mb.Tell.head(w))), List.append(&2, U32, Mb.Tell.head(w), Mb.Tell.rest(w))}

# LEMMA: they are the bytes of w
def nums.are(+w: Ro.Tell, +fits: Mb.Tell.fits(w)) -> {Rb.End(Nums(w), Nil{}) == Ro.Tell.bytes(w) : S.Bytes()}:
  +hs = Mb.Tell.head(w)
  +ns = {List.append(&2, U32, hs, Mb.Tell.rest(w)) : Rb.Us()}
  Equal.trans(S.Bytes(), Rb.End(ns, S.Field(U32.from_nat(Mp.Long(hs)))), Rb.Told(hs, Mb.Tell.rest(w)), Ro.Tell.bytes(w),
    Equal.cong(Nat, S.Bytes(), n => Rb.End(ns, S.Field(U32.from_nat(n))), Mp.Long(hs), Rb.Total(hs, 0n), Equal.sym(Nat, Rb.Total(hs, 0n), Mp.Long(hs), Mp.long.total(hs, 0n))), Mb.tell.is(w, fits))

def end.plus(+vs: Rb.Us(), +bs: S.Bytes()) -> {Rb.End(vs, bs) == S.Plus(bs, Rb.End(vs, Nil{})) : S.Bytes()}:
  +ns = Rb.Names(vs, Nil{})
  +e = Rb.End(vs, Nil{})
  Equal.trans(S.Bytes(), Rb.End(vs, bs), S.Plus(bs, ns), S.Plus(bs, e),
    (%K.app.nil(Word(8n), Rb.End(vs, bs)) : {_ == S.Plus(bs, ns) : S.Bytes()}; Rb.end.is(vs, bs, Nil{})),
    Equal.cong(S.Bytes(), S.Bytes(), xs => S.Plus(bs, xs), ns, e, (%K.app.nil(Word(8n), e) : {ns == _ : S.Bytes()}; Equal.sym(S.Bytes(), S.Plus(e, Nil{}), ns, Rb.end.is(vs, Nil{}, Nil{})))))

# LEMMA: the same after the bytes bs
def nums.after(+w: Ro.Tell, +bs: S.Bytes(), +fits: Mb.Tell.fits(w)) -> {Rb.End(Nums(w), bs) == S.Plus(bs, Ro.Tell.bytes(w)) : S.Bytes()}:
  Equal.trans(S.Bytes(), Rb.End(Nums(w), bs), S.Plus(bs, Rb.End(Nums(w), Nil{})), S.Plus(bs, Ro.Tell.bytes(w)), end.plus(Nums(w), bs),
    Equal.cong(S.Bytes(), S.Bytes(), xs => S.Plus(bs, xs), Rb.End(Nums(w), Nil{}), Ro.Tell.bytes(w), nums.are(w, fits)))

def fits.of(+n: Nat, h: {Nt.Nat.fits(n) == True{} : Bool}) -> Mb.Fits(n):
  K.eq.nat(U32.to_nat(U32.from_nat(n)), n, h)

def fits.few(+n: Nat, +k: Nat, +h: Gc.Le(n, k), +hk: Gc.Upto(k, Gc.Ask.most())) -> {Nt.Nat.fits(n) == True{} : Bool}:
  Ft.fits.le(n, Gc.Ask.most(), K.le.trans(n, k, U32.to_nat(Gc.Ask.most()), h, Ft.upto.le(k, Gc.Ask.most(), hk)))

def names.five(+hs: Rb.Us()) -> Gc.Le(By.len(Rb.Names(hs, Nil{})), Sb.Fives(hs)):
  %Mb.total.is(hs) : Gc.Le(_, Sb.Fives(hs))
  %K.add.zero(Sb.Fives(hs)) : Gc.Le(Rb.Total(hs, 0n), _)
  Sb.total.five(hs, 0n)

# LEMMA: how long a row of few names is fits in a number
def names.fit(+hs: Rb.Us(), +few: Gc.Upto(Sb.Fives(hs), Gc.Ask.most())) -> Mb.Fits(By.len(Rb.Names(hs, Nil{}))):
  fits.of(By.len(Rb.Names(hs, Nil{})), fits.few(By.len(Rb.Names(hs, Nil{})), Sb.Fives(hs), names.five(hs), few))

# Expressions
# -----------

def u32.of(u: U32, -ok: Bool, h: {ok == True{} : Bool}) -> {Maybe.bind(&2, Nt.Wd, Nt.Wd, Nt.Op.u32.of(ok, u), w => Nt.Wd.fit(w)) == Some{S.Wd.u32(u)} : Maybe<&2, Nt.Wd>}:
  match u:
    case U32{+w}:
      %Equal.sym(Bool, ok, True{}, h) : {Maybe.bind(&2, Nt.Wd, Nt.Wd, Nt.Op.u32.of(_, U32{w}), w => Nt.Wd.fit(w)) == Some{Nt.Wd.u32{w}} : Maybe<&2, Nt.Wd>}
      {==}

# LEMMA: a number that fits, as a U32
def u32.run(+n: Nat, +y: Nt.Wd, h: {Nt.Nat.fits(n) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.u32_of_num{}, Nt.Wd.num{n}, y) == Some{S.Wd.u32(U32.from_nat(n))} : Maybe<&2, Nt.Wd>}:
  u32.of(U32.from_nat(n), Nt.Nat.fits(n), h)

def u32.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, +n: Nat, +he: R.Num(m, r, g, ls, e, n), +h: {Nt.Nat.fits(n) == True{} : Bool}) ->
  {Nt.State.exp(R.St(m, r, g), Rt.Op1(Nt.Op.u32_of_num{}, e), ls) == Some{S.Wd.u32(U32.from_nat(n))} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), e, ls), Some{Nt.Wd.num{n}}, he) : {Nt.Exp.op.run(Nt.Op.u32_of_num{}, _, Some{Nt.Wd.none{}}) == Some{S.Wd.u32(U32.from_nat(n))} : Maybe<&2, Nt.Wd>}
  u32.run(n, Nt.Wd.none{}, h)

# the number in a word below the end
def low.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ls: T.Mem(), +i: Nat, +n: Nat, +le: Gc.Le(1n+i, end), +h: {Nt.Mem.get(m, i) == Nt.Wd.num{n} : Nt.Wd}) -> R.Num(m, r, g, ls, Ma.Low.get(i), n):
  %h : {Nt.State.exp(R.St(m, r, g), Ma.Low.get(i), ls) == Some{_} : Maybe<&2, Nt.Wd>}
  O.load(m, Hp.Eng.pages(g), end, i, 0n, e, le)

def sub.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, +n: Nat, +he: R.Num(m, r, g, ls, e, 1n+n), +h: {Nt.Nat.fits(n) == True{} : Bool}) -> R.Num(m, r, g, ls, Rt.Sub(e, Rt.N(1n)), n):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), e, ls), Some{Nt.Wd.num{1n+n}}, he) : {Nt.Exp.op.run(Nt.Op.sub{}, _, Some{Nt.Wd.num{1n}}) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}
  Ev.less.one(n, h)

def twice.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, +n: Nat, +he: R.Num(m, r, g, ls, e, n), +h: {Nt.Nat.fits(Nat.mul(2n, n)) == True{} : Bool}) -> R.Num(m, r, g, ls, Nt.Exp.op{Nt.Op.mul{}, e, Rt.N(2n)}, Nat.mul(2n, n)):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), e, ls), Some{Nt.Wd.num{n}}, he) : {Nt.Exp.op.run(Nt.Op.mul{}, _, Some{Nt.Wd.num{2n}}) == Some{Nt.Wd.num{Nat.mul(2n, n)}} : Maybe<&2, Nt.Wd>}
  Ao.mul(n, 2n, h)

# a word before the bytes of a message
def with.low(+bs: S.Bytes(), +m: T.Mem(), +a: Nat, +i: Nat, +w: Nt.Wd, +lt: Gc.Le(1n+i, a), +h: {Nt.Mem.get(m, i) == w : Nt.Wd}) -> {Nt.Mem.get(S.Mem.with(bs, m, a), i) == w : Nt.Wd}:
  Equal.trans(Nt.Wd, Nt.Mem.get(S.Mem.with(bs, m, a), i), Nt.Mem.get(m, i), w, Me.get.low(Nt.Bytes.words(bs), m, a, i, lt), h)

# The end
# -------

def ends.at(+l: Gc.Lim, +r: Nt.Res, +w: Ro.Tell, -P: Nt.State -> Data, +xs: S.Bytes(), +m: T.Mem(), +a: Nat, +rs: Gc.Regs, +g: Hp.Eng, +end: Nat, +room: S.Room(xs, a, end, g), +f8: {Nt.Nat.fits8(a) == True{} : Bool}, +e: {xs == Ro.Tell.bytes(w) : S.Bytes()},
  run: {r == Nt.Res.ret{Nt.Status.more(), R.St(Sb.Sent(xs, m, a), rs, g)} : Nt.Res}, p: P(R.St(Sb.Sent(Ro.Tell.bytes(w), m, a), rs, g))) -> Sb.Ends(l, r, w, P):
  Inr{(R.St(Sb.Sent(Ro.Tell.bytes(w), m, a), rs, g), ((%e : {r == Nt.Res.ret{Nt.Status.more(), R.St(Sb.Sent(_, m, a), rs, g)} : Nt.Res}; run),
    ((%e : {Nt.State.read(R.St(Sb.Sent(_, m, a), rs, g)) == Some{Ro.Tell.bytes(w)} : Maybe<&2, S.Bytes()>}; %e : {Nt.State.read(R.St(Sb.Sent(xs, m, a), rs, g)) == Some{_} : Maybe<&2, S.Bytes()>}; Sb.read.sent(xs, m, a, rs, g, end, room, f8)), p)))}

# a message of few numbers has room in k words from the address a on
def few.room(+vs: Rb.Us(), +a: Nat, +end: Nat, +g: Hp.Eng, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +two: Gc.Le(2n, a), +k: Nat, +le: Gc.Le(Nat.add(k, a), end),
  +few: Gc.Le(Nt.Byte.words(Nat.add(Sb.Fives(vs), 0n)), k)) -> S.Room(Rb.End(vs, Nil{}), a, end, g):
  +n = By.len(Rb.End(vs, Nil{}))
  (e, (cap, (two, K.le.trans(Nat.add(Nt.Byte.words(n), a), Nat.add(k, a), end, L.le.right(Nt.Byte.words(n), k, a, K.le.trans(Nt.Byte.words(n), Nt.Byte.words(Nat.add(Sb.Fives(vs), 0n)), k, Gb.words.mono(n, Nat.add(Sb.Fives(vs), 0n), Sb.end.five(vs, Nil{})), few)), le))))
