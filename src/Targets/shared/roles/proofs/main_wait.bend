# roles: the message of a main that waits for an answer
# =====================================================
#
# The value of the program came to a frame whose offer has no answer yet. Fun.join of ../main.bend tells the host that it waits
# for this ticket. What the pair reads is Tell{[], [], wait{[n]}}: this file has the run of the message, and main_join.bend the state after it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_num.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as Gb
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_half.bend as Hf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_env.bend as Sv
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/role.bend as Ro
import ../codec.bend as Cd
import ../message.bend as Ms
import ../main.bend as Ma
import ./field_spec.bend as S
import ./field_go.bend as G
import ./field_size.bend as Fz
import ./row_bytes.bend as Rb
import ./message_fields.bend as Mf
import ./message_put.bend as Mp
import ./message_bytes.bend as Mb
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./main_kept.bend as Ke
import ./main_mark.bend as Mm
import ./main_cell.bend as Mc
import ./main_goes.bend as Mg
import ./main_settle.bend as Se
import ./main_told.bend as To

# The bytes
# ---------

def Wait.tell(+k: U32) -> Ro.Tell:
  Ro.Tell{Nil{}, Nil{}, Ro.Last.wait{[k]}}

def Wait.nums(+k: U32) -> Rb.Us():
  [3, 1, k]

def Wait.size(+k: U32) -> U32:
  U32.from_nat(Mp.Long(Wait.nums(k)))

def Wait.all(+k: U32) -> Rb.Us():
  Con{Wait.size(k), Wait.nums(k)}

def Wait.bytes(+k: U32) -> S.Bytes():
  Rb.End(Wait.all(k), Nil{})

def small.of(+n: Nat, +j: U32, h: Gc.Le(n, U32.to_nat(j)), k: {U32.is_le(j, Gc.Ask.most()) == True{} : Bool}) -> Mm.Small(n):
  K.le.trans(n, U32.to_nat(j), U32.to_nat(Gc.Ask.most()), h, Nu.lit.le(j, Gc.Ask.most(), k))

def nums.len(+k: U32) -> Gc.Le(By.len(Rb.Names(Wait.nums(k), Nil{})), 15n):
  %Mb.total.is(Wait.nums(k)) : Gc.Le(_, 15n)
  To.total.few(Wait.nums(k), 0n, 0n, {==})

# FACT: they are the bytes of the message
def bytes.tell(+k: U32) -> {Wait.bytes(k) == Ro.Tell.bytes(Wait.tell(k)) : S.Bytes()}:
  +n = By.len(Rb.Names(Wait.nums(k), Nil{}))
  %Mp.long.total(Wait.nums(k), 0n) : {Rb.End(Con{U32.from_nat(_), Wait.nums(k)}, Nil{}) == Ro.Tell.bytes(Wait.tell(k)) : S.Bytes()}
  Mb.tell.is(Wait.tell(k), (Hf.nat.back(n, Mm.small.fits(n, small.of(n, 15, nums.len(k), {==}))), ({==}, Unit{})))

def bytes.few(+k: U32) -> Gc.Le(By.len(Wait.bytes(k)), 20n):
  To.end.few(Wait.all(k))

def pick.some(b: Bool, n: Nat) -> Gc.Le(1n, Fz.Pick(b, n)):
  match b:
    case True{}: {==}
    case False{}: K.le.of_zero(n)

def field.some(+x: U32) -> Gc.Le(1n, By.len(S.Field(x))):
  %Equal.sym(Nat, By.len(S.Field(x)), Fz.Count(4n, x), Fz.count.is(4n, x, G.few.all(x))) : Gc.Le(1n, _)
  pick.some(U32.is_lt(x, 128), Fz.Count(3n, U32.shrn(x, 7n)))

def bytes.some(+k: U32) -> Gc.Le(1n, By.len(Wait.bytes(k))):
  K.le.trans(1n, By.len(S.Field(Wait.size(k))), By.len(Wait.bytes(k)), field.some(Wait.size(k)), Rb.end.more(Wait.nums(k), S.Field(Wait.size(k))))

def bytes.room(+k: U32, +a: Nat, +end: Nat, +le: Gc.Le(8n+a, end)) -> Gc.Le(Nat.add(Nt.Byte.words(By.len(Wait.bytes(k))), a), end):
  +j = Nt.Byte.words(By.len(Wait.bytes(k)))
  L.lin([j, a, end], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, [L.F{L.V{0n}, L.C{3n}}, L.F{L.P{L.C{8n}, L.V{1n}}, L.V{2n}}], (Gb.words.mono(By.len(Wait.bytes(k)), 20n, bytes.few(k)), (le, Unit{})), {==})

# The fields
# ----------

def Ticket.exp() -> Nt.Exp:
  Rt.Op1(Nt.Op.u32_of_num{}, Rt.Sub(Ma.Low.get(Ma.Ticket.at()), Rt.N(1n)))

def u32.of(b: Bool, v: U32, h: {b == True{} : Bool}) -> {Maybe.bind(&2, Nt.Wd, Nt.Wd, Nt.Op.u32.of(b, v), w => Nt.Wd.fit(w)) == Some{S.Wd.u32(v)} : Maybe<&2, Nt.Wd>}:
  match b v h:
    case True{} U32{_} _: {==}
    case False{} U32{+w} h: K.ff({None{} == Some{S.Wd.u32(U32{w})} : Maybe<&2, Nt.Wd>}, h)

def ticket.fits(+n: Nat, +few: Gc.Le(n, Ma.Open.most())) -> {Nt.Nat.fits(n) == True{} : Bool}:
  Mm.small.fits(n, small.of(n, 64, few, {==}))

def ticket.back(+n: Nat, +few: Gc.Le(n, Ma.Open.most())) -> {Nat.is_eq(U32.to_nat(U32.from_nat(n)), n) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, Hf.nat.back(n, ticket.fits(n, few))) : {Nat.is_eq(_, n) == True{} : Bool}
  K.eq.refl(n)

def ticket.run(+n: Nat, +few: Gc.Le(n, Ma.Open.most())) -> {Nt.Op.run(Nt.Op.u32_of_num{}, Nt.Wd.num{n}, Nt.Wd.none{}) == Some{S.Wd.u32(U32.from_nat(n))} : Maybe<&2, Nt.Wd>}:
  u32.of(Nat.is_eq(U32.to_nat(U32.from_nat(n)), n), U32.from_nat(n), ticket.back(n, few))

# the ticket of the last offer that waits
def ticket.exp(+h: Ss.Here, +ls: T.Mem(), +n: Nat, +few: Gc.Le(n, Ma.Open.most()), +e: {Nt.State.exp(Ss.Here.state(h), Ma.Low.get(Ma.Ticket.at()), ls) == Some{Nt.Wd.num{1n+n}} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Ticket.exp(), ls) == Some{S.Wd.u32(U32.from_nat(n))} : Maybe<&2, Nt.Wd>}:
  Mc.op.two(h, Nt.Op.u32_of_num{}, Rt.Sub(Ma.Low.get(Ma.Ticket.at()), Rt.N(1n)), Rt.W(Nt.Wd.none{}), ls, Nt.Wd.num{n}, Nt.Wd.none{}, Some{S.Wd.u32(U32.from_nat(n))}, Se.less.exp(h, ls, n, few, e), Sv.exp.imm(h, Nt.Wd.none{}, ls),
    ticket.run(n, few))

# three words for the codec: the place, the bytes so far and the number
def give(+h: Ss.Here, +a: Nat, +bs: S.Bytes(), +ls: T.Mem(), +x: Nt.Exp, +e: Nt.Exp, +v: U32, +hp: {Nt.Wds.get(ls, 3n) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, +hx: {Nt.State.exp(Ss.Here.state(h), x, ls) == Some{Nt.Wd.num{By.len(bs)}} : Maybe<&2, Nt.Wd>}, +he: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{S.Wd.u32(v)} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exps(Ss.Here.state(h), [Rt.L(3n), x, e], ls) == Some{[Nt.Wd.adr{a}, Nt.Wd.num{By.len(bs)}, S.Wd.u32(v)]} : Maybe<&2, T.Mem()>}:
  Mf.three.exp(Ss.Here.state(h), ls, Rt.L(3n), x, e, Nt.Wd.adr{a}, Nt.Wd.num{By.len(bs)}, S.Wd.u32(v), Sv.exp.loc(h, 3n, ls, Nt.Wd.adr{a}, hp), hx, he)

# The run
# -------

def Then() -> Nt.Exp -> Nat -> Nt.Ins:
  x => _ => Ma.Ret.message(Rt.L(3n), x)

def Wait.put(+c: Nat) -> Nt.Ins:
  Ms.Tell.put(Ms.Last.wait([Ticket.exp()]), Nil{}, c, Rt.L(3n), Rt.N(0n), 5n, Then())

def Mem.put(+m: T.Mem(), +a: Nat, +k: U32) -> T.Mem():
  S.Mem.with(Wait.bytes(k), m, a)

def Mem.end(+m: T.Mem(), +a: Nat, +k: U32) -> T.Mem():
  Nt.Wds.set(Mem.put(m, a, k), 0n, Nt.Wd.slot{a, By.len(Wait.bytes(k))})

# the low words are what they were
def end.low(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +p: Nat, +past: Gc.Le(Hp.Regs.free(y, r), p), +k: U32, +b: Nat, +lb: Ke.Is.low(b), +nz: {Nat.is_eq(0n, b) == False{} : Bool}) ->
  {Nt.Mem.get(Mem.end(m, p, k), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  Equal.trans(Nt.Wd, Nt.Mem.get(Mem.end(m, p, k), b), Nt.Mem.get(Mem.put(m, p, k), b), Nt.Mem.get(m, b), Me.get.other(Mem.put(m, p, k), 0n, b, Nt.Wd.slot{p, By.len(Wait.bytes(k))}, nz),
    To.past.low(y, fine, q, max, a, c, m, r, g, new, old, in, live, Nt.Bytes.words(Wait.bytes(k)), p, past, b, lb))

# FACT: the heap and the slots are what they were
def end.stand(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old),
  +p: Nat, +past: Gc.Le(Hp.Regs.free(y, r), p), +k: U32) -> Gc.And(Ah.Keeps(m, new, old, Mem.end(m, p, k), new, old), Ke.Stand(y, q, max, a, c, ss, xs, Mem.end(m, p, k), r, g, new, old)):
  +m1 = {Mem.put(m, p, k) : T.Mem()}
  +m2 = {Mem.end(m, p, k) : T.Mem()}
  +one = {To.past.stand(y, fine, q, max, a, c, ss, xs, m, r, g, new, old, in, h, Nt.Bytes.words(Wait.bytes(k)), p, past) : Gc.And(Ah.Keeps(m, new, old, m1, new, old), Ke.Stand(y, q, max, a, c, ss, xs, m1, r, g, new, old))}
  +two = {To.zero.stand(y, fine, q, max, a, c, ss, xs, m1, r, g, new, old, in, L.snd(Ah.Keeps(m, new, old, m1, new, old), Ke.Stand(y, q, max, a, c, ss, xs, m1, r, g, new, old), one), Nt.Wd.slot{p, By.len(Wait.bytes(k))}) : Gc.And(Ah.Keeps(m1, new, old, m2, new, old), Ke.Stand(y, q, max, a, c, ss, xs, m2, r, g, new, old))}
  (Ah.keeps.trans(m, new, old, m1, new, old, m2, new, old, L.fst(Ah.Keeps(m, new, old, m1, new, old), Ke.Stand(y, q, max, a, c, ss, xs, m1, r, g, new, old), one), L.fst(Ah.Keeps(m1, new, old, m2, new, old), Ke.Stand(y, q, max, a, c, ss, xs, m2, r, g, new, old), two)),
    L.snd(Ah.Keeps(m1, new, old, m2, new, old), Ke.Stand(y, q, max, a, c, ss, xs, m2, r, g, new, old), two))

# the locals after some fields
def Locs(+w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +p: Nat) -> T.Mem():
  [w0, w1, w2, Nt.Wd.adr{p}, Nt.Wd.num{0n}]

# FACT: the code tells that the main waits for the ticket n, in at least 5 steps
def put.does(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old),
  +p: Nat, +past: Gc.Le(Hp.Regs.free(y, r), p), +room: Gc.Le(8n+p, Gc.Regs.end(r)), +n: Nat, +few: Gc.Le(n, Ma.Open.most()), +e26: {Nt.Mem.get(m, 26n) == Nt.Wd.num{1n+n} : Nt.Wd}, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +cc: Nat, +fs: R.Funs(), +fw: Mf.Writes(cc, fs), +u: Nat, +steps: Gc.Le(5n, u)) ->
  Gc.And(Do.Does(Wait.put(cc), u, Locs(w0, w1, w2, p), R.St(m, r, g), fs, Nt.Res.ret{Nt.Status.more(), R.St(Mem.end(m, p, U32.from_nat(n)), r, g)}), {Nt.State.read(R.St(Mem.end(m, p, U32.from_nat(n)), r, g)) == Some{Wait.bytes(U32.from_nat(n))} : Maybe<&2, S.Bytes()>}):
  +k = {U32.from_nat(n) : U32}
  +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
  +end = Gc.Regs.end(r)
  +low = {L.fst(Gc.Le(4n, p), To.Apart(new, old, p, 0n), To.free.low(y, fine, q, max, r, g, new, old, live, p, past, 0n)) : Gc.Le(4n, p)}
  +v0 = {Wait.size(k) : U32}
  +b1 = {S.Field(v0) : S.Bytes()}
  +b2 = {S.Plus(b1, S.Field(3)) : S.Bytes()}
  +b3 = {S.Plus(b2, S.Field(1)) : S.Bytes()}
  +b4 = {S.Plus(b3, S.Field(k)) : S.Bytes()}
  +l0 = {Locs(w0, w1, w2, p) : T.Mem()}
  +l1 = {[w0, w1, w2, Nt.Wd.adr{p}, Nt.Wd.num{0n}, Nt.Wd.num{By.len(b1)}] : T.Mem()}
  +l2 = {[w0, w1, w2, Nt.Wd.adr{p}, Nt.Wd.num{0n}, Nt.Wd.num{By.len(b1)}, Nt.Wd.num{By.len(b2)}] : T.Mem()}
  +l3 = {[w0, w1, w2, Nt.Wd.adr{p}, Nt.Wd.num{0n}, Nt.Wd.num{By.len(b1)}, Nt.Wd.num{By.len(b2)}, Nt.Wd.num{By.len(b3)}] : T.Mem()}
  +l4 = {[w0, w1, w2, Nt.Wd.adr{p}, Nt.Wd.num{0n}, Nt.Wd.num{By.len(b1)}, Nt.Wd.num{By.len(b2)}, Nt.Wd.num{By.len(b3)}, Nt.Wd.num{By.len(b4)}] : T.Mem()}
  +h0 = {Ss.Here{S.Mem.with(Nil{}, m, p), r, g, new, old} : Ss.Here}
  +h1 = {Ss.Here{S.Mem.with(b1, m, p), r, g, new, old} : Ss.Here}
  +h2 = {Ss.Here{S.Mem.with(b2, m, p), r, g, new, old} : Ss.Here}
  +h3 = {Ss.Here{S.Mem.with(b3, m, p), r, g, new, old} : Ss.Here}
  +t0 = {ticket.exp(h0, l0, n, few, Ke.low.load(y, q, max, a, c, m, r, g, new, old, in, live, 26n, Nt.Wd.num{1n+n}, Mg.low.ticket(), e26, l0)) : {Nt.State.exp(Ss.Here.state(h0), Ticket.exp(), l0) == Some{S.Wd.u32(k)} : Maybe<&2, Nt.Wd>}}
  +t3 = {ticket.exp(h3, l3, n, few, Ke.low.load(y, q, max, a, c, S.Mem.with(b3, m, p), r, g, new, old, in, live, 26n, Nt.Wd.num{1n+n}, Mg.low.ticket(),
    Equal.trans(Nt.Wd, Nt.Mem.get(S.Mem.with(b3, m, p), 26n), Nt.Mem.get(m, 26n), Nt.Wd.num{1n+n}, To.past.low(y, fine, q, max, a, c, m, r, g, new, old, in, live, Nt.Bytes.words(b3), p, past, 26n, Mg.low.ticket()), e26), l3)) : {Nt.State.exp(Ss.Here.state(h3), Ticket.exp(), l3) == Some{S.Wd.u32(k)} : Maybe<&2, Nt.Wd>}}
  +hd = {Ms.Last.wait([Ticket.exp()]) : List<&2, Nt.Exp>}
  +ret = {To.ret.does(y, fine, q, max, m, r, g, new, old, live, p, b4, low, bytes.some(k), small.of(By.len(b4), 20, bytes.few(k), {==}), bytes.room(k, p, end, room), l4, 3n, 8n, {==}, {==}, fs, u) :
    Gc.And(Do.Does(Ma.Ret.message(Rt.L(3n), Rt.L(8n)), u, l4, R.St(S.Mem.with(b4, m, p), r, g), fs, Nt.Res.ret{Nt.Status.more(), R.St(Mem.end(m, p, k), r, g)}), {Nt.State.read(R.St(Mem.end(m, p, k), r, g)) == Some{b4} : Maybe<&2, S.Bytes()>})}
  (Mp.put.does(Con{Cd.Fields.size(hd), hd}, Wait.all(k), cc, Rt.L(3n), Rt.N(0n), 5n, Then(), Nil{}, l0, m, p, r, g, end, u, fs, Nt.Res.ret{Nt.Status.more(), R.St(Mem.end(m, p, k), r, g)}, fw,
      (give(h0, p, Nil{}, l0, Rt.N(0n), Cd.Fields.size(hd), v0, {==}, Sv.exp.imm(h0, Nt.Wd.num{0n}, l0), Mp.size.exp(hd, Wait.nums(k), Ss.Here.state(h0), l0, (Sv.exp.imm(h0, S.Wd.u32(3), l0), (Sv.exp.imm(h0, S.Wd.u32(1), l0), (t0, Unit{}))))),
        (give(h1, p, b1, l1, Rt.L(5n), Cd.Exp.u32(3), 3, {==}, Sv.exp.loc(h1, 5n, l1, Nt.Wd.num{By.len(b1)}, {==}), Sv.exp.imm(h1, S.Wd.u32(3), l1)),
          (give(h2, p, b2, l2, Rt.L(6n), Cd.Exp.u32(1), 1, {==}, Sv.exp.loc(h2, 6n, l2, Nt.Wd.num{By.len(b2)}, {==}), Sv.exp.imm(h2, S.Wd.u32(1), l2)),
            (give(h3, p, b3, l3, Rt.L(7n), Ticket.exp(), k, {==}, Sv.exp.loc(h3, 7n, l3, Nt.Wd.num{By.len(b3)}, {==}), t3), Unit{})))),
      (Ke.end.of(y, q, max, r, g, new, old, live), (Ke.cap.of(y, q, max, r, g, new, old, live), (K.le.trans(2n, 4n, p, {==}, low), bytes.room(k, p, end, room)))), steps, L.fst(Do.Does(Ma.Ret.message(Rt.L(3n), Rt.L(8n)), u, l4, R.St(S.Mem.with(b4, m, p), r, g), fs, Nt.Res.ret{Nt.Status.more(), R.St(Mem.end(m, p, k), r, g)}), {Nt.State.read(R.St(Mem.end(m, p, k), r, g)) == Some{b4} : Maybe<&2, S.Bytes()>}, ret)),
    L.snd(Do.Does(Ma.Ret.message(Rt.L(3n), Rt.L(8n)), u, l4, R.St(S.Mem.with(b4, m, p), r, g), fs, Nt.Res.ret{Nt.Status.more(), R.St(Mem.end(m, p, k), r, g)}), {Nt.State.read(R.St(Mem.end(m, p, k), r, g)) == Some{b4} : Maybe<&2, S.Bytes()>}, ret))
