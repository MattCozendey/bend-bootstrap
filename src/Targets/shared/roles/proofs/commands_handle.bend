# roles: a value or a call that comes as slices
# =============================================
#
# The run of Fun.handle, for a main and for a helper: the cells of the slices get their values, or they are free, and the word that it gives is what the
# slot of the root has.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/Model/impl.bend as F
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Pr
import ../codec.bend as Cd
import ../block.bend as Bl
import ../commands.bend as Cm
import ../slots.bend as Ss
import ./field_spec.bend as Fs
import ./block_spec.bend as S
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_number.bend as Nu
import ./row_bytes.bend as Rb
import ./says_row.bend as Sr
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./commands_held.bend as Hd
import ./commands_evict.bend as Ev
import ./commands_kids.bend as Kd
import ./commands_state.bend as Cs
import ./commands_read.bend as Rd
import ./commands_slot.bend as Sl2
import ./commands_block.bend as Bk

# After the children
# ------------------

def Held(all: Bool, +vs: B.Vals(), +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +t: Nat) -> Data:
  match all:
    case True{}: S.Kids.at(vs, m, new, old, t)
    case False{}: Unit

def Ls8(+x: Cs.Env, +w1: Nt.Wd, +root: U32, +n: Nat, +k: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd) -> T.Mem():
  [Nt.Wd.adr{Cs.E.e(x)}, w1, Fs.Wd.u32(root), Nt.Wd.num{1n+n}, Fs.Wd.u32(k), w5, w6, w7, w8]

def add.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +a: Nat, +e: Nt.Exp, +n: Nat, +c: Nat, +ec: {c == Nat.add(a, n) : Nat}, +f: {Nt.Nat.fits(c) == True{} : Bool}, +h9: {Nt.State.exp(R.St(m, r, g), Rt.L(9n), ls) == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>}, +he: R.Num(m, r, g, ls, e, n)) ->
  R.Num(m, r, g, ls, Nt.Exp.op{Nt.Op.add{}, Rt.L(9n), e}, c):
  +e1 = {Equal.trans(Nat, Nat.add(n, a), Nat.add(a, n), c, K.add.comm(n, a), Equal.sym(Nat, c, Nat.add(a, n), ec)) : {Nat.add(n, a) == c : Nat}}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Rt.L(9n), ls), Some{Nt.Wd.num{a}}, h9) : {Nt.Exp.op.run(Nt.Op.add{}, _, Nt.State.exp(R.St(m, r, g), e, ls)) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), e, ls), Some{Nt.Wd.num{n}}, he) : {Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{a}}, _) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>}
  %e1 : {Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{a}, Nt.Wd.num{n}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  O.add(a, n, (%Equal.sym(Nat, Nat.add(n, a), c, e1) : {Nt.Nat.fits(_) == True{} : Bool}; f))

def big(+x: Cs.Env, +pre: Fs.Bytes(), +bs: Fs.Bytes(), +zs: Fs.Bytes(), +whole: Rd.Whole(x, pre, bs, zs)) -> Gc.Le(By.len(Fs.Plus(pre, bs)), By.len(Cs.E.all(x))):
  %Equal.sym(Fs.Bytes(), Cs.E.all(x), Fs.Plus(pre, Fs.Plus(bs, zs)), whole) : Gc.Le(By.len(Fs.Plus(pre, bs)), By.len(_))
  %Equal.sym(Nat, By.len(Fs.Plus(pre, bs)), Nat.add(By.len(pre), By.len(bs)), K.len.app(Word(8n), pre, bs)) : Gc.Le(_, By.len(Fs.Plus(pre, Fs.Plus(bs, zs))))
  Bk.pre.le(pre, bs, zs)

def branch(all: Bool, +x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Sl2.Slots.linked(x), +rl: Rd.Read.linked(x), +t: Nat, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +live0: Cs.Live(x, t, new, old), +live: Cs.Live(x, h, new, old), +ok: Cs.Mem.ok(x, m, new, old, ss, xs), +ev: Hd.Evens(Cs.E.k(x), Cs.E.ss0(x), ss),
  +got: Pr.Blocks(), +seen: H.Got.seen(got, Cs.E.cs(x), ss), +i: B.Item, +vs: B.Vals(), +pre: Fs.Bytes(), +bs: Fs.Bytes(), +zs: Fs.Bytes(), +lb: U32, +s: Bk.Slice(x, got, h, t, Rd.Len(vs), pre, bs, zs, lb), +held: Held(all, vs, m, new, old, t), +means: {B.Body.is(Rd.Names(x), vs, bs) == Some{i} : Maybe<&2, B.Item>},
  +w1: Nt.Wd, +root: U32, +n: Nat, +k: U32, +w5: Nt.Wd, +f: {Nt.Nat.fits(n) == True{} : Bool}, +q: Nat, +steps: Bk.Enough(x, q)) ->
  Bk.Goes(x, Rt.If1(Nt.Test.none{}, Rt.L(7n), Sl2.Lost(x), Bk.TD(x)), q, Sl2.Ls(x, w1, root, n, k, w5, Nt.Wd.adr{t}, Hd.Kids.word(all, Nt.Wd.num{0n}), Fs.Wd.u32(lb), Nt.Wd.num{By.len(pre)}, By.len(Fs.Plus(pre, bs)), Nil{}), Sl2.St(x, h, m), Pr.Table.put(~B.Item, got, k, i), By.len(Fs.Plus(pre, bs)), root, n, By.len(zs)):
  match all held:
    case True{} +held:
      +w9 = {Nt.Wd.num{By.len(pre)} : Nt.Wd}
      +p = By.len(Fs.Plus(pre, bs))
      +ls = {Sl2.Ls(x, w1, root, n, k, w5, Nt.Wd.adr{t}, Nt.Wd.num{0n}, Fs.Wd.u32(lb), w9, p, Nil{}) : T.Mem()}
      Bk.goes.map(x, Rt.If1(Nt.Test.none{}, Rt.L(7n), Sl2.Lost(x), Bk.TD(x)), ls, Sl2.St(x, h, m), Bk.TD(x), ls, Sl2.St(x, h, m), q, Pr.Table.put(~B.Item, got, k, i), p, root, n, By.len(zs), +z => d => Inr{({==}, d)},
        Bk.block.of(x, fine, lk, rl, t, h, m, new, old, ss, xs, live0, live, ok, ev, got, seen, i, vs, pre, bs, zs, lb, s, held, means, w1, root, n, k, w5, Nt.Wd.num{0n}, f, q, steps, Rd.size(Rd.Names(x), vs, bs, i, means)))
    case False{} _:
      +kn = Rd.Len(vs)
      +w9 = {Nt.Wd.num{By.len(pre)} : Nt.Wd}
      +p = By.len(Fs.Plus(pre, bs))
      +ls = {Sl2.Ls(x, w1, root, n, k, w5, Nt.Wd.adr{t}, Nt.Wd.none{}, Fs.Wd.u32(lb), w9, p, Nil{}) : T.Mem()}
      +up = {K.le.trans(Gc.Regs.hp(Cs.E.r(x)), t, h, Bk.slice.up(x, got, h, t, kn, pre, bs, zs, lb, s), K.le.trans(t, Nat.add(kn, t), h, L.le.up(kn, t), L.le.eq(Nat.add(kn, t), h, Bk.slice.sum(x, got, h, t, kn, pre, bs, zs, lb, s)))) : Gc.Le(Gc.Regs.hp(Cs.E.r(x)), h)}
      +room = {K.le.trans(Nat.add(By.len(zs), h), Nat.add(Nat.add(By.len(bs), By.len(zs)), h), Bk.Lim(x), L.lin([By.len(bs), By.len(zs), h], L.P{L.V{1n}, L.V{2n}}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, [], Unit{}, {==}), Bk.slice.room(x, got, h, t, kn, pre, bs, zs, lb, s)) : Gc.Le(Nat.add(By.len(zs), h), Bk.Lim(x))}
      Bk.goes.map(x, Rt.If1(Nt.Test.none{}, Rt.L(7n), Sl2.Lost(x), Bk.TD(x)), ls, Sl2.St(x, h, m), Sl2.Lost(x), ls, Sl2.St(x, h, m), q, Pr.Table.put(~B.Item, got, k, i), p, root, n, By.len(zs), +z => d => Inl{({==}, d)},
        Bk.goes.ends(x, Sl2.Lost(x), q, ls, h, m, Pr.Table.put(~B.Item, got, k, i), p, root, n, By.len(zs), room, Sl2.lost(x, fine, lk, h, m, new, old, ss, xs, ((up, live), (ev, ok)), got, seen, i, w1, root, n, k, w5, Nt.Wd.adr{t}, Nt.Wd.none{}, Fs.Wd.u32(lb), w9, p, Nil{}, f, q, Bk.enough.slots(x, q, steps))))

# all: whether all children have a value here
def after(+all: Bool, +x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Sl2.Slots.linked(x), +rl: Rd.Read.linked(x), +t: Nat, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +live0: Cs.Live(x, t, new, old), +live: Cs.Live(x, h, new, old), +ok: Cs.Mem.ok(x, m, new, old, ss, xs), +ev: Hd.Evens(Cs.E.k(x), Cs.E.ss0(x), ss),
  +got: Pr.Blocks(), +seen: H.Got.seen(got, Cs.E.cs(x), ss), +i: B.Item, +vs: B.Vals(), +pre: Fs.Bytes(), +bs: Fs.Bytes(), +zs: Fs.Bytes(), +lb: U32, +s: Bk.Slice(x, got, h, t, Rd.Len(vs), pre, bs, zs, lb), +held: Held(all, vs, m, new, old, t), +means: {B.Body.is(Rd.Names(x), vs, bs) == Some{i} : Maybe<&2, B.Item>},
  +w1: Nt.Wd, +root: U32, +n: Nat, +k: U32, +w5: Nt.Wd, +f: {Nt.Nat.fits(n) == True{} : Bool}, +q: Nat, +steps: Bk.Enough(x, q), +at: {Nt.Mem.get(m, 24n) == Nt.Wd.num{By.len(pre)} : Nt.Wd}, +le32: Gc.Le(32n, Cs.E.end(x)), +ep: {Cs.E.end(x) == Nat.mul(Hp.Eng.pages(Cs.E.g(x)), Nt.Page.words()) : Nat}) ->
  Bk.Goes(x, Bk.TC(x), q, Ls8(x, w1, root, n, k, w5, Nt.Wd.adr{t}, Hd.Kids.word(all, Nt.Wd.num{0n}), Fs.Wd.u32(lb)), Sl2.St(x, h, m), Pr.Table.put(~B.Item, got, k, i), By.len(Fs.Plus(pre, bs)), root, n, By.len(zs)):
  +w7 = {Hd.Kids.word(all, Nt.Wd.num{0n}) : Nt.Wd}
  +a = {Nt.Wd.adr{t} : Nt.Wd}
  +w9 = {Nt.Wd.num{By.len(pre)} : Nt.Wd}
  +p = By.len(Fs.Plus(pre, bs))
  +kn = Rd.Len(vs)
  +g = Cs.E.g(x)
  +r1 = {Hp.Regs.at(Cs.E.r(x), h) : Gc.Regs}
  +ls = {Ls8(x, w1, root, n, k, w5, a, w7, Fs.Wd.u32(lb)) : T.Mem()}
  +ls9 = {Nt.Wds.snoc(ls, w9) : T.Mem()}
  +ls10 = {Sl2.Ls(x, w1, root, n, k, w5, a, w7, Fs.Wd.u32(lb), w9, p, Nil{}) : T.Mem()}
  +got2 = {Pr.Table.put(~B.Item, got, k, i) : Pr.Blocks()}
  +num = {Bk.count.exp(m, r1, g, ls9, Rt.L(8n), lb, By.len(bs), Bk.slice.count(x, got, h, t, kn, pre, bs, zs, lb, s), {==}) : R.Num(m, r1, g, ls9, Rt.Op1(Nt.Op.num{}, Rt.L(8n)), By.len(bs))}
  +sum = {add.exp(m, r1, g, ls9, By.len(pre), Rt.Op1(Nt.Op.num{}, Rt.L(8n)), By.len(bs), p, K.len.app(Word(8n), pre, bs), Bk.short(x, fine, p, big(x, pre, bs, zs, Bk.slice.whole(x, got, h, t, kn, pre, bs, zs, lb, s))), {==}, num) : R.Num(m, r1, g, ls9, Nt.Exp.op{Nt.Op.add{}, Rt.L(9n), Rt.Op1(Nt.Op.num{}, Rt.L(8n))}, p)}
  Bk.goes.map(x, Bk.TC(x), ls, Sl2.St(x, h, m), Rt.If1(Nt.Test.none{}, Rt.L(7n), Sl2.Lost(x), Bk.TD(x)), ls10, Sl2.St(x, h, m), q, got2, p, root, n, By.len(zs),
    +z => d => (w9, (Ev.next.exp(m, r1, g, Cs.E.end(x), ep, le32, w9, ls, at), (Nt.Wd.num{p}, (sum, d)))),
    branch(all, x, fine, lk, rl, t, h, m, new, old, ss, xs, live0, live, ok, ev, got, seen, i, vs, pre, bs, zs, lb, s, held, means, w1, root, n, k, w5, f, q, steps))

# A field
# -------

# the row is bs, the field of v and ys
def At(+x: Cs.Env, +bs: Fs.Bytes(), +v: U32, +ys: Fs.Bytes()) -> Data:
  {Cs.E.all(x) == Fs.Plus(bs, Rb.Name(v, ys)) : Fs.Bytes()}

def at.next(+x: Cs.Env, +bs: Fs.Bytes(), +v: U32, +ys: Fs.Bytes(), h: At(x, bs, v, ys)) -> {Cs.E.all(x) == Fs.Plus(Fs.Plus(bs, Fs.Field(v)), ys) : Fs.Bytes()}:
  Equal.trans(Fs.Bytes(), Cs.E.all(x), Fs.Plus(bs, Rb.Name(v, ys)), Fs.Plus(Fs.Plus(bs, Fs.Field(v)), ys), h, Kd.bytes.next(v, bs, ys))

def ends.pages(+x: Cs.Env, +fine: Cs.Env.fine(x)) -> {Cs.E.end(x) == Nat.mul(Hp.Eng.pages(Cs.E.g(x)), Nt.Page.words()) : Nat}:
  Bk.room.pages(Cs.E.all(x), Cs.E.e(x), Cs.E.end(x), Cs.E.g(x), Cs.fine.room(x, fine))

def ends.low(+x: Cs.Env, +fine: Cs.Env.fine(x)) -> Gc.Le(32n, Cs.E.end(x)):
  R.low.end(Cs.E.a(x), Cs.E.c(x), Cs.E.end(x), Cs.fine.low(x, fine), Bk.place.end(Cs.E.a(x), Cs.E.c(x), Cs.E.end(x), Cs.E.g(x), Cs.fine.place(x, fine)))

def row.of(+x: Cs.Env, +fine: Cs.Env.fine(x), +m: T.Mem(), +all: Fs.Bytes(), +e: {Cs.E.all(x) == all : Fs.Bytes()}, +row: By.words(Cs.E.all(x), m, Cs.E.e(x))) -> Ev.Row(all, m, Cs.E.e(x), Cs.E.a(x), Cs.E.c(x), Cs.E.end(x), Cs.E.g(x)):
  %e : Ev.Row(_, m, Cs.E.e(x), Cs.E.a(x), Cs.E.c(x), Cs.E.end(x), Cs.E.g(x))
  (Cs.fine.room(x, fine), (row, Cs.fine.past(x, fine)))

def get.args(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, +a: Nt.Wd, +b: Nt.Wd, +e0: {Nt.State.exp(R.St(m, r, g), Rt.L(0n), ls) == Some{a} : Maybe<&2, Nt.Wd>}, +e1: {Nt.State.exp(R.St(m, r, g), e, ls) == Some{b} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exps(R.St(m, r, g), [Rt.L(0n), e, Cd.Exp.u32(0), Cd.Exp.u32(1)], ls) == Some{[a, b, Fs.Wd.u32(0), Fs.Wd.u32(1)]} : Maybe<&2, T.Mem()>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Rt.L(0n), ls), Some{a}, e0) : {Nt.Wds.cons(_, Nt.Wds.cons(Nt.State.exp(R.St(m, r, g), e, ls), Nt.Wds.cons(Some{Fs.Wd.u32(0)}, Nt.Wds.cons(Some{Fs.Wd.u32(1)}, Some{Nil{}})))) == Some{[a, b, Fs.Wd.u32(0), Fs.Wd.u32(1)]} : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), e, ls), Some{b}, e1) : {Nt.Wds.cons(Some{a}, Nt.Wds.cons(_, Nt.Wds.cons(Some{Fs.Wd.u32(0)}, Nt.Wds.cons(Some{Fs.Wd.u32(1)}, Some{Nil{}})))) == Some{[a, b, Fs.Wd.u32(0), Fs.Wd.u32(1)]} : Maybe<&2, T.Mem()>}
  {==}

def Reader(+x: Cs.Env) -> Data:
  {Nt.Fun.find(Cs.E.fs(x), Nt.Fn.rt{Cd.Code.field.read(Cs.E.cd(x))}) == Some{Cd.Fun.field.read(Cs.E.cd(x))} : Maybe<&2, Nt.Fun>}

# FACT: the code reads the field of v at the place that the expression e gives
def get.does(+x: Cs.Env, +fine: Cs.Env.fine(x), +fr: Reader(x), +h: Nat, +m: T.Mem(), +row: By.words(Cs.E.all(x), m, Cs.E.e(x)), +bs: Fs.Bytes(), +v: U32, +ys: Fs.Bytes(), +at: At(x, bs, v, ys), +d: Nt.Ins, +e: Nt.Exp, +q: Nat, +steps: Gc.Le(5n, q), +ls: T.Mem(),
  +e0: {Nt.State.exp(Sl2.St(x, h, m), Rt.L(0n), ls) == Some{Nt.Wd.adr{Cs.E.e(x)}} : Maybe<&2, Nt.Wd>}, +e1: {Nt.State.exp(Sl2.St(x, h, m), e, ls) == Some{Nt.Wd.num{By.len(bs)}} : Maybe<&2, Nt.Wd>}, +z: Nt.Res,
  k: Do.Does(d, q, Nt.Wds.snoc(ls, Fs.Wd.u32(v)), Sl2.St(x, h, Ev.Read.mem(v, bs, m)), Cs.E.fs(x), z)) -> Do.Does(Cd.Field.get(Cs.E.cd(x), Rt.L(0n), e, d), q, ls, Sl2.St(x, h, m), Cs.E.fs(x), z):
  +r = {Hp.Regs.at(Cs.E.r(x), h) : Gc.Regs}
  +a = {Nt.Wd.adr{Cs.E.e(x)} : Nt.Wd}
  +b = {Nt.Wd.num{By.len(bs)} : Nt.Wd}
  ([a, b, Fs.Wd.u32(0), Fs.Wd.u32(1)], (Fs.Wd.u32(v), (Sl2.St(x, h, Ev.Read.mem(v, bs, m)), (get.args(m, r, Cs.E.g(x), ls, e, a, b, e0, e1),
    (Kd.read.run(Cs.E.fs(x), Cs.E.cd(x), fr, m, r, Cs.E.g(x), Cs.E.e(x), Cs.E.a(x), Cs.E.c(x), Cs.E.end(x), bs, v, ys, row.of(x, fine, m, Fs.Plus(bs, Rb.Name(v, ys)), at, row), ends.low(x, fine), q, steps), k)))))

def next.does(+x: Cs.Env, +fine: Cs.Env.fine(x), +h: Nat, +m: T.Mem(), +w: Nt.Wd, +ls: T.Mem(), +at: {Nt.Mem.get(m, 24n) == w : Nt.Wd}) -> {Nt.State.exp(Sl2.St(x, h, m), Cm.Exp.next(), ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  Ev.next.exp(m, Hp.Regs.at(Cs.E.r(x), h), Cs.E.g(x), Cs.E.end(x), ends.pages(x, fine), ends.low(x, fine), w, ls, at)

# The children
# ------------

def Hang(+x: Cs.Env) -> Nt.Ins:
  Nt.Ins.call{Cm.Code.kids(Cs.E.v(x)), [Rt.L(0n), Cm.Exp.next(), Rt.L(6n), Rt.Op1(Nt.Op.num{}, Rt.L(5n)), Rt.W(Nt.Wd.num{0n})], Cd.Field.get(Cs.E.cd(x), Rt.L(0n), Cm.Exp.next(), Bk.TC(x))}

def Move(+x: Cs.Env) -> Nt.Ins:
  Nt.Ins.let{Rt.Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.Reg(Nt.Reg.hp()), Rt.Op1(Nt.Op.num{}, Rt.L(5n))), Hang(x)}}

def Body(+x: Cs.Env) -> Nt.Ins:
  Cd.Field.get(Cs.E.cd(x), Rt.L(0n), Rt.L(1n), Cd.Field.get(Cs.E.cd(x), Rt.L(0n), Cm.Exp.next(), Move(x)))

def set.is(+x: Cs.Env, +t: Nat, +h: Nat, +m: T.Mem()) -> {Nt.State.set(Sl2.St(x, t, m), Nt.Reg.hp(), Nt.Wd.adr{h}) == Sl2.St(x, h, m) : Nt.State}:
  %Cs.at.at(Cs.E.r(x), t, h) : {Nt.State.set(Sl2.St(x, t, m), Nt.Reg.hp(), Nt.Wd.adr{h}) == R.St(m, _, Cs.E.g(x)) : Nt.State}
  Hp.set.hp(m, Hp.Regs.at(Cs.E.r(x), t), Cs.E.g(x), h)

def Ls6(+x: Cs.Env, +w1: Nt.Wd, +root: U32, +n: Nat, +k: U32, +c: U32) -> T.Mem():
  [Nt.Wd.adr{Cs.E.e(x)}, w1, Fs.Wd.u32(root), Nt.Wd.num{1n+n}, Fs.Wd.u32(k), Fs.Wd.u32(c)]

# room for the j words of the children
def move.does(+x: Cs.Env, +t: Nat, +j: Nat, +m: T.Mem(), +w1: Nt.Wd, +root: U32, +n: Nat, +k: U32, +c: U32, +ec: {U32.to_nat(c) == j : Nat}, +f: {Nt.Nat.fits(Nat.add(j, t)) == True{} : Bool}, +q: Nat, +z: Nt.Res,
  d: Do.Does(Hang(x), q, Nt.Wds.snoc(Ls6(x, w1, root, n, k, c), Nt.Wd.adr{t}), Sl2.St(x, Nat.add(j, t), m), Cs.E.fs(x), z)) -> Do.Does(Move(x), q, Ls6(x, w1, root, n, k, c), Sl2.St(x, t, m), Cs.E.fs(x), z):
  +ls = {Nt.Wds.snoc(Ls6(x, w1, root, n, k, c), Nt.Wd.adr{t}) : T.Mem()}
  +r = {Hp.Regs.at(Cs.E.r(x), t) : Gc.Regs}
  (Nt.Wd.adr{t}, (Bk.hp.exp(m, Cs.E.r(x), t, Cs.E.g(x), Ls6(x, w1, root, n, k, c)), (Nt.Wd.adr{Nat.add(j, t)}, (Bk.past.exp(m, Cs.E.r(x), t, Cs.E.g(x), ls, Rt.Op1(Nt.Op.num{}, Rt.L(5n)), j, f, Bk.count.exp(m, r, Cs.E.g(x), ls, Rt.L(5n), c, j, ec, {==})),
    (%Equal.sym(Nt.State, Nt.State.set(Sl2.St(x, t, m), Nt.Reg.hp(), Nt.Wd.adr{Nat.add(j, t)}), Sl2.St(x, Nat.add(j, t), m), set.is(x, t, Nat.add(j, t), m)) : Do.Does(Hang(x), q, ls, _, Cs.E.fs(x), z); d)))))

def Kids.linked(+x: Cs.Env) -> Data:
  Kd.Found(Cs.E.v(x), Cs.E.cd(x), Cs.E.bl(x), Cs.E.sl(x), Cs.E.a(x), Cs.E.c(x), Cs.E.fs(x))

def kids.args(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +a: Nt.Wd, +b: Nt.Wd, +c: Nt.Wd, +j: Nat, +e0: {Nt.State.exp(R.St(m, r, g), Rt.L(0n), ls) == Some{a} : Maybe<&2, Nt.Wd>}, +e1: {Nt.State.exp(R.St(m, r, g), Cm.Exp.next(), ls) == Some{b} : Maybe<&2, Nt.Wd>},
  +e2: {Nt.State.exp(R.St(m, r, g), Rt.L(6n), ls) == Some{c} : Maybe<&2, Nt.Wd>}, +e3: R.Num(m, r, g, ls, Rt.Op1(Nt.Op.num{}, Rt.L(5n)), j)) ->
  {Nt.State.exps(R.St(m, r, g), [Rt.L(0n), Cm.Exp.next(), Rt.L(6n), Rt.Op1(Nt.Op.num{}, Rt.L(5n)), Rt.W(Nt.Wd.num{0n})], ls) == Some{[a, b, c, Nt.Wd.num{j}, Nt.Wd.num{0n}]} : Maybe<&2, T.Mem()>}:
  +z = {Some{[a, b, c, Nt.Wd.num{j}, Nt.Wd.num{0n}]} : Maybe<&2, T.Mem()>}
  +l = {Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Some{Nil{}}) : Maybe<&2, T.Mem()>}
  +x1 = {Nt.State.exp(R.St(m, r, g), Cm.Exp.next(), ls) : Maybe<&2, Nt.Wd>}
  +x2 = {Nt.State.exp(R.St(m, r, g), Rt.L(6n), ls) : Maybe<&2, Nt.Wd>}
  +x3 = {Nt.State.exp(R.St(m, r, g), Rt.Op1(Nt.Op.num{}, Rt.L(5n)), ls) : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Rt.L(0n), ls), Some{a}, e0) : {Nt.Wds.cons(_, Nt.Wds.cons(x1, Nt.Wds.cons(x2, Nt.Wds.cons(x3, l)))) == z : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, x1, Some{b}, e1) : {Nt.Wds.cons(Some{a}, Nt.Wds.cons(_, Nt.Wds.cons(x2, Nt.Wds.cons(x3, l)))) == z : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, x2, Some{c}, e2) : {Nt.Wds.cons(Some{a}, Nt.Wds.cons(Some{b}, Nt.Wds.cons(_, Nt.Wds.cons(x3, l)))) == z : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, x3, Some{Nt.Wd.num{j}}, e3) : {Nt.Wds.cons(Some{a}, Nt.Wds.cons(Some{b}, Nt.Wds.cons(Some{c}, Nt.Wds.cons(_, l)))) == z : Maybe<&2, T.Mem()>}
  {==}

# the place after the names of the children
def kids.place(ns: List<&2, U32>, +bs: Fs.Bytes(), +xs: T.Slots(), +m: T.Mem(), +k: Nat) -> {Nt.Mem.get(Kd.Kids.mem(ns, bs, xs, m, k), 24n) == Nt.Wd.num{By.len(Rb.End(ns, bs))} : Nt.Wd}:
  match ns:
    case Nil{}: Me.get.same(m, 24n, Nt.Wd.num{By.len(bs)})
    case Con{+v, +rest}: kids.place(rest, Fs.Plus(bs, Fs.Field(v)), xs, Kd.Kid.mem(Kd.Here(T.At(xs, Nu.Cell(v))), Ev.Read.mem(v, bs, m), k), 1n+k)

def slots.held(+x: Cs.Env, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), ok: Cs.Mem.ok(x, m, new, old, ss, xs)) -> H.Seens.held(ss, xs, m, new, old):
  (_, ((_, (_, h)), _)) = ok
  h

# the values of the children, from the memory after the look
def held.of(all: Bool, +x: Cs.Env, +fine: Cs.Env.fine(x), +t: Nat, +up: Gc.Le(Gc.Regs.hp(Cs.E.r(x)), t), +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +live: Cs.Live(x, t, new, old), +got: Pr.Blocks(), +seen: H.Got.seen(got, Cs.E.cs(x), ss), +ns: List<&2, U32>, +vs: B.Vals(), +bs: Fs.Bytes(), +w: Nt.Wd,
  +vals: {Pr.Blocks.values(got, ns) == Some{vs} : Maybe<&2, B.Vals()>}, +ok: Cs.Mem.ok(x, Kd.Kids.mem(ns, bs, xs, m, t), new, old, ss, xs), +e: {Hd.Kids.all(ns, xs) == all : Bool}) -> Held(all, vs, Nt.Wds.set(Kd.Kids.mem(ns, bs, xs, m, t), 24n, w), new, old, t):
  match all:
    case False{}: Unit{}
    case True{}:
      +o = {Kd.Kids.mem(ns, bs, xs, m, t) : T.Mem()}
      +hv = {Hd.have(ns, vs, got, Cs.E.cs(x), ss, xs, o, new, old, seen, slots.held(x, o, new, old, ss, xs, ok), e, vals) : Hd.Have(ns, vs, xs, o, new, old)}
      Bk.kids.move(vs, o, new, old, 24n, w, t, Bk.low.past(x, fine, 24n, {==}, t, up), Cs.one.keeps(x, fine, t, o, new, old, live, 24n, w, Cs.low.free(x, t, 24n, {==}, {==}, {==})),
        Hd.kids.at(ns, vs, bs, xs, m, t, o, new, old, K.le.trans(32n, Cs.E.a(x), t, Cs.fine.low(x, fine), Cs.high.a(x, fine, Gc.Regs.hp(Cs.E.r(x)), K.le.refl(Gc.Regs.hp(Cs.E.r(x))), t, up)), {==}, hv))

def len.con(+k: U32, +rest: List<&2, U32>, +got: Pr.Blocks(), +vs: B.Vals(), h: Hd.Split(Pr.Table.get(~B.Item, got, k), Pr.Blocks.values(got, rest), vs), more: @+ws: B.Vals() -> {Pr.Blocks.values(got, rest) == Some{ws} : Maybe<&2, B.Vals()>} -> {Rd.Len(ws) == Ev.len(rest) : Nat}) -> {Rd.Len(vs) == 1n+Ev.len(rest) : Nat}:
  match h:
    case Tuple{+v, Tuple{+ws, Tuple{_, Tuple{e, +ev}}}}:
      %Equal.sym(B.Vals(), vs, Con{v, ws}, ev) : {Rd.Len(_) == 1n+Ev.len(rest) : Nat}
      Equal.cong(Nat, Nat, n => 1n+n, Rd.Len(ws), Ev.len(rest), more(ws, e))

def len.vals(ns: List<&2, U32>, +got: Pr.Blocks(), +vs: B.Vals(), +h: {Pr.Blocks.values(got, ns) == Some{vs} : Maybe<&2, B.Vals()>}) -> {Rd.Len(vs) == Ev.len(ns) : Nat}:
  match ns h:
    case Nil{} +h: (%K.some.inj(B.Vals(), Nil{}, vs, h) : {Rd.Len(_) == 0n : Nat}; {==})
    case Con{+k, +rest} +h: len.con(k, rest, got, vs, Hd.split(Pr.Table.get(~B.Item, got, k), Pr.Blocks.values(got, rest), vs, h), +ws => e => len.vals(rest, got, ws, e))

def hang.does(+x: Cs.Env, +fine: Cs.Env.fine(x), +fr: Reader(x), +kl: Kids.linked(x), +t: Nat, +h: Nat, +m: T.Mem(), +xs: T.Slots(), +ns: List<&2, U32>, +bs: Fs.Bytes(), +lb: U32, +ys: Fs.Bytes(), +at: {Cs.E.all(x) == Fs.Plus(bs, Rb.Names(ns, Rb.Name(lb, ys))) : Fs.Bytes()}, +row: By.words(Cs.E.all(x), m, Cs.E.e(x)), +row3: By.words(Cs.E.all(x), Kd.Kids.mem(ns, bs, xs, m, t), Cs.E.e(x)),
  +up: Gc.Le(Gc.Regs.hp(Cs.E.r(x)), t), +eh: {Nat.add(Ev.len(ns), t) == h : Nat}, +hl: Gc.Le(1n+h, Cs.E.end(x)), +tb: T.Table(xs, m, Cs.E.a(x), Cs.E.c(x)), +w1: Nt.Wd, +root: U32, +n: Nat, +k: U32, +c: U32, +ec: {U32.to_nat(c) == Ev.len(ns) : Nat}, +now: {Nt.Mem.get(m, 24n) == Nt.Wd.num{By.len(bs)} : Nt.Wd}, +q: Nat, +steps: Gc.Le(Nat.add(Ev.len(ns), 6n), q), +z: Nt.Res,
  d: Do.Does(Bk.TC(x), q, Ls8(x, w1, root, n, k, Fs.Wd.u32(c), Nt.Wd.adr{t}, Kd.Kids.ok(ns, xs, Nt.Wd.num{0n}), Fs.Wd.u32(lb)), Sl2.St(x, h, Ev.Read.mem(lb, Rb.End(ns, bs), Kd.Kids.mem(ns, bs, xs, m, t))), Cs.E.fs(x), z)) ->
  Do.Does(Hang(x), q, Nt.Wds.snoc(Ls6(x, w1, root, n, k, c), Nt.Wd.adr{t}), Sl2.St(x, h, m), Cs.E.fs(x), z):
  +j = Ev.len(ns)
  +ls = {Nt.Wds.snoc(Ls6(x, w1, root, n, k, c), Nt.Wd.adr{t}) : T.Mem()}
  +r = {Hp.Regs.at(Cs.E.r(x), h) : Gc.Regs}
  +g = Cs.E.g(x)
  +a = {Nt.Wd.adr{Cs.E.e(x)} : Nt.Wd}
  +b = {Nt.Wd.num{By.len(bs)} : Nt.Wd}
  +ok = {Kd.Kids.ok(ns, xs, Nt.Wd.num{0n}) : Nt.Wd}
  +o = {Kd.Kids.mem(ns, bs, xs, m, t) : T.Mem()}
  +cs = {Rb.Name(lb, ys) : Fs.Bytes()}
  +top = {K.le.trans(Cs.E.top(x), Cs.E.e(x), t, Cs.fine.past(x, fine), K.le.trans(Cs.E.e(x), Nat.add(Cs.E.words(x), Cs.E.e(x)), t, L.le.up(Cs.E.words(x), Cs.E.e(x)), K.le.trans(Nat.add(Cs.E.words(x), Cs.E.e(x)), Gc.Regs.hp(Cs.E.r(x)), t, Cs.fine.row(x, fine), up))) : Gc.Le(Cs.E.top(x), t)}
  ([a, b, Nt.Wd.adr{t}, Nt.Wd.num{j}, Nt.Wd.num{0n}], (ok, (Sl2.St(x, h, o), (kids.args(m, r, g, ls, a, b, Nt.Wd.adr{t}, j, {==}, next.does(x, fine, h, m, b, ls, now), {==}, Bk.count.exp(m, r, g, ls, Rt.L(5n), c, j, ec, {==})),
    (Kd.kids.run(ns, q, bs, cs, xs, m, r, g, Cs.E.e(x), t, Nt.Wd.num{0n}, Cs.E.a(x), Cs.E.c(x), Cs.E.end(x), Cs.fine.place(x, fine), Cs.E.v(x), Cs.E.cd(x), Cs.E.bl(x), Cs.E.sl(x), Cs.E.fs(x), kl, row.of(x, fine, m, Fs.Plus(bs, Rb.Names(ns, cs)), at, row),
        (%at : Kd.After(_, Cs.E.e(x), t); K.le.trans(Nat.add(Cs.E.words(x), Cs.E.e(x)), Gc.Regs.hp(Cs.E.r(x)), t, Cs.fine.row(x, fine), up)), top, tb, (%Equal.sym(Nat, Nat.add(j, t), h, eh) : Gc.Le(1n+_, Cs.E.end(x)); hl), steps),
      get.does(x, fine, fr, h, o, row3, Rb.End(ns, bs), lb, ys, Equal.trans(Fs.Bytes(), Cs.E.all(x), Fs.Plus(bs, Rb.Names(ns, cs)), Fs.Plus(Rb.End(ns, bs), cs), at, Equal.sym(Fs.Bytes(), Fs.Plus(Rb.End(ns, bs), cs), Fs.Plus(bs, Rb.Names(ns, cs)), Rb.end.is(ns, bs, cs))), Bk.TC(x), Cm.Exp.next(), q,
        K.le.trans(5n, Nat.add(j, 6n), q, K.le.trans(5n, 6n, Nat.add(j, 6n), {==}, L.le.up(j, 6n)), steps), Nt.Wds.snoc(ls, ok), {==}, next.does(x, fine, h, o, Nt.Wd.num{By.len(Rb.End(ns, bs))}, Nt.Wds.snoc(ls, ok), kids.place(ns, bs, xs, m, t)), z, d))))))

# What the law reads
# ------------------

def read.none(ss: Sr.Slices(), +ns: B.Names, +g: Pr.Blocks(), -d: Data, h: {Pr.Slices.read(ss, ns, None{}) == Some{g} : Maybe<&2, Pr.Blocks()>}) -> d:
  match ss h:
    case Nil{} e: K.none.some(Pr.Blocks(), d, g, e)
    case Con{Pr.Slice{_, _, _}, _} e: K.none.some(Pr.Blocks(), d, g, e)

# the values vs of the children, and the item i of the block
def Reads(+ns: B.Names, +got: Pr.Blocks(), +cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes(), +rest: Sr.Slices(), +got2: Pr.Blocks()) -> Data:
  Hp.Ex(B.Vals(), vs => Hp.Ex(B.Item, i => Gc.And({Pr.Blocks.values(got, kids) == Some{vs} : Maybe<&2, B.Vals()>}, Gc.And({B.Body.is(ns, vs, body) == Some{i} : Maybe<&2, B.Item>},
    {Pr.Slices.read(rest, ns, Some{Pr.Table.put(~B.Item, got, cell, i)}) == Some{got2} : Maybe<&2, Pr.Blocks()>}))))

def reads.item(o: Maybe<&2, B.Item>, +ns: B.Names, +got: Pr.Blocks(), +cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes(), +rest: Sr.Slices(), +got2: Pr.Blocks(), +vs: B.Vals(), +ev: {Pr.Blocks.values(got, kids) == Some{vs} : Maybe<&2, B.Vals()>}, +eo: {B.Body.is(ns, vs, body) == o : Maybe<&2, B.Item>},
  h: {Pr.Slices.read(rest, ns, Maybe.map(&2, B.Item, Pr.Blocks(), x => Pr.Table.put(~B.Item, got, cell, x), o)) == Some{got2} : Maybe<&2, Pr.Blocks()>}) -> Reads(ns, got, cell, kids, body, rest, got2):
  match o eo h:
    case None{} _ e: read.none(rest, ns, got2, Reads(ns, got, cell, kids, body, rest, got2), e)
    case Some{+i} eo e: (vs, (i, (ev, (eo, e))))

def reads.vals(v: Maybe<&2, B.Vals()>, +ns: B.Names, +got: Pr.Blocks(), +cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes(), +rest: Sr.Slices(), +got2: Pr.Blocks(), +ev: {Pr.Blocks.values(got, kids) == v : Maybe<&2, B.Vals()>},
  h: {Pr.Slices.read(rest, ns, Maybe.map(&2, B.Item, Pr.Blocks(), x => Pr.Table.put(~B.Item, got, cell, x), Maybe.bind(&2, B.Vals(), B.Item, v, vs => Maybe.bind(&2, Fs.Bytes(), B.Item, Some{body}, b => B.Body.is(ns, vs, b))))) == Some{got2} : Maybe<&2, Pr.Blocks()>}) -> Reads(ns, got, cell, kids, body, rest, got2):
  match v ev h:
    case None{} _ e: read.none(rest, ns, got2, Reads(ns, got, cell, kids, body, rest, got2), e)
    case Some{+vs} +ev e: reads.item(B.Body.is(ns, vs, body), ns, got, cell, kids, body, rest, got2, vs, ev, {==}, e)

def reads(+ns: B.Names, +got: Pr.Blocks(), +cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes(), +rest: Sr.Slices(), +got2: Pr.Blocks(), h: {Pr.Slices.read(Con{Pr.Slice{cell, kids, body}, rest}, ns, Some{got}) == Some{got2} : Maybe<&2, Pr.Blocks()>}) -> Reads(ns, got, cell, kids, body, rest, got2):
  reads.vals(Pr.Blocks.values(got, kids), ns, got, cell, kids, body, rest, got2, {==}, h)

# How long
# --------

# all: the row; it is pre and then so many bytes
def rest.le(+x: Cs.Env, +pre: Fs.Bytes(), +ys: Fs.Bytes(), +e: {Cs.E.all(x) == Fs.Plus(pre, ys) : Fs.Bytes()}) -> Gc.Le(By.len(ys), By.len(Cs.E.all(x))):
  %Equal.sym(Fs.Bytes(), Cs.E.all(x), Fs.Plus(pre, ys), e) : Gc.Le(By.len(ys), By.len(_))
  %Equal.sym(Nat, By.len(Fs.Plus(pre, ys)), Nat.add(By.len(pre), By.len(ys)), K.len.app(Word(8n), pre, ys)) : Gc.Le(By.len(ys), _)
  L.le.up(By.len(pre), By.len(ys))

def count.is(+x: Cs.Env, +fine: Cs.Env.fine(x), +n: Nat, +le: Gc.Le(n, By.len(Cs.E.all(x)))) -> {U32.to_nat(Sr.Count(n)) == n : Nat}:
  U.to.from(n, Sr.short.le(n, Cs.E.all(x), le, Sr.room.short(Cs.E.all(x), Cs.E.e(x), Cs.E.end(x), Cs.E.g(x), Cs.fine.room(x, fine))))

def Row3(+body: Fs.Bytes(), +zs: Fs.Bytes()) -> Fs.Bytes():
  Rb.Name(Sr.Count(By.len(body)), Fs.Plus(body, zs))

def Row1(+kids: List<&2, U32>, +body: Fs.Bytes(), +zs: Fs.Bytes()) -> Fs.Bytes():
  Rb.Name(Sr.Count(Ev.len(kids)), Rb.Names(kids, Row3(body, zs)))

# a slice has more bytes than it has children and words
def slice.long(+cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes(), +zs: Fs.Bytes()) -> Gc.Le(1n+Nat.add(Ev.len(kids), Nat.add(By.len(body), By.len(zs))), By.len(Rb.Name(cell, Row1(kids, body, zs)))):
  +y3 = Row3(body, zs)
  +y1 = Row1(kids, body, zs)
  +j = Ev.len(kids)
  +l = Nat.add(By.len(body), By.len(zs))
  +a = {(%K.len.app(Word(8n), body, zs) : Gc.Le(_, By.len(y3)); Sr.put.le(U32.to_nat(Sr.Count(By.len(body))), Fs.Plus(body, zs))) : Gc.Le(l, By.len(y3))}
  +b = {K.le.trans(Nat.add(j, By.len(y3)), By.len(Rb.Names(kids, y3)), By.len(y1), Sr.names.le(kids, y3), Sr.put.le(U32.to_nat(Sr.Count(j)), Rb.Names(kids, y3))) : Gc.Le(Nat.add(j, By.len(y3)), By.len(y1))}
  K.le.trans(1n+Nat.add(j, l), 1n+By.len(y1), By.len(Rb.Name(cell, y1)), K.le.trans(Nat.add(j, l), Nat.add(j, By.len(y3)), By.len(y1), L.le.both(j, j, l, By.len(y3), K.le.refl(j), a), b), Sr.put.some(U32.to_nat(cell), y1))

# A slice
# -------

# the functions that a handle calls, and itself
def Linked(+x: Cs.Env) -> Data:
  Gc.And({Nt.Fun.find(Cs.E.fs(x), Nt.Fn.rt{Cm.Code.handle(Cs.E.v(x))}) == Some{Cm.Fun.handle(Sl2.Ways(x))} : Maybe<&2, Nt.Fun>}, Gc.And(Kids.linked(x), Gc.And(Sl2.Slots.linked(x), Rd.Read.linked(x))))

def linked.handle(+x: Cs.Env, h: Linked(x)) -> {Nt.Fun.find(Cs.E.fs(x), Nt.Fn.rt{Cm.Code.handle(Cs.E.v(x))}) == Some{Cm.Fun.handle(Sl2.Ways(x))} : Maybe<&2, Nt.Fun>}: (a, _) = h; a
def linked.kids(+x: Cs.Env, h: Linked(x)) -> Kids.linked(x): (_, (a, _)) = h; a
def linked.slots(+x: Cs.Env, h: Linked(x)) -> Sl2.Slots.linked(x): (_, (_, (a, _))) = h; a
def linked.read(+x: Cs.Env, h: Linked(x)) -> Rd.Read.linked(x): (_, (_, (_, a))) = h; a
def linked.field(+x: Cs.Env, h: Linked(x)) -> Reader(x): (_, ((_, a), _)) = h; a

def Pre2(+pre: Fs.Bytes(), +cell: U32, +kids: List<&2, U32>) -> Fs.Bytes():
  Fs.Plus(Fs.Plus(pre, Fs.Field(cell)), Fs.Field(Sr.Count(Ev.len(kids))))

def Pre4(+pre: Fs.Bytes(), +cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes()) -> Fs.Bytes():
  Fs.Plus(Rb.End(kids, Pre2(pre, cell, kids)), Fs.Field(Sr.Count(By.len(body))))

# the bytes up to the end of the slice
def Pre(+pre: Fs.Bytes(), +cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes()) -> Fs.Bytes():
  Fs.Plus(Pre4(pre, cell, kids, body), body)

def Start(+x: Cs.Env, +w1: Nt.Wd, +root: U32, +n: Nat) -> T.Mem():
  [Nt.Wd.adr{Cs.E.e(x)}, w1, Fs.Wd.u32(root), Nt.Wd.num{1n+n}]

def at.names(+x: Cs.Env, +pre: Fs.Bytes(), +kids: List<&2, U32>, +ys: Fs.Bytes(), +e: {Cs.E.all(x) == Fs.Plus(pre, Rb.Names(kids, ys)) : Fs.Bytes()}) -> {Cs.E.all(x) == Fs.Plus(Rb.End(kids, pre), ys) : Fs.Bytes()}:
  Equal.trans(Fs.Bytes(), Cs.E.all(x), Fs.Plus(pre, Rb.Names(kids, ys)), Fs.Plus(Rb.End(kids, pre), ys), e, Equal.sym(Fs.Bytes(), Fs.Plus(Rb.End(kids, pre), ys), Fs.Plus(pre, Rb.Names(kids, ys)), Rb.end.is(kids, pre, ys)))

def mem.at(+x: Cs.Env, +fine: Cs.Env.fine(x), +h: Nat, +up: Gc.Le(Gc.Regs.hp(Cs.E.r(x)), h), +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +live: Cs.Live(x, h, new, old), +v: U32, +bs: Fs.Bytes(), +ok: Cs.Mem.ok(x, m, new, old, ss, xs)) -> Cs.Mem.ok(x, Ev.Read.mem(v, bs, m), new, old, ss, xs):
  Cs.mem.one(x, fine, h, up, m, new, old, ss, xs, live, 24n, Nt.Wd.num{By.len(Fs.Plus(bs, Fs.Field(v)))}, Cs.low.free(x, h, 24n, {==}, {==}, {==}), ok)

# there is a word past the limit of the cells
def past.end(+x: Cs.Env, +fine: Cs.Env.fine(x), +t: Nat, +new: Cs.Spots(), +old: Cs.Spots(), +live: Cs.Live(x, t, new, old), +h: Nat, +le: Gc.Le(h, Bk.Lim(x))) -> Gc.Le(1n+h, Cs.E.end(x)):
  +e = {Equal.trans(Nat, Gc.Regs.end(Hp.Regs.at(Cs.E.r(x), t)), Nat.mul(Hp.Eng.pages(Cs.E.g(x)), Nt.Page.words()), Cs.E.end(x), Bk.live.pages(x, Cs.E.g(x), t, new, old, live), Equal.sym(Nat, Cs.E.end(x), Nat.mul(Hp.Eng.pages(Cs.E.g(x)), Nt.Page.words()), ends.pages(x, fine))) : {Gc.Regs.end(Hp.Regs.at(Cs.E.r(x), t)) == Cs.E.end(x) : Nat}}
  +most = Hp.Regs.most(Cs.E.y(x), Cs.E.r(x))
  +me = {(%e : Gc.Le(most, _); Rd.ends(x, fine, t, new, old, live)) : Gc.Le(most, Cs.E.end(x))}
  K.le.trans(1n+h, most, Cs.E.end(x), L.le.both(1n, Rt.Layout.spare(Cs.E.y(x)), h, Bk.Lim(x), Wr.fine.some(Cs.E.y(x), Cs.fine.layout(x, fine)), le), me)

def five.slots(+x: Cs.Env, +fine: Cs.Env.fine(x)) -> Gc.Le(5n, 2n+Cs.E.c(x)):
  %Equal.sym(Nat, Cs.E.c(x), U32.to_nat(Ss.Slots.count()), Cs.fine.count(x, fine)) : Gc.Le(5n, 2n+_)
  {==}

def enough.kids(+x: Cs.Env, +q: Nat, +j: Nat, +le: Gc.Le(j, By.len(Cs.E.all(x))), +h: Bk.Enough(x, q)) -> Gc.Le(Nat.add(j, 6n), q):
  L.lin([j, By.len(Cs.E.all(x)), Cs.E.c(x), q], L.P{L.V{0n}, L.C{6n}}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, L.P{L.C{40n}, L.V{2n}}}, L.V{3n}}], (le, (h, Unit{})), {==})

# FACT: the code of a handle does one slice
def slice.body(+x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Linked(x), +t: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +inv: Cs.Inv(x, Cs.Now{t, m, new, old, ss, xs}), +got: Pr.Blocks(), +seen: H.Got.seen(got, Cs.E.cs(x), ss),
  +cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes(), +zs: Fs.Bytes(), +i: B.Item, +vs: B.Vals(), +vals: {Pr.Blocks.values(got, kids) == Some{vs} : Maybe<&2, B.Vals()>}, +means: {B.Body.is(Rd.Names(x), vs, body) == Some{i} : Maybe<&2, B.Item>},
  +pre: Fs.Bytes(), +at: At(x, pre, cell, Row1(kids, body, zs)), +room: Gc.Le(Nat.add(By.len(Rb.Name(cell, Row1(kids, body, zs))), t), Bk.Lim(x)), +root: U32, +n: Nat, +f: {Nt.Nat.fits(n) == True{} : Bool}, +q: Nat, +steps: Bk.Enough(x, q)) ->
  Bk.Goes(x, Body(x), q, Start(x, Nt.Wd.num{By.len(pre)}, root, n), Sl2.St(x, t, m), Pr.Table.put(~B.Item, got, cell, i), By.len(Pre(pre, cell, kids, body)), root, n, By.len(zs)):
  +w1 = {Nt.Wd.num{By.len(pre)} : Nt.Wd}
  +j = Ev.len(kids)
  +l = By.len(body)
  +c = Sr.Count(j)
  +lb = Sr.Count(l)
  +h = Nat.add(j, t)
  +up = Sl2.inv.up(x, t, m, new, old, ss, xs, inv)
  +live0 = Sl2.inv.live(x, t, m, new, old, ss, xs, inv)
  +ev = Sl2.inv.evens(x, t, m, new, old, ss, xs, inv)
  +ok0 = Sl2.inv.mem(x, t, m, new, old, ss, xs, inv)
  +pre1 = Fs.Plus(pre, Fs.Field(cell))
  +pre2 = Pre2(pre, cell, kids)
  +pre3 = Rb.End(kids, pre2)
  +y3 = Row3(body, zs)
  +y0 = Rb.Name(cell, Row1(kids, body, zs))
  +m1 = {Ev.Read.mem(cell, pre, m) : T.Mem()}
  +m2 = {Ev.Read.mem(c, pre1, m1) : T.Mem()}
  +m3 = {Kd.Kids.mem(kids, pre2, xs, m2, t) : T.Mem()}
  +m4 = {Ev.Read.mem(lb, pre3, m3) : T.Mem()}
  +long = {slice.long(cell, kids, body, zs) : Gc.Le(1n+Nat.add(j, Nat.add(l, By.len(zs))), By.len(y0))}
  +inl = {rest.le(x, pre, y0, at) : Gc.Le(By.len(y0), By.len(Cs.E.all(x)))}
  +ja = {K.le.trans(j, By.len(y0), By.len(Cs.E.all(x)), L.lin([j, l, By.len(zs), By.len(y0)], L.V{0n}, L.V{3n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}}, L.V{3n}}], (long, Unit{}), {==}), inl) : Gc.Le(j, By.len(Cs.E.all(x)))}
  +la = {K.le.trans(l, By.len(y0), By.len(Cs.E.all(x)), L.lin([j, l, By.len(zs), By.len(y0)], L.V{1n}, L.V{3n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}}, L.V{3n}}], (long, Unit{}), {==}), inl) : Gc.Le(l, By.len(Cs.E.all(x)))}
  +ec = {count.is(x, fine, j, ja) : {U32.to_nat(c) == j : Nat}}
  +el = {count.is(x, fine, l, la) : {U32.to_nat(lb) == l : Nat}}
  +fit = {L.lin([j, l, By.len(zs), By.len(y0), t, Bk.Lim(x)], L.P{L.P{L.V{1n}, L.V{2n}}, L.P{L.V{0n}, L.V{4n}}}, L.V{5n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}}, L.V{3n}}, L.F{L.P{L.V{3n}, L.V{4n}}, L.V{5n}}], (long, (room, Unit{})), {==}) : Gc.Le(Nat.add(Nat.add(l, By.len(zs)), h), Bk.Lim(x))}
  +hlim = {K.le.trans(h, Nat.add(Nat.add(l, By.len(zs)), h), Bk.Lim(x), L.le.up(Nat.add(l, By.len(zs)), h), fit) : Gc.Le(h, Bk.Lim(x))}
  +most = {K.le.trans(h, Bk.Lim(x), Hp.Regs.most(Cs.E.y(x), Cs.E.r(x)), hlim, Bk.lim.most(Cs.E.y(x), Cs.E.r(x))) : Gc.Le(h, Hp.Regs.most(Cs.E.y(x), Cs.E.r(x)))}
  +live = {Cs.live.up(x, fine, t, new, old, h, L.le.up(j, t), most, live0) : Cs.Live(x, h, new, old)}
  +cap = {Bk.room.cap(Cs.E.all(x), Cs.E.e(x), Cs.E.end(x), Cs.E.g(x), Cs.fine.room(x, fine)) : Ft.Cap(Gc.Pages.most(), Cs.E.end(x))}
  +hend = {past.end(x, fine, t, new, old, live0, h, hlim) : Gc.Le(1n+h, Cs.E.end(x))}
  +ok1 = {mem.at(x, fine, t, up, m, new, old, ss, xs, live0, cell, pre, ok0) : Cs.Mem.ok(x, m1, new, old, ss, xs)}
  +ok2 = {mem.at(x, fine, t, up, m1, new, old, ss, xs, live0, c, pre1, ok1) : Cs.Mem.ok(x, m2, new, old, ss, xs)}
  +ok3 = {Cs.kids.ok(kids, x, fine, t, up, pre2, m2, new, old, ss, xs, live0, t, K.le.refl(t), most, ok2) : Cs.Mem.ok(x, m3, new, old, ss, xs)}
  +ok4 = {mem.at(x, fine, t, up, m3, new, old, ss, xs, live0, lb, pre3, ok3) : Cs.Mem.ok(x, m4, new, old, ss, xs)}
  +at1 = {at.next(x, pre, cell, Row1(kids, body, zs), at) : At(x, pre1, c, Rb.Names(kids, y3))}
  +at2 = {at.next(x, pre1, c, Rb.Names(kids, y3), at1) : {Cs.E.all(x) == Fs.Plus(pre2, Rb.Names(kids, y3)) : Fs.Bytes()}}
  +at3 = {at.names(x, pre2, kids, y3, at2) : At(x, pre3, lb, Fs.Plus(body, zs))}
  +at4 = {at.next(x, pre3, lb, Fs.Plus(body, zs), at3) : Rd.Whole(x, Pre4(pre, cell, kids, body), body, zs)}
  +slice = {(((%Equal.sym(Nat, Rd.Len(vs), j, len.vals(kids, got, vs, vals)) : {Nat.add(_, t) == h : Nat}; {==}), up), (fit, (at4, el))) : Bk.Slice(x, got, h, t, Rd.Len(vs), Pre4(pre, cell, kids, body), body, zs, lb)}
  +all = Hd.Kids.all(kids, xs)
  +okw = {Hd.kids.word(kids, xs, Nt.Wd.num{0n}) : {Kd.Kids.ok(kids, xs, Nt.Wd.num{0n}) == Hd.Kids.word(all, Nt.Wd.num{0n}) : Nt.Wd}}
  +five = {K.le.trans(5n, 2n+Cs.E.c(x), q, five.slots(x, fine), Bk.enough.slots(x, q, steps)) : Gc.Le(5n, q)}
  +six = {enough.kids(x, q, j, ja, steps) : Gc.Le(Nat.add(j, 6n), q)}
  +ls0 = {Start(x, w1, root, n) : T.Mem()}
  +ls1 = {Nt.Wds.snoc(ls0, Fs.Wd.u32(cell)) : T.Mem()}
  Bk.goes.map(x, Body(x), ls0, Sl2.St(x, t, m), Bk.TC(x), Ls8(x, w1, root, n, cell, Fs.Wd.u32(c), Nt.Wd.adr{t}, Hd.Kids.word(all, Nt.Wd.num{0n}), Fs.Wd.u32(lb)), Sl2.St(x, h, m4), q, Pr.Table.put(~B.Item, got, cell, i), By.len(Pre(pre, cell, kids, body)), root, n, By.len(zs),
    +z => d => get.does(x, fine, linked.field(x, lk), t, m, Bk.rows.of(x, m, new, old, ss, xs, ok0), pre, cell, Row1(kids, body, zs), at, Cd.Field.get(Cs.E.cd(x), Rt.L(0n), Cm.Exp.next(), Move(x)), Rt.L(1n), q, five, ls0, {==}, {==}, z,
      get.does(x, fine, linked.field(x, lk), t, m1, Bk.rows.of(x, m1, new, old, ss, xs, ok1), pre1, c, Rb.Names(kids, y3), at1, Move(x), Cm.Exp.next(), q, five, ls1, {==}, next.does(x, fine, t, m1, Nt.Wd.num{By.len(pre1)}, ls1, Me.get.same(m, 24n, Nt.Wd.num{By.len(pre1)})), z,
        move.does(x, t, j, m2, w1, root, n, cell, c, ec, Bk.end.fits(x, fine, t, new, old, live0, h, cap, hlim), q, z,
          hang.does(x, fine, linked.field(x, lk), linked.kids(x, lk), t, h, m2, xs, kids, pre2, lb, Fs.Plus(body, zs), at2, Bk.rows.of(x, m2, new, old, ss, xs, ok2), Bk.rows.of(x, m3, new, old, ss, xs, ok3), up, {==}, hend, Sl2.slots.used(x, m2, new, old, ss, xs, ok2), w1, root, n, cell, c, ec, Me.get.same(m1, 24n, Nt.Wd.num{By.len(pre2)}), q, six, z,
            (%Equal.sym(Nt.Wd, Kd.Kids.ok(kids, xs, Nt.Wd.num{0n}), Hd.Kids.word(all, Nt.Wd.num{0n}), okw) : Do.Does(Bk.TC(x), q, Ls8(x, w1, root, n, cell, Fs.Wd.u32(c), Nt.Wd.adr{t}, _, Fs.Wd.u32(lb)), Sl2.St(x, h, m4), Cs.E.fs(x), z); d))))),
    after(all, x, fine, linked.slots(x, lk), linked.read(x, lk), t, h, m4, new, old, ss, xs, live0, live, ok4, ev, got, seen, i, vs, Pre4(pre, cell, kids, body), body, zs, lb, slice,
      held.of(all, x, fine, t, up, m2, new, old, ss, xs, live0, got, seen, kids, vs, pre2, Nt.Wd.num{By.len(Pre4(pre, cell, kids, body))}, vals, ok3, {==}), means, w1, root, n, cell, Fs.Wd.u32(c), f, q, steps, Me.get.same(m3, 24n, Nt.Wd.num{By.len(Pre4(pre, cell, kids, body))}), ends.low(x, fine), ends.pages(x, fine)))

# The end
# -------

# the word w is what the slot of the root has: none, or a value of ss
def Rooted(+x: Cs.Env, +root: U32, +o: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +w: Nt.Wd) -> Data:
  Gc.Alt({w == Nt.Wd.none{} : Nt.Wd}, Hp.Ex(Fl.Val, v => Gc.And({H.Seens.at(ss, Nu.Cell(root)) == Some{H.Seen{2n, v}} : Ts.X()}, Gc.And({Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(v), o, new, old, w)))))

# the run r ends after the slices, at the place p, with left bytes of the row
def Handled(+x: Cs.Env, +got: Pr.Blocks(), +root: U32, +p: Nat, +left: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, h => Hp.Ex(T.Mem(), o => Hp.Ex(H.Seens(), ss => Hp.Ex(T.Slots(), xs => Hp.Ex(Cs.Spots(), new => Hp.Ex(Cs.Spots(), old => Hp.Ex(Nt.Wd, w => Gc.And({r == Nt.Res.ret{w, Sl2.St(x, h, o)} : Nt.Res},
    Gc.And(Cs.Inv(x, Cs.Now{h, o, new, old, ss, xs}), Gc.And(H.Got.seen(got, Cs.E.cs(x), ss), Gc.And(Gc.Le(Nat.add(left, h), Bk.Lim(x)), Gc.And({Nt.Mem.get(o, 24n) == Nt.Wd.num{p} : Nt.Wd}, Rooted(x, root, o, new, old, ss, w)))))))))))))

# the code that reads the slot of the root
def Look(+x: Cs.Env) -> Nt.Ins:
  Ss.Slot.is(Ss.Slots{Cs.E.a(x), Cs.E.c(x)}, Ss.Slot.cell(Rt.L(2n)), Ss.State.value{}, Nt.Ins.ret{Ss.Slot.value(Ss.Slots{Cs.E.a(x), Cs.E.c(x)}, Ss.Slot.cell(Rt.L(2n)))}, Cm.Ret.none())

def Last(+x: Cs.Env, +w1: Nt.Wd, +root: U32) -> T.Mem():
  [Nt.Wd.adr{Cs.E.e(x)}, w1, Fs.Wd.u32(root), Nt.Wd.num{0n}]

# w: what the slot gives
def Looked(+x: Cs.Env, +root: U32, +h: Nat, +o: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +q: Nat, +ls: T.Mem()) -> Data:
  Hp.Ex(Nt.Wd, w => Gc.And(Do.Does(Look(x), q, ls, Sl2.St(x, h, o), Cs.E.fs(x), Nt.Res.ret{w, Sl2.St(x, h, o)}), Rooted(x, root, o, new, old, ss, w)))

def look.no(+x: Cs.Env, +root: U32, +h: Nat, +o: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +q: Nat, +ls: T.Mem(), +j: Nat, +hs: R.Num(o, Hp.Regs.at(Cs.E.r(x), h), Cs.E.g(x), ls, Ss.Slot.state(Ss.Slots{Cs.E.a(x), Cs.E.c(x)}, Ss.Slot.cell(Rt.L(2n))), j), +ne: {Nat.is_eq(j, 3n) == False{} : Bool}) -> Looked(x, root, h, o, new, old, ss, q, ls):
  (Nt.Wd.none{}, (Inr{(R.test.of(o, Hp.Regs.at(Cs.E.r(x), h), Cs.E.g(x), ls, Nt.Test.eq{}, Ss.Slot.state(Ss.Slots{Cs.E.a(x), Cs.E.c(x)}, Ss.Slot.cell(Rt.L(2n))), Rt.N(3n), j, 3n, False{}, hs, {==}, (%Equal.sym(Bool, Nat.is_eq(j, 3n), False{}, ne) : {Some{_} == Some{False{}} : Maybe<&2, Bool>}; {==})),
    (Nt.Wd.none{}, ({==}, {==})))}, Inl{{==}}))

def look.by(s: T.Slot(), +t: Ts.X(), +x: Cs.Env, +fine: Cs.Env.fine(x), +root: U32, +h: Nat, +o: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +q: Nat, +ls: T.Mem(), +e2: {Nt.State.exp(Sl2.St(x, h, o), Rt.L(2n), ls) == Some{Fs.Wd.u32(root)} : Maybe<&2, Nt.Wd>}, +tb: T.Table(xs, o, Cs.E.a(x), Cs.E.c(x)),
  +es: {T.At(xs, Nu.Cell(root)) == s : T.Slot()}, +et: {H.Seens.at(ss, Nu.Cell(root)) == t : Ts.X()}, +hs: R.Num(o, Hp.Regs.at(Cs.E.r(x), h), Cs.E.g(x), ls, Ss.Slot.state(Ss.Slots{Cs.E.a(x), Cs.E.c(x)}, Ss.Slot.cell(Rt.L(2n))), T.Slot.state(s)), d: H.Seen.held(t, s, o, new, old)) -> Looked(x, root, h, o, new, old, ss, q, ls):
  match s t es hs d:
    case None{} t _ hs _: look.no(x, root, h, o, new, old, ss, q, ls, 0n, hs, {==})
    case Some{T.Full{0n, _}} t _ hs _: look.no(x, root, h, o, new, old, ss, q, ls, 1n, hs, {==})
    case Some{T.Full{1n, _}} t _ hs _: look.no(x, root, h, o, new, old, ss, q, ls, 2n, hs, {==})
    case Some{T.Full{3n+(+j), _}} t _ hs _: look.no(x, root, h, o, new, old, ss, q, ls, 4n+j, hs, {==})
    case Some{T.Full{2n, +w}} None{} _ _ e: Empty.absurd(Looked(x, root, h, o, new, old, ss, q, ls), e)
    case Some{T.Full{2n, +w}} Some{H.Seen{+n, +v}} +es +hs Tuple{+en, Tuple{+good, +hold}}:
      +i = Ss.Slot.cell(Rt.L(2n))
      +r = {Hp.Regs.at(Cs.E.r(x), h) : Gc.Regs}
      (w, (Inl{(R.test.of(o, r, Cs.E.g(x), ls, Nt.Test.eq{}, Ss.Slot.state(Ss.Slots{Cs.E.a(x), Cs.E.c(x)}, i), Rt.N(3n), 3n, 3n, True{}, hs, {==}, {==}),
          (w, (R.value.exp(xs, o, r, Cs.E.g(x), Cs.E.a(x), Cs.E.c(x), Cs.E.end(x), Cs.fine.place(x, fine), ls, i, Nu.Cell(root), tb, Nu.cell.exp(o, r, Cs.E.g(x), ls, Rt.L(2n), root, e2), 2n, w, es), {==})))},
        Inr{(v, ((%Equal.sym(Nat, 2n, n, en) : {H.Seens.at(ss, Nu.Cell(root)) == Some{H.Seen{_, v}} : Ts.X()}; et), (good, hold)))}))

def look(+x: Cs.Env, +fine: Cs.Env.fine(x), +root: U32, +h: Nat, +o: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +q: Nat, +ls: T.Mem(), +e2: {Nt.State.exp(Sl2.St(x, h, o), Rt.L(2n), ls) == Some{Fs.Wd.u32(root)} : Maybe<&2, Nt.Wd>}, +ok: Cs.Mem.ok(x, o, new, old, ss, xs)) -> Looked(x, root, h, o, new, old, ss, q, ls):
  +tb = Sl2.slots.used(x, o, new, old, ss, xs, ok)
  +r = {Hp.Regs.at(Cs.E.r(x), h) : Gc.Regs}
  look.by(T.At(xs, Nu.Cell(root)), H.Seens.at(ss, Nu.Cell(root)), x, fine, root, h, o, new, old, ss, xs, q, ls, e2, tb, {==}, {==},
    R.state.exp(xs, o, r, Cs.E.g(x), Cs.E.a(x), Cs.E.c(x), Cs.E.end(x), Cs.fine.place(x, fine), ls, Ss.Slot.cell(Rt.L(2n)), Nu.Cell(root), tb, Nu.cell.exp(o, r, Cs.E.g(x), ls, Rt.L(2n), root, e2)), Ts.held.at(ss, xs, Nu.Cell(root), o, new, old, slots.held(x, o, new, old, ss, xs, ok)))

def end.of(+x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Linked(x), +t: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +up: Gc.Le(Gc.Regs.hp(Cs.E.r(x)), t), +live: Cs.Live(x, t, new, old), +ev: Hd.Evens(Cs.E.k(x), Cs.E.ss0(x), ss), +got: Pr.Blocks(), +seen: H.Got.seen(got, Cs.E.cs(x), ss), +p: Nat, +left: Nat, +room: Gc.Le(Nat.add(left, t), Bk.Lim(x)), +root: U32, +q: Nat,
  +ok: Cs.Mem.ok(x, Nt.Wds.set(m, 24n, Nt.Wd.num{p}), new, old, ss, xs), l: Looked(x, root, t, Nt.Wds.set(m, 24n, Nt.Wd.num{p}), new, old, ss, q, Last(x, Nt.Wd.num{p}, root))) -> Handled(x, got, root, p, left, Sl2.Run(x, 1n+q, p, root, 0n, t, m)):
  match l:
    case Tuple{+w, Tuple{+d, +rooted}}:
      +a = {Nt.Wd.num{p} : Nt.Wd}
      +o = {Nt.Wds.set(m, 24n, a) : T.Mem()}
      +r = {Hp.Regs.at(Cs.E.r(x), t) : Gc.Regs}
      (t, (o, (ss, (xs, (new, (old, (w, (Do.fun.run(Cm.Fun.handle(Sl2.Ways(x)), q, Last(x, a, root), Sl2.St(x, t, m), Cs.E.fs(x), Nt.Res.ret{w, Sl2.St(x, t, o)}, linked.handle(x, lk), {==},
          Inl{({==}, (24n, (a, (Sl2.St(x, t, o), ({==}, ({==}, (O.store(m, r, Cs.E.g(x), Cs.E.end(x), 24n, a, ends.pages(x, fine), K.le.trans(25n, 32n, Cs.E.end(x), {==}, ends.low(x, fine)), {==}), d)))))))}),
        (((up, live), (ev, ok)), (seen, (room, (Me.get.same(m, 24n, a), rooted))))))))))))

def end(+x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Linked(x), +t: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +inv: Cs.Inv(x, Cs.Now{t, m, new, old, ss, xs}), +got: Pr.Blocks(), +seen: H.Got.seen(got, Cs.E.cs(x), ss), +p: Nat, +left: Nat, +room: Gc.Le(Nat.add(left, t), Bk.Lim(x)), +root: U32, +q: Nat) -> Handled(x, got, root, p, left, Sl2.Run(x, 1n+q, p, root, 0n, t, m)):
  +up = Sl2.inv.up(x, t, m, new, old, ss, xs, inv)
  +live = Sl2.inv.live(x, t, m, new, old, ss, xs, inv)
  +ok = {Cs.mem.one(x, fine, t, up, m, new, old, ss, xs, live, 24n, Nt.Wd.num{p}, Cs.low.free(x, t, 24n, {==}, {==}, {==}), Sl2.inv.mem(x, t, m, new, old, ss, xs, inv)) : Cs.Mem.ok(x, Nt.Wds.set(m, 24n, Nt.Wd.num{p}), new, old, ss, xs)}
  end.of(x, fine, lk, t, m, new, old, ss, xs, up, live, Sl2.inv.evens(x, t, m, new, old, ss, xs, inv), got, seen, p, left, room, root, q, ok, look(x, fine, root, t, Nt.Wds.set(m, 24n, Nt.Wd.num{p}), new, old, ss, xs, q, Last(x, Nt.Wd.num{p}, root), {==}, ok))

# All slices
# ----------

# the bytes up to the end of the slices
def Pres(ss: Sr.Slices(), +pre: Fs.Bytes()) -> Fs.Bytes():
  match ss:
    case Nil{}: pre
    case Con{Pr.Slice{cell, +kids, +body}, rest}: Pres(rest, Pre(pre, cell, kids, body))

def Count(ss: Sr.Slices()) -> Nat:
  List.length(&2, Pr.Slice<Fs.Bytes()>, ss)

def goes.handled(+x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Linked(x), +got: Pr.Blocks(), +root: U32, +got2: Pr.Blocks(), +p: Nat, +p2: Nat, +left: Nat, +left2: Nat, +n: Nat, +t: Nat, +m: T.Mem(), +p0: Nat, +q: Nat,
  more: @+h: Nat -> @+o: T.Mem() -> @+ss: H.Seens() -> @+xs: T.Slots() -> @+new: Cs.Spots() -> @+old: Cs.Spots() -> @+inv: Cs.Inv(x, Cs.Now{h, o, new, old, ss, xs}) -> @+seen: H.Got.seen(got, Cs.E.cs(x), ss) -> @+room: Gc.Le(Nat.add(left, h), Bk.Lim(x)) -> Handled(x, got2, root, p2, left2, Sl2.Run(x, q, p, root, n, h, o)),
  g: Bk.Goes(x, Body(x), q, Start(x, Nt.Wd.num{p0}, root, n), Sl2.St(x, t, m), got, p, root, n, left)) -> Handled(x, got2, root, p2, left2, Sl2.Run(x, 1n+q, p0, root, 1n+n, t, m)):
  match g:
    case Tuple{+h, Tuple{+o, Tuple{+ss, Tuple{+xs, Tuple{+new, Tuple{+old, Tuple{+inv, Tuple{+seen, Tuple{+room, +d}}}}}}}}}:
      +z = {Sl2.Run(x, q, p, root, n, h, o) : Nt.Res}
      %Equal.sym(Nt.Res, Sl2.Run(x, 1n+q, p0, root, 1n+n, t, m), z, Do.fun.run(Cm.Fun.handle(Sl2.Ways(x)), q, Start(x, Nt.Wd.num{p0}, root, n), Sl2.St(x, t, m), Cs.E.fs(x), z, linked.handle(x, lk), {==}, Inr{({==}, d)})) : Handled(x, got2, root, p2, left2, _)
      more(h, o, ss, xs, new, old, inv, seen, room)

def steps.more(+x: Cs.Env, +n: Nat, +u: Nat, +h: Bk.Enough(x, u)) -> Bk.Enough(x, Nat.add(n, u)):
  K.le.trans(Nat.add(Nat.mul(2n, By.len(Cs.E.all(x))), Nat.add(40n, Cs.E.c(x))), u, Nat.add(n, u), h, L.le.up(n, u))

def at.slice(+x: Cs.Env, +pre: Fs.Bytes(), +cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes(), +zs: Fs.Bytes(), +at: At(x, pre, cell, Row1(kids, body, zs))) -> {Cs.E.all(x) == Fs.Plus(Pre(pre, cell, kids, body), zs) : Fs.Bytes()}:
  +c = Sr.Count(Ev.len(kids))
  +lb = Sr.Count(By.len(body))
  +pre2 = Pre2(pre, cell, kids)
  +at2 = {at.next(x, Fs.Plus(pre, Fs.Field(cell)), c, Rb.Names(kids, Row3(body, zs)), at.next(x, pre, cell, Row1(kids, body, zs), at)) : {Cs.E.all(x) == Fs.Plus(pre2, Rb.Names(kids, Row3(body, zs))) : Fs.Bytes()}}
  +at4 = {at.next(x, Rb.End(kids, pre2), lb, Fs.Plus(body, zs), at.names(x, pre2, kids, Row3(body, zs), at2)) : {Cs.E.all(x) == Fs.Plus(Pre4(pre, cell, kids, body), Fs.Plus(body, zs)) : Fs.Bytes()}}
  Equal.trans(Fs.Bytes(), Cs.E.all(x), Fs.Plus(Pre4(pre, cell, kids, body), Fs.Plus(body, zs)), Fs.Plus(Pre(pre, cell, kids, body), zs), at4, Equal.sym(Fs.Bytes(), Fs.Plus(Pre(pre, cell, kids, body), zs), Fs.Plus(Pre4(pre, cell, kids, body), Fs.Plus(body, zs)), Rb.plus.plus(Pre4(pre, cell, kids, body), body, zs)))

# there are fewer slices than bytes
def count.le(+x: Cs.Env, +pre: Fs.Bytes(), +cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes(), +rest: Sr.Slices(), +tail: Fs.Bytes(), +at: At(x, pre, cell, Row1(kids, body, Sr.Slices.row(rest, tail)))) -> Gc.Le(Count(rest), By.len(Cs.E.all(x))):
  +zs = Sr.Slices.row(rest, tail)
  +y0 = Rb.Name(cell, Row1(kids, body, zs))
  K.le.trans(Count(rest), By.len(zs), By.len(Cs.E.all(x)), K.le.trans(Count(rest), Nat.add(Count(rest), By.len(tail)), By.len(zs), K.le.add(Count(rest), By.len(tail)), Sr.slices.le(rest, tail)),
    K.le.trans(By.len(zs), By.len(y0), By.len(Cs.E.all(x)), L.lin([Ev.len(kids), By.len(body), By.len(zs), By.len(y0)], L.V{2n}, L.V{3n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}}, L.V{3n}}], (slice.long(cell, kids, body, zs), Unit{}), {==}), rest.le(x, pre, y0, at)))

# one slice, and then the others
def slices.next(+x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Linked(x), +t: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +sn: H.Seens(), +xs: T.Slots(), +inv: Cs.Inv(x, Cs.Now{t, m, new, old, sn, xs}), +got: Pr.Blocks(), +seen: H.Got.seen(got, Cs.E.cs(x), sn), +got2: Pr.Blocks(),
  +cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes(), +rest: Sr.Slices(), +pre: Fs.Bytes(), +tail: Fs.Bytes(), +at: At(x, pre, cell, Row1(kids, body, Sr.Slices.row(rest, tail))), +room: Gc.Le(Nat.add(By.len(Rb.Name(cell, Row1(kids, body, Sr.Slices.row(rest, tail)))), t), Bk.Lim(x)), +root: U32, +u: Nat, +steps: Bk.Enough(x, u),
  r: Reads(Rd.Names(x), got, cell, kids, body, rest, got2),
  more: @+h: Nat -> @+o: T.Mem() -> @+ss1: H.Seens() -> @+xs1: T.Slots() -> @+new1: Cs.Spots() -> @+old1: Cs.Spots() -> @+inv1: Cs.Inv(x, Cs.Now{h, o, new1, old1, ss1, xs1}) -> @+got1: Pr.Blocks() -> @+seen1: H.Got.seen(got1, Cs.E.cs(x), ss1) -> @+e1: {Pr.Slices.read(rest, Rd.Names(x), Some{got1}) == Some{got2} : Maybe<&2, Pr.Blocks()>} ->
    @+at1: {Cs.E.all(x) == Fs.Plus(Pre(pre, cell, kids, body), Sr.Slices.row(rest, tail)) : Fs.Bytes()} -> @+room1: Gc.Le(Nat.add(By.len(Sr.Slices.row(rest, tail)), h), Bk.Lim(x)) ->
    Handled(x, got2, root, By.len(Pres(rest, Pre(pre, cell, kids, body))), By.len(tail), Sl2.Run(x, 1n+Nat.add(Count(rest), u), By.len(Pre(pre, cell, kids, body)), root, Count(rest), h, o))) ->
  Handled(x, got2, root, By.len(Pres(rest, Pre(pre, cell, kids, body))), By.len(tail), Sl2.Run(x, 2n+Nat.add(Count(rest), u), By.len(pre), root, 1n+Count(rest), t, m)):
  match r:
    case Tuple{+vs, Tuple{+i, Tuple{+vals, Tuple{+means, +e1}}}}:
      +zs = Sr.Slices.row(rest, tail)
      +q = {1n+Nat.add(Count(rest), u) : Nat}
      +n = Count(rest)
      goes.handled(x, fine, lk, Pr.Table.put(~B.Item, got, cell, i), root, got2, By.len(Pre(pre, cell, kids, body)), By.len(Pres(rest, Pre(pre, cell, kids, body))), By.len(zs), By.len(tail), n, t, m, By.len(pre), q,
        +h => +o => +ss1 => +xs1 => +new1 => +old1 => +inv1 => +seen1 => +room1 => more(h, o, ss1, xs1, new1, old1, inv1, Pr.Table.put(~B.Item, got, cell, i), seen1, e1, at.slice(x, pre, cell, kids, body, zs, at), room1),
        slice.body(x, fine, lk, t, m, new, old, sn, xs, inv, got, seen, cell, kids, body, zs, i, vs, vals, means, pre, at, room, root, n, Bk.short(x, fine, n, count.le(x, pre, cell, kids, body, rest, tail, at)), q, steps.more(x, 1n+Count(rest), u, steps)))

# FACT: a handle reads its slices as the law does, and gives what the slot of the root has. tail: the bytes of the row after them. After it the row
# has as many steps left as the slices need, less one for each
def handle.run(ss: Sr.Slices(), +x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Linked(x), +t: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +sn: H.Seens(), +xs: T.Slots(), +inv: Cs.Inv(x, Cs.Now{t, m, new, old, sn, xs}), +got: Pr.Blocks(), +seen: H.Got.seen(got, Cs.E.cs(x), sn), +got2: Pr.Blocks(), +says: {Pr.Slices.read(ss, Rd.Names(x), Some{got}) == Some{got2} : Maybe<&2, Pr.Blocks()>},
  +pre: Fs.Bytes(), +tail: Fs.Bytes(), +at: {Cs.E.all(x) == Fs.Plus(pre, Sr.Slices.row(ss, tail)) : Fs.Bytes()}, +room: Gc.Le(Nat.add(By.len(Sr.Slices.row(ss, tail)), t), Bk.Lim(x)), +root: U32, +u: Nat, +steps: Bk.Enough(x, u)) ->
  Handled(x, got2, root, By.len(Pres(ss, pre)), By.len(tail), Sl2.Run(x, 1n+Nat.add(Count(ss), u), By.len(pre), root, Count(ss), t, m)):
  match ss says at room:
    case Nil{} +e _ +room:
      %K.some.inj(Pr.Blocks(), got, got2, e) : Handled(x, _, root, By.len(pre), By.len(tail), Sl2.Run(x, 1n+u, By.len(pre), root, 0n, t, m))
      end(x, fine, lk, t, m, new, old, sn, xs, inv, got, seen, By.len(pre), By.len(tail), room, root, u)
    case Con{Pr.Slice{+cell, +kids, +body}, +rest} +e +at +room: slices.next(x, fine, lk, t, m, new, old, sn, xs, inv, got, seen, got2, cell, kids, body, rest, pre, tail, at, room, root, u, steps, reads(Rd.Names(x), got, cell, kids, body, rest, got2, e),
      +h => +o => +ss1 => +xs1 => +new1 => +old1 => +inv1 => +got1 => +seen1 => +e1 => +at1 => +room1 => handle.run(rest, x, fine, lk, h, o, new1, old1, ss1, xs1, inv1, got1, seen1, got2, e1, Pre(pre, cell, kids, body), tail, at1, room1, root, u, steps))
