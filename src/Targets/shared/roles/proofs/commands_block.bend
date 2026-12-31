# roles: the block of a slice goes to its slot
# ============================================
#
# The part of Fun.handle after the children of a slice: the block is read, and its cell gets the value.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Pr
import ../block.bend as Bl
import ../commands.bend as Cm
import ../slots.bend as Ss
import ./field_spec.bend as Fs
import ./block_spec.bend as S
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_number.bend as Nu
import ./says_row.bend as Sr
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./read_good.bend as Gd
import ./read_words.bend as Rw
import ./commands_held.bend as Hd
import ./read_step.bend as Sp
import ./commands_evict.bend as Ev
import ./commands_state.bend as Cs
import ./commands_read.bend as Rd
import ./commands_slot.bend as Sl2

# Where a part of the code comes to
# ---------------------------------

def Lim(+x: Cs.Env) -> Nat:
  Hp.Regs.lim(Cs.E.r(x))

# the code d comes to the next slice, which is at the place p. left: how many bytes of the row are left there; there is a word for each
def Goes(+x: Cs.Env, +d: Nt.Ins, +q: Nat, +ls: T.Mem(), +s: Nt.State, +got: Pr.Blocks(), +p: Nat, +root: U32, +n: Nat, +left: Nat) -> Data:
  Hp.Ex(Nat, h => Hp.Ex(T.Mem(), o => Hp.Ex(H.Seens(), ss => Hp.Ex(T.Slots(), xs => Hp.Ex(Cs.Spots(), new => Hp.Ex(Cs.Spots(), old => Gc.And(Cs.Inv(x, Cs.Now{h, o, new, old, ss, xs}),
    Gc.And(H.Got.seen(got, Cs.E.cs(x), ss), Gc.And(Gc.Le(Nat.add(left, h), Lim(x)), Do.Does(d, q, ls, s, Cs.E.fs(x), Sl2.Run(x, q, p, root, n, h, o)))))))))))

def goes.map(+x: Cs.Env, +d: Nt.Ins, +ls: T.Mem(), +s: Nt.State, +d2: Nt.Ins, +ls2: T.Mem(), +s2: Nt.State, +q: Nat, +got: Pr.Blocks(), +p: Nat, +root: U32, +n: Nat, +left: Nat,
  f: @+z: Nt.Res -> Do.Does(d2, q, ls2, s2, Cs.E.fs(x), z) -> Do.Does(d, q, ls, s, Cs.E.fs(x), z), g: Goes(x, d2, q, ls2, s2, got, p, root, n, left)) -> Goes(x, d, q, ls, s, got, p, root, n, left):
  match g:
    case Tuple{+h, Tuple{+o, Tuple{+ss, Tuple{+xs, Tuple{+new, Tuple{+old, Tuple{inv, Tuple{seen, Tuple{le, k}}}}}}}}}:
      (h, (o, (ss, (xs, (new, (old, (inv, (seen, (le, f(Sl2.Run(x, q, p, root, n, h, o), k))))))))))

def goes.ends(+x: Cs.Env, +d: Nt.Ins, +q: Nat, +ls: T.Mem(), +h: Nat, +m: T.Mem(), +got: Pr.Blocks(), +p: Nat, +root: U32, +n: Nat, +left: Nat, le: Gc.Le(Nat.add(left, h), Lim(x)), g: Sl2.Ends(x, d, q, ls, h, m, got, p, root, n)) -> Goes(x, d, q, ls, Sl2.St(x, h, m), got, p, root, n, left):
  match g:
    case Tuple{+o, Tuple{+ss, Tuple{+xs, Tuple{+new, Tuple{+old, Tuple{inv, Tuple{seen, k}}}}}}}:
      (h, (o, (ss, (xs, (new, (old, (inv, (seen, (le, k)))))))))

# Numbers
# -------

def short(+x: Cs.Env, +fine: Cs.Env.fine(x), +n: Nat, +le: Gc.Le(n, By.len(Cs.E.all(x)))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  Ft.fits.of(n, Sr.short.le(n, Cs.E.all(x), le, Sr.room.short(Cs.E.all(x), Cs.E.e(x), Cs.E.end(x), Cs.E.g(x), Cs.fine.room(x, fine))))

def room.cap(+bs: Fs.Bytes(), +a: Nat, +end: Nat, +g: Hp.Eng, h: Fs.Room(bs, a, end, g)) -> Ft.Cap(Gc.Pages.most(), end):
  (_, (c, _)) = h
  c

def room.pages(+bs: Fs.Bytes(), +a: Nat, +end: Nat, +g: Hp.Eng, h: Fs.Room(bs, a, end, g)) -> {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}:
  (c, _) = h
  c

def lim.most(+y: Rt.Layout, r: Gc.Regs) -> Gc.Le(Hp.Regs.lim(r), Hp.Regs.most(y, r)):
  L.le.up(Rt.Layout.spare(y), Hp.Regs.lim(r))

def hp.exp(+m: T.Mem(), r: Gc.Regs, +h: Nat, +g: Hp.Eng, +ls: T.Mem()) -> {Nt.State.exp(R.St(m, Hp.Regs.at(r, h), g), Rt.Reg(Nt.Reg.hp()), ls) == Some{Nt.Wd.adr{h}} : Maybe<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def words.le(n: Nat) -> Gc.Le(Nt.Byte.words(n), n):
  match n:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n+(+p): K.le.trans(1n+Nt.Byte.words(p), 1n+p, 8n+p, words.le(p), L.le.up(7n, 1n+p))

def words.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, +k: Nat, +f: {Nt.Nat.fits(Nt.Byte.words(k)) == True{} : Bool}, +h: R.Num(m, r, g, ls, e, k)) -> R.Num(m, r, g, ls, Rt.Op1(Nt.Op.words{}, e), Nt.Byte.words(k)):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), e, ls), Some{Nt.Wd.num{k}}, h) : {Nt.Exp.op.run(Nt.Op.words{}, _, Some{Nt.Wd.none{}}) == Some{Nt.Wd.num{Nt.Byte.words(k)}} : Maybe<&2, Nt.Wd>}
  O.fit.yes(Nt.Wd.num{Nt.Byte.words(k)}, Nt.Nat.fits(Nt.Byte.words(k)), f)

# n words past Reg.hp
def past.exp(+m: T.Mem(), +r: Gc.Regs, +h: Nat, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, +n: Nat, +f: {Nt.Nat.fits(Nat.add(n, h)) == True{} : Bool}, +he: R.Num(m, Hp.Regs.at(r, h), g, ls, e, n)) ->
  {Nt.State.exp(R.St(m, Hp.Regs.at(r, h), g), Rt.Plus(Rt.Reg(Nt.Reg.hp()), e), ls) == Some{Nt.Wd.adr{Nat.add(n, h)}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, Hp.Regs.at(r, h), g), Rt.Reg(Nt.Reg.hp()), ls), Some{Nt.Wd.adr{h}}, hp.exp(m, r, h, g, ls)) : {Nt.Exp.op.run(Nt.Op.plus{}, _, Nt.State.exp(R.St(m, Hp.Regs.at(r, h), g), e, ls)) == Some{Nt.Wd.adr{Nat.add(n, h)}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, Hp.Regs.at(r, h), g), e, ls), Some{Nt.Wd.num{n}}, he) : {Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{h}}, _) == Some{Nt.Wd.adr{Nat.add(n, h)}} : Maybe<&2, Nt.Wd>}
  O.plus(h, n, f)

def count.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, +v: U32, +n: Nat, +ev: {U32.to_nat(v) == n : Nat}, +he: {Nt.State.exp(R.St(m, r, g), e, ls) == Some{Fs.Wd.u32(v)} : Maybe<&2, Nt.Wd>}) -> R.Num(m, r, g, ls, Rt.Op1(Nt.Op.num{}, e), n):
  %ev : R.Num(m, r, g, ls, Rt.Op1(Nt.Op.num{}, e), _)
  Nu.num.exp(m, r, g, ls, e, v, he)

# The cell of a slice
# -------------------

def cell.in(+k: U32, +c: Nat, +ec: {c == U32.to_nat(Ss.Slots.count()) : Nat}, +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room())) -> Gc.Le(1n+Nu.Cell(k), c):
  +low = {Ts.low.is(Nat.is_lt(U32.to_nat(k), Nu.Room()), U32.to_nat(k), {==}, lt) : {Nu.Low(k) == U32.to_nat(k) : Nat}}
  %Equal.sym(Nat, c, Nat.mul(2n, Nu.Room()), Equal.trans(Nat, c, U32.to_nat(Ss.Slots.count()), Nat.mul(2n, Nu.Room()), ec, Nu.count.is())) : Gc.Le(1n+Nu.Cell(k), _)
  %Equal.sym(Nat, Nu.Low(k), U32.to_nat(k), low) : Gc.Le(2n+Nat.mul(2n, _), Nat.mul(2n, Nu.Room()))
  L.lin([U32.to_nat(k), Nu.Room()], L.P{L.C{2n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (lt, (lt, Unit{})), {==})

def cell.out(+k: U32, +c: Nat, +ec: {c == U32.to_nat(Ss.Slots.count()) : Nat}, +le: Gc.Le(Nu.Room(), U32.to_nat(k))) -> Gc.Le(c, Nu.Cell(k)):
  %Equal.sym(Nat, c, U32.to_nat(Ss.Slots.count()), ec) : Gc.Le(_, Nu.Cell(k))
  L.snd(Gc.Le(U32.to_nat(Ss.Slots.count()), Nu.Ticket(k)), Gc.Le(U32.to_nat(Ss.Slots.count()), Nu.Cell(k)), Nu.past(k, le))

def found.if(b: Bool, +x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Sl2.Slots.linked(x), +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +inv: Cs.Inv(x, Cs.Now{h, m, new, old, ss, xs}), +got: Pr.Blocks(), +seen: H.Got.seen(got, Cs.E.cs(x), ss), +i: B.Item,
  +w1: Nt.Wd, +root: U32, +n: Nat, +k: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +w9: Nt.Wd, +p: Nat, +more: T.Mem(), +f: {Nt.Nat.fits(n) == True{} : Bool}, +q: Nat, +steps: Gc.Le(2n+Cs.E.c(x), q), +v: Fl.Val, +w: Nt.Wd, +made: H.Item.made(i, Cs.E.cs(x), v), +good: {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, +hold: Ah.Holds(Re.Tree.of(v), m, new, old, w),
  +w0: Nt.Wd, +ev: {Nt.State.exp(Sl2.St(x, h, m), Rt.Op1(Nt.Op.share{}, Rt.L(11n)), Sl2.Ls(x, w1, root, n, k, w5, w6, w7, w8, w9, p, Con{w0, more})) == Some{w} : Maybe<&2, Nt.Wd>}, +e: {Nat.is_lt(U32.to_nat(k), Nu.Room()) == b : Bool}) ->
  Sl2.Ends(x, Sl2.Found(x), q, Sl2.Ls(x, w1, root, n, k, w5, w6, w7, w8, w9, p, Con{w0, more}), h, m, Pr.Table.put(~B.Item, got, k, i), p, root, n):
  match b:
    case True{}:
      +lt = {K.lt.le(U32.to_nat(k), Nu.Room(), e) : Gc.Le(1n+U32.to_nat(k), Nu.Room())}
      Sl2.found.in(x, fine, lk, h, m, new, old, ss, xs, inv, got, seen, i, w1, root, n, k, w5, w6, w7, w8, w9, p, more, f, q, steps, v, w, made, good, hold, lt, cell.in(k, Cs.E.c(x), Cs.fine.count(x, fine), lt), w0, ev, Sl2.far.of(Nat.is_lt(Nu.Cell(k), T.Len(xs)), T.Len(xs), Nu.Cell(k), {==}))
    case False{}:
      Sl2.found.out(x, fine, lk, h, m, new, old, ss, xs, inv, got, seen, i, w1, root, n, k, w5, w6, w7, w8, w9, p, more, f, q, K.le.trans(1n, 2n+Cs.E.c(x), q, K.le.of_zero(1n+Cs.E.c(x)), steps), w, cell.out(k, Cs.E.c(x), Cs.fine.count(x, fine), K.lt.not(U32.to_nat(k), Nu.Room(), e)), w0, ev)

# The word that the reader gave
# -----------------------------

def Asks(+x: Cs.Env) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(11n), Sl2.Lost(x), Sl2.Found(x))

def shared.exp(+z: Gc.Tree, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +w: Nt.Wd, h: Rw.Shared(z, m, new, old, w)) -> Gc.And(Rw.Shares(w), Ah.Holds(z, m, new, old, Nt.Wd.with_u(w, False{}))):
  h

# after the reader: w is none, or it holds the value of the item
def asked(+x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Sl2.Slots.linked(x), +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +inv: Cs.Inv(x, Cs.Now{h, m, new, old, ss, xs}), +got: Pr.Blocks(), +seen: H.Got.seen(got, Cs.E.cs(x), ss), +i: B.Item,
  +w1: Nt.Wd, +root: U32, +n: Nat, +k: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +w9: Nt.Wd, +p: Nat, +f: {Nt.Nat.fits(n) == True{} : Bool}, +q: Nat, +steps: Gc.Le(2n+Cs.E.c(x), q), +w: Nt.Wd, a: Gc.Alt({w == Nt.Wd.none{} : Nt.Wd}, Sl2.Valued(i, x, m, new, old, w)), +left: Nat, +le: Gc.Le(Nat.add(left, h), Lim(x))) ->
  Goes(x, Asks(x), q, Sl2.Ls(x, w1, root, n, k, w5, w6, w7, w8, w9, p, [w]), Sl2.St(x, h, m), Pr.Table.put(~B.Item, got, k, i), p, root, n, left):
  match a:
    case Inl{+e}:
      +ls = {Sl2.Ls(x, w1, root, n, k, w5, w6, w7, w8, w9, p, [w]) : T.Mem()}
      goes.map(x, Asks(x), ls, Sl2.St(x, h, m), Sl2.Lost(x), ls, Sl2.St(x, h, m), q, Pr.Table.put(~B.Item, got, k, i), p, root, n, left,
        +z => d => Inl{((%Equal.sym(Nt.Wd, w, Nt.Wd.none{}, e) : {Nt.Test.run(Nt.Test.none{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}), d)},
        goes.ends(x, Sl2.Lost(x), q, ls, h, m, Pr.Table.put(~B.Item, got, k, i), p, root, n, left, le, Sl2.lost(x, fine, lk, h, m, new, old, ss, xs, inv, got, seen, i, w1, root, n, k, w5, w6, w7, w8, w9, p, [w], f, q, steps)))
    case Inr{Tuple{+v, Tuple{+made, Tuple{+good, +hold}}}}:
      +ls = {Sl2.Ls(x, w1, root, n, k, w5, w6, w7, w8, w9, p, [w]) : T.Mem()}
      +sh = Rw.share(v, Cs.E.y(x), Cs.fine.layout(x, fine), Cs.E.l(x), Cs.E.max(x), m, Hp.Regs.at(Cs.E.r(x), h), Cs.E.g(x), new, old, Sl2.inv.live(x, h, m, new, old, ss, xs, inv), w, good, hold)
      +s1 = {L.fst(Rw.Shares(w), Ah.Holds(Re.Tree.of(v), m, new, old, Nt.Wd.with_u(w, False{})), sh) : Rw.Shares(w)}
      +s2 = {L.snd(Rw.Shares(w), Ah.Holds(Re.Tree.of(v), m, new, old, Nt.Wd.with_u(w, False{})), sh) : Ah.Holds(Re.Tree.of(v), m, new, old, Nt.Wd.with_u(w, False{}))}
      goes.map(x, Asks(x), ls, Sl2.St(x, h, m), Sl2.Found(x), ls, Sl2.St(x, h, m), q, Pr.Table.put(~B.Item, got, k, i), p, root, n, left, +z => d => Inr{(Sl2.something(w, s1), d)},
        goes.ends(x, Sl2.Found(x), q, ls, h, m, Pr.Table.put(~B.Item, got, k, i), p, root, n, left, le,
          found.if(Nat.is_lt(U32.to_nat(k), Nu.Room()), x, fine, lk, h, m, new, old, ss, xs, inv, got, seen, i, w1, root, n, k, w5, w6, w7, w8, w9, p, Nil{}, f, q, steps, v, Nt.Wd.with_u(w, False{}), made, good, s2, w, s1, {==})))

# The block
# ---------

# the children stay when a word before them changes
def kids.move(kids: B.Vals(), +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +b: Nat, +w: Nt.Wd, +t: Nat, +lt: Gc.Le(1n+b, t), +k: Ah.Keeps(m, new, old, Nt.Wds.set(m, b, w), new, old), h: S.Kids.at(kids, m, new, old, t)) -> S.Kids.at(kids, Nt.Wds.set(m, b, w), new, old, t):
  match kids h:
    case Nil{} _: Unit{}
    case Con{+v, +rest} Tuple{+h, g}:
      +o = {Nt.Wds.set(m, b, w) : T.Mem()}
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(o, t), Nt.Mem.get(m, t), Me.get.other(m, b, t, w, Me.ne.lt(b, t, lt))) : Ah.Holds(Re.Tree.of(v), o, new, old, _); Ah.keep(Re.Tree.of(v), m, new, old, o, new, old, k, Nt.Mem.get(m, t), h)),
        kids.move(rest, m, new, old, b, w, 1n+t, K.le.trans(1n+b, t, 1n+t, lt, L.le.up(1n, t)), k, g))

def TD(+x: Cs.Env) -> Nt.Ins:
  Nt.Ins.store{Rt.A(Bl.Kids.at()), 0n, Rt.L(6n), Nt.Ins.call{Bl.Code.read(Cs.E.bl(x)), [Rt.L(0n), Rt.L(9n), Rt.L(10n), Rt.Plus(Rt.Reg(Nt.Reg.hp()), Rt.Op1(Nt.Op.words{}, Rt.Op1(Nt.Op.num{}, Rt.L(8n))))], Asks(x)}}

def TC(+x: Cs.Env) -> Nt.Ins:
  Nt.Ins.let{Cm.Exp.next(), Nt.Ins.let{Nt.Exp.op{Nt.Op.add{}, Rt.L(9n), Rt.Op1(Nt.Op.num{}, Rt.L(8n))}, Rt.If1(Nt.Test.none{}, Rt.L(7n), Sl2.Lost(x), TD(x))}}

def read.args(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +a: Nt.Wd, +b: Nt.Wd, +c: Nt.Wd, +d: Nt.Wd, +e: Nt.Exp, +e0: {Nt.State.exp(R.St(m, r, g), Rt.L(0n), ls) == Some{a} : Maybe<&2, Nt.Wd>}, +e1: {Nt.State.exp(R.St(m, r, g), Rt.L(9n), ls) == Some{b} : Maybe<&2, Nt.Wd>},
  +e2: {Nt.State.exp(R.St(m, r, g), Rt.L(10n), ls) == Some{c} : Maybe<&2, Nt.Wd>}, +e3: {Nt.State.exp(R.St(m, r, g), e, ls) == Some{d} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exps(R.St(m, r, g), [Rt.L(0n), Rt.L(9n), Rt.L(10n), e], ls) == Some{[a, b, c, d]} : Maybe<&2, T.Mem()>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Rt.L(0n), ls), Some{a}, e0) : {Nt.Wds.cons(_, Nt.Wds.cons(Nt.State.exp(R.St(m, r, g), Rt.L(9n), ls), Nt.Wds.cons(Nt.State.exp(R.St(m, r, g), Rt.L(10n), ls), Nt.Wds.cons(Nt.State.exp(R.St(m, r, g), e, ls), Some{Nil{}})))) == Some{[a, b, c, d]} : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Rt.L(9n), ls), Some{b}, e1) : {Nt.Wds.cons(Some{a}, Nt.Wds.cons(_, Nt.Wds.cons(Nt.State.exp(R.St(m, r, g), Rt.L(10n), ls), Nt.Wds.cons(Nt.State.exp(R.St(m, r, g), e, ls), Some{Nil{}})))) == Some{[a, b, c, d]} : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Rt.L(10n), ls), Some{c}, e2) : {Nt.Wds.cons(Some{a}, Nt.Wds.cons(Some{b}, Nt.Wds.cons(_, Nt.Wds.cons(Nt.State.exp(R.St(m, r, g), e, ls), Some{Nil{}})))) == Some{[a, b, c, d]} : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), e, ls), Some{d}, e3) : {Nt.Wds.cons(Some{a}, Nt.Wds.cons(Some{b}, Nt.Wds.cons(Some{c}, Nt.Wds.cons(_, Some{Nil{}})))) == Some{[a, b, c, d]} : Maybe<&2, T.Mem()>}
  {==}

# what is known of a slice whose children were looked up: they are from t to h. i: its item; pre: the bytes before its block bs, and zs those after it
def Slice(+x: Cs.Env, +got: Pr.Blocks(), +h: Nat, +t: Nat, +k: Nat, +pre: Fs.Bytes(), +bs: Fs.Bytes(), +zs: Fs.Bytes(), +lb: U32) -> Data:
  Gc.And(Gc.And({Nat.add(k, t) == h : Nat}, Gc.Le(Gc.Regs.hp(Cs.E.r(x)), t)), Gc.And(Gc.Le(Nat.add(Nat.add(By.len(bs), By.len(zs)), h), Lim(x)), Gc.And(Rd.Whole(x, pre, bs, zs), {U32.to_nat(lb) == By.len(bs) : Nat})))

def slice.sum(+x: Cs.Env, +got: Pr.Blocks(), +h: Nat, +t: Nat, +k: Nat, +pre: Fs.Bytes(), +bs: Fs.Bytes(), +zs: Fs.Bytes(), +lb: U32, s: Slice(x, got, h, t, k, pre, bs, zs, lb)) -> {Nat.add(k, t) == h : Nat}: ((a, _), _) = s; a
def slice.up(+x: Cs.Env, +got: Pr.Blocks(), +h: Nat, +t: Nat, +k: Nat, +pre: Fs.Bytes(), +bs: Fs.Bytes(), +zs: Fs.Bytes(), +lb: U32, s: Slice(x, got, h, t, k, pre, bs, zs, lb)) -> Gc.Le(Gc.Regs.hp(Cs.E.r(x)), t): ((_, a), _) = s; a
def slice.room(+x: Cs.Env, +got: Pr.Blocks(), +h: Nat, +t: Nat, +k: Nat, +pre: Fs.Bytes(), +bs: Fs.Bytes(), +zs: Fs.Bytes(), +lb: U32, s: Slice(x, got, h, t, k, pre, bs, zs, lb)) -> Gc.Le(Nat.add(Nat.add(By.len(bs), By.len(zs)), h), Lim(x)): (_, (a, _)) = s; a
def slice.whole(+x: Cs.Env, +got: Pr.Blocks(), +h: Nat, +t: Nat, +k: Nat, +pre: Fs.Bytes(), +bs: Fs.Bytes(), +zs: Fs.Bytes(), +lb: U32, s: Slice(x, got, h, t, k, pre, bs, zs, lb)) -> Rd.Whole(x, pre, bs, zs): (_, (_, (a, _))) = s; a
def slice.count(+x: Cs.Env, +got: Pr.Blocks(), +h: Nat, +t: Nat, +k: Nat, +pre: Fs.Bytes(), +bs: Fs.Bytes(), +zs: Fs.Bytes(), +lb: U32, s: Slice(x, got, h, t, k, pre, bs, zs, lb)) -> {U32.to_nat(lb) == By.len(bs) : Nat}: (_, (_, (_, a))) = s; a

def eight.le(+n: Nat, +l: Nat, +z: Nat, +h: Nat, +lim: Nat, +e: {l == Nat.mul(8n, n) : Nat}, +r: Gc.Le(Nat.add(Nat.add(l, z), h), lim)) -> Gc.Le(Nat.add(z, Nat.add(n, Nat.add(n, h))), lim):
  +r2 = {(%e : Gc.Le(Nat.add(Nat.add(_, z), h), lim); r) : Gc.Le(Nat.add(Nat.add(Nat.mul(8n, n), z), h), lim)}
  +two = {L.le.mul(2n, 8n, n, {==}) : Gc.Le(Nat.mul(2n, n), Nat.mul(8n, n))}
  L.lin([n, z, h, lim, Nat.mul(8n, n)], L.P{L.V{1n}, L.P{L.V{0n}, L.P{L.V{0n}, L.V{2n}}}}, L.V{3n}, [L.F{L.P{L.P{L.V{4n}, L.V{1n}}, L.V{2n}}, L.V{3n}}, L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.V{4n}}], (r2, (two, Unit{})), {==})

def pre.le(+pre: Fs.Bytes(), +bs: Fs.Bytes(), +zs: Fs.Bytes()) -> Gc.Le(Nat.add(By.len(pre), By.len(bs)), By.len(Fs.Plus(pre, Fs.Plus(bs, zs)))):
  %Equal.sym(Nat, By.len(Fs.Plus(pre, Fs.Plus(bs, zs))), Nat.add(By.len(pre), By.len(Fs.Plus(bs, zs))), K.len.app(Word(8n), pre, Fs.Plus(bs, zs))) : Gc.Le(Nat.add(By.len(pre), By.len(bs)), _)
  %Equal.sym(Nat, By.len(Fs.Plus(bs, zs)), Nat.add(By.len(bs), By.len(zs)), K.len.app(Word(8n), bs, zs)) : Gc.Le(Nat.add(By.len(pre), By.len(bs)), Nat.add(By.len(pre), _))
  L.lin([By.len(pre), By.len(bs), By.len(zs)], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, [], Unit{}, {==})

# enough steps for all that a slice does without the slices after it
def Enough(+x: Cs.Env, +q: Nat) -> Data:
  Gc.Le(Nat.add(Nat.mul(2n, By.len(Cs.E.all(x))), Nat.add(40n, Cs.E.c(x))), q)

def enough.slots(+x: Cs.Env, +q: Nat, +h: Enough(x, q)) -> Gc.Le(2n+Cs.E.c(x), q):
  L.lin([Nat.mul(2n, By.len(Cs.E.all(x))), Cs.E.c(x), q], L.P{L.C{2n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{40n}, L.V{1n}}}, L.V{2n}}], (h, Unit{}), {==})

def twice.eight(+n: Nat) -> {Nat.mul(16n, n) == Nat.mul(2n, Nat.mul(8n, n)) : Nat}:
  L.ring([n], L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}}}}}}}}}}},
    L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}}}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}}}, L.C{0n}}}, {==}, {==})

def twice.le(+a: Nat, +b: Nat, +h: Gc.Le(a, b)) -> Gc.Le(Nat.mul(2n, a), Nat.mul(2n, b)):
  L.lin([a, b], L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}], (h, (h, Unit{})), {==})

def enough.read(+x: Cs.Env, +q: Nat, +n: Nat, +l: Nat, +e: {l == Nat.mul(8n, n) : Nat}, +le: Gc.Le(l, By.len(Cs.E.all(x))), +h: Enough(x, q)) -> Gc.Le(Nat.add(Nat.mul(16n, n), 32n), q):
  %Equal.sym(Nat, Nat.mul(16n, n), Nat.mul(2n, Nat.mul(8n, n)), twice.eight(n)) : Gc.Le(Nat.add(_, 32n), q)
  %e : Gc.Le(Nat.add(Nat.mul(2n, _), 32n), q)
  L.lin([Nat.mul(2n, l), Nat.mul(2n, By.len(Cs.E.all(x))), Cs.E.c(x), q], L.P{L.V{0n}, L.C{32n}}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{1n}, L.P{L.C{40n}, L.V{2n}}}, L.V{3n}}], (twice.le(l, By.len(Cs.E.all(x)), le), (h, Unit{})), {==})

def valued.of(+i: B.Item, +x: Cs.Env, +o: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +w: Nt.Wd, +good: {Gd.Item.ok(i) == True{} : Bool}, a: Gc.Alt({w == Nt.Wd.none{} : Nt.Wd}, Sp.Shows(i, Cs.E.cs(x), o, new, old, w))) -> Gc.Alt({w == Nt.Wd.none{} : Nt.Wd}, Sl2.Valued(i, x, o, new, old, w)):
  match a:
    case Inl{e}: Inl{e}
    case Inr{h}: Inr{Sl2.valued(i, x, o, new, old, w, good, h)}

# after the reader, whose word is at the local 11
def taken(+x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Sl2.Slots.linked(x), +h: Nat, +up: Gc.Le(Gc.Regs.hp(Cs.E.r(x)), h), +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +ok: Cs.Mem.ok(x, m, new, old, ss, xs), +ev: Hd.Evens(Cs.E.k(x), Cs.E.ss0(x), ss),
  +got: Pr.Blocks(), +seen: H.Got.seen(got, Cs.E.cs(x), ss), +i: B.Item, +good: {Gd.Item.ok(i) == True{} : Bool}, +w1: Nt.Wd, +root: U32, +n: Nat, +k: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +w9: Nt.Wd, +p: Nat, +f: {Nt.Nat.fits(n) == True{} : Bool}, +q: Nat, +steps: Gc.Le(2n+Cs.E.c(x), q), +left: Nat, +j: Nat,
  +le: Gc.Le(Nat.add(left, Nat.add(j, Nat.add(j, h))), Lim(x)), +r: Nt.Res, +d: Nt.Ins, +ls: T.Mem(), +s: Nt.State,
  back: @+w: Nt.Wd -> @+o: T.Mem() -> @+a: Nat -> {r == Nt.Res.ret{w, Sl2.St(x, a, o)} : Nt.Res} -> @+z: Nt.Res -> Do.Does(Asks(x), q, Sl2.Ls(x, w1, root, n, k, w5, w6, w7, w8, w9, p, [w]), Sl2.St(x, a, o), Cs.E.fs(x), z) -> Do.Does(d, q, ls, s, Cs.E.fs(x), z),
  t: Rd.Took(x, i, h, m, new, old, h, Nat.add(j, Nat.add(j, h)), r)) -> Goes(x, d, q, ls, s, Pr.Table.put(~B.Item, got, k, i), p, root, n, left):
  match t:
    case Tuple{+w, Tuple{+o, Tuple{+a, Tuple{+new2, Tuple{+old2, Tuple{+e, Tuple{Tuple{+lo, +hi}, Tuple{+live, Tuple{Tuple{+keeps, +first}, +shows}}}}}}}}}:
      goes.map(x, d, ls, s, Asks(x), Sl2.Ls(x, w1, root, n, k, w5, w6, w7, w8, w9, p, [w]), Sl2.St(x, a, o), q, Pr.Table.put(~B.Item, got, k, i), p, root, n, left, back(w, o, a, e),
        asked(x, fine, lk, a, o, new2, old2, ss, xs, ((K.le.trans(Gc.Regs.hp(Cs.E.r(x)), h, a, up, lo), live), (ev, Cs.mem.first(x, fine, h, up, m, new, old, ss, xs, o, new2, old2, first, keeps, ok))), got, seen, i, w1, root, n, k, w5, w6, w7, w8, w9, p, f, q, steps, w, valued.of(i, x, o, new2, old2, w, good, shows), left,
          K.le.trans(Nat.add(left, a), Nat.add(left, Nat.add(j, Nat.add(j, h))), Lim(x), L.le.both(left, left, a, Nat.add(j, Nat.add(j, h)), K.le.refl(left), hi), le)))

def ready(+x: Cs.Env, +fine: Cs.Env.fine(x), +got: Pr.Blocks(), +h: Nat, +t: Nat, +k: Nat, +pre: Fs.Bytes(), +bs: Fs.Bytes(), +zs: Fs.Bytes(), +lb: U32, +s: Slice(x, got, h, t, k, pre, bs, zs, lb), +m: T.Mem(), +n: Nat, +e: {By.len(bs) == Nat.mul(8n, n) : Nat}) -> Rd.Ready(x, h, Nt.Wds.set(m, Bl.Kids.at(), Nt.Wd.adr{t}), n, t, k):
  +sum = slice.sum(x, got, h, t, k, pre, bs, zs, lb, s)
  +up = slice.up(x, got, h, t, k, pre, bs, zs, lb, s)
  +th = {K.le.trans(t, Nat.add(k, t), h, L.le.up(k, t), L.le.eq(Nat.add(k, t), h, sum)) : Gc.Le(t, h)}
  +top = Nat.add(n, Nat.add(n, h))
  ((sum, K.le.trans(top, Lim(x), Hp.Regs.most(Cs.E.y(x), Cs.E.r(x)), K.le.trans(top, Nat.add(By.len(zs), top), Lim(x), L.le.up(By.len(zs), top), eight.le(n, By.len(bs), By.len(zs), h, Lim(x), e, slice.room(x, got, h, t, k, pre, bs, zs, lb, s))), lim.most(Cs.E.y(x), Cs.E.r(x)))),
    (K.le.trans(Nat.add(Cs.E.words(x), Cs.E.e(x)), Gc.Regs.hp(Cs.E.r(x)), t, Cs.fine.row(x, fine), up), (K.le.trans(1n+Rt.Layout.start(Cs.E.y(x)), Gc.Regs.hp(Cs.E.r(x)), h, Cs.fine.some(x, fine), K.le.trans(Gc.Regs.hp(Cs.E.r(x)), t, h, up, th)), Me.get.same(m, Bl.Kids.at(), Nt.Wd.adr{t}))))

def rows.of(+x: Cs.Env, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), ok: Cs.Mem.ok(x, m, new, old, ss, xs)) -> By.words(Cs.E.all(x), m, Cs.E.e(x)):
  (_, (_, (a, _))) = ok
  a

def low.past(+x: Cs.Env, +fine: Cs.Env.fine(x), +b: Nat, +lt: Gc.Le(1n+b, 31n), +t: Nat, +up: Gc.Le(Gc.Regs.hp(Cs.E.r(x)), t)) -> Gc.Le(1n+b, t):
  K.le.trans(1n+b, 31n, t, lt, K.le.trans(31n, 32n, t, {==}, K.le.trans(32n, Cs.E.a(x), t, Cs.fine.low(x, fine), Cs.high.a(x, fine, Gc.Regs.hp(Cs.E.r(x)), K.le.refl(Gc.Regs.hp(Cs.E.r(x))), t, up))))

def place.end(+a: Nat, +c: Nat, +end: Nat, +g: Hp.Eng, h: R.Place(a, c, end, g)) -> Gc.Le(Nat.add(c, Nat.add(a, c)), end):
  (_, (_, (_, le))) = h
  le

def live.pages(+x: Cs.Env, g: Hp.Eng, +h: Nat, +new: Cs.Spots(), +old: Cs.Spots(), l: Hp.Live(Cs.E.y(x), Cs.E.l(x), Cs.E.max(x), Hp.Regs.at(Cs.E.r(x), h), g, new, old)) -> {Gc.Regs.end(Hp.Regs.at(Cs.E.r(x), h)) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}:
  match g l:
    case Hp.Eng{_, _, _} Tuple{Tuple{_, Tuple{_, Tuple{e, _}}}, _}: e

# an address up to the limit of the cells
def end.fits(+x: Cs.Env, +fine: Cs.Env.fine(x), +h: Nat, +new: Cs.Spots(), +old: Cs.Spots(), +live: Cs.Live(x, h, new, old), +a: Nat, +cap: Ft.Cap(Gc.Pages.most(), Cs.E.end(x)), +le: Gc.Le(a, Lim(x))) -> {Nt.Nat.fits(a) == True{} : Bool}:
  +e = {Equal.trans(Nat, Gc.Regs.end(Hp.Regs.at(Cs.E.r(x), h)), Nat.mul(Hp.Eng.pages(Cs.E.g(x)), Nt.Page.words()), Cs.E.end(x), live.pages(x, Cs.E.g(x), h, new, old, live), Equal.sym(Nat, Cs.E.end(x), Nat.mul(Hp.Eng.pages(Cs.E.g(x)), Nt.Page.words()), room.pages(Cs.E.all(x), Cs.E.e(x), Cs.E.end(x), Cs.E.g(x), Cs.fine.room(x, fine)))) : {Gc.Regs.end(Hp.Regs.at(Cs.E.r(x), h)) == Cs.E.end(x) : Nat}}
  Ft.below(a, Cs.E.end(x), cap, K.le.trans(a, Lim(x), Cs.E.end(x), le, K.le.trans(Lim(x), Hp.Regs.most(Cs.E.y(x), Cs.E.r(x)), Cs.E.end(x), lim.most(Cs.E.y(x), Cs.E.r(x)), (%e : Gc.Le(Hp.Regs.most(Cs.E.y(x), Cs.E.r(x)), _); Rd.ends(x, fine, h, new, old, live)))))

def plus.len(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +x: Cs.Env, +w1: Nt.Wd, +root: U32, +n: Nat, +k: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +w9: Nt.Wd, +pre: Fs.Bytes(), +bs: Fs.Bytes()) ->
  {Nt.State.exp(R.St(m, r, g), Rt.L(10n), Sl2.Ls(x, w1, root, n, k, w5, w6, w7, w8, w9, By.len(Fs.Plus(pre, bs)), Nil{})) == Some{Nt.Wd.num{Nat.add(By.len(pre), By.len(bs))}} : Maybe<&2, Nt.Wd>}:
  %K.len.app(Word(8n), pre, bs) : {Some{Nt.Wd.num{By.len(Fs.Plus(pre, bs))}} == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  {==}

# the code up to the word of the reader
def block.step(+x: Cs.Env, +t: Nat, +h: Nat, +m: T.Mem(), +w1: Nt.Wd, +root: U32, +n: Nat, +k: U32, +w5: Nt.Wd, +w7: Nt.Wd, +lb: U32, +pre: Fs.Bytes(), +bs: Fs.Bytes(), +q: Nat, +j: Nat, +ep: {Cs.E.end(x) == Nat.mul(Hp.Eng.pages(Cs.E.g(x)), Nt.Page.words()) : Nat}, +le32: Gc.Le(32n, Cs.E.end(x)), +fs: {Nt.Nat.fits(Nat.add(j, h)) == True{} : Bool},
  +wn: R.Num(Nt.Wds.set(m, 29n, Nt.Wd.adr{t}), Hp.Regs.at(Cs.E.r(x), h), Cs.E.g(x), Sl2.Ls(x, w1, root, n, k, w5, Nt.Wd.adr{t}, w7, Fs.Wd.u32(lb), Nt.Wd.num{By.len(pre)}, By.len(Fs.Plus(pre, bs)), Nil{}), Rt.Op1(Nt.Op.words{}, Rt.Op1(Nt.Op.num{}, Rt.L(8n))), j),
  +w: Nt.Wd, +o: T.Mem(), +i1: Nat, +er: {Rd.Run(x, h, Nt.Wds.set(m, 29n, Nt.Wd.adr{t}), pre, bs, Nat.add(j, h), q) == Nt.Res.ret{w, Sl2.St(x, i1, o)} : Nt.Res}, +z: Nt.Res,
  d: Do.Does(Asks(x), q, Sl2.Ls(x, w1, root, n, k, w5, Nt.Wd.adr{t}, w7, Fs.Wd.u32(lb), Nt.Wd.num{By.len(pre)}, By.len(Fs.Plus(pre, bs)), [w]), Sl2.St(x, i1, o), Cs.E.fs(x), z)) ->
  Do.Does(TD(x), q, Sl2.Ls(x, w1, root, n, k, w5, Nt.Wd.adr{t}, w7, Fs.Wd.u32(lb), Nt.Wd.num{By.len(pre)}, By.len(Fs.Plus(pre, bs)), Nil{}), Sl2.St(x, h, m), Cs.E.fs(x), z):
  +a = {Nt.Wd.adr{t} : Nt.Wd}
  +m5 = {Nt.Wds.set(m, 29n, a) : T.Mem()}
  +w9 = {Nt.Wd.num{By.len(pre)} : Nt.Wd}
  +ls = {Sl2.Ls(x, w1, root, n, k, w5, a, w7, Fs.Wd.u32(lb), w9, By.len(Fs.Plus(pre, bs)), Nil{}) : T.Mem()}
  +g = Cs.E.g(x)
  +r1 = {Hp.Regs.at(Cs.E.r(x), h) : Gc.Regs}
  +c = {Nt.Wd.num{Nat.add(By.len(pre), By.len(bs))} : Nt.Wd}
  (29n, (a, (Sl2.St(x, h, m5), ({==}, ({==}, (O.store(m, r1, g, Cs.E.end(x), 29n, a, ep, K.le.trans(30n, 32n, Cs.E.end(x), {==}, le32), {==}),
    ([Nt.Wd.adr{Cs.E.e(x)}, w9, c, Nt.Wd.adr{Nat.add(j, h)}], (w, (Sl2.St(x, i1, o), (read.args(m5, r1, g, ls, Nt.Wd.adr{Cs.E.e(x)}, w9, c, Nt.Wd.adr{Nat.add(j, h)}, Rt.Plus(Rt.Reg(Nt.Reg.hp()), Rt.Op1(Nt.Op.words{}, Rt.Op1(Nt.Op.num{}, Rt.L(8n)))), {==}, {==}, plus.len(m5, r1, g, x, w1, root, n, k, w5, a, w7, Fs.Wd.u32(lb), w9, pre, bs),
      past.exp(m5, Cs.E.r(x), h, g, ls, Rt.Op1(Nt.Op.words{}, Rt.Op1(Nt.Op.num{}, Rt.L(8n))), j, fs, wn)), (er, d)))))))))))

def block.of(+x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Sl2.Slots.linked(x), +rl: Rd.Read.linked(x), +t: Nat, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +live0: Cs.Live(x, t, new, old), +live: Cs.Live(x, h, new, old), +ok: Cs.Mem.ok(x, m, new, old, ss, xs), +ev: Hd.Evens(Cs.E.k(x), Cs.E.ss0(x), ss),
  +got: Pr.Blocks(), +seen: H.Got.seen(got, Cs.E.cs(x), ss), +i: B.Item, +vs: B.Vals(), +pre: Fs.Bytes(), +bs: Fs.Bytes(), +zs: Fs.Bytes(), +lb: U32, +s: Slice(x, got, h, t, Rd.Len(vs), pre, bs, zs, lb), +held: S.Kids.at(vs, m, new, old, t), +means: {B.Body.is(Rd.Names(x), vs, bs) == Some{i} : Maybe<&2, B.Item>},
  +w1: Nt.Wd, +root: U32, +n: Nat, +k: U32, +w5: Nt.Wd, +w7: Nt.Wd, +f: {Nt.Nat.fits(n) == True{} : Bool}, +q: Nat, +steps: Enough(x, q), z: Rd.Sized(bs)) ->
  Goes(x, TD(x), q, Sl2.Ls(x, w1, root, n, k, w5, Nt.Wd.adr{t}, w7, Fs.Wd.u32(lb), Nt.Wd.num{By.len(pre)}, By.len(Fs.Plus(pre, bs)), Nil{}), Sl2.St(x, h, m), Pr.Table.put(~B.Item, got, k, i), By.len(Fs.Plus(pre, bs)), root, n, By.len(zs)):
  match z:
    case Tuple{+j, +e}:
      +kn = Rd.Len(vs)
      +up = slice.up(x, got, h, t, kn, pre, bs, zs, lb, s)
      +th = {K.le.trans(t, Nat.add(kn, t), h, L.le.up(kn, t), L.le.eq(Nat.add(kn, t), h, slice.sum(x, got, h, t, kn, pre, bs, zs, lb, s))) : Gc.Le(t, h)}
      +uh = {K.le.trans(Gc.Regs.hp(Cs.E.r(x)), t, h, up, th) : Gc.Le(Gc.Regs.hp(Cs.E.r(x)), h)}
      +whole = slice.whole(x, got, h, t, kn, pre, bs, zs, lb, s)
      +b = Bl.Kids.at()
      +a = {Nt.Wd.adr{t} : Nt.Wd}
      +m5 = {Nt.Wds.set(m, b, a) : T.Mem()}
      +fr = {Cs.low.free(x, h, 29n, {==}, {==}, {==}) : Cs.Free(x, h, 29n)}
      +ok5 = {Cs.mem.one(x, fine, h, uh, m, new, old, ss, xs, live, b, a, fr, ok) : Cs.Mem.ok(x, m5, new, old, ss, xs)}
      +p = By.len(Fs.Plus(pre, bs))
      +w9 = {Nt.Wd.num{By.len(pre)} : Nt.Wd}
      +ls = {Sl2.Ls(x, w1, root, n, k, w5, a, w7, Fs.Wd.u32(lb), w9, p, Nil{}) : T.Mem()}
      +g = Cs.E.g(x)
      +r1 = {Hp.Regs.at(Cs.E.r(x), h) : Gc.Regs}
      +end = Cs.E.end(x)
      +ep = {room.pages(Cs.E.all(x), Cs.E.e(x), end, g, Cs.fine.room(x, fine)) : {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
      +cap = {room.cap(Cs.E.all(x), Cs.E.e(x), end, g, Cs.fine.room(x, fine)) : Ft.Cap(Gc.Pages.most(), end)}
      +le32 = {R.low.end(Cs.E.a(x), Cs.E.c(x), end, Cs.fine.low(x, fine), place.end(Cs.E.a(x), Cs.E.c(x), end, g, Cs.fine.place(x, fine))) : Gc.Le(32n, end)}
      +room = {eight.le(j, By.len(bs), By.len(zs), h, Lim(x), e, slice.room(x, got, h, t, kn, pre, bs, zs, lb, s)) : Gc.Le(Nat.add(By.len(zs), Nat.add(j, Nat.add(j, h))), Lim(x))}
      +big = {(%Equal.sym(Fs.Bytes(), Cs.E.all(x), Fs.Plus(pre, Fs.Plus(bs, zs)), whole) : Gc.Le(Nat.add(By.len(pre), By.len(bs)), By.len(_)); pre.le(pre, bs, zs)) : Gc.Le(Nat.add(By.len(pre), By.len(bs)), By.len(Cs.E.all(x)))}
      +lbs = {K.le.trans(By.len(bs), Nat.add(By.len(pre), By.len(bs)), By.len(Cs.E.all(x)), L.le.up(By.len(pre), By.len(bs)), big) : Gc.Le(By.len(bs), By.len(Cs.E.all(x)))}
      +jw = {Rd.words.is(bs, j, e) : {Nt.Byte.words(By.len(bs)) == j : Nat}}
      +fj = {short(x, fine, Nt.Byte.words(By.len(bs)), K.le.trans(Nt.Byte.words(By.len(bs)), By.len(bs), By.len(Cs.E.all(x)), words.le(By.len(bs)), lbs)) : {Nt.Nat.fits(Nt.Byte.words(By.len(bs))) == True{} : Bool}}
      +fs = {end.fits(x, fine, h, new, old, live, Nat.add(j, h), cap, K.le.trans(Nat.add(j, h), Nat.add(j, Nat.add(j, h)), Lim(x), L.le.up(j, Nat.add(j, h)), K.le.trans(Nat.add(j, Nat.add(j, h)), Nat.add(By.len(zs), Nat.add(j, Nat.add(j, h))), Lim(x), L.le.up(By.len(zs), Nat.add(j, Nat.add(j, h))), room))) : {Nt.Nat.fits(Nat.add(j, h)) == True{} : Bool}}
      +wn = {(%jw : R.Num(m5, r1, g, ls, Rt.Op1(Nt.Op.words{}, Rt.Op1(Nt.Op.num{}, Rt.L(8n))), _); words.exp(m5, r1, g, ls, Rt.Op1(Nt.Op.num{}, Rt.L(8n)), By.len(bs), fj, count.exp(m5, r1, g, ls, Rt.L(8n), lb, By.len(bs), slice.count(x, got, h, t, kn, pre, bs, zs, lb, s), {==}))) : R.Num(m5, r1, g, ls, Rt.Op1(Nt.Op.words{}, Rt.Op1(Nt.Op.num{}, Rt.L(8n))), j)}
      taken(x, fine, lk, h, uh, m5, new, old, ss, xs, ok5, ev, got, seen, i, Gd.body.good(Rd.Names(x), vs, bs, i, means), w1, root, n, k, w5, a, w7, Fs.Wd.u32(lb), w9, p, f, q, enough.slots(x, q, steps), By.len(zs), j, room, Rd.Run(x, h, m5, pre, bs, Nat.add(j, h), q), TD(x), ls, Sl2.St(x, h, m),
        +w => +o => +i1 => +er => +z => d => block.step(x, t, h, m, w1, root, n, k, w5, w7, lb, pre, bs, q, j, ep, le32, fs, wn, w, o, i1, er, z, d),
        Rd.take(vs, x, fine, rl, i, h, m5, new, old, pre, bs, zs, j, t, whole, rows.of(x, m5, new, old, ss, xs, ok5), ready(x, fine, got, h, t, kn, pre, bs, zs, lb, s, m, j, e), live0, live, e, kids.move(vs, m, new, old, b, a, t, low.past(x, fine, 29n, {==}, t, up), Cs.one.keeps(x, fine, h, m, new, old, live, b, a, fr), held), means, q, enough.read(x, q, j, By.len(bs), e, lbs, steps)))
