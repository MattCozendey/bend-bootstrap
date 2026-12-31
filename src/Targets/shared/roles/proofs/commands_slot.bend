# roles: the end of a slice
# =========================
#
# The last part of Fun.handle for one slice: its cell gets the value that the reader gave, or it is free. Then the next slice comes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Pr
import ../codec.bend as Cd
import ../slots.bend as Ss
import ../commands.bend as Cm
import ./field_spec.bend as Fs
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./slots_number.bend as Nu
import ./commands_evict.bend as Ev
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./read_good.bend as Gd
import ./read_words.bend as Rw
import ./read_ctor.bend as Ct
import ./read_step.bend as Sp
import ./commands_held.bend as Hd
import ./commands_state.bend as Cs

def Ways(+x: Cs.Env) -> Cm.Ways:
  Cm.Ways{Cs.E.v(x), Cs.E.cd(x), Cs.E.bl(x), Cs.E.sl(x), Ss.Slots{Cs.E.a(x), Cs.E.c(x)}}

# the functions of the slots
def Slots.linked(+x: Cs.Env) -> Data:
  Gc.And({Nt.Fun.find(Cs.E.fs(x), Nt.Fn.rt{Ss.Code.put(Cs.E.sl(x))}) == Some{Ss.Fun.put(Cs.E.sl(x), Ss.Slots{Cs.E.a(x), Cs.E.c(x)})} : Maybe<&2, Nt.Fun>},
    Gc.And({Nt.Fun.find(Cs.E.fs(x), Nt.Fn.rt{Ss.Code.free(Cs.E.sl(x))}) == Some{Ss.Fun.free(Cs.E.sl(x), Ss.Slots{Cs.E.a(x), Cs.E.c(x)})} : Maybe<&2, Nt.Fun>},
      {Nt.Fun.find(Cs.E.fs(x), Nt.Fn.rt{Ss.Code.trim(Cs.E.sl(x))}) == Some{Ss.Fun.trim(Cs.E.sl(x), Ss.Slots{Cs.E.a(x), Cs.E.c(x)})} : Maybe<&2, Nt.Fun>}))

def St(+x: Cs.Env, +h: Nat, +m: T.Mem()) -> Nt.State:
  R.St(m, Hp.Regs.at(Cs.E.r(x), h), Cs.E.g(x))

# The values of a slice
# ---------------------

# v is the value that a slot has for the item i, and the word w holds it
def Valued(+i: B.Item, +x: Cs.Env, +o: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +w: Nt.Wd) -> Data:
  Hp.Ex(Fl.Val, v => Gc.And(H.Item.made(i, Cs.E.cs(x), v), Gc.And({Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(v), o, new, old, w))))

def valued(i: B.Item, +x: Cs.Env, +o: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +w: Nt.Wd, good: {Gd.Item.ok(i) == True{} : Bool}, h: Sp.Shows(i, Cs.E.cs(x), o, new, old, w)) -> Valued(i, x, o, new, old, w):
  match i good h:
    case B.Item.val{+v} g h: (v, ({==}, (g, h)))
    case B.Item.hole{} _ e: Empty.absurd(Valued(B.Item.hole{}, x, o, new, old, w), e)
    case B.Item.call{Pa.Offer{+f, +vs, _}} g Tuple{+k, Tuple{cut, h}}: (Fl.Val.fun{k, vs}, ((k, (cut, {==})), (g, h)))

# The slots
# ---------

def slots.few(+x: Cs.Env, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), ok: Cs.Mem.ok(x, m, new, old, ss, xs)) -> Gc.And(Gc.Le(T.Len(xs), Cs.E.c(x)), {T.Len(xs) == Ts.Len(ss) : Nat}):
  (_, (((_, (few, _)), (_, held)), _)) = ok
  (few, Ts.held.len(ss, xs, m, new, old, held))

def slots.used(+x: Cs.Env, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), ok: Cs.Mem.ok(x, m, new, old, ss, xs)) -> T.Table(xs, m, Cs.E.a(x), Cs.E.c(x)):
  (_, ((t, _), _)) = ok
  t

def table.used(+xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat, t: T.Table(xs, m, a, c)) -> T.Used(m, T.Len(xs)):
  (u, _) = t
  u

# how many slots get a place before the slot i does
def far.of(b: Bool, +n: Nat, +i: Nat, +e: {Nat.is_lt(i, n) == b : Bool}) -> Hp.Ex(Nat, j => Gc.And(R.Far(j, n, i), Gc.Le(j, 1n+i))):
  match b:
    case True{}: (0n, (K.lt.le(i, n, e), K.le.of_zero(1n+i)))
    case False{}:
      +le = {K.lt.not(i, n, e) : Gc.Le(n, i)}
      +s = {K.le.sub(n, i, le) : {Nat.add(n, Nat.sub(i, n)) == i : Nat}}
      (1n+Nat.sub(i, n), (Equal.trans(Nat, Nat.add(Nat.sub(i, n), n), Nat.add(n, Nat.sub(i, n)), i, K.add.comm(Nat.sub(i, n), n), s), K.sub.le(i, n)))

# The rest of the code
# --------------------

# the locals that the end of a slice reads: e: the row, root and n: the arguments, k: the cell, p: the place after the slice
def Ls(+x: Cs.Env, +w1: Nt.Wd, +root: U32, +n: Nat, +k: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +w9: Nt.Wd, +p: Nat, more: T.Mem()) -> T.Mem():
  Con{Nt.Wd.adr{Cs.E.e(x)}, Con{w1, Con{Fs.Wd.u32(root), Con{Nt.Wd.num{1n+n}, Con{Fs.Wd.u32(k), Con{w5, Con{w6, Con{w7, Con{w8, Con{w9, Con{Nt.Wd.num{p}, more}}}}}}}}}}}

def Args(+x: Cs.Env, +p: Nat, +root: U32, +n: Nat) -> T.Mem():
  [Nt.Wd.adr{Cs.E.e(x)}, Nt.Wd.num{p}, Fs.Wd.u32(root), Nt.Wd.num{n}]

def Run(+x: Cs.Env, +q: Nat, +p: Nat, +root: U32, +n: Nat, +h: Nat, +m: T.Mem()) -> Nt.Res:
  Gc.Fn.run(q, Nt.Fn.rt{Cm.Code.handle(Cs.E.v(x))}, Args(x, p, root, n), St(x, h, m), Cs.E.fs(x))

def Next(+x: Cs.Env) -> Nt.Ins:
  Rt.Go(Cm.Code.handle(Cs.E.v(x)), [Rt.L(0n), Rt.L(10n), Rt.L(2n), Rt.Sub(Rt.L(3n), Rt.N(1n))])

def Lost(+x: Cs.Env) -> Nt.Ins:
  Ss.Slot.free(Cs.E.sl(x), Ss.Slot.cell(Rt.L(4n)), Next(x))

def Found(+x: Cs.Env) -> Nt.Ins:
  Ss.Slot.put(Cs.E.sl(x), Ss.Slot.cell(Rt.L(4n)), Ss.State.value{}, Rt.Op1(Nt.Op.share{}, Rt.L(11n)), Next(x))

def next.args(+x: Cs.Env, +h: Nat, +m: T.Mem(), +w1: Nt.Wd, +root: U32, +n: Nat, +k: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +w9: Nt.Wd, +p: Nat, +more: T.Mem(), +f: {Nt.Nat.fits(n) == True{} : Bool}) ->
  {Nt.State.exps(St(x, h, m), [Rt.L(0n), Rt.L(10n), Rt.L(2n), Rt.Sub(Rt.L(3n), Rt.N(1n))], Ls(x, w1, root, n, k, w5, w6, w7, w8, w9, p, more)) == Some{Args(x, p, root, n)} : Maybe<&2, T.Mem()>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+n}, Nt.Wd.num{1n}), Some{Nt.Wd.num{n}}, Ev.less.one(n, f)) :
    {Nt.Wds.cons(Some{Nt.Wd.adr{Cs.E.e(x)}}, Nt.Wds.cons(Some{Nt.Wd.num{p}}, Nt.Wds.cons(Some{Fs.Wd.u32(root)}, Nt.Wds.cons(_, Some{Nil{}})))) == Some{Args(x, p, root, n)} : Maybe<&2, T.Mem()>}
  {==}

# the state after a slice, and that the code d comes to it
def Ends(+x: Cs.Env, +d: Nt.Ins, +q: Nat, +ls: T.Mem(), +h: Nat, +m: T.Mem(), +got: Pr.Blocks(), +p: Nat, +root: U32, +n: Nat) -> Data:
  Hp.Ex(T.Mem(), o => Hp.Ex(H.Seens(), ss => Hp.Ex(T.Slots(), xs => Hp.Ex(Cs.Spots(), new => Hp.Ex(Cs.Spots(), old => Gc.And(Cs.Inv(x, Cs.Now{h, o, new, old, ss, xs}),
    Gc.And(H.Got.seen(got, Cs.E.cs(x), ss), Do.Does(d, q, ls, St(x, h, m), Cs.E.fs(x), Run(x, q, p, root, n, h, o)))))))))

def Something(+w: Nt.Wd) -> Data:
  {Nt.Test.run(Nt.Test.none{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}

# a word that can be shared is there
def something(w: Nt.Wd, h: Rw.Shares(w)) -> Something(w):
  match w h:
    case Nt.Wd.ptr{+x0, +x1, +x2, +x3} _: {==}
    case Nt.Wd.ctor{+x0} _: {==}
    case Nt.Wd.odd{+x0} _: {==}
    case Nt.Wd.lab{+x0} _: {==}
    case Nt.Wd.rfl{} _: {==}
    case Nt.Wd.opq{} _: {==}
    case Nt.Wd.nil{} _: {==}
    case Nt.Wd.nat{+x0} _: {==}
    case Nt.Wd.word{+x0, +x1} _: {==}
    case Nt.Wd.u32{+x0} _: {==}
    case Nt.Wd.fun{+x0} _: {==}
    case Nt.Wd.exp{+x0} _: {==}
    case Nt.Wd.none{} e: K.none.some(Nt.Wd, Something(Nt.Wd.none{}), Nt.Wd.with_u(Nt.Wd.none{}, False{}), e)
    case Nt.Wd.fwd{+x0} e: K.none.some(Nt.Wd, Something(Nt.Wd.fwd{x0}), Nt.Wd.with_u(Nt.Wd.fwd{x0}, False{}), e)
    case Nt.Wd.adr{+x0} e: K.none.some(Nt.Wd, Something(Nt.Wd.adr{x0}), Nt.Wd.with_u(Nt.Wd.adr{x0}, False{}), e)
    case Nt.Wd.num{+x0} e: K.none.some(Nt.Wd, Something(Nt.Wd.num{x0}), Nt.Wd.with_u(Nt.Wd.num{x0}, False{}), e)
    case Nt.Wd.arr{+x0, +x1, +x2, +x3} _: {==}
    case Nt.Wd.flat{+x0, +x1} e: K.none.some(Nt.Wd, Something(Nt.Wd.flat{x0, x1}), Nt.Wd.with_u(Nt.Wd.flat{x0, x1}, False{}), e)
    case Nt.Wd.slot{+x0, +x1} e: K.none.some(Nt.Wd, Something(Nt.Wd.slot{x0, x1}), Nt.Wd.with_u(Nt.Wd.slot{x0, x1}, False{}), e)
    case Nt.Wd.raw{+x0} e: K.none.some(Nt.Wd, Something(Nt.Wd.raw{x0}), Nt.Wd.with_u(Nt.Wd.raw{x0}, False{}), e)
    case Nt.Wd.hdr{+x0, +x1} e: K.none.some(Nt.Wd, Something(Nt.Wd.hdr{x0, x1}), Nt.Wd.with_u(Nt.Wd.hdr{x0, x1}, False{}), e)

def inv.live(+x: Cs.Env, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), inv: Cs.Inv(x, Cs.Now{h, m, new, old, ss, xs})) -> Cs.Live(x, h, new, old): ((_, a), _) = inv; a
def inv.up(+x: Cs.Env, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), inv: Cs.Inv(x, Cs.Now{h, m, new, old, ss, xs})) -> Gc.Le(Gc.Regs.hp(Cs.E.r(x)), h): ((a, _), _) = inv; a
def inv.evens(+x: Cs.Env, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), inv: Cs.Inv(x, Cs.Now{h, m, new, old, ss, xs})) -> Hd.Evens(Cs.E.k(x), Cs.E.ss0(x), ss): (_, (a, _)) = inv; a
def inv.mem(+x: Cs.Env, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), inv: Cs.Inv(x, Cs.Now{h, m, new, old, ss, xs})) -> Cs.Mem.ok(x, m, new, old, ss, xs): (_, (_, a)) = inv; a

def linked.free(+x: Cs.Env, h: Slots.linked(x)) -> {Nt.Fun.find(Cs.E.fs(x), Nt.Fn.rt{Ss.Code.free(Cs.E.sl(x))}) == Some{Ss.Fun.free(Cs.E.sl(x), Ss.Slots{Cs.E.a(x), Cs.E.c(x)})} : Maybe<&2, Nt.Fun>}: (_, (a, _)) = h; a
def linked.trim(+x: Cs.Env, h: Slots.linked(x)) -> {Nt.Fun.find(Cs.E.fs(x), Nt.Fn.rt{Ss.Code.trim(Cs.E.sl(x))}) == Some{Ss.Fun.trim(Cs.E.sl(x), Ss.Slots{Cs.E.a(x), Cs.E.c(x)})} : Maybe<&2, Nt.Fun>}: (_, (_, a)) = h; a
def linked.put(+x: Cs.Env, h: Slots.linked(x)) -> {Nt.Fun.find(Cs.E.fs(x), Nt.Fn.rt{Ss.Code.put(Cs.E.sl(x))}) == Some{Ss.Fun.put(Cs.E.sl(x), Ss.Slots{Cs.E.a(x), Cs.E.c(x)})} : Maybe<&2, Nt.Fun>}: (a, _) = h; a

# FACT: a cell without a value here is free
def lost(+x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Slots.linked(x), +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +inv: Cs.Inv(x, Cs.Now{h, m, new, old, ss, xs}), +got: Pr.Blocks(), +seen: H.Got.seen(got, Cs.E.cs(x), ss), +i: B.Item,
  +w1: Nt.Wd, +root: U32, +n: Nat, +k: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +w9: Nt.Wd, +p: Nat, +more: T.Mem(), +f: {Nt.Nat.fits(n) == True{} : Bool}, +q: Nat, +steps: Gc.Le(2n+Cs.E.c(x), q)) -> Ends(x, Lost(x), q, Ls(x, w1, root, n, k, w5, w6, w7, w8, w9, p, more), h, m, Pr.Table.put(~B.Item, got, k, i), p, root, n):
  +a = Cs.E.a(x)
  +c = Cs.E.c(x)
  +ls = {Ls(x, w1, root, n, k, w5, w6, w7, w8, w9, p, more) : T.Mem()}
  +j = Nu.Cell(k)
  +ok = inv.mem(x, h, m, new, old, ss, xs, inv)
  +both = slots.few(x, m, new, old, ss, xs, ok)
  +few = {L.fst(Gc.Le(T.Len(xs), c), {T.Len(xs) == Ts.Len(ss) : Nat}, both) : Gc.Le(T.Len(xs), c)}
  +len = {L.snd(Gc.Le(T.Len(xs), c), {T.Len(xs) == Ts.Len(ss) : Nat}, both) : {T.Len(xs) == Ts.Len(ss) : Nat}}
  +t = Nat.is_lt(j, T.Len(xs))
  +lt = {(%len : {Nat.is_lt(j, _) == t : Bool}; {==}) : {Nat.is_lt(j, Ts.Len(ss)) == t : Bool}}
  +o = {Fe.Free.mem(t, xs, m, a, c, j) : T.Mem()}
  +g = Cs.E.g(x)
  +r = Hp.Regs.at(Cs.E.r(x), h)
  (o, (Ts.Free(t, ss, j), (Fe.Free(t, xs, j), (new, (old, (((inv.up(x, h, m, new, old, ss, xs, inv), inv.live(x, h, m, new, old, ss, xs, inv)),
      (Hd.evens.free(Cs.E.k(x), Cs.E.ss0(x), ss, t, k, lt, inv.evens(x, h, m, new, old, ss, xs, inv)), Cs.mem.free(x, fine, h, m, new, old, ss, xs, inv.live(x, h, m, new, old, ss, xs, inv), t, j, {==}, ok))),
    (Ts.got.lost(got, Cs.E.cs(x), t, ss, k, i, lt, seen),
      ([Nt.Wd.num{j}], (Nt.Wd.num{0n}, (St(x, h, o), (Ev.one.arg(m, r, g, ls, Ss.Slot.cell(Rt.L(4n)), j, Nu.cell.exp(m, r, g, ls, Rt.L(4n), k, {==})),
        (Fe.free.run(t, q, Cs.E.sl(x), xs, m, r, g, a, c, Cs.E.end(x), Cs.fine.place(x, fine), Cs.E.fs(x), linked.free(x, lk), linked.trim(x, lk), j, {==}, slots.used(x, m, new, old, ss, xs, ok), K.le.trans(2n+T.Len(xs), 2n+c, q, few, steps)),
          (Args(x, p, root, n), (next.args(x, h, o, w1, root, n, k, w5, w6, w7, w8, w9, p, Nt.Wds.snoc(more, Nt.Wd.num{0n}), f), {==}))))))))))))))

def put.args(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +i: Nt.Exp, +v: Nt.Exp, +j: Nat, +w: Nt.Wd, +hi: R.Num(m, r, g, ls, i, j), +hv: {Nt.State.exp(R.St(m, r, g), v, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exps(R.St(m, r, g), [i, Rt.N(3n), v], ls) == Some{[Nt.Wd.num{j}, Nt.Wd.num{3n}, w]} : Maybe<&2, T.Mem()>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), i, ls), Some{Nt.Wd.num{j}}, hi) : {Nt.Wds.cons(_, Nt.Wds.cons(Some{Nt.Wd.num{3n}}, Nt.Wds.cons(Nt.State.exp(R.St(m, r, g), v, ls), Some{Nil{}}))) == Some{[Nt.Wd.num{j}, Nt.Wd.num{3n}, w]} : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), v, ls), Some{w}, hv) : {Nt.Wds.cons(Some{Nt.Wd.num{j}}, Nt.Wds.cons(Some{Nt.Wd.num{3n}}, Nt.Wds.cons(_, Some{Nil{}}))) == Some{[Nt.Wd.num{j}, Nt.Wd.num{3n}, w]} : Maybe<&2, T.Mem()>}
  {==}

# the slot of a cell with a number that is not too large
def found.in(+x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Slots.linked(x), +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +inv: Cs.Inv(x, Cs.Now{h, m, new, old, ss, xs}), +got: Pr.Blocks(), +seen: H.Got.seen(got, Cs.E.cs(x), ss), +i: B.Item,
  +w1: Nt.Wd, +root: U32, +n: Nat, +k: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +w9: Nt.Wd, +p: Nat, +more: T.Mem(), +f: {Nt.Nat.fits(n) == True{} : Bool}, +q: Nat, +steps: Gc.Le(2n+Cs.E.c(x), q), +v: Fl.Val, +w: Nt.Wd, +made: H.Item.made(i, Cs.E.cs(x), v), +good: {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, +hold: Ah.Holds(Re.Tree.of(v), m, new, old, w), +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), +hi: Gc.Le(1n+Nu.Cell(k), Cs.E.c(x)), +w0: Nt.Wd, +ev: {Nt.State.exp(St(x, h, m), Rt.Op1(Nt.Op.share{}, Rt.L(11n)), Ls(x, w1, root, n, k, w5, w6, w7, w8, w9, p, Con{w0, more})) == Some{w} : Maybe<&2, Nt.Wd>},
  fj: Hp.Ex(Nat, j => Gc.And(R.Far(j, T.Len(xs), Nu.Cell(k)), Gc.Le(j, 1n+Nu.Cell(k))))) -> Ends(x, Found(x), q, Ls(x, w1, root, n, k, w5, w6, w7, w8, w9, p, Con{w0, more}), h, m, Pr.Table.put(~B.Item, got, k, i), p, root, n):
  match fj:
    case Tuple{+u, Tuple{+far, +ub}}:
      +a = Cs.E.a(x)
      +c = Cs.E.c(x)
      +ls = {Ls(x, w1, root, n, k, w5, w6, w7, w8, w9, p, Con{w0, more}) : T.Mem()}
      +j = Nu.Cell(k)
      +ok = inv.mem(x, h, m, new, old, ss, xs, inv)
      +sl = {Some{T.Full{2n, w}} : T.Slot()}
      +sn = {Some{H.Seen{2n, v}} : Ts.X()}
      +o = {R.Put.mem(u, m, a, c, T.Len(xs), j, sl) : T.Mem()}
      +g = Cs.E.g(x)
      +r = Hp.Regs.at(Cs.E.r(x), h)
      +used = slots.used(x, m, new, old, ss, xs, ok)
      (o, (Ts.Put(ss, j, sn), (T.Put(xs, j, sl), (new, (old, (((inv.up(x, h, m, new, old, ss, xs, inv), inv.live(x, h, m, new, old, ss, xs, inv)),
          (Hd.evens.put(Cs.E.k(x), Cs.E.ss0(x), ss, k, sn, inv.evens(x, h, m, new, old, ss, xs, inv)), Cs.mem.put(x, fine, h, m, new, old, ss, xs, inv.live(x, h, m, new, old, ss, xs, inv), u, j, sn, sl, hi, far, ({==}, (good, hold)), ok))),
        (Ts.got.put(got, Cs.E.cs(x), ss, k, i, v, lt, made, seen),
          ([Nt.Wd.num{j}, Nt.Wd.num{3n}, w], (Nt.Wd.num{0n}, (St(x, h, o), (put.args(m, r, g, ls, Ss.Slot.cell(Rt.L(4n)), Rt.Op1(Nt.Op.share{}, Rt.L(11n)), j, w, Nu.cell.exp(m, r, g, ls, Rt.L(4n), k, {==}), ev),
            (R.put.run(u, q, Cs.E.sl(x), m, r, g, a, c, Cs.E.end(x), Cs.fine.place(x, fine), Cs.E.fs(x), linked.put(x, lk), T.Len(xs), j, sl, table.used(xs, m, a, c, used), hi, far, K.le.trans(1n+u, 2n+j, q, ub, K.le.trans(2n+j, 1n+c, q, hi, K.le.trans(1n+c, 2n+c, q, L.le.up(1n, 1n+c), steps)))),
              (Args(x, p, root, n), (next.args(x, h, o, w1, root, n, k, w5, w6, w7, w8, w9, p, Con{w0, Nt.Wds.snoc(more, Nt.Wd.num{0n})}, f), {==}))))))))))))))

# the slot of a cell with a number that is too large: nothing is there, and it stays so
def found.out(+x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Slots.linked(x), +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +inv: Cs.Inv(x, Cs.Now{h, m, new, old, ss, xs}), +got: Pr.Blocks(), +seen: H.Got.seen(got, Cs.E.cs(x), ss), +i: B.Item,
  +w1: Nt.Wd, +root: U32, +n: Nat, +k: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +w9: Nt.Wd, +p: Nat, +more: T.Mem(), +f: {Nt.Nat.fits(n) == True{} : Bool}, +q: Nat, +steps: Gc.Le(1n, q), +w: Nt.Wd, +hi: Gc.Le(Cs.E.c(x), Nu.Cell(k)), +w0: Nt.Wd, +ev: {Nt.State.exp(St(x, h, m), Rt.Op1(Nt.Op.share{}, Rt.L(11n)), Ls(x, w1, root, n, k, w5, w6, w7, w8, w9, p, Con{w0, more})) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Ends(x, Found(x), q, Ls(x, w1, root, n, k, w5, w6, w7, w8, w9, p, Con{w0, more}), h, m, Pr.Table.put(~B.Item, got, k, i), p, root, n):
  +a = Cs.E.a(x)
  +c = Cs.E.c(x)
  +ls = {Ls(x, w1, root, n, k, w5, w6, w7, w8, w9, p, Con{w0, more}) : T.Mem()}
  +j = Nu.Cell(k)
  +ok = inv.mem(x, h, m, new, old, ss, xs, inv)
  +both = slots.few(x, m, new, old, ss, xs, ok)
  +few = {L.fst(Gc.Le(T.Len(xs), c), {T.Len(xs) == Ts.Len(ss) : Nat}, both) : Gc.Le(T.Len(xs), c)}
  +len = {L.snd(Gc.Le(T.Len(xs), c), {T.Len(xs) == Ts.Len(ss) : Nat}, both) : {T.Len(xs) == Ts.Len(ss) : Nat}}
  +lt = {(%len : {Nat.is_lt(j, _) == False{} : Bool}; O.not.lt(j, T.Len(xs), K.le.trans(T.Len(xs), c, j, few, hi))) : {Nat.is_lt(j, Ts.Len(ss)) == False{} : Bool}}
  +g = Cs.E.g(x)
  +r = Hp.Regs.at(Cs.E.r(x), h)
  (m, (ss, (xs, (new, (old, (inv, (Ts.got.lost(got, Cs.E.cs(x), False{}, ss, k, i, lt, seen),
    ([Nt.Wd.num{j}, Nt.Wd.num{3n}, w], (Nt.Wd.none{}, (St(x, h, m), (put.args(m, r, g, ls, Ss.Slot.cell(Rt.L(4n)), Rt.Op1(Nt.Op.share{}, Rt.L(11n)), j, w, Nu.cell.exp(m, r, g, ls, Rt.L(4n), k, {==}), ev),
      (R.put.none(q, Cs.E.sl(x), m, r, g, a, c, Cs.E.end(x), Cs.fine.place(x, fine), Cs.E.fs(x), linked.put(x, lk), T.Len(xs), j, Some{T.Full{2n, w}}, table.used(xs, m, a, c, slots.used(x, m, new, old, ss, xs, ok)), few, hi, steps),
        (Args(x, p, root, n), (next.args(x, h, m, w1, root, n, k, w5, w6, w7, w8, w9, p, Con{w0, Nt.Wds.snoc(more, Nt.Wd.none{})}, f), {==}))))))))))))))
