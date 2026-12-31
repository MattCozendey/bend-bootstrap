# roles: how a step ends with a message
# =====================================
#
# At the end of a step a role stores where its message is in the word 0. The host reads the bytes from there. A message is
# past all cells, so there can be no memory for it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_input.bend as In
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_major.bend as Mj
import ../../../../Compiler/Runtime/proofs/gc_collect.bend as Cl
import ../../../../Compiler/Runtime/proofs/gc_reach.bend as Re
import ../../../../Compiler/Runtime/proofs/gc_free.bend as Fr
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../Compiler/Runtime/proofs/gc_new.bend as Nw
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../Pair/role.bend as Ro
import ../main.bend as Ma
import ./field_spec.bend as S
import ./field_go.bend as G
import ./field_size.bend as Fz
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./row_bytes.bend as Rb

# The end of a step
# -----------------

# the host reads the message w in the state s
def Says(+w: Ro.Tell, +s: Nt.State) -> Data:
  {Nt.State.read(s) == Some{Ro.Tell.bytes(w)} : Maybe<&2, S.Bytes()>}

# the run r ends the step with the message w, in a state of P; or there is no memory for it, which only a run can come to whose
# memory is not known
def Ends(+l: Gc.Lim, +r: Nt.Res, +w: Ro.Tell, -P: Nt.State -> Data) -> Data:
  Gc.Alt(Gc.And({Hp.Lim.is_none(l) == True{} : Bool}, Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res})),
    Hp.Ex(Nt.State, s => Gc.And({r == Nt.Res.ret{Nt.Status.more(), s} : Nt.Res}, Gc.And(Says(w, s), P(s)))))

# the memory m with the bytes bs from the address a on, and their place in the word 0
def Slot(+bs: S.Bytes(), +a: Nat) -> Nt.Wd:
  Nt.Wd.slot{a, By.len(bs)}

def Sent(+bs: S.Bytes(), +m: T.Mem(), +a: Nat) -> T.Mem():
  Nt.Wds.set(S.Mem.with(bs, m, a), 0n, Slot(bs, a))

# How long fields are
# -------------------

def count.pick(b: Bool, +n: Nat, +j: Nat, h: Gc.Le(n, 1n+j)) -> Gc.Le(Fz.Pick(b, n), 2n+j):
  match b:
    case True{}:
      K.le.of_zero(1n+j)
    case False{}:
      h

def count.five(k: Nat, +x: U32) -> Gc.Le(Fz.Count(k, x), 1n+k):
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      count.pick(U32.is_lt(x, 128), Fz.Count(j, U32.shrn(x, 7n)), j, count.five(j, U32.shrn(x, 7n)))

def field.five(+v: U32) -> Gc.Le(By.len(S.Field(v)), 5n):
  %Equal.sym(Nat, By.len(S.Field(v)), Fz.Count(4n, v), Fz.count.is(4n, v, G.few.all(v))) : Gc.Le(_, 5n)
  count.five(4n, v)

def Fives(vs: Rb.Us()) -> Nat:
  match vs:
    case Nil{}:
      0n
    case Con{_, rest}:
      5n+Fives(rest)

def total.five(vs: Rb.Us(), +k: Nat) -> Gc.Le(Rb.Total(vs, k), Nat.add(Fives(vs), k)):
  match vs:
    case Nil{}:
      K.le.refl(k)
    case Con{+v, +rest}:
      +n = By.len(S.Field(v))
      K.le.trans(Rb.Total(rest, Nat.add(k, n)), Nat.add(Fives(rest), Nat.add(k, n)), 5n+Nat.add(Fives(rest), k), total.five(rest, Nat.add(k, n)),
        L.lin([Fives(rest), k, n], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.C{5n}, L.P{L.V{0n}, L.V{1n}}}, [L.F{L.V{2n}, L.C{5n}}], (field.five(v), Unit{}), {==}))

# LEMMA: the bytes after the fields vs are at most five more for each one
def end.five(+vs: Rb.Us(), +bs: S.Bytes()) -> Gc.Le(By.len(Rb.End(vs, bs)), Nat.add(Fives(vs), By.len(bs))):
  %Rb.total.len(vs, bs) : Gc.Le(_, Nat.add(Fives(vs), By.len(bs)))
  total.five(vs, By.len(bs))

# The word 0
# ----------

def with.len(+bs: S.Bytes(), +m: T.Mem(), +a: Nat) -> By.words(bs, S.Mem.with(bs, m, a), a):
  In.bytes.at(m, a, bs)

# LEMMA: the host reads the bytes that a step sent
def read.sent(+bs: S.Bytes(), +m: T.Mem(), +a: Nat, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, room: S.Room(bs, a, end, g), +f8: {Nt.Nat.fits8(a) == True{} : Bool}) ->
  {Nt.State.read(R.St(Sent(bs, m, a), r, g)) == Some{bs} : Maybe<&2, S.Bytes()>}:
  match room:
    case Tuple{+e, Tuple{_, Tuple{+two, +le}}}:
      +n = {S.Mem.with(bs, m, a) : T.Mem()}
      +k = Nt.Byte.words(By.len(bs))
      Db.read.all(Sent(bs, m, a), Hp.Eng.pages(g), end, a, bs, e, Me.get.same(n, 0n, Slot(bs, a)), f8, le,
        Equal.trans(T.Mem(), Hp.Mem.words(k, Sent(bs, m, a), a), Hp.Mem.words(k, n, a), Nt.Bytes.words(bs), Me.words.high(k, n, 0n, Slot(bs, a), a, K.le.trans(1n, 2n, a, {==}, two)), with.len(bs, m, a)))

# a store in the word 0, which is not the word of the arrays
def store.zero(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +w: Nt.Wd, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +h: Gc.Le(1n, end)) ->
  {Nt.State.store(R.St(m, r, g), 0n, w) == Some{R.St(Nt.Wds.set(m, 0n, w), r, g)} : Maybe<&2, Nt.State>}:
  %Equal.sym(Bool, Nt.Mem.has(0n, Hp.Eng.pages(g)), True{}, K.le.lt(0n, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), (%e : Gc.Le(1n, _); h))) :
    {Nt.State.store.if(_ && True{}, 0n, w, m, Gc.Regs.words(r), Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g)) == Some{R.St(Nt.Wds.set(m, 0n, w), r, g)} : Maybe<&2, Nt.State>}
  {==}

# LEMMA: the code Ret.message ends the step with them
def message.does(+bs: S.Bytes(), +m: T.Mem(), +a: Nat, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, room: S.Room(bs, a, end, g), +f8: {Nt.Nat.fits8(a) == True{} : Bool}, +fn: {Nt.Nat.fits(By.len(bs)) == True{} : Bool},
  +p: Nt.Exp, +x: Nt.Exp, +ls: T.Mem(), +q: Nat, +fs: R.Funs(), hp: {Nt.State.exp(R.St(S.Mem.with(bs, m, a), r, g), p, ls) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>},
  hx: {Nt.State.exp(R.St(S.Mem.with(bs, m, a), r, g), x, ls) == Some{Nt.Wd.num{By.len(bs)}} : Maybe<&2, Nt.Wd>}) ->
  Do.Does(Ma.Ret.message(p, x), q, ls, R.St(S.Mem.with(bs, m, a), r, g), fs, Nt.Res.ret{Nt.Status.more(), R.St(Sent(bs, m, a), r, g)}):
  match room:
    case Tuple{+e, Tuple{_, Tuple{+two, +le}}}:
      +n = {S.Mem.with(bs, m, a) : T.Mem()}
      +s = {R.St(n, r, g) : Nt.State}
      +ae = {K.le.trans(a, Nat.add(Nt.Byte.words(By.len(bs)), a), end, L.le.up(Nt.Byte.words(By.len(bs)), a), le) : Gc.Le(a, end)}
      (0n, (Slot(bs, a), (R.St(Sent(bs, m, a), r, g), ({==}, (
        (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(s, p, ls), Some{Nt.Wd.adr{a}}, hp) : {Nt.Exp.op.run(Nt.Op.slot{}, _, Nt.State.exp(s, x, ls)) == Some{Slot(bs, a)} : Maybe<&2, Nt.Wd>};
          %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(s, x, ls), Some{Nt.Wd.num{By.len(bs)}}, hx) : {Nt.Exp.op.run(Nt.Op.slot{}, Some{Nt.Wd.adr{a}}, _) == Some{Slot(bs, a)} : Maybe<&2, Nt.Wd>};
          O.fit.yes(Slot(bs, a), Nt.Nat.fits8(a) && Nt.Nat.fits(By.len(bs)), K.and.i(Nt.Nat.fits8(a), Nt.Nat.fits(By.len(bs)), f8, fn))),
        (store.zero(n, r, g, end, Slot(bs, a), e, K.le.trans(1n, a, end, K.le.trans(1n, 2n, a, {==}, two), ae)), (Nt.Status.more(), ({==}, {==}))))))))

# More memory
# -----------

# the engine has the memory up to the address e, with a grow to spare, when it is known
def Space(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +e: Nat) -> Data:
  Gc.Alt({Hp.Lim.is_none(l) == True{} : Bool}, Gc.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), e), Nat.mul(max, Nt.Page.words())))

def Has.ensure(+y: Rt.Layout, +fs: R.Funs()) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}

# how the call of Rt.ensure ends. The end of the memory never goes back
def Grew(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +q: Nat, +e: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fs: R.Funs()) -> Data:
  Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Gc.And(Hp.Live(y, l, max, Hp.Regs.ended(r, end), h, new, old), Gc.And(Gc.Le(Gc.Regs.end(r), end),
    Gc.Alt(Gc.And(Gc.Le(e, end), {En.Ensure(q, e, m, r, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, R.St(m, Hp.Regs.ended(r, end), h)} : Nt.Res}),
      Gc.And({Hp.Lim.is_none(l) == True{} : Bool}, {En.Ensure(q, e, m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, R.St(m, Hp.Regs.ended(r, end), h)} : Nt.Res}))))))

def grew.alt(+y: Rt.Layout, +l: Gc.Lim, +q: Nat, +e: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +h: Hp.Eng, +end: Nat, ok: Bool, +fs: R.Funs(),
  +run: {En.Ensure(q, e, m, r, g, fs) == Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), R.St(m, Hp.Regs.ended(r, end), h)} : Nt.Res},
  a: Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(e, end)), Gc.And({ok == False{} : Bool}, {Hp.Lim.is_none(l) == True{} : Bool}))) ->
  Gc.Alt(Gc.And(Gc.Le(e, end), {En.Ensure(q, e, m, r, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, R.St(m, Hp.Regs.ended(r, end), h)} : Nt.Res}),
    Gc.And({Hp.Lim.is_none(l) == True{} : Bool}, {En.Ensure(q, e, m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, R.St(m, Hp.Regs.ended(r, end), h)} : Nt.Res})):
  match ok run a:
    case True{} +run Inl{Tuple{_, le}}:
      Inl{(le, run)}
    case True{} _ Inr{Tuple{e1, _}}:
      K.ft(Gc.Alt(Gc.And(Gc.Le(e, end), {En.Ensure(q, e, m, r, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, R.St(m, Hp.Regs.ended(r, end), h)} : Nt.Res}),
        Gc.And({Hp.Lim.is_none(l) == True{} : Bool}, {En.Ensure(q, e, m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, R.St(m, Hp.Regs.ended(r, end), h)} : Nt.Res})), e1)
    case False{} _ Inl{Tuple{e1, _}}:
      K.ff(Gc.Alt(Gc.And(Gc.Le(e, end), {En.Ensure(q, e, m, r, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, R.St(m, Hp.Regs.ended(r, end), h)} : Nt.Res}),
        Gc.And({Hp.Lim.is_none(l) == True{} : Bool}, {En.Ensure(q, e, m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, R.St(m, Hp.Regs.ended(r, end), h)} : Nt.Res})), e1)
    case False{} +run Inr{Tuple{_, no}}:
      Inr{(no, run)}

def engine.run(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Nat, +e: Nat, +m: T.Mem(), +r: Gc.Regs, +pages: Nat, +top: Nat, +oks: List<&2, Bool>, +fs: R.Funs(), +found: Has.ensure(y, fs), h: En.Engine(Hp.Eng{pages, top, oks}),
  +pg: {Gc.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +steps: Gc.Le(2n+top, q)) -> En.Ensured(y, q, e, m, r, Hp.Eng{pages, top, oks}, fs):
  match h:
    case Tuple{+le, +most}:
      En.ensure.run(q, y, fs, found, Mj.fine.grow(y, fine), e, m, r, pages, top, Me.le.or(e, Gc.Regs.end(r)), oks, pg, le, most, K.le.trans(2n+top, q, Nat.add(q, pages), steps, K.le.add(q, pages)))

def grew.of(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +q: Nat, +e: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fs: R.Funs(), +live: Hp.Live(y, l, max, r, g, new, old), +room: Re.Roomy(y, l, g, e),
  h: En.Ensured(y, q, e, m, r, g, fs)) -> Grew(y, l, max, q, e, m, r, g, new, old, fs):
  (+h, (+end, (+ok, (+run, (+pg, (+gr, (+up, +alt))))))) = h
  (h, (end, (Gr.live.ended(y, l, max, r, g, new, old, live, h, end, pg, gr, up), (up, grew.alt(y, l, q, e, m, r, g, h, end, ok, fs, run, Gr.reached(y, l, g, h, e, end, ok, pg, gr, room, alt))))))

# LEMMA: with a step for each page and two more, the memory reaches e; or it can not
def ensured(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +q: Nat, +e: Nat, +m: T.Mem(), +r: Gc.Regs, g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fs: R.Funs(), +found: Has.ensure(y, fs), +live: Hp.Live(y, l, max, r, g, new, old),
  +space: Space(y, l, max, e), +steps: Gc.Le(2n+max, q)) -> Grew(y, l, max, q, e, m, r, g, new, old, fs):
  match g live:
    case Hp.Eng{+pages, +top, +oks} +live:
      +i = {Hp.Eng{pages, top, oks} : Hp.Eng}
      +em = {Gr.live.max(y, l, max, r, i, new, old, live) : {top == max : Nat}}
      grew.of(y, l, max, q, e, m, r, i, new, old, fs, live, Gr.roomy.of(y, l, i, max, e, Cl.grants.of(y, l, Nil{}, r, i, Gr.live.fits(y, l, max, r, i, new, old, live)), em, space),
        engine.run(y, fine, q, e, m, r, pages, top, oks, fs, found, Gr.live.engine(y, l, max, r, i, new, old, live), Gr.live.pages(y, l, max, r, i, new, old, live), (%Equal.sym(Nat, top, max, em) : Gc.Le(2n+_, q); steps)))

# Where a message can be
# ----------------------

# past all cells, and past the start of the nursery
def hp.start(+y: Rt.Layout, r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, fit: Gc.Regs.fit(y, r, new, old)) -> Gc.Le(Rt.Layout.start(y), Gc.Regs.hp(r)):
  match r fit:
    case Gc.Regs{+hp, _, _, _, _, _, _, _} Inl{Tuple{_, Tuple{fn, _}}}:
      Wr.fit.le(new, Rt.Layout.start(y), hp, fn)
    case Gc.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{_, Tuple{fo, _}}}}:
      K.le.trans(Rt.Layout.start(y), Rt.Layout.old(y), hp, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)), Wr.old.le(from, to, old, Rt.Layout.old(y), hp, fo))

def free.hp(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old)) -> Gc.Le(Gc.Regs.hp(r), Hp.Regs.free(y, r)):
  +a = Hp.Regs.free(y, r)
  L.fst(Gc.Le(Gc.Regs.hp(r), a), Gc.And(Hp.Spots.apart(new, a, 0n), Hp.Spots.apart(old, a, 0n)), Fr.free.apart(y, fine, r, new, old, fit, a, 0n, K.le.refl(a)))

def free.start(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old)) -> Gc.Le(Rt.Layout.start(y), Hp.Regs.free(y, r)):
  K.le.trans(Rt.Layout.start(y), Gc.Regs.hp(r), Hp.Regs.free(y, r), hp.start(y, r, new, old, fit), free.hp(y, fine, r, new, old, fit))

def pick.sum(b: Bool, +top: Nat, +s: Nat, +end: Nat, +cap: Nat, +ask: Nat, +k: Nat, +hk: Gc.Le(k, ask), +ht: Gc.Le(top, end), +hs: Gc.Le(s, Nat.add(end, end)), +he: Gc.Le(end, cap)) -> Gc.Le(Nat.add(k, Bool.pick(Nat, b, top, s)), Nat.add(ask, Nat.add(cap, cap))):
  match b:
    case True{}:
      L.lin([k, top, end, cap, ask], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{4n}, L.P{L.V{3n}, L.V{3n}}}, [L.F{L.V{0n}, L.V{4n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (hk, (ht, (he, Unit{}))), {==})
    case False{}:
      L.lin([k, s, end, cap, ask], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{4n}, L.P{L.V{3n}, L.V{3n}}}, [L.F{L.V{0n}, L.V{4n}}, L.F{L.V{1n}, L.P{L.V{2n}, L.V{2n}}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{2n}, L.V{3n}}], (hk, (hs, (he, (he, Unit{})))), {==})

def spare.sum(+spare: Nat, +hp: Nat, +lim: Nat, +end: Nat, +a: Gc.Le(hp, Nat.add(spare, lim)), +b: Gc.Le(Nat.add(spare, lim), end)) -> Gc.Le(Nat.add(spare, hp), Nat.add(end, end)):
  L.lin([spare, hp, lim, end], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{3n}, L.V{3n}}, [L.F{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, L.F{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}, L.F{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}], (a, (b, (b, Unit{}))), {==})

def top.end(+y: Rt.Layout, r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +e: {Hp.Regs.is_small(y, r) == True{} : Bool}, +fine: Gc.Layout.fine(y), fit: Gc.Regs.fit(y, r, new, old)) -> Gc.Le(Fr.Regs.top(r), Gc.Regs.end(r)):
  match r fit:
    case Gc.Regs{_, _, _, _, _, _, _, _} Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, le}}}}}:
      le
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inr{in}:
      +rs = {Gc.Regs{hp, lim, from, to, top, full, end, next} : Gc.Regs}
      K.ft(Gc.Le(top, end), Equal.trans(Bool, True{}, Hp.Regs.is_small(y, rs), False{}, Equal.sym(Bool, Hp.Regs.is_small(y, rs), True{}, e), Wr.small.no(y, fine, rs, new, old, in)))

def free.sum(b: Bool, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old), +e: {Hp.Regs.is_small(y, r) == b : Bool}, +cap: Nat, +ask: Nat, +k: Nat, +hk: Gc.Le(k, ask), +he: Gc.Le(Gc.Regs.end(r), cap),
  +hs: Gc.Le(Nat.add(Rt.Layout.spare(y), Gc.Regs.hp(r)), Nat.add(Gc.Regs.end(r), Gc.Regs.end(r)))) -> Gc.Le(Nat.add(k, Hp.Regs.free(y, r)), Nat.add(ask, Nat.add(cap, cap))):
  match b:
    case True{}:
      %Equal.sym(Nat, Hp.Regs.free(y, r), Fr.Regs.top(r), Fr.free.of(y, r, True{}, e)) : Gc.Le(Nat.add(k, _), Nat.add(ask, Nat.add(cap, cap)))
      pick.sum(True{}, Fr.Regs.top(r), Nat.add(Rt.Layout.spare(y), Gc.Regs.hp(r)), Gc.Regs.end(r), cap, ask, k, hk, top.end(y, r, new, old, e, fine, fit), hs, he)
    case False{}:
      %Equal.sym(Nat, Hp.Regs.free(y, r), Nat.add(Rt.Layout.spare(y), Gc.Regs.hp(r)), Fr.free.of(y, r, False{}, e)) : Gc.Le(Nat.add(k, _), Nat.add(ask, Nat.add(cap, cap)))
      pick.sum(False{}, 0n, Nat.add(Rt.Layout.spare(y), Gc.Regs.hp(r)), Gc.Regs.end(r), cap, ask, k, hk, K.le.of_zero(Gc.Regs.end(r)), hs, he)

def free.twice(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old)) -> Gc.Le(Nat.add(Rt.Layout.spare(y), Gc.Regs.hp(r)), Nat.add(Gc.Regs.end(r), Gc.Regs.end(r))):
  spare.sum(Rt.Layout.spare(y), Gc.Regs.hp(r), Hp.Regs.lim(r), Gc.Regs.end(r), Nw.hp.most(y, fine, r, new, old, fit), L.snd(Gc.Le(4n, Gc.Regs.end(r)), Gc.Le(Hp.Regs.most(y, r), Gc.Regs.end(r)), Ce.end.of(y, fine, r, new, old, fit)))

# LEMMA: some words more than the address of a message is a number of the machine
def free.fits(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, l, max, r, g, new, old), +k: Nat, +hk: Gc.Upto(k, Gc.Ask.most())) -> {Nt.Nat.fits(Nat.add(k, Hp.Regs.free(y, r))) == True{} : Bool}:
  Fr.near.live(y, l, max, r, g, new, old, live, Nat.add(k, Hp.Regs.free(y, r)),
    free.sum(Hp.Regs.is_small(y, r), y, fine, r, new, old, Wr.live.fit(y, l, max, r, g, new, old, live), {==}, Nat.mul(Hp.Eng.max(g), Nt.Page.words()), U32.to_nat(Gc.Ask.most()), k, Ft.upto.le(k, Gc.Ask.most(), hk), Fr.end.cap(y, l, max, r, g, new, old, live), free.twice(y, fine, r, new, old, Wr.live.fit(y, l, max, r, g, new, old, live))))
