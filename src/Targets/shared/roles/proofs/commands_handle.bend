# roles: the run of a handle
# ==========================
#
# Each slice: its cell, the values of its children, its block, and the slot of the cell.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Pr
import ../names.bend as Nm
import ../codec.bend as Cd
import ../block.bend as Bl
import ../slots.bend as Ss
import ../commands.bend as Cm
import ./names_spec.bend as Ns
import ./field_spec.bend as S
import ./block_spec.bend as Bs
import ./block_items.bend as I
import ./row_bytes.bend as Rb
import ./says_row.bend as Sr
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./slots_number.bend as Nu
import ./commands_evict.bend as Ev
import ./commands_kids.bend as Kd
import ./read_state.bend as St
import ./read_words.bend as Rw
import ./read_ctor.bend as Ct
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./commands_held.bend as C
import ./commands_state.bend as V
import ./commands_read.bend as Rd
import ./commands_handle_spec.bend as Hs


# The functions
# -------------

def fun.handle(+k: Hs.Kit, +v: V.Env, fd: Hs.Linked(k, v)) -> {Nt.Fun.find(Hs.J.fs(k), Nt.Fn.rt{Cm.Code.handle(Hs.J.b(k))}) == Some{Cm.Fun.handle(Hs.Ways(k, v))} : Maybe<&2, Nt.Fun>}:
  (((x, _), _), _) = fd
  x

def fun.kids(+k: Hs.Kit, +v: V.Env, fd: Hs.Linked(k, v)) -> Kd.Found(Hs.J.b(k), Hs.J.cd(k), Hs.J.bl(k), Hs.J.sl(k), V.E.a(v), V.E.c(v), Hs.J.fs(k)):
  (((_, (x, _)), ((y, _), _)), _) = fd
  (x, y)

def fun.put(+k: Hs.Kit, +v: V.Env, fd: Hs.Linked(k, v)) -> {Nt.Fun.find(Hs.J.fs(k), Nt.Fn.rt{Ss.Code.put(Hs.J.sl(k))}) == Some{Ss.Fun.put(Hs.J.sl(k), Ss.Slots{V.E.a(v), V.E.c(v)})} : Maybe<&2, Nt.Fun>}:
  ((_, (_, (x, _))), _) = fd
  x

def fun.free(+k: Hs.Kit, +v: V.Env, fd: Hs.Linked(k, v)) -> {Nt.Fun.find(Hs.J.fs(k), Nt.Fn.rt{Ss.Code.free(Hs.J.sl(k))}) == Some{Ss.Fun.free(Hs.J.sl(k), Ss.Slots{V.E.a(v), V.E.c(v)})} : Maybe<&2, Nt.Fun>}:
  ((_, (_, (_, (x, _)))), _) = fd
  x

def fun.trim(+k: Hs.Kit, +v: V.Env, fd: Hs.Linked(k, v)) -> {Nt.Fun.find(Hs.J.fs(k), Nt.Fn.rt{Ss.Code.trim(Hs.J.sl(k))}) == Some{Ss.Fun.trim(Hs.J.sl(k), Ss.Slots{V.E.a(v), V.E.c(v)})} : Maybe<&2, Nt.Fun>}:
  ((_, (_, (_, (_, (x, _))))), _) = fd
  x

def fun.fine(+k: Hs.Kit, +v: V.Env, fd: Hs.Linked(k, v)) -> Ns.Names.fine(Hs.J.ns(k)):
  (_, (x, _)) = fd
  x

def fun.taker(+k: Hs.Kit, +v: V.Env, fd: Hs.Linked(k, v)) -> Rd.Taker.in(Hs.J.t(k), Hs.J.bl(k), Hs.J.ns(k), Hs.J.us(k), V.E.cs(v), Hs.J.fs(k)):
  (_, (_, x)) = fd
  x

# The machine
# -----------

def place.end(+a: Nat, +c: Nat, +end: Nat, +g: Hp.Eng, p: R.Place(a, c, end, g)) -> {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}:
  (x, _) = p
  x

def place.cap(+a: Nat, +c: Nat, +end: Nat, +g: Hp.Eng, p: R.Place(a, c, end, g)) -> Ft.Cap(Gc.Pages.most(), end):
  (_, (x, _)) = p
  x

def ok.end(+v: V.Env, +ok: V.Ok(v)) -> {V.E.end(v) == Nat.mul(Hp.Eng.pages(V.E.g(v)), Nt.Page.words()) : Nat}:
  place.end(V.E.a(v), V.E.c(v), V.E.end(v), V.E.g(v), V.ok.place(v, ok))

def ok.cap(+v: V.Env, +ok: V.Ok(v)) -> Ft.Cap(Gc.Pages.most(), V.E.end(v)):
  place.cap(V.E.a(v), V.E.c(v), V.E.end(v), V.E.g(v), V.ok.place(v, ok))

def ok.fits(+v: V.Env, +ok: V.Ok(v), +n: Nat, +le: Gc.Le(n, V.E.end(v))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  Ft.below(n, V.E.end(v), ok.cap(v, ok), le)

# a state with its slots
def Fits(+v: V.Env, +h: Nat) -> Data:
  Gc.And(Gc.Le(V.E.last(v), h), Gc.Le(h, V.E.most(v)))

def ok.low(+v: V.Env, +ok: V.Ok(v), +h: Nat, f: Fits(v, h)) -> Gc.Le(32n, V.E.end(v)):
  match f:
    case Tuple{+a, +b}:
      K.le.trans(32n, h, V.E.end(v), K.le.trans(32n, V.E.e(v), h, V.ok.low.e(v, ok), K.le.trans(V.E.e(v), V.E.last(v), h, L.le.up(V.E.words(v), V.E.e(v)), a)), K.le.trans(h, V.E.most(v), V.E.end(v), b, V.ok.most(v, ok)))

def ok.last(+v: V.Env, +ok: V.Ok(v), +h: Nat, f: Fits(v, h)) -> Gc.Le(V.E.last(v), V.E.end(v)):
  match f:
    case Tuple{+a, +b}: K.le.trans(V.E.last(v), h, V.E.end(v), a, K.le.trans(h, V.E.most(v), V.E.end(v), b, V.ok.most(v, ok)))

def ok.room(+v: V.Env, +ok: V.Ok(v), +le: Gc.Le(V.E.last(v), V.E.end(v))) -> S.Room(V.E.all(v), V.E.e(v), V.E.end(v), V.E.g(v)):
  (ok.end(v, ok), (ok.cap(v, ok), (K.le.trans(2n, 32n, V.E.e(v), {==}, V.ok.low.e(v, ok)), le)))

# the row, after the bytes bs and before the bytes cs
def Cuts(+v: V.Env, +bs: S.Bytes(), +cs: S.Bytes()) -> Data:
  {S.Plus(bs, cs) == V.E.all(v) : S.Bytes()}

def held.row(+v: V.Env, +ok: V.Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Fits(v, h), +t: V.Held(v, got, h, m, new, old, ss, xs), +bs: S.Bytes(), +cs: S.Bytes(), +e: Cuts(v, bs, cs)) -> Ev.Row(S.Plus(bs, cs), m, V.E.e(v), V.E.a(v), V.E.c(v), V.E.end(v), V.E.g(v)):
  %Equal.sym(S.Bytes(), S.Plus(bs, cs), V.E.all(v), e) : Ev.Row(_, m, V.E.e(v), V.E.a(v), V.E.c(v), V.E.end(v), V.E.g(v))
  (ok.room(v, ok, ok.last(v, ok, h, f)), (V.held.words(v, got, h, m, new, old, ss, xs, t), V.ok.row(v, ok)))

def cuts.name(+v: V.Env, +bs: S.Bytes(), +w: U32, +cs: S.Bytes(), +e: Cuts(v, bs, Rb.Name(w, cs))) -> Cuts(v, S.Plus(bs, S.Field(w)), cs):
  Equal.trans(S.Bytes(), S.Plus(S.Plus(bs, S.Field(w)), cs), S.Plus(bs, Rb.Name(w, cs)), V.E.all(v), Equal.sym(S.Bytes(), S.Plus(bs, Rb.Name(w, cs)), S.Plus(S.Plus(bs, S.Field(w)), cs), Kd.bytes.next(w, bs, cs)), e)

def cuts.names(+v: V.Env, +bs: S.Bytes(), +ns: List<&2, U32>, +cs: S.Bytes(), +e: Cuts(v, bs, Rb.Names(ns, cs))) -> Cuts(v, Rb.End(ns, bs), cs):
  Equal.trans(S.Bytes(), S.Plus(Rb.End(ns, bs), cs), S.Plus(bs, Rb.Names(ns, cs)), V.E.all(v), Rb.end.is(ns, bs, cs), e)

def cuts.body(+v: V.Env, +bs: S.Bytes(), +ds: S.Bytes(), +cs: S.Bytes(), +e: Cuts(v, bs, S.Plus(ds, cs))) -> Cuts(v, S.Plus(bs, ds), cs):
  Equal.trans(S.Bytes(), S.Plus(S.Plus(bs, ds), cs), S.Plus(bs, S.Plus(ds, cs)), V.E.all(v), Rb.plus.plus(bs, ds, cs), e)

# a part of the row is not longer than a U32 can say
def cuts.len(+v: V.Env, +bs: S.Bytes(), +cs: S.Bytes(), +e: Cuts(v, bs, cs)) -> Gc.Le(By.len(cs), By.len(V.E.all(v))):
  %e : Gc.Le(By.len(cs), By.len(_))
  %Equal.sym(Nat, By.len(S.Plus(bs, cs)), Nat.add(By.len(bs), By.len(cs)), K.len.app(Word(8n), bs, cs)) : Gc.Le(By.len(cs), _)
  L.le.up(By.len(bs), By.len(cs))

def count.is(+v: V.Env, +ok: V.Ok(v), +h: Nat, +f: Fits(v, h), +n: Nat, +bs: S.Bytes(), +cs: S.Bytes(), +e: Cuts(v, bs, cs), +le: Gc.Le(n, By.len(cs))) -> {U32.to_nat(Sr.Count(n)) == n : Nat}:
  U.to.from(n, Sr.short.le(n, V.E.all(v), K.le.trans(n, By.len(cs), By.len(V.E.all(v)), le, cuts.len(v, bs, cs, e)), Sr.room.short(V.E.all(v), V.E.e(v), V.E.end(v), V.E.g(v), ok.room(v, ok, ok.last(v, ok, h, f)))))

# The slots
# ---------

def table.of(+ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +a: Nat, +c: Nat, h: H.Table(ss, xs, m, new, old, a, c)) -> T.Table(xs, m, a, c):
  (x, _) = h
  x

def table.used(+xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat, h: T.Table(xs, m, a, c)) -> T.Used(m, T.Len(xs)):
  (x, _) = h
  x

def table.held(+ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +a: Nat, +c: Nat, h: H.Table(ss, xs, m, new, old, a, c)) -> H.Seens.held(ss, xs, m, new, old):
  (_, (_, x)) = h
  x

def Fars(+n: Nat, +i: Nat) -> Data:
  Hp.Ex(Nat, j => Gc.And(R.Far(j, n, i), Gc.Le(j, 1n+i)))

def sub.le(+a: Nat, +b: Nat, +h: Gc.Le(a, b)) -> Gc.Le(Nat.sub(b, a), b):
  +e = {I.sub.up(a, b, h) : {Nat.add(Nat.sub(b, a), a) == b : Nat}}
  K.le.trans(Nat.sub(b, a), Nat.add(Nat.sub(b, a), a), b, K.le.add(Nat.sub(b, a), a), L.le.eq(Nat.add(Nat.sub(b, a), a), b, e))

def fars(b: Bool, +n: Nat, +i: Nat, +e: {Nat.is_lt(i, n) == b : Bool}) -> Fars(n, i):
  match b:
    case True{}: (0n, (K.lt.le(i, n, e), K.le.of_zero(1n+i)))
    case False{}: (1n+Nat.sub(i, n), (I.sub.up(n, i, K.lt.not(i, n, e)), sub.le(n, i, K.lt.not(i, n, e))))

# The end of a slice
# ------------------

def Next(+b: Nat) -> Nt.Ins:
  Rt.Go(Cm.Code.handle(b), [Rt.L(0n), Rt.L(10n), Rt.L(2n), Rt.Sub(Rt.L(3n), Rt.N(1n))])

def Lost(+b: Nat, +sl: Nat) -> Nt.Ins:
  Ss.Slot.free(sl, Ss.Slot.cell(Rt.L(4n)), Next(b))

# the words of a slice: the row, the cell, and what follows
def Words(+e: Nat, +x: Nt.Wd, +root: U32, +n: Nat, +cell: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +w9: Nt.Wd, +y: Nat, +ts: T.Mem()) -> T.Mem():
  Con{Nt.Wd.adr{e}, Con{x, Con{S.Wd.u32(root), Con{Nt.Wd.num{1n+n}, Con{S.Wd.u32(cell), Con{w5, Con{w6, Con{w7, Con{w8, Con{w9, Con{Nt.Wd.num{y}, ts}}}}}}}}}}}


# the run z is the run of the slices after it, with the cells got
def Stepped(+k: Hs.Kit, +v: V.Env, +u: Nat, +got: Pr.Blocks(), +h: Nat, +top: Nat, +ws: T.Mem(), +z: Nt.Res) -> Data:
  Hp.Ex(T.Mem(), m => Hp.Ex(Nat, i => Hp.Ex(C.Spots(), new => Hp.Ex(C.Spots(), old => Hp.Ex(H.Seens(), ss => Hp.Ex(T.Slots(), xs =>
    Gc.And({z == Hs.Run(k, v, u, ws, i, m) : Nt.Res}, Gc.And(Gc.And(Gc.Le(h, i), Gc.Le(i, top)), V.Held(v, got, i, m, new, old, ss, xs)))))))))

def Goes(+c: Nt.Ins, +k: Hs.Kit, +v: V.Env, +u: Nat, +ls: T.Mem(), +i: Nat, +m: T.Mem(), +got: Pr.Blocks(), +h: Nat, +top: Nat, +ws: T.Mem()) -> Data:
  Hp.Ex(Nt.Res, z => Gc.And(Do.Does(c, u, ls, Hs.At(v, i, m), Hs.J.fs(k), z), Stepped(k, v, u, got, h, top, ws, z)))

def next.args(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +x: Nt.Wd, +root: U32, +n: Nat, +cell: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +w9: Nt.Wd, +y: Nat, +ts: T.Mem(), +e: Nat, +fn: {Nt.Nat.fits(n) == True{} : Bool}) -> {Nt.State.exps(R.St(m, r, g), [Rt.L(0n), Rt.L(10n), Rt.L(2n), Rt.Sub(Rt.L(3n), Rt.N(1n))], Words(e, x, root, n, cell, w5, w6, w7, w8, w9, y, ts)) == Some{Hs.Args(e, y, root, n)} : Maybe<&2, T.Mem()>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+n}, Nt.Wd.num{1n}), Some{Nt.Wd.num{n}}, Ev.less.one(n, fn)) : {Nt.Wds.cons(Some{Nt.Wd.adr{e}}, Nt.Wds.cons(Some{Nt.Wd.num{y}}, Nt.Wds.cons(Some{S.Wd.u32(root)}, Nt.Wds.cons(_, Some{Nil{}})))) == Some{Hs.Args(e, y, root, n)} : Maybe<&2, T.Mem()>}
  {==}

def next(+k: Hs.Kit, +v: V.Env, +u: Nat, +x: Nt.Wd, +root: U32, +n: Nat, +cell: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +w9: Nt.Wd, +y: Nat, +ts: T.Mem(), +fn: {Nt.Nat.fits(n) == True{} : Bool}, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +h0: Nat, +top: Nat, +lo: Gc.Le(h0, h), +hi: Gc.Le(h, top), t: V.Held(v, got, h, m, new, old, ss, xs)) -> Goes(Next(Hs.J.b(k)), k, v, u, Words(V.E.e(v), x, root, n, cell, w5, w6, w7, w8, w9, y, ts), h, m, got, h0, top, Hs.Args(V.E.e(v), y, root, n)):
  (Hs.Run(k, v, u, Hs.Args(V.E.e(v), y, root, n), h, m), ((Hs.Args(V.E.e(v), y, root, n), (next.args(m, V.E.at(v, h), V.E.g(v), x, root, n, cell, w5, w6, w7, w8, w9, y, ts, V.E.e(v), fn), {==})), (m, (h, (new, (old, (ss, (xs, ({==}, ((lo, hi), t))))))))))

def after.free(+k: Hs.Kit, +v: V.Env, +u: Nat, +ls: T.Mem(), +h: Nat, +m: T.Mem(), +o: T.Mem(), +i: Nat, +got: Pr.Blocks(), +h0: Nat, +top: Nat, +ws: T.Mem(), +he: {Nt.State.exps(Hs.At(v, h, m), [Ss.Slot.cell(Rt.L(4n))], ls) == Some{[Nt.Wd.num{i}]} : Maybe<&2, T.Mem()>},
  +hr: {Gc.Fn.run(u, Nt.Fn.rt{Ss.Code.free(Hs.J.sl(k))}, [Nt.Wd.num{i}], Hs.At(v, h, m), Hs.J.fs(k)) == Nt.Res.ret{Nt.Wd.num{0n}, Hs.At(v, h, o)} : Nt.Res}, g: Goes(Next(Hs.J.b(k)), k, v, u, Nt.Wds.snoc(ls, Nt.Wd.num{0n}), h, o, got, h0, top, ws)) ->
  Goes(Lost(Hs.J.b(k), Hs.J.sl(k)), k, v, u, ls, h, m, got, h0, top, ws):
  (+z, (d, p)) = g
  (z, (([Nt.Wd.num{i}], (Nt.Wd.num{0n}, (Hs.At(v, h, o), (he, (hr, d))))), p))

# the cell gets no value
def lost(+k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +fd: Hs.Linked(k, v), +u: Nat, +x: Nt.Wd, +root: U32, +n: Nat, +cell: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +w9: Nt.Wd, +y: Nat, +ts: T.Mem(), +fn: {Nt.Nat.fits(n) == True{} : Bool}, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +h0: Nat, +top: Nat, +lo: Gc.Le(h0, h), +hi: Gc.Le(h, top), +i: B.Item, +steps: Gc.Le(2n+V.E.c(v), u), +t: V.Held(v, got, h, m, new, old, ss, xs)) ->
  Goes(Lost(Hs.J.b(k), Hs.J.sl(k)), k, v, u, Words(V.E.e(v), x, root, n, cell, w5, w6, w7, w8, w9, y, ts), h, m, Pr.Table.put(~B.Item, got, cell, i), h0, top, Hs.Args(V.E.e(v), y, root, n)):
  +c = V.E.c(v)
  +a = V.E.a(v)
  +j = Nu.Cell(cell)
  +b = Nat.is_lt(j, T.Len(xs))
  +tb = {V.held.table(v, got, h, m, new, old, ss, xs, t) : H.Table(ss, xs, m, new, old, a, c)}
  +hc = {V.table.few(ss, xs, m, new, old, a, c, tb) : Gc.Le(T.Len(xs), c)}
  +o = {Fe.Free.mem(b, xs, m, a, c, j) : T.Mem()}
  +ls = Words(V.E.e(v), x, root, n, cell, w5, w6, w7, w8, w9, y, ts)
  after.free(k, v, u, ls, h, m, o, j, Pr.Table.put(~B.Item, got, cell, i), h0, top, Hs.Args(V.E.e(v), y, root, n),
    Ev.one.arg(m, V.E.at(v, h), V.E.g(v), ls, Ss.Slot.cell(Rt.L(4n)), j, Nu.cell.exp(m, V.E.at(v, h), V.E.g(v), ls, Rt.L(4n), cell, {==})),
    Fe.free.run(b, u, Hs.J.sl(k), xs, m, V.E.at(v, h), V.E.g(v), a, c, V.E.end(v), V.ok.place(v, ok), Hs.J.fs(k), fun.free(k, v, fd), fun.trim(k, v, fd), j, {==}, table.of(ss, xs, m, new, old, a, c, tb), K.le.trans(2n+T.Len(xs), 2n+c, u, hc, steps)),
    next(k, v, u, x, root, n, cell, w5, w6, w7, w8, w9, y, Nt.Wds.snoc(ts, Nt.Wd.num{0n}), fn, Pr.Table.put(~B.Item, got, cell, i), h, o, new, old, Ts.Free(b, ss, j), Fe.Free(b, xs, j), h0, top, lo, hi,
      V.held.lost(v, ok, got, h, m, new, old, ss, xs, cell, i, b, {==}, V.held.quiet(v, ok, got, h, m, new, old, ss, xs, t), t)))

# The slot gets a value
# ---------------------

def Some.word(+w: Nt.Wd) -> Data:
  {Nt.Test.run(Nt.Test.none{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}

def some.word(w: Nt.Wd, h: Rw.Shares(w)) -> Some.word(w):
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
    case Nt.Wd.arr{+x0, +x1, +x2, +x3} _: {==}
    case Nt.Wd.none{} e: K.none.some(Nt.Wd, Some.word(Nt.Wd.none{}), Nt.Wd.with_u(Nt.Wd.none{}, False{}), e)
    case Nt.Wd.fwd{+x0} e: K.none.some(Nt.Wd, Some.word(Nt.Wd.fwd{x0}), Nt.Wd.with_u(Nt.Wd.fwd{x0}, False{}), e)
    case Nt.Wd.adr{+x0} e: K.none.some(Nt.Wd, Some.word(Nt.Wd.adr{x0}), Nt.Wd.with_u(Nt.Wd.adr{x0}, False{}), e)
    case Nt.Wd.num{+x0} e: K.none.some(Nt.Wd, Some.word(Nt.Wd.num{x0}), Nt.Wd.with_u(Nt.Wd.num{x0}, False{}), e)
    case Nt.Wd.flat{+x0, +x1} e: K.none.some(Nt.Wd, Some.word(Nt.Wd.flat{x0, x1}), Nt.Wd.with_u(Nt.Wd.flat{x0, x1}, False{}), e)
    case Nt.Wd.slot{+x0, +x1} e: K.none.some(Nt.Wd, Some.word(Nt.Wd.slot{x0, x1}), Nt.Wd.with_u(Nt.Wd.slot{x0, x1}, False{}), e)
    case Nt.Wd.raw{+x0} e: K.none.some(Nt.Wd, Some.word(Nt.Wd.raw{x0}), Nt.Wd.with_u(Nt.Wd.raw{x0}, False{}), e)
    case Nt.Wd.hdr{+x0, +x1} e: K.none.some(Nt.Wd, Some.word(Nt.Wd.hdr{x0, x1}), Nt.Wd.with_u(Nt.Wd.hdr{x0, x1}, False{}), e)

def Put(+b: Nat, +sl: Nat) -> Nt.Ins:
  Ss.Slot.put(sl, Ss.Slot.cell(Rt.L(4n)), Ss.State.value{}, Rt.Op1(Nt.Op.share{}, Rt.L(11n)), Next(b))

def Kept(+b: Nat, +sl: Nat) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(11n), Lost(b, sl), Put(b, sl))

def Full(+w: Nt.Wd) -> T.Slot():
  Some{T.Full{2n, w}}

def put.args(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +e: Nat, +x: Nt.Wd, +root: U32, +n: Nat, +cell: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +w9: Nt.Wd, +y: Nat, +ts: T.Mem(), +w: Nt.Wd, +sh: Rw.Shares(w), +et: {ts == [w] : T.Mem()}) ->
  {Nt.State.exps(R.St(m, r, g), [Ss.Slot.cell(Rt.L(4n)), Rt.N(Ss.State.number(Ss.State.value{})), Rt.Op1(Nt.Op.share{}, Rt.L(11n))], Words(e, x, root, n, cell, w5, w6, w7, w8, w9, y, ts)) == Some{R.Put.args(Nu.Cell(cell), Full(Nt.Wd.with_u(w, False{})))} : Maybe<&2, T.Mem()>}:
  %Equal.sym(T.Mem(), ts, [w], et) : {Nt.State.exps(R.St(m, r, g), [Ss.Slot.cell(Rt.L(4n)), Rt.N(Ss.State.number(Ss.State.value{})), Rt.Op1(Nt.Op.share{}, Rt.L(11n))], Words(e, x, root, n, cell, w5, w6, w7, w8, w9, y, _)) == Some{R.Put.args(Nu.Cell(cell), Full(Nt.Wd.with_u(w, False{})))} : Maybe<&2, T.Mem()>}
  +ls = Words(e, x, root, n, cell, w5, w6, w7, w8, w9, y, [w])
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Ss.Slot.cell(Rt.L(4n)), ls), Some{Nt.Wd.num{Nu.Cell(cell)}}, Nu.cell.exp(m, r, g, ls, Rt.L(4n), cell, {==})) :
    {Nt.Wds.cons(_, Nt.Wds.cons(Some{Nt.Wd.num{3n}}, Nt.Wds.cons(Nt.Op.run(Nt.Op.share{}, w, Nt.Wd.none{}), Some{Nil{}}))) == Some{R.Put.args(Nu.Cell(cell), Full(Nt.Wd.with_u(w, False{})))} : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.share{}, w, Nt.Wd.none{}), Some{Nt.Wd.with_u(w, False{})}, sh) :
    {Nt.Wds.cons(Some{Nt.Wd.num{Nu.Cell(cell)}}, Nt.Wds.cons(Some{Nt.Wd.num{3n}}, Nt.Wds.cons(_, Some{Nil{}}))) == Some{R.Put.args(Nu.Cell(cell), Full(Nt.Wd.with_u(w, False{})))} : Maybe<&2, T.Mem()>}
  {==}

def after.put(+k: Hs.Kit, +v: V.Env, +u: Nat, +ls: T.Mem(), +h: Nat, +m: T.Mem(), +o: T.Mem(), +i: Nat, +s: T.Slot(), +w: Nt.Wd, +got: Pr.Blocks(), +h0: Nat, +top: Nat, +ws: T.Mem(),
  +he: {Nt.State.exps(Hs.At(v, h, m), [Ss.Slot.cell(Rt.L(4n)), Rt.N(Ss.State.number(Ss.State.value{})), Rt.Op1(Nt.Op.share{}, Rt.L(11n))], ls) == Some{R.Put.args(i, s)} : Maybe<&2, T.Mem()>},
  +hr: {Gc.Fn.run(u, Nt.Fn.rt{Ss.Code.put(Hs.J.sl(k))}, R.Put.args(i, s), Hs.At(v, h, m), Hs.J.fs(k)) == Nt.Res.ret{w, Hs.At(v, h, o)} : Nt.Res}, g: Goes(Next(Hs.J.b(k)), k, v, u, Nt.Wds.snoc(ls, w), h, o, got, h0, top, ws)) ->
  Goes(Put(Hs.J.b(k), Hs.J.sl(k)), k, v, u, ls, h, m, got, h0, top, ws):
  (+z, (d, p)) = g
  (z, ((R.Put.args(i, s), (w, (Hs.At(v, h, o), (he, (hr, d))))), p))

def cell.past(+v: V.Env, +ok: V.Ok(v), +cell: U32, +ge: Gc.Le(Nu.Room(), U32.to_nat(cell))) -> Gc.Le(V.E.c(v), Nu.Cell(cell)):
  %Equal.sym(Nat, V.E.c(v), Nat.mul(2n, Nu.Room()), V.ok.count(v, ok)) : Gc.Le(_, Nu.Cell(cell))
  %Nu.count.is() : Gc.Le(_, Nu.Cell(cell))
  L.snd(Gc.Le(U32.to_nat(Ss.Slots.count()), Nu.Ticket(cell)), Gc.Le(U32.to_nat(Ss.Slots.count()), Nu.Cell(cell)), Nu.past(cell, ge))

def put.in(+k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +fd: Hs.Linked(k, v), +u: Nat, +x: Nt.Wd, +root: U32, +n: Nat, +cell: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +w9: Nt.Wd, +y: Nat, +ts: T.Mem(), +w: Nt.Wd, +et: {ts == [w] : T.Mem()}, +fn: {Nt.Nat.fits(n) == True{} : Bool}, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +h0: Nat, +top: Nat, +lo: Gc.Le(h0, h), +hi: Gc.Le(h, top), +i: B.Item, +f: Fl.Val, +made: H.Item.made(i, V.E.cs(v), f), +good: {Re.Val.is_good(f, Re.Place.value{}) == True{} : Bool},
  +sh: Rw.Shares(w), +hw: Ah.Holds(Re.Tree.of(f), m, new, old, Nt.Wd.with_u(w, False{})), +steps: Gc.Le(2n+V.E.c(v), u), +t: V.Held(v, got, h, m, new, old, ss, xs), +lt: Gc.Le(1n+U32.to_nat(cell), Nu.Room()), j: Fars(T.Len(xs), Nu.Cell(cell))) ->
  Goes(Put(Hs.J.b(k), Hs.J.sl(k)), k, v, u, Words(V.E.e(v), x, root, n, cell, w5, w6, w7, w8, w9, y, ts), h, m, Pr.Table.put(~B.Item, got, cell, i), h0, top, Hs.Args(V.E.e(v), y, root, n)):
  match j:
    case Tuple{+j, Tuple{+far, +jl}}:
      +a = V.E.a(v)
      +c = V.E.c(v)
      +l = T.Len(xs)
      +p = Nu.Cell(cell)
      +w2 = {Nt.Wd.with_u(w, False{}) : Nt.Wd}
      +o = {R.Put.mem(j, m, a, c, l, p, Full(w2)) : T.Mem()}
      +tb = {table.of(ss, xs, m, new, old, a, c, V.held.table(v, got, h, m, new, old, ss, xs, t)) : T.Table(xs, m, a, c)}
      +pc = {V.cell.in(v, ok, cell, lt) : Gc.Le(1n+p, c)}
      after.put(k, v, u, Words(V.E.e(v), x, root, n, cell, w5, w6, w7, w8, w9, y, ts), h, m, o, p, Full(w2), Nt.Wd.num{0n}, Pr.Table.put(~B.Item, got, cell, i), h0, top, Hs.Args(V.E.e(v), y, root, n), put.args(m, V.E.at(v, h), V.E.g(v), V.E.e(v), x, root, n, cell, w5, w6, w7, w8, w9, y, ts, w, sh, et),
        R.put.run(j, u, Hs.J.sl(k), m, V.E.at(v, h), V.E.g(v), a, c, V.E.end(v), V.ok.place(v, ok), Hs.J.fs(k), fun.put(k, v, fd), l, p, Full(w2), table.used(xs, m, a, c, tb), pc, far, K.le.trans(1n+j, 2n+c, u, K.le.trans(1n+j, 1n+c, 2n+c, K.le.trans(j, 1n+p, c, jl, pc), L.le.up(1n, 1n+c)), steps)),
        next(k, v, u, x, root, n, cell, w5, w6, w7, w8, w9, y, Nt.Wds.snoc(ts, Nt.Wd.num{0n}), fn, Pr.Table.put(~B.Item, got, cell, i), h, o, new, old, Ts.Put(ss, p, Some{H.Seen{2n, f}}), T.Put(xs, p, Full(w2)), h0, top, lo, hi,
          V.held.put(v, ok, got, h, m, new, old, ss, xs, cell, i, f, w2, j, lt, far, made, good, hw, V.held.quiet(v, ok, got, h, m, new, old, ss, xs, t), t)))

def put.out(+k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +fd: Hs.Linked(k, v), +u: Nat, +x: Nt.Wd, +root: U32, +n: Nat, +cell: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +w9: Nt.Wd, +y: Nat, +ts: T.Mem(), +w: Nt.Wd, +et: {ts == [w] : T.Mem()}, +fn: {Nt.Nat.fits(n) == True{} : Bool}, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +h0: Nat, +top: Nat, +lo: Gc.Le(h0, h), +hi: Gc.Le(h, top), +i: B.Item, +sh: Rw.Shares(w), +steps: Gc.Le(2n+V.E.c(v), u), +t: V.Held(v, got, h, m, new, old, ss, xs), +ge: Gc.Le(Nu.Room(), U32.to_nat(cell))) ->
  Goes(Put(Hs.J.b(k), Hs.J.sl(k)), k, v, u, Words(V.E.e(v), x, root, n, cell, w5, w6, w7, w8, w9, y, ts), h, m, Pr.Table.put(~B.Item, got, cell, i), h0, top, Hs.Args(V.E.e(v), y, root, n)):
  +a = V.E.a(v)
  +c = V.E.c(v)
  +l = T.Len(xs)
  +p = Nu.Cell(cell)
  +w2 = {Nt.Wd.with_u(w, False{}) : Nt.Wd}
  +ht = {V.held.table(v, got, h, m, new, old, ss, xs, t) : H.Table(ss, xs, m, new, old, a, c)}
  +tb = {table.of(ss, xs, m, new, old, a, c, ht) : T.Table(xs, m, a, c)}
  +hc = {V.table.few(ss, xs, m, new, old, a, c, ht) : Gc.Le(l, c)}
  +cp = {cell.past(v, ok, cell, ge) : Gc.Le(c, p)}
  after.put(k, v, u, Words(V.E.e(v), x, root, n, cell, w5, w6, w7, w8, w9, y, ts), h, m, m, p, Full(w2), Nt.Wd.none{}, Pr.Table.put(~B.Item, got, cell, i), h0, top, Hs.Args(V.E.e(v), y, root, n), put.args(m, V.E.at(v, h), V.E.g(v), V.E.e(v), x, root, n, cell, w5, w6, w7, w8, w9, y, ts, w, sh, et),
    R.put.none(u, Hs.J.sl(k), m, V.E.at(v, h), V.E.g(v), a, c, V.E.end(v), V.ok.place(v, ok), Hs.J.fs(k), fun.put(k, v, fd), l, p, Full(w2), table.used(xs, m, a, c, tb), hc, cp, K.le.trans(1n, 2n+c, u, K.le.of_zero(1n+c), steps)),
    next(k, v, u, x, root, n, cell, w5, w6, w7, w8, w9, y, Nt.Wds.snoc(ts, Nt.Wd.none{}), fn, Pr.Table.put(~B.Item, got, cell, i), h, m, new, old, ss, xs, h0, top, lo, hi,
      V.held.lost(v, ok, got, h, m, new, old, ss, xs, cell, i, False{}, O.not.lt(p, l, K.le.trans(l, c, p, hc, cp)), V.held.quiet(v, ok, got, h, m, new, old, ss, xs, t), t)))

def put.by(b: Bool, +k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +fd: Hs.Linked(k, v), +u: Nat, +x: Nt.Wd, +root: U32, +n: Nat, +cell: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +w9: Nt.Wd, +y: Nat, +ts: T.Mem(), +w: Nt.Wd, +et: {ts == [w] : T.Mem()}, +fn: {Nt.Nat.fits(n) == True{} : Bool}, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +h0: Nat, +top: Nat, +lo: Gc.Le(h0, h), +hi: Gc.Le(h, top), +i: B.Item, +f: Fl.Val, +made: H.Item.made(i, V.E.cs(v), f), +good: {Re.Val.is_good(f, Re.Place.value{}) == True{} : Bool},
  +sh: Rw.Shares(w), +hw: Ah.Holds(Re.Tree.of(f), m, new, old, Nt.Wd.with_u(w, False{})), +steps: Gc.Le(2n+V.E.c(v), u), +t: V.Held(v, got, h, m, new, old, ss, xs), +e: {Nat.is_lt(U32.to_nat(cell), Nu.Room()) == b : Bool}) ->
  Goes(Put(Hs.J.b(k), Hs.J.sl(k)), k, v, u, Words(V.E.e(v), x, root, n, cell, w5, w6, w7, w8, w9, y, ts), h, m, Pr.Table.put(~B.Item, got, cell, i), h0, top, Hs.Args(V.E.e(v), y, root, n)):
  match b:
    case True{}: put.in(k, v, ok, fd, u, x, root, n, cell, w5, w6, w7, w8, w9, y, ts, w, et, fn, got, h, m, new, old, ss, xs, h0, top, lo, hi, i, f, made, good, sh, hw, steps, t, K.lt.le(U32.to_nat(cell), Nu.Room(), e), fars(Nat.is_lt(Nu.Cell(cell), T.Len(xs)), T.Len(xs), Nu.Cell(cell), {==}))
    case False{}: put.out(k, v, ok, fd, u, x, root, n, cell, w5, w6, w7, w8, w9, y, ts, w, et, fn, got, h, m, new, old, ss, xs, h0, top, lo, hi, i, sh, steps, t, K.lt.not(U32.to_nat(cell), Nu.Room(), e))

def test.no(+k: Hs.Kit, +v: V.Env, +u: Nat, +x: Nt.Wd, +root: U32, +n: Nat, +cell: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +w9: Nt.Wd, +y: Nat, +ts: T.Mem(), +w: Nt.Wd, +et: {ts == [w] : T.Mem()}, +h: Nat, +m: T.Mem(), +got: Pr.Blocks(), +h0: Nat, +top: Nat, +ws: T.Mem(), +some: Some.word(w), g: Goes(Put(Hs.J.b(k), Hs.J.sl(k)), k, v, u, Words(V.E.e(v), x, root, n, cell, w5, w6, w7, w8, w9, y, ts), h, m, got, h0, top, ws)) ->
  Goes(Kept(Hs.J.b(k), Hs.J.sl(k)), k, v, u, Words(V.E.e(v), x, root, n, cell, w5, w6, w7, w8, w9, y, ts), h, m, got, h0, top, ws):
  (+z, (d, p)) = g
  (z, (Inr{((%Equal.sym(T.Mem(), ts, [w], et) : {Nt.State.test(Hs.At(v, h, m), Nt.Test.none{}, Rt.L(11n), Sl.Exp.any(), Words(V.E.e(v), x, root, n, cell, w5, w6, w7, w8, w9, y, _)) == Some{False{}} : Maybe<&2, Bool>}; some), d)}, p))

def test.yes(+k: Hs.Kit, +v: V.Env, +u: Nat, +x: Nt.Wd, +root: U32, +n: Nat, +cell: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +w9: Nt.Wd, +y: Nat, +ts: T.Mem(), +w: Nt.Wd, +et: {ts == [w] : T.Mem()}, +h: Nat, +m: T.Mem(), +got: Pr.Blocks(), +h0: Nat, +top: Nat, +ws: T.Mem(), +none: {w == Nt.Wd.none{} : Nt.Wd}, g: Goes(Lost(Hs.J.b(k), Hs.J.sl(k)), k, v, u, Words(V.E.e(v), x, root, n, cell, w5, w6, w7, w8, w9, y, ts), h, m, got, h0, top, ws)) ->
  Goes(Kept(Hs.J.b(k), Hs.J.sl(k)), k, v, u, Words(V.E.e(v), x, root, n, cell, w5, w6, w7, w8, w9, y, ts), h, m, got, h0, top, ws):
  (+z, (d, p)) = g
  (z, (Inl{((%Equal.sym(T.Mem(), ts, [w], et) : {Nt.State.test(Hs.At(v, h, m), Nt.Test.none{}, Rt.L(11n), Sl.Exp.any(), Words(V.E.e(v), x, root, n, cell, w5, w6, w7, w8, w9, y, _)) == Some{True{}} : Maybe<&2, Bool>};
    %Equal.sym(Nt.Wd, w, Nt.Wd.none{}, none) : {Nt.Test.run(Nt.Test.none{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}), d)}, p))

# the block was read, and w is what the reader gave
def kept(+k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +fd: Hs.Linked(k, v), +u: Nat, +x: Nt.Wd, +root: U32, +n: Nat, +cell: U32, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +w9: Nt.Wd, +y: Nat, +ts: T.Mem(), +w: Nt.Wd, +et: {ts == [w] : T.Mem()}, +fn: {Nt.Nat.fits(n) == True{} : Bool}, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +h0: Nat, +top: Nat, +lo: Gc.Le(h0, h), +hi: Gc.Le(h, top), +i: B.Item, +steps: Gc.Le(2n+V.E.c(v), u), +t: V.Held(v, got, h, m, new, old, ss, xs),
  a: Gc.Alt({w == Nt.Wd.none{} : Nt.Wd}, Rd.Shown(i, V.E.cs(v), m, new, old, w))) -> Goes(Kept(Hs.J.b(k), Hs.J.sl(k)), k, v, u, Words(V.E.e(v), x, root, n, cell, w5, w6, w7, w8, w9, y, ts), h, m, Pr.Table.put(~B.Item, got, cell, i), h0, top, Hs.Args(V.E.e(v), y, root, n)):
  match a:
    case Inl{+none}: test.yes(k, v, u, x, root, n, cell, w5, w6, w7, w8, w9, y, ts, w, et, h, m, Pr.Table.put(~B.Item, got, cell, i), h0, top, Hs.Args(V.E.e(v), y, root, n), none, lost(k, v, ok, fd, u, x, root, n, cell, w5, w6, w7, w8, w9, y, ts, fn, got, h, m, new, old, ss, xs, h0, top, lo, hi, i, steps, t))
    case Inr{Tuple{+f, Tuple{+made, Tuple{+good, +hw}}}}:
      +s = {Rw.share(f, V.E.y(v), V.ok.fine(v, ok), V.E.q(v), V.E.max(v), m, V.E.at(v, h), V.E.g(v), new, old, V.held.live(v, got, h, m, new, old, ss, xs, t), w, good, hw) : Rw.Shared(Re.Tree.of(f), m, new, old, w)}
      +sh = {L.fst(Rw.Shares(w), Ah.Holds(Re.Tree.of(f), m, new, old, Nt.Wd.with_u(w, False{})), s) : Rw.Shares(w)}
      test.no(k, v, u, x, root, n, cell, w5, w6, w7, w8, w9, y, ts, w, et, h, m, Pr.Table.put(~B.Item, got, cell, i), h0, top, Hs.Args(V.E.e(v), y, root, n), some.word(w, sh),
        put.by(Nat.is_lt(U32.to_nat(cell), Nu.Room()), k, v, ok, fd, u, x, root, n, cell, w5, w6, w7, w8, w9, y, ts, w, et, fn, got, h, m, new, old, ss, xs, h0, top, lo, hi, i, f, made, good, sh, L.snd(Rw.Shares(w), Ah.Holds(Re.Tree.of(f), m, new, old, Nt.Wd.with_u(w, False{})), s), steps, t, {==}))

# The block of a slice
# --------------------

def le.min(k: Nat, a: Nat, b: Nat, h: Gc.Le(k, a), g: Gc.Le(k, b)) -> Gc.Le(k, Nat.min(a, b)):
  match k a b h g:
    case 0n +a +b _ _: K.le.of_zero(Nat.min(a, b))
    case 1n+_ 0n +b h _: h
    case 1n+_ 1n+_ 0n _ g: g
    case 1n+(+k) 1n+(+a) 1n+(+b) h g: le.min(k, a, b, h, g)

# one low word more, and the children are as they were
def kids.set(vs: B.Vals(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +b: Nat, +w: Nt.Wd, +t: Nat, +lt: Gc.Le(1n+b, t), +kp: Ah.Keeps(m, new, old, Nt.Wds.set(m, b, w), new, old), h: Bs.Kids.at(vs, m, new, old, t)) -> Bs.Kids.at(vs, Nt.Wds.set(m, b, w), new, old, t):
  match vs h:
    case Nil{} _: Unit{}
    case Con{+x, +rest} Tuple{p, g}:
      +o = {Nt.Wds.set(m, b, w) : T.Mem()}
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(o, t), Nt.Mem.get(m, t), Me.get.other(m, b, t, w, Me.ne.lt(b, t, lt))) : Ah.Holds(Re.Tree.of(x), o, new, old, _); Ah.keep(Re.Tree.of(x), m, new, old, o, new, old, kp, Nt.Mem.get(m, t), p)),
        kids.set(rest, m, new, old, b, w, 1n+t, K.le.trans(1n+b, t, 1n+t, lt, L.le.up(1n, t)), kp, g))

def keeps.low(+v: V.Env, +ok: V.Ok(v), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +b: Nat, +w: Nt.Wd, +low: Gc.Le(4n, b), +lt: Gc.Le(1n+b, 31n), q: Ts.Low(new, old, V.E.top(v))) -> Ah.Keeps(m, new, old, Nt.Wds.set(m, b, w), new, old):
  match q:
    case Tuple{+qn, +qo}:
      +bt = {K.le.trans(1n+b, 32n, V.E.top(v), K.le.trans(1n+b, 31n, 32n, lt, {==}), V.ok.te(v, ok)) : Gc.Le(1n+b, V.E.top(v))}
      Ah.put(m, new, old, [w], b, low, Ts.apart.one(new, V.E.top(v), b, bt, qn), Ts.apart.one(old, V.E.top(v), b, bt, qo))

# the places of a reader, with hp at i
def Pl(+i: Nat, +most: Nat, +end: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +n: Nat, +a: Nat, +k: Nat, +s: Nat, +t: Nat, +c: Nat) -> Data:
  Gc.And(Gc.And(Gc.Le(Nat.add(n, i), most), Bs.Room(n, s, new, old, end)), Gc.And(Gc.And(Gc.Le(Nat.add(k, a), end), Gc.Le(Nat.add(c, t), end)),
    Gc.And(Gc.And(Bs.Apart(n, i, n, s), Gc.And(Bs.Apart(k, a, n, i), Bs.Apart(k, a, n, s))), Gc.And(Gc.And(Bs.Apart(c, t, n, i), Bs.Apart(c, t, n, s)),
      Gc.And(Gc.Le(1n+Bl.Kids.at(), Nat.min(i, s)), {Nt.Mem.get(m, Bl.Kids.at()) == Nt.Wd.adr{t} : Nt.Wd})))))

def pl.of(+v: V.Env, +i: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +n: Nat, +l: Nat, +s: Nat, +t: Nat, +c: Nat, h: Pl(i, V.E.most(v), V.E.end(v), m, new, old, n, V.E.e(v), Nt.Byte.words(l), s, t, c)) -> Bs.Places(V.E.y(v), m, V.E.at(v, i), new, old, n, V.E.e(v), l, s, t, c):
  +r = V.E.at(v, i)
  +h1 = {(%Equal.sym(Nat, Gc.Regs.hp(r), i, St.at.hp(V.E.r(v), i)) : Pl(_, V.E.most(v), V.E.end(v), m, new, old, n, V.E.e(v), Nt.Byte.words(l), s, t, c); h) : Pl(Gc.Regs.hp(r), V.E.most(v), V.E.end(v), m, new, old, n, V.E.e(v), Nt.Byte.words(l), s, t, c)}
  +h2 = {(%Equal.sym(Nat, Hp.Regs.most(V.E.y(v), r), V.E.most(v), St.at.most(V.E.r(v), V.E.y(v), i)) : Pl(Gc.Regs.hp(r), _, V.E.end(v), m, new, old, n, V.E.e(v), Nt.Byte.words(l), s, t, c); h1) : Pl(Gc.Regs.hp(r), Hp.Regs.most(V.E.y(v), r), V.E.end(v), m, new, old, n, V.E.e(v), Nt.Byte.words(l), s, t, c)}
  +h3 = {(%Equal.sym(Nat, Gc.Regs.end(r), V.E.end(v), St.at.end(V.E.r(v), i)) : Pl(Gc.Regs.hp(r), Hp.Regs.most(V.E.y(v), r), _, m, new, old, n, V.E.e(v), Nt.Byte.words(l), s, t, c); h2) : Pl(Gc.Regs.hp(r), Hp.Regs.most(V.E.y(v), r), Gc.Regs.end(r), m, new, old, n, V.E.e(v), Nt.Byte.words(l), s, t, c)}
  h3

def pl.is(+v: V.Env, +ok: V.Ok(v), +i: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +n: Nat, +k: Nat, +t: Nat, +c: Nat, +le: Gc.Le(Nat.add(n, Nat.add(n, i)), V.E.most(v)), +ke: Gc.Le(Nat.add(k, V.E.e(v)), i), +ct: Gc.Le(Nat.add(c, t), i), +lo: Gc.Le(32n, i), +op: V.Open(Nat.add(n, i), n, new, old),
  +at: {Nt.Mem.get(m, 29n) == Nt.Wd.adr{t} : Nt.Wd}) -> Pl(i, V.E.most(v), V.E.end(v), m, new, old, n, V.E.e(v), k, Nat.add(n, i), t, c):
  +s = Nat.add(n, i)
  +sm = {K.le.trans(s, Nat.add(n, s), V.E.most(v), L.le.up(n, s), le) : Gc.Le(s, V.E.most(v))}
  +me = V.ok.most(v, ok)
  +si = {L.le.up(n, i) : Gc.Le(i, s)}
  +ie = {K.le.trans(i, V.E.most(v), V.E.end(v), K.le.trans(i, s, V.E.most(v), si, sm), me) : Gc.Le(i, V.E.end(v))}
  ((sm, (K.le.trans(4n, 32n, s, {==}, K.le.trans(32n, i, s, lo, si)), (K.le.trans(Nat.add(n, s), V.E.most(v), V.E.end(v), le, me), op))), ((K.le.trans(Nat.add(k, V.E.e(v)), i, V.E.end(v), ke, ie), K.le.trans(Nat.add(c, t), i, V.E.end(v), ct, ie)),
    ((Inl{K.le.refl(s)}, (Inl{ke}, Inl{K.le.trans(Nat.add(k, V.E.e(v)), i, s, ke, si)})), ((Inl{ct}, Inl{K.le.trans(Nat.add(c, t), i, s, ct, si)}),
      (K.le.trans(30n, 32n, Nat.min(i, s), {==}, le.min(32n, i, s, lo, K.le.trans(32n, i, s, lo, si))), at)))))

# What the code computes
# ----------------------

def add.exp(+a: Nat, +n: Nat, +y: Nat, -e: Maybe<&2, Nt.Wd>, +he: {e == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, +hy: {y == Nat.add(a, n) : Nat}, +f: {Nt.Nat.fits(y) == True{} : Bool}) -> {Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{a}}, e) == Some{Nt.Wd.num{y}} : Maybe<&2, Nt.Wd>}:
  +ey = {Equal.trans(Nat, y, Nat.add(a, n), Nat.add(n, a), hy, K.add.comm(a, n)) : {y == Nat.add(n, a) : Nat}}
  %Equal.sym(Maybe<&2, Nt.Wd>, e, Some{Nt.Wd.num{n}}, he) : {Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{a}}, _) == Some{Nt.Wd.num{y}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Nat, y, Nat.add(n, a), ey) : {Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{a}, Nt.Wd.num{n}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  O.add(a, n, (%ey : {Nt.Nat.fits(_) == True{} : Bool}; f))

def words.exp(-e: Maybe<&2, Nt.Wd>, +n: Nat, +he: {e == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, +f: {Nt.Nat.fits(Nt.Byte.words(n)) == True{} : Bool}) -> {Nt.Exp.op.run(Nt.Op.words{}, e, Some{Nt.Wd.none{}}) == Some{Nt.Wd.num{Nt.Byte.words(n)}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, e, Some{Nt.Wd.num{n}}, he) : {Nt.Exp.op.run(Nt.Op.words{}, _, Some{Nt.Wd.none{}}) == Some{Nt.Wd.num{Nt.Byte.words(n)}} : Maybe<&2, Nt.Wd>}
  O.fit.yes(Nt.Wd.num{Nt.Byte.words(n)}, Nt.Nat.fits(Nt.Byte.words(n)), f)

# the number of a U32 that says n
def num.is(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, +k: U32, +n: Nat, +he: {Nt.State.exp(R.St(m, r, g), e, ls) == Some{S.Wd.u32(k)} : Maybe<&2, Nt.Wd>}, +hn: {U32.to_nat(k) == n : Nat}) -> R.Num(m, r, g, ls, Rt.Op1(Nt.Op.num{}, e), n):
  %hn : R.Num(m, r, g, ls, Rt.Op1(Nt.Op.num{}, e), _)
  Nu.num.exp(m, r, g, ls, e, k, he)

def hp.plus(+m: T.Mem(), +r: Gc.Regs, +h: Nat, +g: Hp.Eng, +ls: T.Mem(), +i: Nt.Exp, +k: Nat, +hi: R.Num(m, Hp.Regs.at(r, h), g, ls, i, k), +f: {Nt.Nat.fits(Nat.add(k, h)) == True{} : Bool}) ->
  {Nt.State.exp(R.St(m, Hp.Regs.at(r, h), g), Rt.Plus(Rt.Reg(Nt.Reg.hp()), i), ls) == Some{Nt.Wd.adr{Nat.add(k, h)}} : Maybe<&2, Nt.Wd>}:
  +s = {R.St(m, Hp.Regs.at(r, h), g) : Nt.State}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(s, i, ls), Some{Nt.Wd.num{k}}, hi) : {Nt.Exp.op.run(Nt.Op.plus{}, Nt.State.exp(s, Rt.Reg(Nt.Reg.hp()), ls), _) == Some{Nt.Wd.adr{Nat.add(k, h)}} : Maybe<&2, Nt.Wd>}
  Ct.plus.of(Nt.State.exp(s, Rt.Reg(Nt.Reg.hp()), ls), h, k, Ct.reg.hp(r, h), f)

# When the children have values
# -----------------------------

def Read(+k: Hs.Kit) -> Nt.Ins:
  Nt.Ins.store{Rt.A(Bl.Kids.at()), 0n, Rt.L(6n), Nt.Ins.call{Bl.Code.read(Hs.J.bl(k)), [Rt.L(0n), Rt.L(9n), Rt.L(10n), Rt.Plus(Rt.Reg(Nt.Reg.hp()), Rt.Op1(Nt.Op.words{}, Rt.Op1(Nt.Op.num{}, Rt.L(8n))))], Kept(Hs.J.b(k), Hs.J.sl(k))}}

def Choice(+k: Hs.Kit) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(7n), Lost(Hs.J.b(k), Hs.J.sl(k)), Read(k))


# its words, with the children from t on, and the block between the bytes xs1 and r0
def Mid(+e: Nat, +t: Nat, +x: Nt.Wd, +root: U32, +n: Nat, +cell: U32, +w5: Nt.Wd, +w7: Nt.Wd, +size: U32, +xs1: S.Bytes(), +body: S.Bytes(), +r0: S.Bytes()) -> T.Mem():
  Words(e, x, root, n, cell, w5, Nt.Wd.adr{t}, w7, S.Wd.u32(size), Nt.Wd.num{By.len(xs1)}, By.len(S.Plus(xs1, body)), Nil{})

def Read.args(+e: Nat, +xs1: S.Bytes(), +body: S.Bytes(), +s: Nat) -> T.Mem():
  [Nt.Wd.adr{e}, Nt.Wd.num{By.len(xs1)}, Nt.Wd.num{By.len(S.Plus(xs1, body))}, Nt.Wd.adr{s}]

def read.args(+m: T.Mem(), +r: Gc.Regs, +i: Nat, +g: Hp.Eng, +e: Nat, +t: Nat, +x: Nt.Wd, +root: U32, +n: Nat, +cell: U32, +w5: Nt.Wd, +w7: Nt.Wd, +size: U32, +xs1: S.Bytes(), +body: S.Bytes(), +r0: S.Bytes(), +hs: {U32.to_nat(size) == By.len(body) : Nat}, +f: {Nt.Nat.fits(Nat.add(Rd.Count(body), i)) == True{} : Bool}, +fb: {Nt.Nat.fits(Rd.Count(body)) == True{} : Bool}) ->
  {Nt.State.exps(R.St(m, Hp.Regs.at(r, i), g), [Rt.L(0n), Rt.L(9n), Rt.L(10n), Rt.Plus(Rt.Reg(Nt.Reg.hp()), Rt.Op1(Nt.Op.words{}, Rt.Op1(Nt.Op.num{}, Rt.L(8n))))], Mid(e, t, x, root, n, cell, w5, w7, size, xs1, body, r0)) == Some{Read.args(e, xs1, body, Nat.add(Rd.Count(body), i))} : Maybe<&2, T.Mem()>}:
  +s = {R.St(m, Hp.Regs.at(r, i), g) : Nt.State}
  +ls = Mid(e, t, x, root, n, cell, w5, w7, size, xs1, body, r0)
  +w = {words.exp(Nt.State.exp(s, Rt.Op1(Nt.Op.num{}, Rt.L(8n)), ls), By.len(body), num.is(m, Hp.Regs.at(r, i), g, ls, Rt.L(8n), size, By.len(body), {==}, hs), fb) : R.Num(m, Hp.Regs.at(r, i), g, ls, Rt.Op1(Nt.Op.words{}, Rt.Op1(Nt.Op.num{}, Rt.L(8n))), Rd.Count(body))}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(s, Rt.Plus(Rt.Reg(Nt.Reg.hp()), Rt.Op1(Nt.Op.words{}, Rt.Op1(Nt.Op.num{}, Rt.L(8n)))), ls), Some{Nt.Wd.adr{Nat.add(Rd.Count(body), i)}}, hp.plus(m, r, i, g, ls, Rt.Op1(Nt.Op.words{}, Rt.Op1(Nt.Op.num{}, Rt.L(8n))), Rd.Count(body), w, f)) :
    {Nt.Wds.cons(Some{Nt.Wd.adr{e}}, Nt.Wds.cons(Some{Nt.Wd.num{By.len(xs1)}}, Nt.Wds.cons(Some{Nt.Wd.num{By.len(S.Plus(xs1, body))}}, Nt.Wds.cons(_, Some{Nil{}})))) == Some{Read.args(e, xs1, body, Nat.add(Rd.Count(body), i))} : Maybe<&2, T.Mem()>}
  {==}

def after.call(+k: Hs.Kit, +v: V.Env, +u: Nat, +ls: T.Mem(), +h: Nat, +m: T.Mem(), +j: Nat, +o: T.Mem(), +w: Nt.Wd, +xs1: S.Bytes(), +body: S.Bytes(), +got: Pr.Blocks(), +h0: Nat, +top: Nat, +ws: T.Mem(),
  +he: {Nt.State.exps(Hs.At(v, h, m), [Rt.L(0n), Rt.L(9n), Rt.L(10n), Rt.Plus(Rt.Reg(Nt.Reg.hp()), Rt.Op1(Nt.Op.words{}, Rt.Op1(Nt.Op.num{}, Rt.L(8n))))], ls) == Some{Read.args(V.E.e(v), xs1, body, Nat.add(Rd.Count(body), h))} : Maybe<&2, T.Mem()>},
  +hr: {Gc.Fn.run(u, Nt.Fn.rt{Bl.Code.read(Hs.J.bl(k))}, Read.args(V.E.e(v), xs1, body, Nat.add(Rd.Count(body), h)), Hs.At(v, h, m), Hs.J.fs(k)) == Nt.Res.ret{w, Hs.At(v, j, o)} : Nt.Res}, g: Goes(Kept(Hs.J.b(k), Hs.J.sl(k)), k, v, u, Nt.Wds.snoc(ls, w), j, o, got, h0, top, ws)) ->
  Goes(Nt.Ins.call{Bl.Code.read(Hs.J.bl(k)), [Rt.L(0n), Rt.L(9n), Rt.L(10n), Rt.Plus(Rt.Reg(Nt.Reg.hp()), Rt.Op1(Nt.Op.words{}, Rt.Op1(Nt.Op.num{}, Rt.L(8n))))], Kept(Hs.J.b(k), Hs.J.sl(k))}, k, v, u, ls, h, m, got, h0, top, ws):
  (+z, (d, p)) = g
  (z, ((Read.args(V.E.e(v), xs1, body, Nat.add(Rd.Count(body), h)), (w, (Hs.At(v, j, o), (he, (hr, d))))), p))

# the block is read
def after.read(+k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +fd: Hs.Linked(k, v), +u: Nat, +t0: Nat, +x: Nt.Wd, +root: U32, +n: Nat, +cell: U32, +w5: Nt.Wd, +w7: Nt.Wd, +size: U32, +xs1: S.Bytes(), +body: S.Bytes(), +r0: S.Bytes(), +fn: {Nt.Nat.fits(n) == True{} : Bool}, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +h0: Nat, +top: Nat, +lo: Gc.Le(h0, h), +i: B.Item, +steps: Gc.Le(2n+V.E.c(v), u), +t: V.Held(v, got, h, m, new, old, ss, xs),
  +up: Gc.Le(Nat.add(Rd.Count(body), Nat.add(Rd.Count(body), h)), top), +e4: Cuts(v, xs1, S.Plus(body, r0)), +he: {Nt.State.exps(Hs.At(v, h, m), [Rt.L(0n), Rt.L(9n), Rt.L(10n), Rt.Plus(Rt.Reg(Nt.Reg.hp()), Rt.Op1(Nt.Op.words{}, Rt.Op1(Nt.Op.num{}, Rt.L(8n))))], Mid(V.E.e(v), t0, x, root, n, cell, w5, w7, size, xs1, body, r0)) == Some{Read.args(V.E.e(v), xs1, body, Nat.add(Rd.Count(body), h))} : Maybe<&2, T.Mem()>},
  g: Rd.Reads(i, V.E.cs(v), V.E.y(v), V.E.q(v), V.E.max(v), V.E.r(v), V.E.g(v), S.Plus(xs1, S.Plus(body, r0)), V.E.e(v), h, Nat.add(Rd.Count(body), h), Nat.add(Rd.Count(body), Nat.add(Rd.Count(body), h)), m, new, old, Gc.Fn.run(u, Nt.Fn.rt{Bl.Code.read(Hs.J.bl(k))}, Read.args(V.E.e(v), xs1, body, Nat.add(Rd.Count(body), h)), Hs.At(v, h, m), Hs.J.fs(k)))) ->
  Goes(Nt.Ins.call{Bl.Code.read(Hs.J.bl(k)), [Rt.L(0n), Rt.L(9n), Rt.L(10n), Rt.Plus(Rt.Reg(Nt.Reg.hp()), Rt.Op1(Nt.Op.words{}, Rt.Op1(Nt.Op.num{}, Rt.L(8n))))], Kept(Hs.J.b(k), Hs.J.sl(k))}, k, v, u, Mid(V.E.e(v), t0, x, root, n, cell, w5, w7, size, xs1, body, r0), h, m, Pr.Table.put(~B.Item, got, cell, i), h0, top, Hs.Args(V.E.e(v), By.len(S.Plus(xs1, body)), root, n)):
  match g:
    case Tuple{+w, Tuple{+o, Tuple{+j, Tuple{+new2, Tuple{+old2, Tuple{+er, Tuple{Tuple{+l1, +l2}, Tuple{+live, Tuple{+keeps, Tuple{+alt, Tuple{+row, +first}}}}}}}}}}}:
      +nb = Rd.Count(body)
      +s = Nat.add(nb, h)
      +tp = {V.held.top(v, ok, got, h, m, new, old, ss, xs, t) : Gc.Le(V.E.top(v), h)}
      +row2 = {(%e4 : By.words(_, o, V.E.e(v)); row) : By.words(V.E.all(v), o, V.E.e(v))}
      +t2 = {V.held.read(v, ok, got, h, m, new, old, ss, xs, Nat.min(h, s), j, o, new2, old2, K.le.trans(Gc.Regs.hp(V.E.r(v)), h, j, V.held.up(v, got, h, m, new, old, ss, xs, t), l1), le.min(V.E.top(v), h, s, tp, K.le.trans(V.E.top(v), h, s, tp, L.le.up(nb, h))), live, keeps, first, row2, t) : V.Held(v, got, j, o, new2, old2, ss, xs)}
      after.call(k, v, u, Mid(V.E.e(v), t0, x, root, n, cell, w5, w7, size, xs1, body, r0), h, m, j, o, w, xs1, body, Pr.Table.put(~B.Item, got, cell, i), h0, top, Hs.Args(V.E.e(v), By.len(S.Plus(xs1, body)), root, n), he, er,
        kept(k, v, ok, fd, u, x, root, n, cell, w5, Nt.Wd.adr{t0}, w7, S.Wd.u32(size), Nt.Wd.num{By.len(xs1)}, By.len(S.Plus(xs1, body)), [w], w, {==}, fn, got, j, o, new2, old2, ss, xs, h0, top, K.le.trans(h0, h, j, lo, l1), K.le.trans(j, Nat.add(nb, s), top, l2, up), i, steps, t2, alt))


# the memory before the block is read: the children from t on, and the word 24 past the size
def Mem4(+kids: List<&2, U32>, +bs2: S.Bytes(), +xs: T.Slots(), +m2: T.Mem(), +t: Nat, +w: Nt.Wd) -> T.Mem():
  Nt.Wds.set(Kd.Kids.mem(kids, bs2, xs, m2, t), 24n, w)

def store.kids(+k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +u: Nat, +t: Nat, +x: Nt.Wd, +root: U32, +n: Nat, +cell: U32, +w5: Nt.Wd, +w7: Nt.Wd, +size: U32, +xs1: S.Bytes(), +body: S.Bytes(), +r0: S.Bytes(), +h: Nat, +m: T.Mem(), +got: Pr.Blocks(), +h0: Nat, +top: Nat, +ws: T.Mem(), +low: Gc.Le(32n, V.E.end(v)),
  g: Goes(Nt.Ins.call{Bl.Code.read(Hs.J.bl(k)), [Rt.L(0n), Rt.L(9n), Rt.L(10n), Rt.Plus(Rt.Reg(Nt.Reg.hp()), Rt.Op1(Nt.Op.words{}, Rt.Op1(Nt.Op.num{}, Rt.L(8n))))], Kept(Hs.J.b(k), Hs.J.sl(k))}, k, v, u, Mid(V.E.e(v), t, x, root, n, cell, w5, w7, size, xs1, body, r0), h, Nt.Wds.set(m, 29n, Nt.Wd.adr{t}), got, h0, top, ws)) ->
  Goes(Read(k), k, v, u, Mid(V.E.e(v), t, x, root, n, cell, w5, w7, size, xs1, body, r0), h, m, got, h0, top, ws):
  (+z, (d, p)) = g
  (z, ((29n, (Nt.Wd.adr{t}, (Hs.At(v, h, Nt.Wds.set(m, 29n, Nt.Wd.adr{t})), ({==}, ({==}, (O.store(m, V.E.at(v, h), V.E.g(v), V.E.end(v), 29n, Nt.Wd.adr{t}, ok.end(v, ok), K.le.trans(30n, 32n, V.E.end(v), {==}, low), {==}), d)))))), p))

def choice.yes(+k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +fd: Hs.Linked(k, v), +u: Nat, +x: Nt.Wd, +root: U32, +n: Nat, +cell: U32, +w5: Nt.Wd, +w7: Nt.Wd, +size: U32, +xs1: S.Bytes(), +body: S.Bytes(), +r0: S.Bytes(), +fn: {Nt.Nat.fits(n) == True{} : Bool}, +got: Pr.Blocks(), +h: Nat, +kids: List<&2, U32>, +bs2: S.Bytes(), +m2: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Nat, +vals: B.Vals(), +h0: Nat, +top: Nat, +lo: Gc.Le(h0, h), +i: B.Item, +t3: V.Held(v, got, h, Kd.Kids.mem(kids, bs2, xs, m2, t), new, old, ss, xs), +e4: Cuts(v, xs1, S.Plus(body, r0)), +hs: {U32.to_nat(size) == By.len(body) : Nat},
  +tt: Gc.Le(V.E.top(v), t), +tk: Gc.Le(Nat.add(List.length(&2, U32, kids), t), h), +hv: {Pr.Blocks.values(got, kids) == Some{vals} : Maybe<&2, B.Vals()>}, +means: {B.Body.is(Ns.Names.of(Hs.J.ns(k), Hs.J.us(k)), vals, body) == Some{i} : Maybe<&2, B.Item>}, +all: {C.Kids.all(kids, xs) == True{} : Bool},
  +up: Gc.Le(Nat.add(Rd.Count(body), Nat.add(Rd.Count(body), h)), top), +room: Gc.Le(top, V.E.most(v)), +s1: Gc.Le(Nat.add(Nat.mul(16n, Rd.Count(body)), 32n), u), +s2: Gc.Le(2n+V.E.c(v), u)) ->
  Goes(Read(k), k, v, u, Mid(V.E.e(v), t, x, root, n, cell, w5, w7, size, xs1, body, r0), h, Mem4(kids, bs2, xs, m2, t, Nt.Wd.num{By.len(xs1)}), Pr.Table.put(~B.Item, got, cell, i), h0, top, Hs.Args(V.E.e(v), By.len(S.Plus(xs1, body)), root, n)):
  +nb = Rd.Count(body)
  +s = Nat.add(nb, h)
  +a = V.E.a(v)
  +c = V.E.c(v)
  +w4 = {Nt.Wd.num{By.len(xs1)} : Nt.Wd}
  +m3 = {Kd.Kids.mem(kids, bs2, xs, m2, t) : T.Mem()}
  +m4 = {Nt.Wds.set(m3, 24n, w4) : T.Mem()}
  +m5 = {Nt.Wds.set(m4, 29n, Nt.Wd.adr{t}) : T.Mem()}
  +t4 = {V.held.low(v, ok, got, h, m3, new, old, ss, xs, 24n, w4, {==}, {==}, {==}, t3) : V.Held(v, got, h, m4, new, old, ss, xs)}
  +t5 = {V.held.low(v, ok, got, h, m4, new, old, ss, xs, 29n, Nt.Wd.adr{t}, {==}, {==}, {==}, t4) : V.Held(v, got, h, m5, new, old, ss, xs)}
  +q = {V.held.quiet(v, ok, got, h, m3, new, old, ss, xs, t3) : Ts.Low(new, old, V.E.top(v))}
  +t32 = {K.le.trans(32n, V.E.top(v), t, V.ok.te(v, ok), tt) : Gc.Le(32n, t)}
  +hve = {C.have(kids, vals, got, V.E.cs(v), ss, xs, m3, new, old, V.held.got(v, got, h, m3, new, old, ss, xs, t3), table.held(ss, xs, m3, new, old, a, c, V.held.table(v, got, h, m3, new, old, ss, xs, t3)), all, hv) : C.Have(kids, vals, xs, m3, new, old)}
  +k3 = {C.kids.at(kids, vals, bs2, xs, m2, t, m3, new, old, t32, {==}, hve) : Bs.Kids.at(vals, m3, new, old, t)}
  +k4 = {kids.set(vals, m3, new, old, 24n, w4, t, K.le.trans(25n, 32n, t, {==}, t32), keeps.low(v, ok, m3, new, old, 24n, w4, {==}, {==}, q), k3) : Bs.Kids.at(vals, m4, new, old, t)}
  +k5 = {kids.set(vals, m4, new, old, 29n, Nt.Wd.adr{t}, t, K.le.trans(30n, 32n, t, {==}, t32), keeps.low(v, ok, m4, new, old, 29n, Nt.Wd.adr{t}, {==}, {==}, q), k4) : Bs.Kids.at(vals, m5, new, old, t)}
  +le = {K.le.trans(Nat.add(nb, s), top, V.E.most(v), up, room) : Gc.Le(Nat.add(nb, s), V.E.most(v))}
  +past = {V.held.past(v, ok, got, h, m5, new, old, ss, xs, t5) : Gc.Le(V.E.last(v), h)}
  +l32 = {K.le.trans(32n, t, h, t32, K.le.trans(t, Nat.add(List.length(&2, U32, kids), t), h, L.le.up(List.length(&2, U32, kids), t), tk)) : Gc.Le(32n, h)}
  +sm = {K.le.trans(s, Nat.add(nb, s), V.E.most(v), L.le.up(nb, s), le) : Gc.Le(s, V.E.most(v))}
  +fs = {ok.fits(v, ok, s, K.le.trans(s, V.E.most(v), V.E.end(v), sm, V.ok.most(v, ok))) : {Nt.Nat.fits(s) == True{} : Bool}}
  +op = {V.held.open(v, ok, got, s, m5, new, old, ss, xs, nb, le, V.held.go(v, ok, got, h, m5, new, old, ss, xs, s, L.le.up(nb, h), sm, t5)) : V.Open(s, nb, new, old)}
  +ln = {C.have.len(kids, vals, xs, m3, new, old, hve) : {List.length(&2, U32, kids) == List.length(&2, Fl.Val, vals) : Nat}}
  +all1 = S.Plus(xs1, S.Plus(body, r0))
  +ke = {(%Equal.sym(S.Bytes(), all1, V.E.all(v), e4) : Gc.Le(Nat.add(Nt.Byte.words(By.len(_)), V.E.e(v)), h); past) : Gc.Le(Nat.add(Nt.Byte.words(By.len(all1)), V.E.e(v)), h)}
  +pl = {pl.of(v, h, m5, new, old, nb, By.len(all1), s, t, List.length(&2, Fl.Val, vals), pl.is(v, ok, h, m5, new, old, nb, Nt.Byte.words(By.len(all1)), t, List.length(&2, Fl.Val, vals), le, ke, (%ln : Gc.Le(Nat.add(_, t), h); tk), l32, op, Me.get.same(m4, 29n, Nt.Wd.adr{t}))) :
    Bs.Places(V.E.y(v), m5, V.E.at(v, h), new, old, nb, V.E.e(v), By.len(all1), s, t, List.length(&2, Fl.Val, vals))}
  +mg = {Rd.means.good(Ns.Names.of(Hs.J.ns(k), Hs.J.us(k)), vals, body, i, means) : Gc.And({B.Item.is_good(i) == True{} : Bool}, {By.len(body) == Nat.mul(8n, nb) : Nat})}
  +gd = {L.fst({B.Item.is_good(i) == True{} : Bool}, {By.len(body) == Nat.mul(8n, nb) : Nat}, mg) : {B.Item.is_good(i) == True{} : Bool}}
  +sz = {L.snd({B.Item.is_good(i) == True{} : Bool}, {By.len(body) == Nat.mul(8n, nb) : Nat}, mg) : {By.len(body) == Nat.mul(8n, nb) : Nat}}
  +th = {(%Equal.sym(S.Bytes(), all1, V.E.all(v), e4) : By.words(_, m5, V.E.e(v)); V.held.words(v, got, h, m5, new, old, ss, xs, t5)) : By.words(all1, m5, V.E.e(v))}
  +rd = {(%Equal.sym(Nat, By.len(S.Plus(xs1, body)), Nat.add(By.len(xs1), By.len(body)), K.len.app(Word(8n), xs1, body)) : Rd.Reads(i, V.E.cs(v), V.E.y(v), V.E.q(v), V.E.max(v), V.E.r(v), V.E.g(v), all1, V.E.e(v), h, s, Nat.add(nb, s), m5, new, old, Gc.Fn.run(u, Nt.Fn.rt{Bl.Code.read(Hs.J.bl(k))}, [Nt.Wd.adr{V.E.e(v)}, Nt.Wd.num{By.len(xs1)}, Nt.Wd.num{_}, Nt.Wd.adr{s}], Hs.At(v, h, m5), Hs.J.fs(k)));
    Rd.read(i, Hs.J.t(k), Hs.J.fs(k), Hs.J.bl(k), Hs.J.ns(k), fun.fine(k, v, fd), Hs.J.us(k), vals, V.E.y(v), V.ok.fine(v, ok), V.E.q(v), V.E.max(v), m5, V.E.r(v), h, V.E.g(v), new, old, V.held.live(v, got, h, m5, new, old, ss, xs, t5), xs1, body, r0, V.E.e(v), nb, sz, th, t, pl, k5, V.E.cs(v), u, s1, fun.taker(k, v, fd), le, means, gd)) :
    Rd.Reads(i, V.E.cs(v), V.E.y(v), V.E.q(v), V.E.max(v), V.E.r(v), V.E.g(v), all1, V.E.e(v), h, s, Nat.add(nb, s), m5, new, old, Gc.Fn.run(u, Nt.Fn.rt{Bl.Code.read(Hs.J.bl(k))}, Read.args(V.E.e(v), xs1, body, s), Hs.At(v, h, m5), Hs.J.fs(k)))}
  store.kids(k, v, ok, u, t, x, root, n, cell, w5, w7, size, xs1, body, r0, h, m4, Pr.Table.put(~B.Item, got, cell, i), h0, top, Hs.Args(V.E.e(v), By.len(S.Plus(xs1, body)), root, n), K.le.trans(32n, h, V.E.end(v), l32, K.le.trans(h, s, V.E.end(v), L.le.up(nb, h), K.le.trans(s, V.E.most(v), V.E.end(v), sm, V.ok.most(v, ok)))),
    after.read(k, v, ok, fd, u, t, x, root, n, cell, w5, w7, size, xs1, body, r0, fn, got, h, m5, new, old, ss, xs, h0, top, lo, i, s2, t5, up, e4, read.args(m5, V.E.r(v), h, V.E.g(v), V.E.e(v), t, x, root, n, cell, w5, w7, size, xs1, body, r0, hs, fs, ok.fits(v, ok, nb, K.le.trans(nb, s, V.E.end(v), K.le.add(nb, h), K.le.trans(s, V.E.most(v), V.E.end(v), sm, V.ok.most(v, ok))))), rd))

# The head of a slice
# -------------------

# the row of a slice, before its body
def Row1(+body: S.Bytes(), +r0: S.Bytes()) -> S.Bytes():
  Sr.Bytes.row(body, r0)

def Len.kids(+kids: List<&2, U32>) -> Nat:
  List.length(&2, U32, kids)

def Size(+body: S.Bytes()) -> U32:
  Sr.Count(By.len(body))

def End.kids(+kids: List<&2, U32>, +bs2: S.Bytes()) -> S.Bytes():
  Rb.End(kids, bs2)

def kids.next(ns: List<&2, U32>, +bs: S.Bytes(), +xs: T.Slots(), +m: T.Mem(), +k: Nat) -> {Nt.Mem.get(Kd.Kids.mem(ns, bs, xs, m, k), 24n) == Nt.Wd.num{By.len(Rb.End(ns, bs))} : Nt.Wd}:
  match ns:
    case Nil{}: Me.get.same(m, 24n, Nt.Wd.num{By.len(bs)})
    case Con{+v, +rest}: kids.next(rest, S.Plus(bs, S.Field(v)), xs, Kd.Kid.mem(Kd.Here(T.At(xs, Nu.Cell(v))), Ev.Read.mem(v, bs, m), k), 1n+k)

def Field.args(+e: Nat, +x: Nat) -> T.Mem():
  [Nt.Wd.adr{e}, Nt.Wd.num{x}, S.Wd.u32(0), S.Wd.u32(1)]

def field.args(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +eq: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +low: Gc.Le(32n, end), +e: Nat, +x: Nat, +ls: T.Mem(), +h: {Nt.Mem.get(m, 24n) == Nt.Wd.num{x} : Nt.Wd}) ->
  {Nt.State.exps(R.St(m, r, g), [Rt.L(0n), Cm.Exp.next(), Cd.Exp.u32(0), Cd.Exp.u32(1)], Con{Nt.Wd.adr{e}, ls}) == Some{Field.args(e, x)} : Maybe<&2, T.Mem()>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Cm.Exp.next(), Con{Nt.Wd.adr{e}, ls}), Some{Nt.Wd.num{x}}, Ev.next.exp(m, r, g, end, eq, low, Nt.Wd.num{x}, Con{Nt.Wd.adr{e}, ls}, h)) :
    {Nt.Wds.cons(Some{Nt.Wd.adr{e}}, Nt.Wds.cons(_, Nt.Wds.cons(Some{S.Wd.u32(0)}, Nt.Wds.cons(Some{S.Wd.u32(1)}, Some{Nil{}})))) == Some{Field.args(e, x)} : Maybe<&2, T.Mem()>}
  {==}


def Start(+e: Nat, +x: Nat, +root: U32, +n: Nat, +cell: U32, +nk: U32, +h: Nat) -> T.Mem():
  [Nt.Wd.adr{e}, Nt.Wd.num{x}, S.Wd.u32(root), Nt.Wd.num{1n+n}, S.Wd.u32(cell), S.Wd.u32(nk), Nt.Wd.adr{h}]

def kids.args(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +eq: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +low: Gc.Le(32n, end), +e: Nat, +x: Nat, +root: U32, +n: Nat, +cell: U32, +nk: U32, +h: Nat, +j: Nat, +b: Nat, +hx: {Nt.Mem.get(m, 24n) == Nt.Wd.num{b} : Nt.Wd}, +hn: {U32.to_nat(nk) == j : Nat}) ->
  {Nt.State.exps(R.St(m, r, g), [Rt.L(0n), Cm.Exp.next(), Rt.L(6n), Rt.Op1(Nt.Op.num{}, Rt.L(5n)), Rt.W(Nt.Wd.num{0n})], Start(e, x, root, n, cell, nk, h)) == Some{Kd.Args(e, Nt.Wd.num{b}, h, j, Nt.Wd.num{0n})} : Maybe<&2, T.Mem()>}:
  +ls = Start(e, x, root, n, cell, nk, h)
  +y = {Nt.State.exp(R.St(m, r, g), Rt.Op1(Nt.Op.num{}, Rt.L(5n)), ls) : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Cm.Exp.next(), ls), Some{Nt.Wd.num{b}}, Ev.next.exp(m, r, g, end, eq, low, Nt.Wd.num{b}, ls, hx)) :
    {Nt.Wds.cons(Some{Nt.Wd.adr{e}}, Nt.Wds.cons(_, Nt.Wds.cons(Some{Nt.Wd.adr{h}}, Nt.Wds.cons(y, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Some{Nil{}}))))) == Some{Kd.Args(e, Nt.Wd.num{b}, h, j, Nt.Wd.num{0n})} : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, y, Some{Nt.Wd.num{j}}, num.is(m, r, g, ls, Rt.L(5n), nk, j, {==}, hn)) :
    {Nt.Wds.cons(Some{Nt.Wd.adr{e}}, Nt.Wds.cons(Some{Nt.Wd.num{b}}, Nt.Wds.cons(Some{Nt.Wd.adr{h}}, Nt.Wds.cons(_, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Some{Nil{}}))))) == Some{Kd.Args(e, Nt.Wd.num{b}, h, j, Nt.Wd.num{0n})} : Maybe<&2, T.Mem()>}
  {==}

# one field of the row, and then what follows
def after.field(+k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +fd: Hs.Linked(k, v), +u: Nat, +x: Nt.Exp, +c: Nt.Ins, +ls: T.Mem(), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Fits(v, h), +t: V.Held(v, got, h, m, new, old, ss, xs), +bs: S.Bytes(), +w: U32, +cs: S.Bytes(), +e: Cuts(v, bs, Rb.Name(w, cs)), +steps: Gc.Le(5n, u),
  +he: {Nt.State.exps(Hs.At(v, h, m), [Rt.L(0n), x, Cd.Exp.u32(0), Cd.Exp.u32(1)], ls) == Some{Field.args(V.E.e(v), By.len(bs))} : Maybe<&2, T.Mem()>}, +z: Nt.Res, d: Do.Does(c, u, Nt.Wds.snoc(ls, S.Wd.u32(w)), Hs.At(v, h, Ev.Read.mem(w, bs, m)), Hs.J.fs(k), z)) ->
  Do.Does(Cd.Field.get(Hs.J.cd(k), Rt.L(0n), x, c), u, ls, Hs.At(v, h, m), Hs.J.fs(k), z):
  (Field.args(V.E.e(v), By.len(bs)), (S.Wd.u32(w), (Hs.At(v, h, Ev.Read.mem(w, bs, m)), (he, (
    Kd.read.run(Hs.J.fs(k), Hs.J.cd(k), L.snd({Nt.Fun.find(Hs.J.fs(k), Nt.Fn.rt{Cm.Code.kids(Hs.J.b(k))}) == Some{Cm.Fun.kids(Hs.Ways(k, v))} : Maybe<&2, Nt.Fun>}, {Nt.Fun.find(Hs.J.fs(k), Nt.Fn.rt{Cd.Code.field.read(Hs.J.cd(k))}) == Some{Cd.Fun.field.read(Hs.J.cd(k))} : Maybe<&2, Nt.Fun>}, fun.kids(k, v, fd)),
      m, V.E.at(v, h), V.E.g(v), V.E.e(v), V.E.a(v), V.E.c(v), V.E.end(v), bs, w, cs, held.row(v, ok, got, h, m, new, old, ss, xs, f, t, bs, Rb.Name(w, cs), e), ok.low(v, ok, h, f), u, steps), d)))))

def held.field(+v: V.Env, +ok: V.Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: V.Held(v, got, h, m, new, old, ss, xs), +bs: S.Bytes(), +w: U32) -> V.Held(v, got, h, Ev.Read.mem(w, bs, m), new, old, ss, xs):
  V.held.low(v, ok, got, h, m, new, old, ss, xs, 24n, Nt.Wd.num{By.len(S.Plus(bs, S.Field(w)))}, {==}, {==}, {==}, t)

# the part after the names of the children
def Last(+k: Hs.Kit) -> Nt.Ins:
  Nt.Ins.let{Cm.Exp.next(), Nt.Ins.let{Nt.Exp.op{Nt.Op.add{}, Rt.L(9n), Rt.Op1(Nt.Op.num{}, Rt.L(8n))}, Choice(k)}}

def cuts.pre(+v: V.Env, +bs: S.Bytes(), +cs: S.Bytes(), +e: Cuts(v, bs, cs)) -> Gc.Le(By.len(bs), By.len(V.E.all(v))):
  %e : Gc.Le(By.len(bs), By.len(_))
  %Equal.sym(Nat, By.len(S.Plus(bs, cs)), Nat.add(By.len(bs), By.len(cs)), K.len.app(Word(8n), bs, cs)) : Gc.Le(By.len(bs), _)
  K.le.add(By.len(bs), By.len(cs))

def pre.fits(+v: V.Env, +ok: V.Ok(v), +h: Nat, +f: Fits(v, h), +bs: S.Bytes(), +cs: S.Bytes(), +e: Cuts(v, bs, cs)) -> {Nt.Nat.fits(By.len(bs)) == True{} : Bool}:
  Ft.fits.of(By.len(bs), Sr.short.le(By.len(bs), V.E.all(v), cuts.pre(v, bs, cs, e), Sr.room.short(V.E.all(v), V.E.e(v), V.E.end(v), V.E.g(v), ok.room(v, ok, ok.last(v, ok, h, f)))))

# the place after the size, and the end of the body
def last(+k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +u: Nat, +t: Nat, +x: Nt.Wd, +root: U32, +n: Nat, +cell: U32, +w5: Nt.Wd, +w7: Nt.Wd, +size: U32, +xs1: S.Bytes(), +body: S.Bytes(), +r0: S.Bytes(), +h: Nat, +m: T.Mem(), +f: Fits(v, h), +e5: Cuts(v, S.Plus(xs1, body), r0),
  +hm: {Nt.Mem.get(m, 24n) == Nt.Wd.num{By.len(xs1)} : Nt.Wd}, +hs: {U32.to_nat(size) == By.len(body) : Nat}, +z: Nt.Res, d: Do.Does(Choice(k), u, Mid(V.E.e(v), t, x, root, n, cell, w5, w7, size, xs1, body, r0), Hs.At(v, h, m), Hs.J.fs(k), z)) ->
  Do.Does(Last(k), u, [Nt.Wd.adr{V.E.e(v)}, x, S.Wd.u32(root), Nt.Wd.num{1n+n}, S.Wd.u32(cell), w5, Nt.Wd.adr{t}, w7, S.Wd.u32(size)], Hs.At(v, h, m), Hs.J.fs(k), z):
  +r = V.E.at(v, h)
  +g = V.E.g(v)
  +ls = {[Nt.Wd.adr{V.E.e(v)}, x, S.Wd.u32(root), Nt.Wd.num{1n+n}, S.Wd.u32(cell), w5, Nt.Wd.adr{t}, w7, S.Wd.u32(size)] : T.Mem()}
  +l2 = {[Nt.Wd.adr{V.E.e(v)}, x, S.Wd.u32(root), Nt.Wd.num{1n+n}, S.Wd.u32(cell), w5, Nt.Wd.adr{t}, w7, S.Wd.u32(size), Nt.Wd.num{By.len(xs1)}] : T.Mem()}
  (Nt.Wd.num{By.len(xs1)}, (Ev.next.exp(m, r, g, V.E.end(v), ok.end(v, ok), ok.low(v, ok, h, f), Nt.Wd.num{By.len(xs1)}, ls, hm),
    (Nt.Wd.num{By.len(S.Plus(xs1, body))}, (add.exp(By.len(xs1), By.len(body), By.len(S.Plus(xs1, body)), Nt.State.exp(R.St(m, r, g), Rt.Op1(Nt.Op.num{}, Rt.L(8n)), l2), num.is(m, r, g, l2, Rt.L(8n), size, By.len(body), {==}, hs), K.len.app(Word(8n), xs1, body), pre.fits(v, ok, h, f, S.Plus(xs1, body), r0, e5)), d))))

# the state when the names of the children were read, and hp is past them
def Kids.ins(+k: Hs.Kit) -> Nt.Ins:
  Nt.Ins.call{Cm.Code.kids(Hs.J.b(k)), [Rt.L(0n), Cm.Exp.next(), Rt.L(6n), Rt.Op1(Nt.Op.num{}, Rt.L(5n)), Rt.W(Nt.Wd.num{0n})], Cd.Field.get(Hs.J.cd(k), Rt.L(0n), Cm.Exp.next(), Last(k))}

def Top.ins(+k: Hs.Kit) -> Nt.Ins:
  Nt.Ins.let{Rt.Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.Reg(Nt.Reg.hp()), Rt.Op1(Nt.Op.num{}, Rt.L(5n))), Kids.ins(k)}}

def Mem3(+kids: List<&2, U32>, +bs2: S.Bytes(), +xs: T.Slots(), +m2: T.Mem(), +h: Nat) -> T.Mem():
  Kd.Kids.mem(kids, bs2, xs, m2, h)

def slice.kids(+k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +fd: Hs.Linked(k, v), +u: Nat, +x: Nat, +root: U32, +n: Nat, +cell: U32, +nk: U32, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +kids: List<&2, U32>, +bs2: S.Bytes(), +body: S.Bytes(), +r0: S.Bytes(), +t: V.Held(v, got, h, m, new, old, ss, xs), +hn: {U32.to_nat(nk) == Len.kids(kids) : Nat}, +room: Gc.Le(1n+Nat.add(Len.kids(kids), h), V.E.most(v)), +steps: Gc.Le(Nat.add(Len.kids(kids), 6n), u),
  +e2: Cuts(v, bs2, Rb.Names(kids, Row1(body, r0))), +hm: {Nt.Mem.get(m, 24n) == Nt.Wd.num{By.len(bs2)} : Nt.Wd}, +t3: V.Held(v, got, Nat.add(Len.kids(kids), h), Mem3(kids, bs2, xs, m, h), new, old, ss, xs), +e3: Cuts(v, End.kids(kids, bs2), Row1(body, r0)), +z: Nt.Res,
  d: Do.Does(Choice(k), u, Mid(V.E.e(v), h, Nt.Wd.num{x}, root, n, cell, S.Wd.u32(nk), Kd.Kids.ok(kids, xs, Nt.Wd.num{0n}), Size(body), S.Plus(End.kids(kids, bs2), S.Field(Size(body))), body, r0), Hs.At(v, Nat.add(Len.kids(kids), h), Ev.Read.mem(Size(body), End.kids(kids, bs2), Mem3(kids, bs2, xs, m, h))), Hs.J.fs(k), z)) ->
  Do.Does(Top.ins(k), u, [Nt.Wd.adr{V.E.e(v)}, Nt.Wd.num{x}, S.Wd.u32(root), Nt.Wd.num{1n+n}, S.Wd.u32(cell), S.Wd.u32(nk)], Hs.At(v, h, m), Hs.J.fs(k), z):
  +a = V.E.a(v)
  +c = V.E.c(v)
  +e = V.E.e(v)
  +g = V.E.g(v)
  +end = V.E.end(v)
  +j = Len.kids(kids)
  +i = Nat.add(j, h)
  +past = {V.held.past(v, ok, got, h, m, new, old, ss, xs, t) : Gc.Le(V.E.last(v), h)}
  +iv = {K.le.trans(i, 1n+i, V.E.most(v), L.le.up(1n, i), room) : Gc.Le(i, V.E.most(v))}
  +hi = {K.le.trans(h, i, V.E.most(v), L.le.up(j, h), iv) : Gc.Le(h, V.E.most(v))}
  +f = {(past, hi) : Fits(v, h)}
  +f3 = {(K.le.trans(V.E.last(v), h, i, past, L.le.up(j, h)), iv) : Fits(v, i)}
  +low = ok.low(v, ok, h, f)
  +m3 = {Mem3(kids, bs2, xs, m, h) : T.Mem()}
  +bs3 = End.kids(kids, bs2)
  +xs1 = S.Plus(bs3, S.Field(Size(body)))
  +e4 = {cuts.name(v, bs3, Size(body), S.Plus(body, r0), e3) : Cuts(v, xs1, S.Plus(body, r0))}
  +l7 = Start(e, x, root, n, cell, nk, h)
  +l8 = {[Nt.Wd.adr{e}, Nt.Wd.num{x}, S.Wd.u32(root), Nt.Wd.num{1n+n}, S.Wd.u32(cell), S.Wd.u32(nk), Nt.Wd.adr{h}, Kd.Kids.ok(kids, xs, Nt.Wd.num{0n})] : T.Mem()}
  +more = {[Nt.Wd.num{x}, S.Wd.u32(root), Nt.Wd.num{1n+n}, S.Wd.u32(cell), S.Wd.u32(nk), Nt.Wd.adr{h}, Kd.Kids.ok(kids, xs, Nt.Wd.num{0n})] : T.Mem()}
  +rest = {after.field(k, v, ok, fd, u, Cm.Exp.next(), Last(k), l8, got, i, m3, new, old, ss, xs, f3, t3, bs3, Size(body), S.Plus(body, r0), e3, K.le.trans(5n, Nat.add(j, 6n), u, K.le.trans(5n, 6n, Nat.add(j, 6n), {==}, L.le.up(j, 6n)), steps),
    field.args(m3, V.E.at(v, i), g, end, ok.end(v, ok), low, e, By.len(bs3), more, kids.next(kids, bs2, xs, m, h)), z,
    last(k, v, ok, u, h, Nt.Wd.num{x}, root, n, cell, S.Wd.u32(nk), Kd.Kids.ok(kids, xs, Nt.Wd.num{0n}), Size(body), xs1, body, r0, i, Ev.Read.mem(Size(body), bs3, m3), f3, cuts.body(v, xs1, body, r0, e4), Me.get.same(m3, 24n, Nt.Wd.num{By.len(xs1)}),
      count.is(v, ok, h, f, By.len(body), xs1, S.Plus(body, r0), e4, (%Equal.sym(Nat, By.len(S.Plus(body, r0)), Nat.add(By.len(body), By.len(r0)), K.len.app(Word(8n), body, r0)) : Gc.Le(By.len(body), _); K.le.add(By.len(body), By.len(r0)))), z, d)) :
    Do.Does(Cd.Field.get(Hs.J.cd(k), Rt.L(0n), Cm.Exp.next(), Last(k)), u, l8, Hs.At(v, i, m3), Hs.J.fs(k), z)}
  +kr = {Kd.kids.run(kids, u, bs2, Row1(body, r0), xs, m, V.E.at(v, i), g, e, h, Nt.Wd.num{0n}, a, c, end, V.ok.place(v, ok), Hs.J.b(k), Hs.J.cd(k), Hs.J.bl(k), Hs.J.sl(k), Hs.J.fs(k), fun.kids(k, v, fd), held.row(v, ok, got, h, m, new, old, ss, xs, f, t, bs2, Rb.Names(kids, Row1(body, r0)), e2),
    (%Equal.sym(S.Bytes(), S.Plus(bs2, Rb.Names(kids, Row1(body, r0))), V.E.all(v), e2) : Kd.After(_, e, h); past), V.held.top(v, ok, got, h, m, new, old, ss, xs, t), table.of(ss, xs, m, new, old, a, c, V.held.table(v, got, h, m, new, old, ss, xs, t)), K.le.trans(1n+i, V.E.most(v), end, room, V.ok.most(v, ok)), steps) :
    {Gc.Fn.run(u, Nt.Fn.rt{Cm.Code.kids(Hs.J.b(k))}, Kd.Args(e, Nt.Wd.num{By.len(bs2)}, h, j, Nt.Wd.num{0n}), Hs.At(v, i, m), Hs.J.fs(k)) == Nt.Res.ret{Kd.Kids.ok(kids, xs, Nt.Wd.num{0n}), Hs.At(v, i, m3)} : Nt.Res}}
  (Nt.Wd.adr{h}, (Ct.reg.hp(V.E.r(v), h), (Nt.Wd.adr{i}, (hp.plus(m, V.E.r(v), h, g, l7, Rt.Op1(Nt.Op.num{}, Rt.L(5n)), j, num.is(m, V.E.at(v, h), g, l7, Rt.L(5n), nk, j, {==}, hn), ok.fits(v, ok, i, K.le.trans(i, V.E.most(v), end, iv, V.ok.most(v, ok)))),
    (%Equal.sym(Nt.State, Nt.State.set(Hs.At(v, h, m), Nt.Reg.hp(), Nt.Wd.adr{i}), Hs.At(v, i, m), Ct.reg.set(V.E.r(v), g, m, h, i)) : Do.Does(Kids.ins(k), u, l7, _, Hs.J.fs(k), z);
      (Kd.Args(e, Nt.Wd.num{By.len(bs2)}, h, j, Nt.Wd.num{0n}), (Kd.Kids.ok(kids, xs, Nt.Wd.num{0n}), (Hs.At(v, i, m3), (kids.args(m, V.E.at(v, i), g, end, ok.end(v, ok), low, e, x, root, n, cell, nk, h, j, By.len(bs2), hm, hn), (kr, rest))))))))))
  

# A slice
# -------

def choice.some(+k: Hs.Kit, +v: V.Env, +u: Nat, +t: Nat, +x: Nt.Wd, +root: U32, +n: Nat, +cell: U32, +w5: Nt.Wd, +w7: Nt.Wd, +size: U32, +xs1: S.Bytes(), +body: S.Bytes(), +r0: S.Bytes(), +h: Nat, +m: T.Mem(), +got: Pr.Blocks(), +h0: Nat, +top: Nat, +ws: T.Mem(), +hw: {w7 == Nt.Wd.num{0n} : Nt.Wd}, g: Goes(Read(k), k, v, u, Mid(V.E.e(v), t, x, root, n, cell, w5, w7, size, xs1, body, r0), h, m, got, h0, top, ws)) -> Goes(Choice(k), k, v, u, Mid(V.E.e(v), t, x, root, n, cell, w5, w7, size, xs1, body, r0), h, m, got, h0, top, ws):
  (+z, (d, p)) = g
  (z, (Inr{((%Equal.sym(Nt.Wd, w7, Nt.Wd.num{0n}, hw) : {Nt.Test.run(Nt.Test.none{}, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; {==}), d)}, p))

def choice.none(+k: Hs.Kit, +v: V.Env, +u: Nat, +t: Nat, +x: Nt.Wd, +root: U32, +n: Nat, +cell: U32, +w5: Nt.Wd, +w7: Nt.Wd, +size: U32, +xs1: S.Bytes(), +body: S.Bytes(), +r0: S.Bytes(), +h: Nat, +m: T.Mem(), +got: Pr.Blocks(), +h0: Nat, +top: Nat, +ws: T.Mem(), +hw: {w7 == Nt.Wd.none{} : Nt.Wd}, g: Goes(Lost(Hs.J.b(k), Hs.J.sl(k)), k, v, u, Mid(V.E.e(v), t, x, root, n, cell, w5, w7, size, xs1, body, r0), h, m, got, h0, top, ws)) -> Goes(Choice(k), k, v, u, Mid(V.E.e(v), t, x, root, n, cell, w5, w7, size, xs1, body, r0), h, m, got, h0, top, ws):
  (+z, (d, p)) = g
  (z, (Inl{((%Equal.sym(Nt.Wd, w7, Nt.Wd.none{}, hw) : {Nt.Test.run(Nt.Test.none{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}), d)}, p))

def choice.by(b: Bool, +k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +fd: Hs.Linked(k, v), +u: Nat, +x: Nt.Wd, +root: U32, +n: Nat, +cell: U32, +w5: Nt.Wd, +w7: Nt.Wd, +size: U32, +xs1: S.Bytes(), +body: S.Bytes(), +r0: S.Bytes(), +fn: {Nt.Nat.fits(n) == True{} : Bool}, +got: Pr.Blocks(), +h: Nat, +kids: List<&2, U32>, +bs2: S.Bytes(), +m2: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Nat, +vals: B.Vals(), +h0: Nat, +top: Nat, +lo: Gc.Le(h0, h), +i: B.Item, +t3: V.Held(v, got, h, Kd.Kids.mem(kids, bs2, xs, m2, t), new, old, ss, xs), +t4: V.Held(v, got, h, Mem4(kids, bs2, xs, m2, t, Nt.Wd.num{By.len(xs1)}), new, old, ss, xs), +e4: Cuts(v, xs1, S.Plus(body, r0)), +hs: {U32.to_nat(size) == By.len(body) : Nat},
  +tt: Gc.Le(V.E.top(v), t), +tk: Gc.Le(Nat.add(List.length(&2, U32, kids), t), h), +hv: {Pr.Blocks.values(got, kids) == Some{vals} : Maybe<&2, B.Vals()>}, +means: {B.Body.is(Ns.Names.of(Hs.J.ns(k), Hs.J.us(k)), vals, body) == Some{i} : Maybe<&2, B.Item>}, +all: {C.Kids.all(kids, xs) == b : Bool}, +hw: {w7 == C.Kids.word(b, Nt.Wd.num{0n}) : Nt.Wd},
  +up: Gc.Le(Nat.add(Rd.Count(body), Nat.add(Rd.Count(body), h)), top), +room: Gc.Le(top, V.E.most(v)), +s1: Gc.Le(Nat.add(Nat.mul(16n, Rd.Count(body)), 32n), u), +s2: Gc.Le(2n+V.E.c(v), u)) ->
  Goes(Choice(k), k, v, u, Mid(V.E.e(v), t, x, root, n, cell, w5, w7, size, xs1, body, r0), h, Mem4(kids, bs2, xs, m2, t, Nt.Wd.num{By.len(xs1)}), Pr.Table.put(~B.Item, got, cell, i), h0, top, Hs.Args(V.E.e(v), By.len(S.Plus(xs1, body)), root, n)):
  match b:
    case True{}: choice.some(k, v, u, t, x, root, n, cell, w5, w7, size, xs1, body, r0, h, Mem4(kids, bs2, xs, m2, t, Nt.Wd.num{By.len(xs1)}), Pr.Table.put(~B.Item, got, cell, i), h0, top, Hs.Args(V.E.e(v), By.len(S.Plus(xs1, body)), root, n), hw,
      choice.yes(k, v, ok, fd, u, x, root, n, cell, w5, w7, size, xs1, body, r0, fn, got, h, kids, bs2, m2, new, old, ss, xs, t, vals, h0, top, lo, i, t3, e4, hs, tt, tk, hv, means, all, up, room, s1, s2))
    case False{}: choice.none(k, v, u, t, x, root, n, cell, w5, w7, size, xs1, body, r0, h, Mem4(kids, bs2, xs, m2, t, Nt.Wd.num{By.len(xs1)}), Pr.Table.put(~B.Item, got, cell, i), h0, top, Hs.Args(V.E.e(v), By.len(S.Plus(xs1, body)), root, n), hw,
      lost(k, v, ok, fd, u, x, root, n, cell, w5, Nt.Wd.adr{t}, w7, S.Wd.u32(size), Nt.Wd.num{By.len(xs1)}, By.len(S.Plus(xs1, body)), Nil{}, fn, got, h, Mem4(kids, bs2, xs, m2, t, Nt.Wd.num{By.len(xs1)}), new, old, ss, xs, h0, top, lo, K.le.trans(h, Nat.add(Rd.Count(body), Nat.add(Rd.Count(body), h)), top, K.le.trans(h, Nat.add(Rd.Count(body), h), Nat.add(Rd.Count(body), Nat.add(Rd.Count(body), h)), L.le.up(Rd.Count(body), h), L.le.up(Rd.Count(body), Nat.add(Rd.Count(body), h))), up), i, s2, t4))

def Need1(+kids: List<&2, U32>, +body: S.Bytes(), +h: Nat) -> Nat:
  Nat.add(Rd.Count(body), Nat.add(Rd.Count(body), Nat.add(Len.kids(kids), h)))

def Bs2(+bs: S.Bytes(), +cell: U32, +kids: List<&2, U32>) -> S.Bytes():
  S.Plus(S.Plus(bs, S.Field(cell)), S.Field(Sr.Count(Len.kids(kids))))

def Xs1(+bs: S.Bytes(), +cell: U32, +kids: List<&2, U32>, +body: S.Bytes()) -> S.Bytes():
  S.Plus(End.kids(kids, Bs2(bs, cell, kids)), S.Field(Size(body)))

# the bytes after a slice
def Bs5(+bs: S.Bytes(), +cell: U32, +kids: List<&2, U32>, +body: S.Bytes()) -> S.Bytes():
  S.Plus(Xs1(bs, cell, kids, body), body)

def Slice.row(+cell: U32, +kids: List<&2, U32>, +body: S.Bytes(), +r0: S.Bytes()) -> S.Bytes():
  Rb.Name(cell, Sr.List.row(kids, Sr.Bytes.row(body, r0)))


def cuts.two(+v: V.Env, +bs: S.Bytes(), +cell: U32, +kids: List<&2, U32>, +body: S.Bytes(), +r0: S.Bytes(), +e: Cuts(v, bs, Slice.row(cell, kids, body, r0))) -> Cuts(v, Bs2(bs, cell, kids), Rb.Names(kids, Row1(body, r0))):
  cuts.name(v, S.Plus(bs, S.Field(cell)), Sr.Count(Len.kids(kids)), Rb.Names(kids, Row1(body, r0)), cuts.name(v, bs, cell, Sr.List.row(kids, Row1(body, r0)), e))

def cuts.three(+v: V.Env, +bs: S.Bytes(), +cell: U32, +kids: List<&2, U32>, +body: S.Bytes(), +r0: S.Bytes(), +e: Cuts(v, bs, Slice.row(cell, kids, body, r0))) -> Cuts(v, End.kids(kids, Bs2(bs, cell, kids)), Row1(body, r0)):
  cuts.names(v, Bs2(bs, cell, kids), kids, Row1(body, r0), cuts.two(v, bs, cell, kids, body, r0, e))

def cuts.four(+v: V.Env, +bs: S.Bytes(), +cell: U32, +kids: List<&2, U32>, +body: S.Bytes(), +r0: S.Bytes(), +e: Cuts(v, bs, Slice.row(cell, kids, body, r0))) -> Cuts(v, Xs1(bs, cell, kids, body), S.Plus(body, r0)):
  cuts.name(v, End.kids(kids, Bs2(bs, cell, kids)), Size(body), S.Plus(body, r0), cuts.three(v, bs, cell, kids, body, r0, e))

def cuts.five(+v: V.Env, +bs: S.Bytes(), +cell: U32, +kids: List<&2, U32>, +body: S.Bytes(), +r0: S.Bytes(), +e: Cuts(v, bs, Slice.row(cell, kids, body, r0))) -> Cuts(v, Bs5(bs, cell, kids, body), r0):
  cuts.body(v, Xs1(bs, cell, kids, body), body, r0, cuts.four(v, bs, cell, kids, body, r0, e))

# the run up to the choice
def slice.run(+k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +fd: Hs.Linked(k, v), +u: Nat, +bs: S.Bytes(), +root: U32, +n: Nat, +cell: U32, +kids: List<&2, U32>, +body: S.Bytes(), +r0: S.Bytes(), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: V.Held(v, got, h, m, new, old, ss, xs), +e: Cuts(v, bs, Slice.row(cell, kids, body, r0)), +room: Gc.Le(1n+Nat.add(Len.kids(kids), h), V.E.most(v)), +steps: Gc.Le(Nat.add(Len.kids(kids), 6n), u), +m2: T.Mem(), +em: {m2 == Ev.Read.mem(Sr.Count(Len.kids(kids)), S.Plus(bs, S.Field(cell)), Ev.Read.mem(cell, bs, m)) : T.Mem()},
  +t2: V.Held(v, got, h, m2, new, old, ss, xs), +t3: V.Held(v, got, Nat.add(Len.kids(kids), h), Mem3(kids, Bs2(bs, cell, kids), xs, m2, h), new, old, ss, xs), +z: Nt.Res,
  d: Do.Does(Choice(k), u, Mid(V.E.e(v), h, Nt.Wd.num{By.len(bs)}, root, n, cell, S.Wd.u32(Sr.Count(Len.kids(kids))), Kd.Kids.ok(kids, xs, Nt.Wd.num{0n}), Size(body), Xs1(bs, cell, kids, body), body, r0),
    Hs.At(v, Nat.add(Len.kids(kids), h), Mem4(kids, Bs2(bs, cell, kids), xs, m2, h, Nt.Wd.num{By.len(Xs1(bs, cell, kids, body))})), Hs.J.fs(k), z)) ->
  {Hs.Run(k, v, 1n+u, Hs.Args(V.E.e(v), By.len(bs), root, 1n+n), h, m) == z : Nt.Res}:
  +j = Len.kids(kids)
  +nk = Sr.Count(j)
  +ea = V.E.e(v)
  +bs1 = S.Plus(bs, S.Field(cell))
  +bs2 = Bs2(bs, cell, kids)
  +r1 = Row1(body, r0)
  +e1 = {cuts.name(v, bs, cell, Sr.List.row(kids, r1), e) : Cuts(v, bs1, Rb.Name(nk, Rb.Names(kids, r1)))}
  +e2 = {cuts.two(v, bs, cell, kids, body, r0, e) : Cuts(v, bs2, Rb.Names(kids, r1))}
  +m1 = {Ev.Read.mem(cell, bs, m) : T.Mem()}
  +t1 = {held.field(v, ok, got, h, m, new, old, ss, xs, t, bs, cell) : V.Held(v, got, h, m1, new, old, ss, xs)}
  +past = {V.held.past(v, ok, got, h, m, new, old, ss, xs, t) : Gc.Le(V.E.last(v), h)}
  +hi = {K.le.trans(h, 1n+Nat.add(j, h), V.E.most(v), K.le.trans(h, Nat.add(j, h), 1n+Nat.add(j, h), L.le.up(j, h), L.le.up(1n, Nat.add(j, h))), room) : Gc.Le(h, V.E.most(v))}
  +f = {(past, hi) : Fits(v, h)}
  +five = {K.le.trans(5n, Nat.add(j, 6n), u, K.le.trans(5n, 6n, Nat.add(j, 6n), {==}, L.le.up(j, 6n)), steps) : Gc.Le(5n, u)}
  +ls = Hs.Args(ea, By.len(bs), root, 1n+n)
  +l5 = {[Nt.Wd.num{By.len(bs)}, S.Wd.u32(root), Nt.Wd.num{1n+n}, S.Wd.u32(cell)] : T.Mem()}
  +hn = {count.is(v, ok, h, f, j, bs2, Rb.Names(kids, r1), e2, K.le.trans(j, Nat.add(j, By.len(r1)), By.len(Rb.Names(kids, r1)), K.le.add(j, By.len(r1)), Sr.names.le(kids, r1))) : {U32.to_nat(nk) == j : Nat}}
  +hm = {(%Equal.sym(T.Mem(), m2, Ev.Read.mem(nk, bs1, m1), em) : {Nt.Mem.get(_, 24n) == Nt.Wd.num{By.len(bs2)} : Nt.Wd}; Me.get.same(m1, 24n, Nt.Wd.num{By.len(bs2)})) : {Nt.Mem.get(m2, 24n) == Nt.Wd.num{By.len(bs2)} : Nt.Wd}}
  +inner = {slice.kids(k, v, ok, fd, u, By.len(bs), root, n, cell, nk, got, h, m2, new, old, ss, xs, kids, bs2, body, r0, t2, hn, room, steps, e2, hm, t3, cuts.three(v, bs, cell, kids, body, r0, e), z, d) :
    Do.Does(Top.ins(k), u, [Nt.Wd.adr{ea}, Nt.Wd.num{By.len(bs)}, S.Wd.u32(root), Nt.Wd.num{1n+n}, S.Wd.u32(cell), S.Wd.u32(nk)], Hs.At(v, h, m2), Hs.J.fs(k), z)}
  +in2 = {(%em : Do.Does(Top.ins(k), u, [Nt.Wd.adr{ea}, Nt.Wd.num{By.len(bs)}, S.Wd.u32(root), Nt.Wd.num{1n+n}, S.Wd.u32(cell), S.Wd.u32(nk)], Hs.At(v, h, _), Hs.J.fs(k), z); inner) :
    Do.Does(Top.ins(k), u, [Nt.Wd.adr{ea}, Nt.Wd.num{By.len(bs)}, S.Wd.u32(root), Nt.Wd.num{1n+n}, S.Wd.u32(cell), S.Wd.u32(nk)], Hs.At(v, h, Ev.Read.mem(nk, bs1, m1)), Hs.J.fs(k), z)}
  Do.fun.run(Cm.Fun.handle(Hs.Ways(k, v)), u, ls, Hs.At(v, h, m), Hs.J.fs(k), z, fun.handle(k, v, fd), {==},
    Inr{({==}, after.field(k, v, ok, fd, u, Rt.L(1n), Cd.Field.get(Hs.J.cd(k), Rt.L(0n), Cm.Exp.next(), Top.ins(k)), ls, got, h, m, new, old, ss, xs, f, t, bs, cell, Sr.List.row(kids, r1), e, five, {==}, z,
      after.field(k, v, ok, fd, u, Cm.Exp.next(), Top.ins(k), Con{Nt.Wd.adr{ea}, l5}, got, h, m1, new, old, ss, xs, f, t1, bs1, nk, Rb.Names(kids, r1), e1, five,
        field.args(m1, V.E.at(v, h), V.E.g(v), V.E.end(v), ok.end(v, ok), ok.low(v, ok, h, f), ea, By.len(bs1), l5, Me.get.same(m, 24n, Nt.Wd.num{By.len(bs1)})), z, in2)))})

def slice.end(+k: Hs.Kit, +v: V.Env, +u: Nat, +got: Pr.Blocks(), +h: Nat, +top: Nat, +ws: T.Mem(), +a: Nt.Res, g: Hp.Ex(Nt.Res, z => Gc.And({a == z : Nt.Res}, Stepped(k, v, u, got, h, top, ws, z)))) -> Stepped(k, v, u, got, h, top, ws, a):
  (+z, (+e, p)) = g
  %Equal.sym(Nt.Res, a, z, e) : Stepped(k, v, u, got, h, top, ws, _)
  p

def slice.goes(+k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +fd: Hs.Linked(k, v), +u: Nat, +bs: S.Bytes(), +root: U32, +n: Nat, +cell: U32, +kids: List<&2, U32>, +body: S.Bytes(), +r0: S.Bytes(), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: V.Held(v, got, h, m, new, old, ss, xs), +e: Cuts(v, bs, Slice.row(cell, kids, body, r0)), +room: Gc.Le(1n+Nat.add(Len.kids(kids), h), V.E.most(v)), +steps: Gc.Le(Nat.add(Len.kids(kids), 6n), u), +m2: T.Mem(), +em: {m2 == Ev.Read.mem(Sr.Count(Len.kids(kids)), S.Plus(bs, S.Field(cell)), Ev.Read.mem(cell, bs, m)) : T.Mem()},
  +t2: V.Held(v, got, h, m2, new, old, ss, xs), +t3: V.Held(v, got, Nat.add(Len.kids(kids), h), Mem3(kids, Bs2(bs, cell, kids), xs, m2, h), new, old, ss, xs), +got2: Pr.Blocks(), +top: Nat,
  g: Goes(Choice(k), k, v, u, Mid(V.E.e(v), h, Nt.Wd.num{By.len(bs)}, root, n, cell, S.Wd.u32(Sr.Count(Len.kids(kids))), Kd.Kids.ok(kids, xs, Nt.Wd.num{0n}), Size(body), Xs1(bs, cell, kids, body), body, r0),
    Nat.add(Len.kids(kids), h), Mem4(kids, Bs2(bs, cell, kids), xs, m2, h, Nt.Wd.num{By.len(Xs1(bs, cell, kids, body))}), got2, h, top, Hs.Args(V.E.e(v), By.len(Bs5(bs, cell, kids, body)), root, n))) ->
  Stepped(k, v, u, got2, h, top, Hs.Args(V.E.e(v), By.len(Bs5(bs, cell, kids, body)), root, n), Hs.Run(k, v, 1n+u, Hs.Args(V.E.e(v), By.len(bs), root, 1n+n), h, m)):
  (+z, (d, p)) = g
  slice.end(k, v, u, got2, h, top, Hs.Args(V.E.e(v), By.len(Bs5(bs, cell, kids, body)), root, n), Hs.Run(k, v, 1n+u, Hs.Args(V.E.e(v), By.len(bs), root, 1n+n), h, m), (z, (slice.run(k, v, ok, fd, u, bs, root, n, cell, kids, body, r0, got, h, m, new, old, ss, xs, t, e, room, steps, m2, em, t2, t3, z, d), p)))

# the children go to the words from h on, that no cell has
def kids.held(+v: V.Env, +ok: V.Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +kids: List<&2, U32>, +bs: S.Bytes(), +room: Gc.Le(Nat.add(Len.kids(kids), h), V.E.most(v)), +t: V.Held(v, got, h, m, new, old, ss, xs), op: V.Open(h, Len.kids(kids), new, old)) -> V.Held(v, got, Nat.add(Len.kids(kids), h), Mem3(kids, bs, xs, m, h), new, old, ss, xs):
  match op:
    case Tuple{+an, +ao}:
      +i = Nat.add(Len.kids(kids), h)
      V.held.kids(kids, v, ok, got, i, bs, m, new, old, ss, xs, h, V.held.top(v, ok, got, h, m, new, old, ss, xs, t), V.held.past(v, ok, got, h, m, new, old, ss, xs, t), an, ao, V.held.go(v, ok, got, h, m, new, old, ss, xs, i, L.le.up(Len.kids(kids), h), room, t))

# FACT: one slice
def slice.step(+k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +fd: Hs.Linked(k, v), +u: Nat, +bs: S.Bytes(), +root: U32, +n: Nat, +cell: U32, +kids: List<&2, U32>, +body: S.Bytes(), +r0: S.Bytes(), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: V.Held(v, got, h, m, new, old, ss, xs), +e: Cuts(v, bs, Slice.row(cell, kids, body, r0)), +fn: {Nt.Nat.fits(n) == True{} : Bool}, +vals: B.Vals(), +i: B.Item, +hv: {Pr.Blocks.values(got, kids) == Some{vals} : Maybe<&2, B.Vals()>}, +means: {B.Body.is(Ns.Names.of(Hs.J.ns(k), Hs.J.us(k)), vals, body) == Some{i} : Maybe<&2, B.Item>},
  +room: Gc.Le(1n+Nat.add(Len.kids(kids), h), V.E.most(v)), +all: Gc.Le(Need1(kids, body, h), V.E.most(v)), +s0: Gc.Le(Nat.add(Len.kids(kids), 6n), u), +s1: Gc.Le(Nat.add(Nat.mul(16n, Rd.Count(body)), 32n), u), +s2: Gc.Le(2n+V.E.c(v), u)) ->
  Stepped(k, v, u, Pr.Table.put(~B.Item, got, cell, i), h, Need1(kids, body, h), Hs.Args(V.E.e(v), By.len(Bs5(bs, cell, kids, body)), root, n), Hs.Run(k, v, 1n+u, Hs.Args(V.E.e(v), By.len(bs), root, 1n+n), h, m)):
  +j = Len.kids(kids)
  +nk = Sr.Count(j)
  +bs1 = S.Plus(bs, S.Field(cell))
  +bs2 = Bs2(bs, cell, kids)
  +xs1 = Xs1(bs, cell, kids, body)
  +l = Nat.add(j, h)
  +m2 = {Ev.Read.mem(nk, bs1, Ev.Read.mem(cell, bs, m)) : T.Mem()}
  +t2 = {held.field(v, ok, got, h, Ev.Read.mem(cell, bs, m), new, old, ss, xs, held.field(v, ok, got, h, m, new, old, ss, xs, t, bs, cell), bs1, nk) : V.Held(v, got, h, m2, new, old, ss, xs)}
  +le = {K.le.trans(l, 1n+l, V.E.most(v), L.le.up(1n, l), room) : Gc.Le(l, V.E.most(v))}
  +t3 = {kids.held(v, ok, got, h, m2, new, old, ss, xs, kids, bs2, le, t2, V.held.open(v, ok, got, h, m2, new, old, ss, xs, j, le, t2)) : V.Held(v, got, l, Mem3(kids, bs2, xs, m2, h), new, old, ss, xs)}
  +t4 = {V.held.low(v, ok, got, l, Mem3(kids, bs2, xs, m2, h), new, old, ss, xs, 24n, Nt.Wd.num{By.len(xs1)}, {==}, {==}, {==}, t3) : V.Held(v, got, l, Mem4(kids, bs2, xs, m2, h, Nt.Wd.num{By.len(xs1)}), new, old, ss, xs)}
  +f = {(V.held.past(v, ok, got, l, Mem3(kids, bs2, xs, m2, h), new, old, ss, xs, t3), le) : Fits(v, l)}
  +e4 = {cuts.four(v, bs, cell, kids, body, r0, e) : Cuts(v, xs1, S.Plus(body, r0))}
  +hs = {count.is(v, ok, l, f, By.len(body), xs1, S.Plus(body, r0), e4, (%Equal.sym(Nat, By.len(S.Plus(body, r0)), Nat.add(By.len(body), By.len(r0)), K.len.app(Word(8n), body, r0)) : Gc.Le(By.len(body), _); K.le.add(By.len(body), By.len(r0)))) : {U32.to_nat(Size(body)) == By.len(body) : Nat}}
  slice.goes(k, v, ok, fd, u, bs, root, n, cell, kids, body, r0, got, h, m, new, old, ss, xs, t, e, room, s0, m2, {==}, t2, t3, Pr.Table.put(~B.Item, got, cell, i), Need1(kids, body, h),
    choice.by(C.Kids.all(kids, xs), k, v, ok, fd, u, Nt.Wd.num{By.len(bs)}, root, n, cell, S.Wd.u32(nk), Kd.Kids.ok(kids, xs, Nt.Wd.num{0n}), Size(body), xs1, body, r0, fn, got, l, kids, bs2, m2, new, old, ss, xs, h, vals, h, Need1(kids, body, h), L.le.up(j, h), i, t3, t4, e4, hs,
      V.held.top(v, ok, got, h, m, new, old, ss, xs, t), K.le.refl(l), hv, means, {==}, C.kids.word(kids, xs, Nt.Wd.num{0n}), K.le.refl(Need1(kids, body, h)), all, s1, s2))

# What the slices mean
# --------------------

def Added(+vs: Maybe<&2, B.Vals()>, +bn: B.Names, +got: Pr.Blocks(), +cell: U32, +body: S.Bytes(), +rest: Sr.Slices(), +got2: Pr.Blocks()) -> Data:
  Hp.Ex(B.Vals(), w => Hp.Ex(B.Item, x => Gc.And({vs == Some{w} : Maybe<&2, B.Vals()>}, Gc.And({B.Body.is(bn, w, body) == Some{x} : Maybe<&2, B.Item>}, {Pr.Slices.read(rest, bn, Some{Pr.Table.put(~B.Item, got, cell, x)}) == Some{got2} : Maybe<&2, Pr.Blocks()>}))))

def slices.none(rest: Sr.Slices(), +bn: B.Names) -> {Pr.Slices.read(rest, bn, None{}) == None{} : Maybe<&2, Pr.Blocks()>}:
  match rest:
    case Nil{}: {==}
    case Con{Pr.Slice{+cell, +kids, +body}, +more}: {==}

def Put.of(+got: Pr.Blocks(), +cell: U32, x: Maybe<&2, B.Item>) -> Maybe<&2, Pr.Blocks()>:
  Maybe.map(&2, B.Item, Pr.Blocks(), x => Pr.Table.put(~B.Item, got, cell, x), x)

def no.slices(+rest: Sr.Slices(), +bn: B.Names, +got2: Pr.Blocks(), -G: Data, +h: {Pr.Slices.read(rest, bn, None{}) == Some{got2} : Maybe<&2, Pr.Blocks()>}) -> G:
  K.none.some(Pr.Blocks(), G, got2, Equal.trans(Maybe<&2, Pr.Blocks()>, None{}, Pr.Slices.read(rest, bn, None{}), Some{got2}, Equal.sym(Maybe<&2, Pr.Blocks()>, Pr.Slices.read(rest, bn, None{}), None{}, slices.none(rest, bn)), h))

def added.item(y: Maybe<&2, B.Item>, +bn: B.Names, +got: Pr.Blocks(), +cell: U32, +body: S.Bytes(), +rest: Sr.Slices(), +got2: Pr.Blocks(), +w: B.Vals(), +e: {B.Body.is(bn, w, body) == y : Maybe<&2, B.Item>}, +h: {Pr.Slices.read(rest, bn, Put.of(got, cell, y)) == Some{got2} : Maybe<&2, Pr.Blocks()>}) -> Added(Some{w}, bn, got, cell, body, rest, got2):
  match y:
    case Some{+x}: (w, (x, ({==}, (e, h))))
    case None{}: no.slices(rest, bn, got2, Added(Some{w}, bn, got, cell, body, rest, got2), h)

def added(vs: Maybe<&2, B.Vals()>, +bn: B.Names, +got: Pr.Blocks(), +cell: U32, +body: S.Bytes(), +rest: Sr.Slices(), +got2: Pr.Blocks(),
  +h: {Pr.Slices.read(rest, bn, Put.of(got, cell, Maybe.bind(&2, B.Vals(), B.Item, vs, w => B.Body.is(bn, w, body)))) == Some{got2} : Maybe<&2, Pr.Blocks()>}) -> Added(vs, bn, got, cell, body, rest, got2):
  match vs:
    case Some{+w}: added.item(B.Body.is(bn, w, body), bn, got, cell, body, rest, got2, w, {==}, h)
    case None{}: no.slices(rest, bn, got2, Added(None{}, bn, got, cell, body, rest, got2), h)

def count.one(c: Nat, +l: Nat, +e: {1n+l == Nat.mul(8n, c) : Nat}) -> Gc.Le(1n, c):
  match c:
    case 0n: L.le.eq(1n+l, 0n, e)
    case 1n+(+p): K.le.of_zero(p)

# a block that means something has a word
def body.some(body: S.Bytes(), +bn: B.Names, +vs: B.Vals(), +x: B.Item, +h: {B.Body.is(bn, vs, body) == Some{x} : Maybe<&2, B.Item>}) -> Gc.Le(1n, Rd.Count(body)):
  match body:
    case Nil{}: K.none.some(B.Item, Gc.Le(1n, Rd.Count(Nil{})), x, h)
    case Con{+b, +rest}:
      +bs = {Con{b, rest} : S.Bytes()}
      count.one(Rd.Count(bs), By.len(rest), L.snd({B.Item.is_good(x) == True{} : Bool}, {By.len(bs) == Nat.mul(8n, Rd.Count(bs)) : Nat}, Rd.means.good(bn, vs, bs, x, h)))

# The end of the slices
# ---------------------

def Ends(+k: Hs.Kit, +v: V.Env, +u: Nat, +ls: T.Mem(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +root: U32) -> Data:
  Hp.Ex(Nt.Wd, w => Gc.And(Do.Does(Ss.Slot.is(Ss.Slots{V.E.a(v), V.E.c(v)}, Ss.Slot.cell(Rt.L(2n)), Ss.State.value{}, Nt.Ins.ret{Ss.Slot.value(Ss.Slots{V.E.a(v), V.E.c(v)}, Ss.Slot.cell(Rt.L(2n)))}, Cm.Ret.none()), u, ls, Hs.At(v, h, m), Hs.J.fs(k), Nt.Res.ret{w, Hs.At(v, h, m)}), Hs.Rooted(root, m, new, old, ss, w)))


def ends.no(+j: Nat, +k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +u: Nat, +ls: T.Mem(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +root: U32, +ne: {Nat.is_eq(j, 3n) == False{} : Bool}, +hs: R.Num(m, V.E.at(v, h), V.E.g(v), ls, Ss.Slot.state(Ss.Slots{V.E.a(v), V.E.c(v)}, Ss.Slot.cell(Rt.L(2n))), j)) -> Ends(k, v, u, ls, h, m, new, old, ss, root):
  (Nt.Wd.none{}, (Inr{(R.test.of(m, V.E.at(v, h), V.E.g(v), ls, Nt.Test.eq{}, Ss.Slot.state(Ss.Slots{V.E.a(v), V.E.c(v)}, Ss.Slot.cell(Rt.L(2n))), Rt.N(3n), j, 3n, False{}, hs, {==}, (%Equal.sym(Bool, Nat.is_eq(j, 3n), False{}, ne) : {Some{_} == Some{False{}} : Maybe<&2, Bool>}; {==})),
    (Nt.Wd.none{}, ({==}, {==})))}, Inl{{==}}))

def ends.by(x: T.Slot(), s: Maybe<&2, H.Seen>, +k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +u: Nat, +ls: T.Mem(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +root: U32, +xs: T.Slots(), +t: T.Table(xs, m, V.E.a(v), V.E.c(v)), +ex: {T.At(xs, Nu.Cell(root)) == x : T.Slot()}, +es: {H.Seens.at(ss, Nu.Cell(root)) == s : Maybe<&2, H.Seen>}, +hi: R.Num(m, V.E.at(v, h), V.E.g(v), ls, Ss.Slot.cell(Rt.L(2n)), Nu.Cell(root)),
  +hs: R.Num(m, V.E.at(v, h), V.E.g(v), ls, Ss.Slot.state(Ss.Slots{V.E.a(v), V.E.c(v)}, Ss.Slot.cell(Rt.L(2n))), T.Slot.state(x)), g: H.Seen.held(s, x, m, new, old)) -> Ends(k, v, u, ls, h, m, new, old, ss, root):
  match x s g:
    case None{} _ _: ends.no(0n, k, v, ok, u, ls, h, m, new, old, ss, root, {==}, hs)
    case Some{T.Full{0n, _}} _ _: ends.no(1n, k, v, ok, u, ls, h, m, new, old, ss, root, {==}, hs)
    case Some{T.Full{1n, _}} _ _: ends.no(2n, k, v, ok, u, ls, h, m, new, old, ss, root, {==}, hs)
    case Some{T.Full{3n+(+j), _}} _ _: ends.no(4n+j, k, v, ok, u, ls, h, m, new, old, ss, root, {==}, hs)
    case Some{T.Full{2n, +w}} None{} g: Empty.absurd(Ends(k, v, u, ls, h, m, new, old, ss, root), g)
    case Some{T.Full{2n, +w}} Some{H.Seen{+q, +y}} Tuple{+eq, Tuple{+good, +hw}}:
      +i = Ss.Slot.cell(Rt.L(2n))
      +sl = {Ss.Slots{V.E.a(v), V.E.c(v)} : Ss.Slots}
      (w, (Inl{(R.test.of(m, V.E.at(v, h), V.E.g(v), ls, Nt.Test.eq{}, Ss.Slot.state(sl, i), Rt.N(3n), 3n, 3n, True{}, hs, {==}, {==}), (w, (R.value.exp(xs, m, V.E.at(v, h), V.E.g(v), V.E.a(v), V.E.c(v), V.E.end(v), V.ok.place(v, ok), ls, i, Nu.Cell(root), t, hi, 2n, w, ex), {==})))},
        Inr{(y, ((%Equal.sym(Nat, 2n, q, eq) : {H.Seens.at(ss, Nu.Cell(root)) == Some{H.Seen{_, y}} : Maybe<&2, H.Seen>}; es), (good, hw)))}))

def ends(+k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +u: Nat, +ls: T.Mem(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +root: U32, +xs: T.Slots(), +ht: H.Table(ss, xs, m, new, old, V.E.a(v), V.E.c(v)), +hx: {Nt.State.exp(Hs.At(v, h, m), Rt.L(2n), ls) == Some{S.Wd.u32(root)} : Maybe<&2, Nt.Wd>}) -> Ends(k, v, u, ls, h, m, new, old, ss, root):
  +a = V.E.a(v)
  +c = V.E.c(v)
  +t = {table.of(ss, xs, m, new, old, a, c, ht) : T.Table(xs, m, a, c)}
  +hi = {Nu.cell.exp(m, V.E.at(v, h), V.E.g(v), ls, Rt.L(2n), root, hx) : R.Num(m, V.E.at(v, h), V.E.g(v), ls, Ss.Slot.cell(Rt.L(2n)), Nu.Cell(root))}
  ends.by(T.At(xs, Nu.Cell(root)), H.Seens.at(ss, Nu.Cell(root)), k, v, ok, u, ls, h, m, new, old, ss, root, xs, t, {==}, {==}, hi, R.state.exp(xs, m, V.E.at(v, h), V.E.g(v), a, c, V.E.end(v), V.ok.place(v, ok), ls, Ss.Slot.cell(Rt.L(2n)), Nu.Cell(root), t, hi), Ts.held.at(ss, xs, Nu.Cell(root), m, new, old, table.held(ss, xs, m, new, old, a, c, ht)))

def none.run(+k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +fd: Hs.Linked(k, v), +u: Nat, +root: U32, +bs: S.Bytes(), +cs: S.Bytes(), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: V.Held(v, got, h, m, new, old, ss, xs), +hi: Gc.Le(h, V.E.most(v)), +e: Cuts(v, bs, cs), +t2: V.Held(v, got, h, Nt.Wds.set(m, 24n, Nt.Wd.num{By.len(bs)}), new, old, ss, xs),
  g: Ends(k, v, u, Hs.Args(V.E.e(v), By.len(bs), root, 0n), h, Nt.Wds.set(m, 24n, Nt.Wd.num{By.len(bs)}), new, old, ss, root)) -> Hs.Done(v, got, root, cs, h, h, Hs.Run(k, v, 1n+u, Hs.Args(V.E.e(v), By.len(bs), root, 0n), h, m)):
  (+w, (d, rt)) = g
  +x = {Nt.Wd.num{By.len(bs)} : Nt.Wd}
  +m2 = {Nt.Wds.set(m, 24n, x) : T.Mem()}
  +ls = Hs.Args(V.E.e(v), By.len(bs), root, 0n)
  +low = {ok.low(v, ok, h, (V.held.past(v, ok, got, h, m, new, old, ss, xs, t), hi)) : Gc.Le(32n, V.E.end(v))}
  (w, (m2, (h, (new, (old, (ss, (xs, (Do.fun.run(Cm.Fun.handle(Hs.Ways(k, v)), u, ls, Hs.At(v, h, m), Hs.J.fs(k), Nt.Res.ret{w, Hs.At(v, h, m2)}, fun.handle(k, v, fd), {==},
    Inl{({==}, (24n, (x, (Hs.At(v, h, m2), ({==}, ({==}, (O.store(m, V.E.at(v, h), V.E.g(v), V.E.end(v), 24n, x, ok.end(v, ok), K.le.trans(25n, 32n, V.E.end(v), {==}, low), {==}), d)))))))}), ((K.le.refl(h), K.le.refl(h)), (t2, ((bs, (e, Me.get.same(m, 24n, x))), rt)))))))))))

# The loop
# --------

def steps.low(ss: Sr.Slices(), +c: Nat) -> Gc.Le(Nat.add(40n, c), Hs.Steps(ss, c)):
  match ss:
    case Nil{}: K.le.refl(Nat.add(40n, c))
    case Con{Pr.Slice{_, +kids, +body}, +rest}:
      +a = Nat.add(List.length(&2, U32, kids), Nat.mul(16n, Rd.Count(body)))
      K.le.trans(Nat.add(40n, c), Hs.Steps(rest, c), 1n+Nat.add(a, Hs.Steps(rest, c)), steps.low(rest, c), K.le.trans(Hs.Steps(rest, c), Nat.add(a, Hs.Steps(rest, c)), 1n+Nat.add(a, Hs.Steps(rest, c)), L.le.up(a, Hs.Steps(rest, c)), L.le.up(1n, Nat.add(a, Hs.Steps(rest, c)))))

# the end of the others is the end of all of them
def done.up(+v: V.Env, +got: Pr.Blocks(), +root: U32, +cs: S.Bytes(), +h: Nat, +h2: Nat, +top: Nat, +top2: Nat, +a: Nt.Res, +b: Nt.Res, +e: {a == b : Nt.Res}, +lo: Gc.Le(h, h2), +hi: Gc.Le(top2, top), d: Hs.Done(v, got, root, cs, h2, top2, b)) -> Hs.Done(v, got, root, cs, h, top, a):
  match d:
    case Tuple{+w, Tuple{+m, Tuple{+i, Tuple{+new, Tuple{+old, Tuple{+ss, Tuple{+xs, Tuple{+er, Tuple{Tuple{+l1, +l2}, g}}}}}}}}}:
      (w, (m, (i, (new, (old, (ss, (xs, (Equal.trans(Nt.Res, a, b, Nt.Res.ret{w, Hs.At(v, i, m)}, e, er), ((K.le.trans(h, h2, i, lo, l1), K.le.trans(i, top2, top, l2, hi)), g)))))))))

def LoopT(+rest: Sr.Slices(), +u: Nat, +k: Hs.Kit, +v: V.Env, +root: U32, +cs: S.Bytes(), +got: Pr.Blocks(), +got2: Pr.Blocks(), +bs: S.Bytes()) -> Type:
  @+h: Nat -> @+m: T.Mem() -> @+new: C.Spots() -> @+old: C.Spots() -> @+ss: H.Seens() -> @+xs: T.Slots() -> @+t: V.Held(v, got, h, m, new, old, ss, xs) -> @+room: Gc.Le(Nat.add(Hs.Need(rest), h), V.E.most(v)) ->
    Hs.Done(v, got2, root, cs, h, Nat.add(Hs.Need(rest), h), Hs.Run(k, v, u, Hs.Args(V.E.e(v), By.len(bs), root, List.length(&2, Pr.Slice<S.Bytes()>, rest)), h, m))

def loop.next(+rest: Sr.Slices(), +u: Nat, +k: Hs.Kit, +v: V.Env, +root: U32, +cs: S.Bytes(), +got: Pr.Blocks(), +got2: Pr.Blocks(), +bs: S.Bytes(), +h: Nat, +top: Nat, +a: Nt.Res, +room: Gc.Le(Nat.add(Hs.Need(rest), top), V.E.most(v)), f: LoopT(rest, u, k, v, root, cs, got, got2, bs),
  g: Stepped(k, v, u, got, h, top, Hs.Args(V.E.e(v), By.len(bs), root, List.length(&2, Pr.Slice<S.Bytes()>, rest)), a)) -> Hs.Done(v, got2, root, cs, h, Nat.add(Hs.Need(rest), top), a):
  match g:
    case Tuple{+m, Tuple{+i, Tuple{+new, Tuple{+old, Tuple{+ss, Tuple{+xs, Tuple{+er, Tuple{Tuple{+l1, +l2}, +t}}}}}}}}:
      +n = Hs.Need(rest)
      +le = {L.lin([n, i, top], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{0n}, L.V{2n}}, [L.F{L.V{1n}, L.V{2n}}], (l2, Unit{}), {==}) : Gc.Le(Nat.add(n, i), Nat.add(n, top))}
      done.up(v, got2, root, cs, h, i, Nat.add(n, top), Nat.add(n, i), a, Hs.Run(k, v, u, Hs.Args(V.E.e(v), By.len(bs), root, List.length(&2, Pr.Slice<S.Bytes()>, rest)), i, m), er, l1, le, f(i, m, new, old, ss, xs, t, K.le.trans(Nat.add(n, i), Nat.add(n, top), V.E.most(v), le, room)))

def steps.rest(+rest: Sr.Slices(), +kids: List<&2, U32>, +body: S.Bytes(), +c: Nat, +u: Nat, +h: Gc.Le(Nat.add(Nat.add(List.length(&2, U32, kids), Nat.mul(16n, Rd.Count(body))), Hs.Steps(rest, c)), u)) -> Gc.Le(Hs.Steps(rest, c), u):
  +a = Nat.add(List.length(&2, U32, kids), Nat.mul(16n, Rd.Count(body)))
  K.le.trans(Hs.Steps(rest, c), Nat.add(a, Hs.Steps(rest, c)), u, L.le.up(a, Hs.Steps(rest, c)), h)

# one slice, and then the others
def slice.more(+k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +fd: Hs.Linked(k, v), +u: Nat, +bs: S.Bytes(), +root: U32, +cell: U32, +kids: List<&2, U32>, +body: S.Bytes(), +rest: Sr.Slices(), +cs: S.Bytes(), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +got2: Pr.Blocks(), +t: V.Held(v, got, h, m, new, old, ss, xs), +e: Cuts(v, bs, Slice.row(cell, kids, body, Sr.Slices.row(rest, cs))),
  +room: Gc.Le(Nat.add(Nat.add(Nat.add(List.length(&2, U32, kids), Nat.mul(2n, Rd.Count(body))), Hs.Need(rest)), h), V.E.most(v)), +steps: Gc.Le(Nat.add(Nat.add(List.length(&2, U32, kids), Nat.mul(16n, Rd.Count(body))), Hs.Steps(rest, V.E.c(v))), u),
  a: Added(Pr.Blocks.values(got, kids), Ns.Names.of(Hs.J.ns(k), Hs.J.us(k)), got, cell, body, rest, got2),
  f: @+x: B.Item -> @+hm: {Pr.Slices.read(rest, Ns.Names.of(Hs.J.ns(k), Hs.J.us(k)), Some{Pr.Table.put(~B.Item, got, cell, x)}) == Some{got2} : Maybe<&2, Pr.Blocks()>} -> LoopT(rest, u, k, v, root, cs, Pr.Table.put(~B.Item, got, cell, x), got2, Bs5(bs, cell, kids, body))) ->
  Hs.Done(v, got2, root, cs, h, Nat.add(Nat.add(Nat.add(List.length(&2, U32, kids), Nat.mul(2n, Rd.Count(body))), Hs.Need(rest)), h), Hs.Run(k, v, 1n+u, Hs.Args(V.E.e(v), By.len(bs), root, 1n+List.length(&2, Pr.Slice<S.Bytes()>, rest)), h, m)):
  match a:
    case Tuple{+vals, Tuple{+x, Tuple{+hv, Tuple{+hb, +hm}}}}:
      +j = Len.kids(kids)
      +nb = Rd.Count(body)
      +nr = Hs.Need(rest)
      +st = Hs.Steps(rest, V.E.c(v))
      +c = V.E.c(v)
      +ln = List.length(&2, Pr.Slice<S.Bytes()>, rest)
      +bs5 = Bs5(bs, cell, kids, body)
      +r0 = Sr.Slices.row(rest, cs)
      +x16 = Nat.mul(16n, nb)
      +mo = V.E.most(v)
      +one = {body.some(body, Ns.Names.of(Hs.J.ns(k), Hs.J.us(k)), vals, x, hb) : Gc.Le(1n, nb)}
      +low = {steps.low(rest, c) : Gc.Le(Nat.add(40n, c), st)}
      +top = Need1(kids, body, h)
      +l1 = {L.lin([j, nb, nr, h, mo], L.P{L.C{1n}, L.P{L.V{0n}, L.V{3n}}}, L.V{4n}, [L.F{L.C{1n}, L.V{1n}}, L.F{L.P{L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}, L.V{2n}}, L.V{3n}}, L.V{4n}}], (one, (room, Unit{})), {==}) : Gc.Le(1n+Nat.add(j, h), mo)}
      +l2 = {L.lin([j, nb, nr, h, mo], L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{3n}}}}, L.V{4n}, [L.F{L.P{L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}, L.V{2n}}, L.V{3n}}, L.V{4n}}], (room, Unit{}), {==}) : Gc.Le(top, mo)}
      +l3 = {L.lin([j, nb, nr, h, mo], L.P{L.V{2n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{3n}}}}}, L.V{4n}, [L.F{L.P{L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}, L.V{2n}}, L.V{3n}}, L.V{4n}}], (room, Unit{}), {==}) : Gc.Le(Nat.add(nr, top), mo)}
      +l4 = {L.lin([j, nb, nr, h], L.P{L.V{2n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{3n}}}}}, L.P{L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}, L.V{2n}}, L.V{3n}}, [], Unit{}, {==}) : Gc.Le(Nat.add(nr, top), Nat.add(Nat.add(Nat.add(j, Nat.mul(2n, nb)), nr), h))}
      +s0 = {L.lin([j, x16, st, c, u], L.P{L.V{0n}, L.C{6n}}, L.V{4n}, [L.F{L.P{L.C{40n}, L.V{3n}}, L.V{2n}}, L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.V{4n}}], (low, (steps, Unit{})), {==}) : Gc.Le(Nat.add(j, 6n), u)}
      +s1 = {L.lin([j, x16, st, c, u], L.P{L.V{1n}, L.C{32n}}, L.V{4n}, [L.F{L.P{L.C{40n}, L.V{3n}}, L.V{2n}}, L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.V{4n}}], (low, (steps, Unit{})), {==}) : Gc.Le(Nat.add(x16, 32n), u)}
      +s2 = {L.lin([j, x16, st, c, u], L.P{L.C{2n}, L.V{3n}}, L.V{4n}, [L.F{L.P{L.C{40n}, L.V{3n}}, L.V{2n}}, L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.V{4n}}], (low, (steps, Unit{})), {==}) : Gc.Le(2n+c, u)}
      +hh = {K.le.trans(h, 1n+Nat.add(j, h), mo, K.le.trans(h, Nat.add(j, h), 1n+Nat.add(j, h), L.le.up(j, h), L.le.up(1n, Nat.add(j, h))), l1) : Gc.Le(h, mo)}
      +f0 = {(V.held.past(v, ok, got, h, m, new, old, ss, xs, t), hh) : Fits(v, h)}
      +e5 = {cuts.five(v, bs, cell, kids, body, r0, e) : Cuts(v, bs5, r0)}
      +fn = {Ft.fits.of(ln, Sr.short.le(ln, V.E.all(v), K.le.trans(ln, By.len(r0), By.len(V.E.all(v)), K.le.trans(ln, Nat.add(ln, By.len(cs)), By.len(r0), K.le.add(ln, By.len(cs)), Sr.slices.le(rest, cs)), cuts.len(v, bs5, r0, e5)), Sr.room.short(V.E.all(v), V.E.e(v), V.E.end(v), V.E.g(v), ok.room(v, ok, ok.last(v, ok, h, f0))))) : {Nt.Nat.fits(ln) == True{} : Bool}}
      +a0 = Hs.Run(k, v, 1n+u, Hs.Args(V.E.e(v), By.len(bs), root, 1n+ln), h, m)
      done.up(v, got2, root, cs, h, h, Nat.add(Nat.add(Nat.add(j, Nat.mul(2n, nb)), nr), h), Nat.add(nr, top), a0, a0, {==}, K.le.refl(h), l4,
        loop.next(rest, u, k, v, root, cs, Pr.Table.put(~B.Item, got, cell, x), got2, bs5, h, top, a0, l3, f(x, hm),
          slice.step(k, v, ok, fd, u, bs, root, ln, cell, kids, body, r0, got, h, m, new, old, ss, xs, t, e, fn, vals, x, hv, hb, l1, l2, s0, s1, s2)))

# FACT: the run of all the slices
def handle.run(ss: Sr.Slices(), q: Nat, +k: Hs.Kit, +v: V.Env, +ok: V.Ok(v), +fd: Hs.Linked(k, v), +root: U32, +bs: S.Bytes(), +cs: S.Bytes(), +got: Pr.Blocks(), +got2: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ts: H.Seens(), +xs: T.Slots(), +t: V.Held(v, got, h, m, new, old, ts, xs),
  +row: {S.Plus(bs, Sr.Slices.row(ss, cs)) == V.E.all(v) : S.Bytes()}, +means: {Pr.Slices.read(ss, Ns.Names.of(Hs.J.ns(k), Hs.J.us(k)), Some{got}) == Some{got2} : Maybe<&2, Pr.Blocks()>}, +room: Gc.Le(Nat.add(Hs.Need(ss), h), V.E.most(v)), +steps: Gc.Le(Hs.Steps(ss, V.E.c(v)), q)) ->
  Hs.Done(v, got2, root, cs, h, Nat.add(Hs.Need(ss), h), Hs.Run(k, v, q, Hs.Args(V.E.e(v), By.len(bs), root, List.length(&2, Pr.Slice<S.Bytes()>, ss)), h, m)):
  match ss q:
    case Nil{} 0n: K.ff(Hs.Done(v, got2, root, cs, h, h, Hs.Run(k, v, 0n, Hs.Args(V.E.e(v), By.len(bs), root, 0n), h, m)), steps)
    case Con{Pr.Slice{+cell, +kids, +body}, +rest} 0n: K.ff(Hs.Done(v, got2, root, cs, h, Nat.add(Hs.Need(Con{Pr.Slice{cell, kids, body}, rest}), h), Hs.Run(k, v, 0n, Hs.Args(V.E.e(v), By.len(bs), root, List.length(&2, Pr.Slice<S.Bytes()>, Con{Pr.Slice{cell, kids, body}, rest})), h, m)), steps)
    case Nil{} 1n+(+u):
      +t2 = {V.held.low(v, ok, got, h, m, new, old, ts, xs, 24n, Nt.Wd.num{By.len(bs)}, {==}, {==}, {==}, t) : V.Held(v, got, h, Nt.Wds.set(m, 24n, Nt.Wd.num{By.len(bs)}), new, old, ts, xs)}
      %K.some.inj(Pr.Blocks(), got, got2, means) : Hs.Done(v, _, root, cs, h, h, Hs.Run(k, v, 1n+u, Hs.Args(V.E.e(v), By.len(bs), root, 0n), h, m))
      none.run(k, v, ok, fd, u, root, bs, cs, got, h, m, new, old, ts, xs, t, room, row, t2, ends(k, v, ok, u, Hs.Args(V.E.e(v), By.len(bs), root, 0n), h, Nt.Wds.set(m, 24n, Nt.Wd.num{By.len(bs)}), new, old, ts, root, xs, V.held.table(v, got, h, Nt.Wds.set(m, 24n, Nt.Wd.num{By.len(bs)}), new, old, ts, xs, t2), {==}))
    case Con{Pr.Slice{+cell, +kids, +body}, +rest} 1n+(+u):
      slice.more(k, v, ok, fd, u, bs, root, cell, kids, body, rest, cs, got, h, m, new, old, ts, xs, got2, t, row, room, steps,
        added(Pr.Blocks.values(got, kids), Ns.Names.of(Hs.J.ns(k), Hs.J.us(k)), got, cell, body, rest, got2, means),
        +x => +hm => +h1 => +m1 => +new1 => +old1 => +ts1 => +xs1 => +t1 => +r1 => handle.run(rest, u, k, v, ok, fd, root, Bs5(bs, cell, kids, body), cs, Pr.Table.put(~B.Item, got, cell, x), got2, h1, m1, new1, old1, ts1, xs1, t1, cuts.five(v, bs, cell, kids, body, Sr.Slices.row(rest, cs), row), hm, r1, steps.rest(rest, kids, body, V.E.c(v), u, steps)))

# FACT: Fun.handle is right
def handle.is_right() -> Hs.Handle.is_right():
  +ss => +q => +k => +v => +ok => +fd => +root => +bs => +cs => +got => +got2 => +h => +m => +new => +old => +ts => +xs => +t => +row => +means => +room => +steps => handle.run(ss, q, k, v, ok, fd, root, bs, cs, got, got2, h, m, new, old, ts, xs, t, row, means, room, steps)
