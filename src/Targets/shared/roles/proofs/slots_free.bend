# roles: the table after a slot is written, or free again
# =======================================================
#
# What the memory of slots_run.bend holds, and the runs of free and trim.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../slots.bend as Ss
import ./slots_table.bend as T
import ./slots_run.bend as R

# The table after put
# -------------------

def sep(+n: Nat, +a: Nat, +c: Nat, +h: Gc.Le(n, c)) -> Gc.Le(Nat.add(n, a), Nat.add(a, c)):
  L.lin([n, a, c], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{1n}, L.V{2n}}, [L.F{L.V{0n}, L.V{2n}}], (h, Unit{}), {==})

def sep.one(+i: Nat, +a: Nat, +c: Nat, +h: Gc.Le(1n+i, c)) -> Gc.Le(1n+Nat.add(i, a), Nat.add(a, c)):
  L.lin([i, a, c], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{1n}, L.V{2n}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}], (h, Unit{}), {==})

# the word of Used.at is before all slots
def has.used(+xs: T.Slots(), +m: T.Mem(), +w: Nt.Wd, +a: Nat, +c: Nat, +lo: Gc.Le(32n, a), h: T.Has(xs, m, a, Nat.add(a, c))) -> T.Has(xs, Nt.Wds.set(m, 31n, w), a, Nat.add(a, c)):
  T.has.keep(xs, m, 31n, w, a, Nat.add(a, c), Inl{lo}, Inl{K.le.trans(32n, a, Nat.add(a, c), lo, K.le.add(a, c))}, h)

# FACT: after put the memory holds the table with x in the slot i
def put.table(k: Nat, +xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat, +i: Nat, +x: T.Slot(), +lo: Gc.Le(32n, a), +hi: Gc.Le(1n+i, c), +far: R.Far(k, T.Len(xs), i), t: T.Table(xs, m, a, c)) ->
  T.Table(T.Put(xs, i, x), R.Put.mem(k, m, a, c, T.Len(xs), i, x), a, c):
  match k t:
    case 0n Tuple{+hu, Tuple{+hc, +h}}:
      +n = T.Len(xs)
      +e = {T.len.set(xs, i, x, far) : {T.Len(T.Put(xs, i, x)) == n : Nat}}
      ((%Equal.sym(Nat, T.Len(T.Put(xs, i, x)), n, e) : T.Used(R.Slot.mem(m, a, c, i, x), _); R.used.slot(m, a, c, i, x, n, lo, hu)),
        ((%Equal.sym(Nat, T.Len(T.Put(xs, i, x)), n, e) : Gc.Le(_, c); hc),
          T.has.set(xs, i, x, m, a, Nat.add(a, c), K.le.trans(i, 1n+i, n, L.le.up(1n, i), far), sep(n, a, c, hc), sep.one(i, a, c, hi), h)))
    case 1n+(+j) Tuple{+hu, Tuple{+hc, +h}}:
      +n = T.Len(xs)
      +ys = {T.Put(xs, n, None{}) : T.Slots()}
      +e = {T.len.next(xs, None{}) : {T.Len(ys) == 1n+n : Nat}}
      +ni = {R.far.le(j, n, i, far) : Gc.Le(n, i)}
      +nc = {K.le.trans(1n+n, 1n+i, c, ni, hi) : Gc.Le(1n+n, c)}
      +m2 = {R.Slot.mem(m, a, c, n, None{}) : T.Mem()}
      +m3 = {Nt.Wds.set(m2, 31n, Nt.Wd.num{1n+n}) : T.Mem()}
      +ty = {((%Equal.sym(Nat, T.Len(ys), 1n+n, e) : T.Used(m3, _); Me.get.same(m2, 31n, Nt.Wd.num{1n+n})), ((%Equal.sym(Nat, T.Len(ys), 1n+n, e) : Gc.Le(_, c); nc),
        has.used(ys, m2, Nt.Wd.num{1n+n}, a, c, lo, T.has.set(xs, n, None{}, m, a, Nat.add(a, c), K.le.refl(n), sep(n, a, c, hc), sep.one(n, a, c, nc), h)))) : T.Table(ys, m3, a, c)}
      %T.set.next(xs, i, x, ni) : T.Table(_, R.Put.mem(j, m3, a, c, 1n+n, i, x), a, c)
      %e : T.Table(T.Put(ys, i, x), R.Put.mem(j, m3, a, c, _, i, x), a, c)
      put.table(j, ys, m3, a, c, i, x, lo, hi, (%Equal.sym(Nat, T.Len(ys), 1n+n, e) : R.Far(j, _, i); R.far.next(j, n, i, far)), ty)

# the word b is not one of the slots, nor the number of those that are used
def Out(+b: Nat, +a: Nat, +c: Nat) -> Data:
  Gc.And({Nat.is_eq(31n, b) == False{} : Bool}, Gc.And(T.Apart(b, c, a), T.Apart(b, c, Nat.add(a, c))))

def apart.at(+b: Nat, +c: Nat, +s: Nat, +i: Nat, +hi: Gc.Le(1n+i, c), h: T.Apart(b, c, s)) -> {Nat.is_eq(Nat.add(i, s), b) == False{} : Bool}:
  match h:
    case Inl{+h}:
      Me.ne.gt(Nat.add(i, s), b, L.lin([b, s, i], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{2n}, L.V{1n}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (h, Unit{}), {==}))
    case Inr{+h}:
      Me.ne.lt(Nat.add(i, s), b, L.lin([b, s, i, c], L.P{L.C{1n}, L.P{L.V{2n}, L.V{1n}}}, L.V{0n}, [L.F{L.P{L.V{3n}, L.V{1n}}, L.V{0n}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}], (h, (hi, Unit{})), {==}))

def slot.same(+m: T.Mem(), +a: Nat, +c: Nat, +i: Nat, +x: T.Slot(), +b: Nat, +hi: Gc.Le(1n+i, c), out: Out(b, a, c)) -> {Nt.Mem.get(R.Slot.mem(m, a, c, i, x), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  match out:
    case Tuple{_, Tuple{hs, hv}}:
      +n = {Nt.Wds.set(m, Nat.add(i, a), T.Slot.word(x)) : T.Mem()}
      Equal.trans(Nt.Wd, Nt.Mem.get(R.Slot.mem(m, a, c, i, x), b), Nt.Mem.get(n, b), Nt.Mem.get(m, b), Me.get.other(n, Nat.add(i, Nat.add(a, c)), b, T.Slot.value(x), apart.at(b, c, Nat.add(a, c), i, hi, hv)),
        Me.get.other(m, Nat.add(i, a), b, T.Slot.word(x), apart.at(b, c, a, i, hi, hs)))

# FACT: put changes no other word
def put.same(k: Nat, +m: T.Mem(), +a: Nat, +c: Nat, +n: Nat, +i: Nat, +x: T.Slot(), +b: Nat, +hi: Gc.Le(1n+i, c), +far: R.Far(k, n, i), +out: Out(b, a, c)) -> {Nt.Mem.get(R.Put.mem(k, m, a, c, n, i, x), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  match k:
    case 0n:
      slot.same(m, a, c, i, x, b, hi, out)
    case 1n+(+j):
      +m2 = {R.Slot.mem(m, a, c, n, None{}) : T.Mem()}
      +m3 = {Nt.Wds.set(m2, 31n, Nt.Wd.num{1n+n}) : T.Mem()}
      Equal.trans(Nt.Wd, Nt.Mem.get(R.Put.mem(j, m3, a, c, 1n+n, i, x), b), Nt.Mem.get(m3, b), Nt.Mem.get(m, b), put.same(j, m3, a, c, 1n+n, i, x, b, hi, R.far.next(j, n, i, far), out),
        Equal.trans(Nt.Wd, Nt.Mem.get(m3, b), Nt.Mem.get(m2, b), Nt.Mem.get(m, b), Me.get.other(m2, 31n, b, Nt.Wd.num{1n+n}, K.p2.fst({Nat.is_eq(31n, b) == False{} : Bool}, Gc.And(T.Apart(b, c, a), T.Apart(b, c, Nat.add(a, c))), out)),
          slot.same(m, a, c, n, None{}, b, K.le.trans(1n+n, 1n+i, c, R.far.le(j, n, i, far), hi), out)))

# The end of the table
# --------------------

def Take(n: Nat, xs: T.Slots()) -> T.Slots():
  match n xs:
    case 0n _:
      Nil{}
    case 1n+_ Nil{}:
      Nil{}
    case 1n+p Con{x, rest}:
      Con{x, Take(p, rest)}

def Cut.or(x: T.Slot(), a: T.Slots(), b: T.Slots()) -> T.Slots():
  match x:
    case None{}:
      a
    case Some{_}:
      b

# the first n slots without the free ones at their end
def Cut(n: Nat, +xs: T.Slots()) -> T.Slots():
  match n:
    case 0n:
      Nil{}
    case 1n+(+p):
      Cut.or(T.At(xs, p), Cut(p, xs), Take(1n+p, xs))

def Mem.or(x: T.Slot(), a: T.Mem(), b: T.Mem()) -> T.Mem():
  match x:
    case None{}:
      a
    case Some{_}:
      b

def Trim.mem(n: Nat, +xs: T.Slots(), +m: T.Mem()) -> T.Mem():
  match n:
    case 0n:
      m
    case 1n+(+p):
      Mem.or(T.At(xs, p), Trim.mem(p, xs, Nt.Wds.set(m, 31n, Nt.Wd.num{p})), m)

def take.len(n: Nat, xs: T.Slots(), +le: Gc.Le(n, T.Len(xs))) -> {T.Len(Take(n, xs)) == n : Nat}:
  match n xs le:
    case 0n _ _:
      {==}
    case 1n+(+p) Nil{} le:
      K.ff({0n == 1n+p : Nat}, le)
    case 1n+(+p) Con{_, +rest} +le:
      Equal.cong(Nat, Nat, k => 1n+k, T.Len(Take(p, rest)), p, take.len(p, rest, le))

def take.has(n: Nat, xs: T.Slots(), +m: T.Mem(), +s: Nat, +v: Nat, h: T.Has(xs, m, s, v)) -> T.Has(Take(n, xs), m, s, v):
  match n xs h:
    case 0n _ _:
      Unit{}
    case 1n+_ Nil{} _:
      Unit{}
    case 1n+(+p) Con{_, +rest} Tuple{h, g}:
      (h, take.has(p, rest, m, 1n+s, 1n+v, g))

def take.all(xs: T.Slots()) -> {Take(T.Len(xs), xs) == xs : T.Slots()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(T.Slots(), T.Slots(), r => Con{x, r}, Take(T.Len(rest), rest), rest, take.all(rest))

def take.free(p: Nat, xs: T.Slots(), j: Nat, +e: {T.At(xs, p) == None{} : T.Slot()}) -> {T.At(Take(p, xs), j) == T.At(Take(1n+p, xs), j) : T.Slot()}:
  match p xs j:
    case 0n Nil{} _:
      {==}
    case 0n Con{+x, _} 0n:
      Equal.sym(T.Slot(), x, None{}, e)
    case 0n Con{_, _} 1n+_:
      {==}
    case 1n+_ Nil{} _:
      {==}
    case 1n+_ Con{_, _} 0n:
      {==}
    case 1n+(+q) Con{_, +rest} 1n+(+i):
      take.free(q, rest, i, e)

def cut.if(x: T.Slot(), +p: Nat, +xs: T.Slots(), +j: Nat, +e: {T.At(xs, p) == x : T.Slot()}, next: {T.At(Cut(p, xs), j) == T.At(Take(p, xs), j) : T.Slot()}) ->
  {T.At(Cut.or(x, Cut(p, xs), Take(1n+p, xs)), j) == T.At(Take(1n+p, xs), j) : T.Slot()}:
  match x:
    case None{}:
      Equal.trans(T.Slot(), T.At(Cut(p, xs), j), T.At(Take(p, xs), j), T.At(Take(1n+p, xs), j), next, take.free(p, xs, j, e))
    case Some{_}:
      {==}

def at.cut(n: Nat, +xs: T.Slots(), +j: Nat) -> {T.At(Cut(n, xs), j) == T.At(Take(n, xs), j) : T.Slot()}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      cut.if(T.At(xs, p), p, xs, j, {==}, at.cut(p, xs, j))

# FACT: a table has the same slots without the free ones at its end
def at.trim(+xs: T.Slots(), +j: Nat) -> {T.At(Cut(T.Len(xs), xs), j) == T.At(xs, j) : T.Slot()}:
  %take.all(xs) : {T.At(Cut(T.Len(xs), xs), j) == T.At(_, j) : T.Slot()}
  at.cut(T.Len(xs), xs, j)

def cut.table(x: T.Slot(), +p: Nat, +xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat, +hu: T.Used(m, 1n+p), +hn: Gc.Le(1n+p, T.Len(xs)), +hc: Gc.Le(T.Len(xs), c), h: T.Has(xs, m, a, Nat.add(a, c)),
  next: T.Table(Cut(p, xs), Trim.mem(p, xs, Nt.Wds.set(m, 31n, Nt.Wd.num{p})), a, c)) -> T.Table(Cut.or(x, Cut(p, xs), Take(1n+p, xs)), Mem.or(x, Trim.mem(p, xs, Nt.Wds.set(m, 31n, Nt.Wd.num{p})), m), a, c):
  match x:
    case None{}:
      next
    case Some{_}:
      +e = {take.len(1n+p, xs, hn) : {T.Len(Take(1n+p, xs)) == 1n+p : Nat}}
      ((%Equal.sym(Nat, T.Len(Take(1n+p, xs)), 1n+p, e) : T.Used(m, _); hu), ((%Equal.sym(Nat, T.Len(Take(1n+p, xs)), 1n+p, e) : Gc.Le(_, c); K.le.trans(1n+p, T.Len(xs), c, hn, hc)), take.has(1n+p, xs, m, a, Nat.add(a, c), h)))

# FACT: after trim the memory holds the table without the free slots at its end
def trim.table(n: Nat, +xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat, +lo: Gc.Le(32n, a), +hu: T.Used(m, n), +hn: Gc.Le(n, T.Len(xs)), +hc: Gc.Le(T.Len(xs), c), +h: T.Has(xs, m, a, Nat.add(a, c))) -> T.Table(Cut(n, xs), Trim.mem(n, xs, m), a, c):
  match n:
    case 0n:
      (hu, (K.le.of_zero(c), Unit{}))
    case 1n+(+p):
      cut.table(T.At(xs, p), p, xs, m, a, c, hu, hn, hc, h,
        trim.table(p, xs, Nt.Wds.set(m, 31n, Nt.Wd.num{p}), a, c, lo, Me.get.same(m, 31n, Nt.Wd.num{p}), K.le.trans(p, 1n+p, T.Len(xs), L.le.up(1n, p), hn), hc, has.used(xs, m, Nt.Wd.num{p}, a, c, lo, h)))

def trim.same.if(x: T.Slot(), +y: T.Mem(), +m: T.Mem(), +b: Nat, h: {Nt.Mem.get(y, b) == Nt.Mem.get(m, b) : Nt.Wd}) -> {Nt.Mem.get(Mem.or(x, y, m), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  match x:
    case None{}:
      h
    case Some{_}:
      {==}

def trim.same(n: Nat, +xs: T.Slots(), +m: T.Mem(), +b: Nat, +ne: {Nat.is_eq(31n, b) == False{} : Bool}) -> {Nt.Mem.get(Trim.mem(n, xs, m), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      trim.same.if(T.At(xs, p), Trim.mem(p, xs, Nt.Wds.set(m, 31n, Nt.Wd.num{p})), m, b,
        Equal.trans(Nt.Wd, Nt.Mem.get(Trim.mem(p, xs, Nt.Wds.set(m, 31n, Nt.Wd.num{p})), b), Nt.Mem.get(Nt.Wds.set(m, 31n, Nt.Wd.num{p}), b), Nt.Mem.get(m, b), trim.same(p, xs, Nt.Wds.set(m, 31n, Nt.Wd.num{p}), b, ne), Me.get.other(m, 31n, b, Nt.Wd.num{p}, ne)))

# Trim
# ----

# the slot p, the last one of those that are used, is free or not
def trim.last(x: T.Slot(), +p: Nat, +u: Nat, +b: Nat, +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(32n, end), +a: Nat, +c: Nat, +fs: R.Funs(),
  +hs: R.Num(m, r, g, [Nt.Wd.num{p}], Ss.Slot.state(Ss.Slots{a, c}, Rt.L(0n)), T.Slot.state(x)),
  next: {Gc.Fn.run(u, Nt.Fn.rt{Ss.Code.trim(b)}, Nil{}, R.St(Nt.Wds.set(m, 31n, Nt.Wd.num{p}), r, g), fs) == Nt.Res.ret{Nt.Wd.num{0n}, R.St(Trim.mem(p, xs, Nt.Wds.set(m, 31n, Nt.Wd.num{p})), r, g)} : Nt.Res}) ->
  Do.Does(Ss.Slot.is(Ss.Slots{a, c}, Rt.L(0n), Ss.State.free{}, Nt.Ins.store{Rt.A(Ss.Used.at()), 0n, Rt.L(0n), Rt.Go(Ss.Code.trim(b), [])}, Rt.Ret(Nt.Wd.num{0n})), u, [Nt.Wd.num{p}], R.St(m, r, g), fs,
    Nt.Res.ret{Nt.Wd.num{0n}, R.St(Mem.or(x, Trim.mem(p, xs, Nt.Wds.set(m, 31n, Nt.Wd.num{p})), m), r, g)}):
  match x:
    case None{}:
      Inl{(R.test.of(m, r, g, [Nt.Wd.num{p}], Nt.Test.eq{}, Ss.Slot.state(Ss.Slots{a, c}, Rt.L(0n)), Rt.N(0n), 0n, 0n, True{}, hs, {==}, {==}),
        (31n, (Nt.Wd.num{p}, (R.St(Nt.Wds.set(m, 31n, Nt.Wd.num{p}), r, g), ({==}, ({==}, (O.store(m, r, g, end, 31n, Nt.Wd.num{p}, e, le, {==}), (Nil{}, ({==}, next)))))))))}
    case Some{T.Full{+t, +w}}:
      Inr{(R.test.of(m, r, g, [Nt.Wd.num{p}], Nt.Test.eq{}, Ss.Slot.state(Ss.Slots{a, c}, Rt.L(0n)), Rt.N(0n), 1n+t, 0n, False{}, hs, {==}, {==}), (Nt.Wd.num{0n}, ({==}, {==})))}

def last.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +le: Gc.Le(32n, end), +p: Nat, +ls: T.Mem(), +hu: T.Used(m, 1n+p), +hp: Gc.Le(1n+p, end)) ->
  R.Num(m, r, g, ls, Rt.Sub(Ss.Exp.used(), Rt.N(1n)), p):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Ss.Exp.used(), ls), Some{Nt.Wd.num{1n+p}}, R.used.exp(m, r, g, end, e, le, 1n+p, ls, hu)) : {Nt.Exp.op.run(Nt.Op.sub{}, _, Some{Nt.Wd.num{1n}}) == Some{Nt.Wd.num{p}} : Maybe<&2, Nt.Wd>}
  %K.sub.zero(p) : {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+p}, Nt.Wd.num{1n}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  O.sub(1n+p, 1n, K.le.of_zero(p), (%Equal.sym(Nat, Nat.sub(p, 0n), p, K.sub.zero(p)) : {Nt.Nat.fits(_) == True{} : Bool}; R.fits(p, end, cap, hp)))

# FACT: trim leaves out the free slots at the end
def trim.run(n: Nat, q: Nat, +b: Nat, +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +fs: R.Funs(),
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.trim(b)}) == Some{Ss.Fun.trim(b, Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>},
  +hu: T.Used(m, n), +hn: Gc.Le(n, T.Len(xs)), +hc: Gc.Le(T.Len(xs), c), +h: T.Has(xs, m, a, Nat.add(a, c)), +steps: Gc.Le(1n+n, q)) ->
  {Gc.Fn.run(q, Nt.Fn.rt{Ss.Code.trim(b)}, Nil{}, R.St(m, r, g), fs) == Nt.Res.ret{Nt.Wd.num{0n}, R.St(Trim.mem(n, xs, m), r, g)} : Nt.Res}:
  match n q p:
    case n 0n _:
      K.ff({Gc.Fn.run(0n, Nt.Fn.rt{Ss.Code.trim(b)}, Nil{}, R.St(m, r, g), fs) == Nt.Res.ret{Nt.Wd.num{0n}, R.St(Trim.mem(n, xs, m), r, g)} : Nt.Res}, steps)
    case 0n 1n+(+u) Tuple{+e, Tuple{_, Tuple{+lo, +le}}}:
      Do.fun.run(Ss.Fun.trim(b, Ss.Slots{a, c}), u, Nil{}, R.St(m, r, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, R.St(m, r, g)}, found, {==},
        Inl{(R.test.of(m, r, g, Nil{}, Nt.Test.eq{}, Ss.Exp.used(), Rt.N(0n), 0n, 0n, True{}, R.used.exp(m, r, g, end, e, R.low.end(a, c, end, lo, le), 0n, Nil{}, hu), {==}, {==}), (Nt.Wd.num{0n}, ({==}, {==})))})
    case 1n+(+k) 1n+(+u) Tuple{+e, Tuple{+cap, Tuple{+lo, +le}}}:
      +low = {R.low.end(a, c, end, lo, le) : Gc.Le(32n, end)}
      +kc = {K.le.trans(1n+k, T.Len(xs), c, hn, hc) : Gc.Le(1n+k, c)}
      +ke = {K.le.trans(1n+k, c, end, kc, L.lin([a, c, end], L.V{1n}, L.V{2n}, [L.F{L.P{L.V{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (le, Unit{}), {==})) : Gc.Le(1n+k, end)}
      Do.fun.run(Ss.Fun.trim(b, Ss.Slots{a, c}), u, Nil{}, R.St(m, r, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, R.St(Trim.mem(1n+k, xs, m), r, g)}, found, {==},
        Inr{(R.test.of(m, r, g, Nil{}, Nt.Test.eq{}, Ss.Exp.used(), Rt.N(0n), 1n+k, 0n, False{}, R.used.exp(m, r, g, end, e, low, 1n+k, Nil{}, hu), {==}, {==}),
          (Nt.Wd.num{k}, (last.exp(m, r, g, end, e, cap, low, k, Nil{}, hu, ke),
            trim.last(T.At(xs, k), k, u, b, xs, m, r, g, end, e, low, a, c, fs, R.state.yes(xs, m, r, g, a, c, end, (e, (cap, (lo, le))), [Nt.Wd.num{k}], Rt.L(0n), k, 1n+k, hu, hn, hc, h, {==}, K.le.refl(1n+k)),
              trim.run(k, u, b, xs, Nt.Wds.set(m, 31n, Nt.Wd.num{k}), r, g, a, c, end, (e, (cap, (lo, le))), fs, found, Me.get.same(m, 31n, Nt.Wd.num{k}), K.le.trans(k, 1n+k, T.Len(xs), L.le.up(1n, k), hn), hc, has.used(xs, m, Nt.Wd.num{k}, a, c, lo, h), steps)))))})

# Free
# ----

def Free.mem(b: Bool, +xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat, +i: Nat) -> T.Mem():
  match b:
    case True{}:
      Trim.mem(T.Len(xs), T.Put(xs, i, None{}), R.Slot.mem(m, a, c, i, None{}))
    case False{}:
      m

def Free(b: Bool, +xs: T.Slots(), +i: Nat) -> T.Slots():
  match b:
    case True{}:
      Cut(T.Len(xs), T.Put(xs, i, None{}))
    case False{}:
      xs

# FACT: free gives the slot i no state, and then it is trim
def free.run(t: Bool, q: Nat, +b: Nat, +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, p: R.Place(a, c, end, g), +fs: R.Funs(),
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.free(b)}) == Some{Ss.Fun.free(b, Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>}, +trim: {Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.trim(b)}) == Some{Ss.Fun.trim(b, Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>},
  +i: Nat, +lt: {Nat.is_lt(i, T.Len(xs)) == t : Bool}, tb: T.Table(xs, m, a, c), +steps: Gc.Le(2n+T.Len(xs), q)) ->
  {Gc.Fn.run(q, Nt.Fn.rt{Ss.Code.free(b)}, [Nt.Wd.num{i}], R.St(m, r, g), fs) == Nt.Res.ret{Nt.Wd.num{0n}, R.St(Free.mem(t, xs, m, a, c, i), r, g)} : Nt.Res}:
  match t q p tb:
    case t 0n _ _:
      K.ff({Gc.Fn.run(0n, Nt.Fn.rt{Ss.Code.free(b)}, [Nt.Wd.num{i}], R.St(m, r, g), fs) == Nt.Res.ret{Nt.Wd.num{0n}, R.St(Free.mem(t, xs, m, a, c, i), r, g)} : Nt.Res}, steps)
    case True{} 1n+(+u) Tuple{+e, Tuple{+cap, Tuple{+lo, +le}}} Tuple{+hu, Tuple{+hc, +h}}:
      +n = T.Len(xs)
      +ls = {[Nt.Wd.num{i}] : T.Mem()}
      +il = {K.lt.le(i, n, lt) : Gc.Le(1n+i, n)}
      +ic = {K.le.trans(1n+i, n, c, il, hc) : Gc.Le(1n+i, c)}
      +ys = {T.Put(xs, i, None{}) : T.Slots()}
      +m2 = {R.Slot.mem(m, a, c, i, None{}) : T.Mem()}
      +el = {T.len.set(xs, i, None{}, il) : {T.Len(ys) == n : Nat}}
      +z = {Nt.Res.ret{Nt.Wd.num{0n}, R.St(Trim.mem(n, ys, m2), r, g)} : Nt.Res}
      Do.fun.run(Ss.Fun.free(b, Ss.Slots{a, c}), u, ls, R.St(m, r, g), fs, z, found, {==},
        Inl{(R.test.of(m, r, g, ls, Nt.Test.lt{}, Rt.L(0n), Ss.Exp.used(), i, n, True{}, {==}, R.used.exp(m, r, g, end, e, R.low.end(a, c, end, lo, le), n, ls, hu), O.less.yes(i, n, il)),
          R.does.set(m, r, g, a, c, end, (e, (cap, (lo, le))), ls, Rt.L(0n), Rt.N(0n), Rt.W(Nt.Wd.nil{}), Rt.Go(Ss.Code.trim(b), []), i, None{}, u, fs, z, ic, {==}, {==}, {==}, {==},
            (Nil{}, ({==}, trim.run(n, u, b, ys, m2, r, g, a, c, end, (e, (cap, (lo, le))), fs, trim, R.used.slot(m, a, c, i, None{}, n, lo, hu), (%Equal.sym(Nat, T.Len(ys), n, el) : Gc.Le(n, _); K.le.refl(n)), (%Equal.sym(Nat, T.Len(ys), n, el) : Gc.Le(_, c); hc),
              T.has.set(xs, i, None{}, m, a, Nat.add(a, c), K.le.trans(i, 1n+i, n, L.le.up(1n, i), il), sep(n, a, c, hc), sep.one(i, a, c, ic), h), steps))))) })
    case False{} 1n+(+u) Tuple{+e, Tuple{_, Tuple{+lo, +le}}} Tuple{+hu, Tuple{_, _}}:
      +n = T.Len(xs)
      +ls = {[Nt.Wd.num{i}] : T.Mem()}
      Do.fun.run(Ss.Fun.free(b, Ss.Slots{a, c}), u, ls, R.St(m, r, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, R.St(m, r, g)}, found, {==},
        Inr{(R.test.of(m, r, g, ls, Nt.Test.lt{}, Rt.L(0n), Ss.Exp.used(), i, n, False{}, {==}, R.used.exp(m, r, g, end, e, R.low.end(a, c, end, lo, le), n, ls, hu), O.less.no(i, n, K.lt.not(i, n, lt))), (Nt.Wd.num{0n}, ({==}, {==})))})

# FACT: after free the memory holds the table without the slot i
def free.table(t: Bool, +xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat, +i: Nat, +lo: Gc.Le(32n, a), +lt: {Nat.is_lt(i, T.Len(xs)) == t : Bool}, +tb: T.Table(xs, m, a, c)) -> T.Table(Free(t, xs, i), Free.mem(t, xs, m, a, c, i), a, c):
  match t tb:
    case True{} Tuple{+hu, Tuple{+hc, +h}}:
      +n = T.Len(xs)
      +ys = {T.Put(xs, i, None{}) : T.Slots()}
      +il = {K.lt.le(i, n, lt) : Gc.Le(1n+i, n)}
      +el = {T.len.set(xs, i, None{}, il) : {T.Len(ys) == n : Nat}}
      trim.table(n, ys, R.Slot.mem(m, a, c, i, None{}), a, c, lo, R.used.slot(m, a, c, i, None{}, n, lo, hu), (%Equal.sym(Nat, T.Len(ys), n, el) : Gc.Le(n, _); K.le.refl(n)), (%Equal.sym(Nat, T.Len(ys), n, el) : Gc.Le(_, c); hc),
        T.has.set(xs, i, None{}, m, a, Nat.add(a, c), K.le.trans(i, 1n+i, n, L.le.up(1n, i), il), sep(n, a, c, hc), sep.one(i, a, c, K.le.trans(1n+i, n, c, il, hc)), h))
    case False{} +tb:
      tb

def past.free(+xs: T.Slots(), +i: Nat, +j: Nat, b: Bool, +e: {Nat.is_eq(i, j) == b : Bool}, +le: Gc.Le(T.Len(xs), i)) -> {T.At(xs, j) == T.Pick(b, None{}, T.At(xs, j)) : T.Slot()}:
  match b:
    case True{}:
      %K.eq.nat(i, j, e) : {T.At(xs, _) == None{} : T.Slot()}
      T.at.past(xs, i, le)
    case False{}:
      {==}

# FACT: get after free. The slot i is free, any other one has what it had
def at.free(t: Bool, +xs: T.Slots(), +i: Nat, +j: Nat, +lt: {Nat.is_lt(i, T.Len(xs)) == t : Bool}) -> {T.At(Free(t, xs, i), j) == T.Pick(Nat.is_eq(i, j), None{}, T.At(xs, j)) : T.Slot()}:
  match t:
    case True{}:
      +n = T.Len(xs)
      +ys = {T.Put(xs, i, None{}) : T.Slots()}
      %T.len.set(xs, i, None{}, K.lt.le(i, n, lt)) : {T.At(Cut(_, ys), j) == T.Pick(Nat.is_eq(i, j), None{}, T.At(xs, j)) : T.Slot()}
      Equal.trans(T.Slot(), T.At(Cut(T.Len(ys), ys), j), T.At(ys, j), T.Pick(Nat.is_eq(i, j), None{}, T.At(xs, j)), at.trim(ys, j), T.at.set(xs, i, None{}, j))
    case False{}:
      past.free(xs, i, j, Nat.is_eq(i, j), {==}, K.lt.not(i, T.Len(xs), lt))

# FACT: and free changes no other word
def free.same(t: Bool, +xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat, +i: Nat, +b: Nat, +lt: {Nat.is_lt(i, T.Len(xs)) == t : Bool}, +hc: Gc.Le(T.Len(xs), c), +out: Out(b, a, c)) -> {Nt.Mem.get(Free.mem(t, xs, m, a, c, i), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  match t:
    case True{}:
      +m2 = {R.Slot.mem(m, a, c, i, None{}) : T.Mem()}
      Equal.trans(Nt.Wd, Nt.Mem.get(Trim.mem(T.Len(xs), T.Put(xs, i, None{}), m2), b), Nt.Mem.get(m2, b), Nt.Mem.get(m, b),
        trim.same(T.Len(xs), T.Put(xs, i, None{}), m2, b, K.p2.fst({Nat.is_eq(31n, b) == False{} : Bool}, Gc.And(T.Apart(b, c, a), T.Apart(b, c, Nat.add(a, c))), out)),
        slot.same(m, a, c, i, None{}, b, K.le.trans(1n+i, T.Len(xs), c, K.lt.le(i, T.Len(xs), lt), hc), out))
    case False{}:
      {==}
