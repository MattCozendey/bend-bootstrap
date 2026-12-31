# roles: the values of the children of a slice
# ============================================
#
# The run of Fun.kids: the values of the cells that a row names go to the words from k on.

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
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../codec.bend as Cd
import ../slots.bend as Ss
import ../commands.bend as Cm
import ./field_spec.bend as S
import ./field_read.bend as Fr
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./row_bytes.bend as Rb
import ./commands_evict.bend as Ev

# the value of a slot that has one
def Here(x: T.Slot()) -> Maybe<&2, Nt.Wd>:
  match x:
    case None{}:
      None{}
    case Some{T.Full{0n, _}}:
      None{}
    case Some{T.Full{1n, _}}:
      None{}
    case Some{T.Full{2n, w}}:
      Some{w}
    case Some{T.Full{3n+_, _}}:
      None{}

def Kid.mem(y: Maybe<&2, Nt.Wd>, +m: T.Mem(), +k: Nat) -> T.Mem():
  match y:
    case None{}:
      m
    case Some{w}:
      Nt.Wds.set(m, k, w)

def Kid.ok(y: Maybe<&2, Nt.Wd>, ok: Nt.Wd) -> Nt.Wd:
  match y:
    case None{}:
      Nt.Wd.none{}
    case Some{_}:
      ok

def Kids.mem(ns: List<&2, U32>, +bs: S.Bytes(), +xs: T.Slots(), +m: T.Mem(), +k: Nat) -> T.Mem():
  match ns:
    case Nil{}:
      Nt.Wds.set(m, 24n, Nt.Wd.num{By.len(bs)})
    case Con{+v, rest}:
      Kids.mem(rest, S.Plus(bs, S.Field(v)), xs, Kid.mem(Here(T.At(xs, Ev.Cell(v))), Ev.Read.mem(v, bs, m), k), 1n+k)

def Kids.ok(ns: List<&2, U32>, +xs: T.Slots(), ok: Nt.Wd) -> Nt.Wd:
  match ns:
    case Nil{}:
      ok
    case Con{+v, rest}:
      Kids.ok(rest, xs, Kid.ok(Here(T.At(xs, Ev.Cell(v))), ok))

# What a stored word leaves as it was
# -----------------------------------

# the word k is past the row xs at the address e
def After(+xs: S.Bytes(), +e: Nat, +k: Nat) -> Data:
  Gc.Le(Nat.add(Nt.Byte.words(By.len(xs)), e), k)

def bytes.next(+v: U32, +bs: S.Bytes(), +cs: S.Bytes()) -> {S.Plus(bs, Rb.Name(v, cs)) == S.Plus(S.Plus(bs, S.Field(v)), cs) : S.Bytes()}:
  %Equal.sym(S.Bytes(), S.Plus(S.Plus(bs, S.Field(v)), cs), S.Plus(bs, S.Plus(S.Field(v), cs)), Rb.plus.plus(bs, S.Field(v), cs)) : {S.Plus(bs, Rb.Name(v, cs)) == _ : S.Bytes()}
  %Equal.sym(S.Bytes(), Rb.Name(v, cs), S.Plus(S.Field(v), cs), Rb.name.app(v, cs)) : {S.Plus(bs, _) == S.Plus(bs, S.Plus(S.Field(v), cs)) : S.Bytes()}
  {==}

def after.next(+v: U32, +bs: S.Bytes(), +cs: S.Bytes(), +e: Nat, +k: Nat, h: After(S.Plus(bs, Rb.Name(v, cs)), e, k)) -> After(S.Plus(S.Plus(bs, S.Field(v)), cs), e, 1n+k):
  +k1 = {(%bytes.next(v, bs, cs) : After(_, e, k); h) : After(S.Plus(S.Plus(bs, S.Field(v)), cs), e, k)}
  K.le.trans(Nat.add(Nt.Byte.words(By.len(S.Plus(S.Plus(bs, S.Field(v)), cs))), e), k, 1n+k, k1, L.le.up(1n, k))

def words.past(n: Nat, +m: T.Mem(), +b: Nat, +w: Nt.Wd, +e: Nat, +lt: Gc.Le(Nat.add(n, e), b)) -> {Hp.Mem.words(n, Nt.Wds.set(m, b, w), e) == Hp.Mem.words(n, m, e) : T.Mem()}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +o = {Nt.Wds.set(m, b, w) : T.Mem()}
      +eb = {K.le.trans(1n+e, 1n+Nat.add(p, e), b, L.le.up(p, e), lt) : Gc.Le(1n+e, b)}
      %Equal.sym(Nt.Wd, Nt.Mem.get(o, e), Nt.Mem.get(m, e), Me.get.other(m, b, e, w, Me.ne.gt(b, e, eb))) : {Con{_, Hp.Mem.words(p, o, 1n+e)} == Con{Nt.Mem.get(m, e), Hp.Mem.words(p, m, 1n+e)} : T.Mem()}
      Equal.cong(T.Mem(), T.Mem(), r => Con{Nt.Mem.get(m, e), r}, Hp.Mem.words(p, o, 1n+e), Hp.Mem.words(p, m, 1n+e), words.past(p, m, b, w, 1n+e, (%Equal.sym(Nat, Nat.add(p, 1n+e), 1n+Nat.add(p, e), K.add.succ(p, e)) : Gc.Le(_, b); lt)))

def kid.row(y: Maybe<&2, Nt.Wd>, +xs: S.Bytes(), +m: T.Mem(), +k: Nat, +e: Nat, +a: Nat, +c: Nat, +end: Nat, +g: Hp.Eng, h: Ev.Row(xs, m, e, a, c, end, g), +far: After(xs, e, k)) -> Ev.Row(xs, Kid.mem(y, m, k), e, a, c, end, g):
  match y:
    case None{}:
      h
    case Some{+w}:
      Ev.row.words(xs, m, Nt.Wds.set(m, k, w), e, a, c, end, g, h, words.past(Nt.Byte.words(By.len(xs)), m, k, w, e, far))

def kid.low(+k: Nat, +a: Nat, +c: Nat, +lo: Gc.Le(32n, a), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), k)) -> Gc.Le(32n, k):
  K.le.trans(32n, a, k, lo, K.le.trans(a, Nat.add(c, Nat.add(a, c)), k, L.lin([a, c], L.V{0n}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}), past))

def kid.table(y: Maybe<&2, Nt.Wd>, +xs: T.Slots(), +m: T.Mem(), +k: Nat, +a: Nat, +c: Nat, +lo: Gc.Le(32n, a), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), k), t: T.Table(xs, m, a, c)) -> T.Table(xs, Kid.mem(y, m, k), a, c):
  match y t:
    case None{} t:
      t
    case Some{+w} Tuple{hu, Tuple{+hc, h}}:
      +n = T.Len(xs)
      (R.used.keep(m, k, w, n, kid.low(k, a, c, lo, past), hu), (hc, T.has.keep(xs, m, k, w, a, Nat.add(a, c),
        Inr{L.lin([n, a, c, k], L.P{L.V{0n}, L.V{1n}}, L.V{3n}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.V{2n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}], (hc, (past, Unit{})), {==})},
        Inr{L.lin([n, a, c, k], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.V{2n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}], (hc, (past, Unit{})), {==})}, h)))

def kid.next(y: Maybe<&2, Nt.Wd>, +m: T.Mem(), +k: Nat, +w: Nt.Wd, +lo: Gc.Le(32n, k), h: {Nt.Mem.get(m, 24n) == w : Nt.Wd}) -> {Nt.Mem.get(Kid.mem(y, m, k), 24n) == w : Nt.Wd}:
  match y:
    case None{}:
      h
    case Some{+x}:
      Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, k, x), 24n), Nt.Mem.get(m, 24n), w, Me.get.other(m, k, 24n, x, Me.ne.gt(k, 24n, K.le.trans(25n, 32n, k, {==}, lo))), h)

def past.low(+a: Nat, +c: Nat, +e: Nat, h: Gc.Le(Nat.add(c, Nat.add(a, c)), e)) -> Gc.Le(a, e):
  K.le.trans(a, Nat.add(c, Nat.add(a, c)), e, L.lin([a, c], L.V{0n}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}), h)

# a field is read from the row
def read.row(+v: U32, +bs: S.Bytes(), +ys: S.Bytes(), +m: T.Mem(), +e: Nat, +a: Nat, +c: Nat, +end: Nat, +g: Hp.Eng, +lo: Gc.Le(32n, a), +h: Ev.Row(S.Plus(bs, Rb.Name(v, ys)), m, e, a, c, end, g)) -> Ev.Row(S.Plus(S.Plus(bs, S.Field(v)), ys), Ev.Read.mem(v, bs, m), e, a, c, end, g):
  +zs = S.Plus(S.Plus(bs, S.Field(v)), ys)
  +ae = {past.low(a, c, e, K.p2.snd(By.words(S.Plus(bs, Rb.Name(v, ys)), m, e), Gc.Le(Nat.add(c, Nat.add(a, c)), e), K.p2.snd(S.Room(S.Plus(bs, Rb.Name(v, ys)), e, end, g), Gc.And(By.words(S.Plus(bs, Rb.Name(v, ys)), m, e), Gc.Le(Nat.add(c, Nat.add(a, c)), e)), h))) : Gc.Le(a, e)}
  Ev.row.words(zs, m, Ev.Read.mem(v, bs, m), e, a, c, end, g, Ev.row.next(v, bs, ys, m, e, a, c, end, g, h), Ev.words.set(Nt.Byte.words(By.len(zs)), m, 24n, Nt.Wd.num{By.len(S.Plus(bs, S.Field(v)))}, e, K.le.trans(25n, 32n, e, {==}, K.le.trans(32n, a, e, lo, ae))))

def read.run(+fs: R.Funs(), +cd: Nat, +fr: {Nt.Fun.find(fs, Nt.Fn.rt{Cd.Code.field.read(cd)}) == Some{Cd.Fun.field.read(cd)} : Maybe<&2, Nt.Fun>}, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +e: Nat, +a: Nat, +c: Nat, +end: Nat, +bs: S.Bytes(), +v: U32, +ys: S.Bytes(),
  h: Ev.Row(S.Plus(bs, Rb.Name(v, ys)), m, e, a, c, end, g), +low: Gc.Le(32n, end), +u: Nat, +steps: Gc.Le(5n, u)) ->
  {Gc.Fn.run(u, Nt.Fn.rt{Cd.Code.field.read(cd)}, [Nt.Wd.adr{e}, Nt.Wd.num{By.len(bs)}, S.Wd.u32(0), S.Wd.u32(1)], R.St(m, r, g), fs) == Nt.Res.ret{S.Wd.u32(v), R.St(Ev.Read.mem(v, bs, m), r, g)} : Nt.Res}:
  match h:
    case Tuple{+room, Tuple{+ws, _}}:
      S.field.read(fs, cd, fr, m, r, g, e, end, bs, v, ys, (%Rb.name.app(v, ys) : S.Room(S.Plus(bs, _), e, end, g); room), (%Rb.name.app(v, ys) : By.words(S.Plus(bs, _), m, e); ws), K.le.trans(25n, 32n, end, {==}, low), u, steps)

# The run
# -------

def Args(+e: Nat, +x: Nt.Wd, +k: Nat, +n: Nat, +ok: Nt.Wd) -> T.Mem():
  [Nt.Wd.adr{e}, x, Nt.Wd.adr{k}, Nt.Wd.num{n}, ok]

# the call for the next cells, where o gives the word ok
def again(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +eq: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +low: Gc.Le(32n, end), +w: Nt.Wd, +e: Nat, +x: Nt.Wd, +k: Nat, +n: Nat, +ok0: Nt.Wd, +v: Nt.Wd, +o: Nt.Exp, +ok: Nt.Wd,
  +fk: {Nt.Nat.fits(1n+k) == True{} : Bool}, +fn: {Nt.Nat.fits(n) == True{} : Bool}, +h: {Nt.Mem.get(m, 24n) == w : Nt.Wd}, +ho: {Nt.State.exp(R.St(m, r, g), o, Nt.Wds.snoc(Args(e, x, k, 1n+n, ok0), v)) == Some{ok} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exps(R.St(m, r, g), [Rt.L(0n), Cm.Exp.next(), Rt.Plus(Rt.L(2n), Rt.N(1n)), Rt.Sub(Rt.L(3n), Rt.N(1n)), o], Nt.Wds.snoc(Args(e, x, k, 1n+n, ok0), v)) == Some{Args(e, w, 1n+k, n, ok)} : Maybe<&2, T.Mem()>}:
  +ls = {Nt.Wds.snoc(Args(e, x, k, 1n+n, ok0), v) : T.Mem()}
  +dn = {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+n}, Nt.Wd.num{1n}) : Maybe<&2, Nt.Wd>}
  +up = {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{k}, Nt.Wd.num{1n}) : Maybe<&2, Nt.Wd>}
  +last = {Nt.State.exp(R.St(m, r, g), o, ls) : Maybe<&2, Nt.Wd>}
  +p = {Some{Nt.Wd.adr{e}} : Maybe<&2, Nt.Wd>}
  +z = {Some{Args(e, w, 1n+k, n, ok)} : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Cm.Exp.next(), ls), Some{w}, Ev.next.exp(m, r, g, end, eq, low, w, ls, h)) : {Nt.Wds.cons(p, Nt.Wds.cons(_, Nt.Wds.cons(up, Nt.Wds.cons(dn, Nt.Wds.cons(last, Some{Nil{}}))))) == z : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, up, Some{Nt.Wd.adr{1n+k}}, O.plus(k, 1n, fk)) : {Nt.Wds.cons(p, Nt.Wds.cons(Some{w}, Nt.Wds.cons(_, Nt.Wds.cons(dn, Nt.Wds.cons(last, Some{Nil{}}))))) == z : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, dn, Some{Nt.Wd.num{n}}, Ev.less.one(n, fn)) : {Nt.Wds.cons(p, Nt.Wds.cons(Some{w}, Nt.Wds.cons(Some{Nt.Wd.adr{1n+k}}, Nt.Wds.cons(_, Nt.Wds.cons(last, Some{Nil{}}))))) == z : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, last, Some{ok}, ho) : {Nt.Wds.cons(p, Nt.Wds.cons(Some{w}, Nt.Wds.cons(Some{Nt.Wd.adr{1n+k}}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, Nt.Wds.cons(_, Some{Nil{}}))))) == z : Maybe<&2, T.Mem()>}
  {==}

# the rest of the run for one cell
def Rest(+u: Nat, +b: Nat, +e: Nat, +w: Nt.Wd, +k: Nat, +n: Nat, +ok: Nt.Wd, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +fs: R.Funs(), +z: Nt.Res) -> Data:
  {Gc.Fn.run(u, Nt.Fn.rt{Cm.Code.kids(b)}, Args(e, w, 1n+k, n, ok), R.St(m, r, g), fs) == z : Nt.Res}

def Code(+b: Nat, +a: Nat, +c: Nat) -> Nt.Ins:
  Ss.Slot.is(Ss.Slots{a, c}, Ss.Slot.cell(Rt.L(5n)), Ss.State.value{}, Nt.Ins.store{Rt.L(2n), 0n, Ss.Slot.value(Ss.Slots{a, c}, Ss.Slot.cell(Rt.L(5n))), Cm.Kids.next(b, Rt.L(4n))}, Cm.Kids.next(b, Rt.W(Nt.Wd.none{})))

# a cell without a value
def cell.no(+j: Nat, +u: Nat, +b: Nat, +e: Nat, +x: Nt.Wd, +w: Nt.Wd, +k: Nat, +n: Nat, +ok: Nt.Wd, +v: U32, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +fs: R.Funs(), +z: Nt.Res, +a: Nat, +c: Nat, +end: Nat, p: R.Place(a, c, end, g),
  +kl: Gc.Le(2n+k, end), +fn: {Nt.Nat.fits(n) == True{} : Bool}, +h: {Nt.Mem.get(m, 24n) == w : Nt.Wd}, +hs: R.Num(m, r, g, Nt.Wds.snoc(Args(e, x, k, 1n+n, ok), S.Wd.u32(v)), Ss.Slot.state(Ss.Slots{a, c}, Ss.Slot.cell(Rt.L(5n))), j),
  +ne: {Nat.is_eq(j, 3n) == False{} : Bool}, +next: Rest(u, b, e, w, k, n, Nt.Wd.none{}, m, r, g, fs, z)) -> Do.Does(Code(b, a, c), u, Nt.Wds.snoc(Args(e, x, k, 1n+n, ok), S.Wd.u32(v)), R.St(m, r, g), fs, z):
  match p:
    case Tuple{+eq, Tuple{+cap, Tuple{+lo, +le}}}:
      +ls = {Nt.Wds.snoc(Args(e, x, k, 1n+n, ok), S.Wd.u32(v)) : T.Mem()}
      Inr{(R.test.of(m, r, g, ls, Nt.Test.eq{}, Ss.Slot.state(Ss.Slots{a, c}, Ss.Slot.cell(Rt.L(5n))), Rt.N(3n), j, 3n, False{}, hs, {==}, (%Equal.sym(Bool, Nat.is_eq(j, 3n), False{}, ne) : {Some{_} == Some{False{}} : Maybe<&2, Bool>}; {==})),
        (Args(e, w, 1n+k, n, Nt.Wd.none{}), (again(m, r, g, end, eq, R.low.end(a, c, end, lo, le), w, e, x, k, n, ok, S.Wd.u32(v), Rt.W(Nt.Wd.none{}), Nt.Wd.none{}, R.fits(1n+k, end, cap, kl), fn, h, {==}), next)))}

def cell.by(x: T.Slot(), +xs: T.Slots(), +u: Nat, +b: Nat, +e: Nat, +y: Nt.Wd, +w: Nt.Wd, +k: Nat, +n: Nat, +ok: Nt.Wd, +v: U32, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng,
  +fs: R.Funs(), +z: Nt.Res, +a: Nat, +c: Nat, +end: Nat, +hx: {T.At(xs, Ev.Cell(v)) == x : T.Slot()}, +t: T.Table(xs, m, a, c), +p: R.Place(a, c, end, g), +kl: Gc.Le(2n+k, end), +kg: Gc.Le(32n, k), +fn: {Nt.Nat.fits(n) == True{} : Bool}, +h: {Nt.Mem.get(m, 24n) == w : Nt.Wd},
  +hi: R.Num(m, r, g, Nt.Wds.snoc(Args(e, y, k, 1n+n, ok), S.Wd.u32(v)), Ss.Slot.cell(Rt.L(5n)), Ev.Cell(v)), +hs: R.Num(m, r, g, Nt.Wds.snoc(Args(e, y, k, 1n+n, ok), S.Wd.u32(v)), Ss.Slot.state(Ss.Slots{a, c}, Ss.Slot.cell(Rt.L(5n))), T.Slot.state(x)),
  +next: Rest(u, b, e, w, k, n, Kid.ok(Here(x), ok), Kid.mem(Here(x), m, k), r, g, fs, z)) -> Do.Does(Code(b, a, c), u, Nt.Wds.snoc(Args(e, y, k, 1n+n, ok), S.Wd.u32(v)), R.St(m, r, g), fs, z):
  match x p:
    case None{} +p:
      cell.no(0n, u, b, e, y, w, k, n, ok, v, m, r, g, fs, z, a, c, end, p, kl, fn, h, hs, {==}, next)
    case Some{T.Full{0n, _}} +p:
      cell.no(1n, u, b, e, y, w, k, n, ok, v, m, r, g, fs, z, a, c, end, p, kl, fn, h, hs, {==}, next)
    case Some{T.Full{1n, _}} +p:
      cell.no(2n, u, b, e, y, w, k, n, ok, v, m, r, g, fs, z, a, c, end, p, kl, fn, h, hs, {==}, next)
    case Some{T.Full{2n, +d}} Tuple{+eq, Tuple{+cap, Tuple{+lo, +le}}}:
      +ls = {Nt.Wds.snoc(Args(e, y, k, 1n+n, ok), S.Wd.u32(v)) : T.Mem()}
      +m2 = {Nt.Wds.set(m, k, d) : T.Mem()}
      Inl{(R.test.of(m, r, g, ls, Nt.Test.eq{}, Ss.Slot.state(Ss.Slots{a, c}, Ss.Slot.cell(Rt.L(5n))), Rt.N(3n), 3n, 3n, True{}, hs, {==}, {==}),
        (k, (d, (R.St(m2, r, g), ({==}, (R.value.exp(xs, m, r, g, a, c, end, (eq, (cap, (lo, le))), ls, Ss.Slot.cell(Rt.L(5n)), Ev.Cell(v), t, hi, 2n, d, hx),
          (O.store(m, r, g, end, k, d, eq, K.le.trans(1n+k, 2n+k, end, L.le.up(1n, 1n+k), kl), R.two(k, kg)),
            (Args(e, w, 1n+k, n, ok), (again(m2, r, g, end, eq, R.low.end(a, c, end, lo, le), w, e, y, k, n, ok, S.Wd.u32(v), Rt.L(4n), ok, R.fits(1n+k, end, cap, kl), fn, kid.next(Some{d}, m, k, w, kg, h), {==}), next)))))))))}
    case Some{T.Full{3n+(+j), _}} +p:
      cell.no(4n+j, u, b, e, y, w, k, n, ok, v, m, r, g, fs, z, a, c, end, p, kl, fn, h, hs, {==}, next)

def cell.does(+x: T.Slot(), +xs: T.Slots(), +u: Nat, +b: Nat, +e: Nat, +y: Nt.Wd, +w: Nt.Wd, +k: Nat, +n: Nat, +ok: Nt.Wd, +v: U32, +sv: Ev.Small(v), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng,
  +fs: R.Funs(), +z: Nt.Res, +a: Nat, +c: Nat, +end: Nat, +hx: {T.At(xs, Ev.Cell(v)) == x : T.Slot()}, +t: T.Table(xs, m, a, c), +p: R.Place(a, c, end, g), +kl: Gc.Le(2n+k, end), +kg: Gc.Le(32n, k), +fn: {Nt.Nat.fits(n) == True{} : Bool}, +h: {Nt.Mem.get(m, 24n) == w : Nt.Wd},
  +next: Rest(u, b, e, w, k, n, Kid.ok(Here(x), ok), Kid.mem(Here(x), m, k), r, g, fs, z)) -> Do.Does(Code(b, a, c), u, Nt.Wds.snoc(Args(e, y, k, 1n+n, ok), S.Wd.u32(v)), R.St(m, r, g), fs, z):
  +ls = {Nt.Wds.snoc(Args(e, y, k, 1n+n, ok), S.Wd.u32(v)) : T.Mem()}
  +i = Ss.Slot.cell(Rt.L(5n))
  +hi = {Ev.cell.exp(m, r, g, ls, Rt.L(5n), v, {==}, sv) : R.Num(m, r, g, ls, i, Ev.Cell(v))}
  +hs = {(%hx : R.Num(m, r, g, ls, Ss.Slot.state(Ss.Slots{a, c}, i), T.Slot.state(_)); R.state.exp(xs, m, r, g, a, c, end, p, ls, i, Ev.Cell(v), t, hi)) : R.Num(m, r, g, ls, Ss.Slot.state(Ss.Slots{a, c}, i), T.Slot.state(x))}
  cell.by(x, xs, u, b, e, y, w, k, n, ok, v, m, r, g, fs, z, a, c, end, hx, t, p, kl, kg, fn, h, hi, hs, next)

def Found(+b: Nat, +cd: Nat, +bl: Nat, +sl: Nat, +a: Nat, +c: Nat, +fs: R.Funs()) -> Data:
  Gc.And({Nt.Fun.find(fs, Nt.Fn.rt{Cm.Code.kids(b)}) == Some{Cm.Fun.kids(Cm.Ways{b, cd, bl, sl, Ss.Slots{a, c}})} : Maybe<&2, Nt.Fun>}, {Nt.Fun.find(fs, Nt.Fn.rt{Cd.Code.field.read(cd)}) == Some{Cd.Fun.field.read(cd)} : Maybe<&2, Nt.Fun>})

# FACT: kids puts the values of the cells ns from k on, leaves the place after the names, and gives ok when all of them have a value
def kids.run(ns: List<&2, U32>, q: Nat, +bs: S.Bytes(), +cs: S.Bytes(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +e: Nat, +k: Nat, +ok: Nt.Wd, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +b: Nat, +cd: Nat, +bl: Nat, +sl: Nat, +fs: R.Funs(),
  +fd: Found(b, cd, bl, sl, a, c, fs), +row: Ev.Row(S.Plus(bs, Rb.Names(ns, cs)), m, e, a, c, end, g), +far: After(S.Plus(bs, Rb.Names(ns, cs)), e, k), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), k), +t: T.Table(xs, m, a, c), small: Ev.Smalls(ns),
  +fits: Gc.Le(1n+Nat.add(Ev.len(ns), k), end), +steps: Gc.Le(Nat.add(Ev.len(ns), 6n), q)) ->
  {Gc.Fn.run(q, Nt.Fn.rt{Cm.Code.kids(b)}, Args(e, Nt.Wd.num{By.len(bs)}, k, Ev.len(ns), ok), R.St(m, r, g), fs) == Nt.Res.ret{Kids.ok(ns, xs, ok), R.St(Kids.mem(ns, bs, xs, m, k), r, g)} : Nt.Res}:
  match ns q p fd small:
    case ns 0n _ _ _:
      K.ff({Gc.Fn.run(0n, Nt.Fn.rt{Cm.Code.kids(b)}, Args(e, Nt.Wd.num{By.len(bs)}, k, Ev.len(ns), ok), R.St(m, r, g), fs) == Nt.Res.ret{Kids.ok(ns, xs, ok), R.St(Kids.mem(ns, bs, xs, m, k), r, g)} : Nt.Res},
        K.le.trans(1n, Nat.add(Ev.len(ns), 6n), 0n, Ev.some.steps(Ev.len(ns), 5n), steps))
    case Nil{} 1n+(+u) Tuple{+eq, Tuple{+cap, Tuple{+lo, +le}}} Tuple{+fk, _} _:
      +low = {R.low.end(a, c, end, lo, le) : Gc.Le(32n, end)}
      +x = {Nt.Wd.num{By.len(bs)} : Nt.Wd}
      +m2 = {Nt.Wds.set(m, 24n, x) : T.Mem()}
      Do.fun.run(Cm.Fun.kids(Cm.Ways{b, cd, bl, sl, Ss.Slots{a, c}}), u, Args(e, x, k, 0n, ok), R.St(m, r, g), fs, Nt.Res.ret{ok, R.St(m2, r, g)}, fk, {==},
        Inl{({==}, (24n, (x, (R.St(m2, r, g), ({==}, ({==}, (O.store(m, r, g, end, 24n, x, eq, K.le.trans(25n, 32n, end, {==}, low), {==}), (ok, ({==}, {==})))))))))})
    case Con{+v, +rest} 1n+(+u) Tuple{+eq, Tuple{+cap, Tuple{+lo, +le}}} Tuple{+fk, +fr} Tuple{+sv, +sr}:
      +n = Ev.len(rest)
      +ls = Args(e, Nt.Wd.num{By.len(bs)}, k, 1n+n, ok)
      +ys = Rb.Names(rest, cs)
      +low = {R.low.end(a, c, end, lo, le) : Gc.Le(32n, end)}
      +bs2 = S.Plus(bs, S.Field(v))
      +w = {Nt.Wd.num{By.len(bs2)} : Nt.Wd}
      +m1 = {Ev.Read.mem(v, bs, m) : T.Mem()}
      +y = {Here(T.At(xs, Ev.Cell(v))) : Maybe<&2, Nt.Wd>}
      +m2 = {Kid.mem(y, m1, k) : T.Mem()}
      +ok2 = {Kid.ok(y, ok) : Nt.Wd}
      +z = {Nt.Res.ret{Kids.ok(rest, xs, ok2), R.St(Kids.mem(rest, bs2, xs, m2, 1n+k), r, g)} : Nt.Res}
      +kg = {kid.low(k, a, c, lo, past) : Gc.Le(32n, k)}
      +kl = {K.le.trans(2n+k, 2n+Nat.add(n, k), end, L.le.up(n, k), fits) : Gc.Le(2n+k, end)}
      +nl = {K.le.trans(1n+n, 2n+Nat.add(n, k), end, L.lin([n, k], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}), fits) : Gc.Le(1n+n, end)}
      +su = {steps : Gc.Le(Nat.add(n, 6n), u)}
      +t1 = {Ev.table.low(xs, m, a, c, 24n, w, lo, {==}, t) : T.Table(xs, m1, a, c)}
      +row2 = {read.row(v, bs, ys, m, e, a, c, end, g, lo, row) : Ev.Row(S.Plus(bs2, ys), m1, e, a, c, end, g)}
      +far1 = {(%bytes.next(v, bs, ys) : After(_, e, k); far) : After(S.Plus(bs2, ys), e, k)}
      Do.fun.run(Cm.Fun.kids(Cm.Ways{b, cd, bl, sl, Ss.Slots{a, c}}), u, ls, R.St(m, r, g), fs, z, fk, {==},
        Inr{({==}, ([Nt.Wd.adr{e}, Nt.Wd.num{By.len(bs)}, S.Wd.u32(0), S.Wd.u32(1)], (S.Wd.u32(v), (R.St(m1, r, g), ({==}, (
          read.run(fs, cd, fr, m, r, g, e, a, c, end, bs, v, ys, row, low, u, K.le.trans(5n, Nat.add(n, 6n), u, K.le.trans(5n, 6n, Nat.add(n, 6n), {==}, L.le.up(n, 6n)), su)),
          cell.does(T.At(xs, Ev.Cell(v)), xs, u, b, e, Nt.Wd.num{By.len(bs)}, w, k, n, ok, v, sv, m1, r, g, fs, z, a, c, end, {==}, t1, (eq, (cap, (lo, le))), kl, kg, R.fits(n, end, cap, nl), Me.get.same(m, 24n, w),
            kids.run(rest, u, bs2, cs, xs, m2, r, g, e, 1n+k, ok2, a, c, end, (eq, (cap, (lo, le))), b, cd, bl, sl, fs, (fk, fr), kid.row(y, S.Plus(bs2, ys), m1, k, e, a, c, end, g, row2, far1), after.next(v, bs, ys, e, k, far),
              K.le.trans(Nat.add(c, Nat.add(a, c)), k, 1n+k, past, L.le.up(1n, k)), kid.table(y, xs, m1, k, a, c, lo, past, t1), sr, (%Equal.sym(Nat, Nat.add(n, 1n+k), 1n+Nat.add(n, k), K.add.succ(n, k)) : Gc.Le(1n+_, end); fits), su))))))))})
