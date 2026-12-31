# roles: the row that says which cells are free
# =============================================
#
# The run of Fun.evict on the bytes that the pair writes (Names), with the table of slots_table.bend.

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
import ../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/Model/impl.bend as F
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Shared/proofs/num.bend as N
import ../codec.bend as Cd
import ../slots.bend as Ss
import ../commands.bend as Cm
import ../../../../Shared/proofs/u32.bend as Ub
import ./field_spec.bend as S
import ./field_read.bend as Fr
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe

# Rows of names
# -------------

def go.if(b: Bool, +n: Nat, +tail: S.Bytes(), +k: Nat, ih: {F.Field.go(k, Nat.div(n, 128n), tail) == S.Plus(F.Field.go(k, Nat.div(n, 128n), Nil{}), tail) : S.Bytes()}) ->
  {F.Field.write(b, n, tail, m => bs => F.Field.go(k, m, bs)) == S.Plus(F.Field.write(b, n, Nil{}, m => bs => F.Field.go(k, m, bs)), tail) : S.Bytes()}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.cong(S.Bytes(), S.Bytes(), r => Con{N.from(8n, Nat.add(128n, Nat.mod(n, 128n))), r}, F.Field.go(k, Nat.div(n, 128n), tail), S.Plus(F.Field.go(k, Nat.div(n, 128n), Nil{}), tail), ih)

def go.app(k: Nat, +n: Nat, +tail: S.Bytes()) -> {F.Field.go(k, n, tail) == S.Plus(F.Field.go(k, n, Nil{}), tail) : S.Bytes()}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      go.if(Nat.is_lt(n, 128n), n, tail, j, go.app(j, Nat.div(n, 128n), tail))

# what Name.put and Names.put of Pair/role.bend put
def Name(v: U32, tail: S.Bytes()) -> S.Bytes():
  F.Field.put(U32.to_nat(v), tail)

def Names(ns: List<&2, U32>, tail: S.Bytes()) -> S.Bytes():
  match ns:
    case Nil{}:
      tail
    case Con{v, rest}:
      Name(v, Names(rest, tail))

# a name is its field, and then the rest
def name.app(+v: U32, +tail: S.Bytes()) -> {Name(v, tail) == S.Plus(S.Field(v), tail) : S.Bytes()}:
  go.app(U32.to_nat(v), U32.to_nat(v), tail)

# the bytes before the ones that are read next, after the names ns
def End(ns: List<&2, U32>, +bs: S.Bytes()) -> S.Bytes():
  match ns:
    case Nil{}:
      bs
    case Con{+v, rest}:
      End(rest, S.Plus(bs, S.Field(v)))

def plus.plus(+a: S.Bytes(), +b: S.Bytes(), +c: S.Bytes()) -> {S.Plus(S.Plus(a, b), c) == S.Plus(a, S.Plus(b, c)) : S.Bytes()}:
  K.app.assoc(Word(8n), a, b, c)

def end.is(ns: List<&2, U32>, +bs: S.Bytes(), +cs: S.Bytes()) -> {S.Plus(End(ns, bs), cs) == S.Plus(bs, Names(ns, cs)) : S.Bytes()}:
  match ns:
    case Nil{}:
      {==}
    case Con{+v, +rest}:
      +ys = Names(rest, cs)
      Equal.trans(S.Bytes(), S.Plus(End(rest, S.Plus(bs, S.Field(v))), cs), S.Plus(S.Plus(bs, S.Field(v)), ys), S.Plus(bs, Name(v, ys)), end.is(rest, S.Plus(bs, S.Field(v)), cs),
        (%Equal.sym(S.Bytes(), Name(v, ys), S.Plus(S.Field(v), ys), name.app(v, ys)) : {S.Plus(S.Plus(bs, S.Field(v)), ys) == S.Plus(bs, _) : S.Bytes()}; plus.plus(bs, S.Field(v), ys)))

# the row xs is at the address e, past the slots
def Row(+xs: S.Bytes(), +m: T.Mem(), +e: Nat, +a: Nat, +c: Nat, +end: Nat, +g: Hp.Eng) -> Data:
  Gc.And(S.Room(xs, e, end, g), Gc.And(By.words(xs, m, e), Gc.Le(Nat.add(c, Nat.add(a, c)), e)))

def row.next(+v: U32, +bs: S.Bytes(), +cs: S.Bytes(), +m: T.Mem(), +e: Nat, +a: Nat, +c: Nat, +end: Nat, +g: Hp.Eng, h: Row(S.Plus(bs, Name(v, cs)), m, e, a, c, end, g)) -> Row(S.Plus(S.Plus(bs, S.Field(v)), cs), m, e, a, c, end, g):
  %Equal.sym(S.Bytes(), S.Plus(S.Plus(bs, S.Field(v)), cs), S.Plus(bs, S.Plus(S.Field(v), cs)), plus.plus(bs, S.Field(v), cs)) : Row(_, m, e, a, c, end, g)
  %name.app(v, cs) : Row(S.Plus(bs, _), m, e, a, c, end, g)
  h

def out.of(+b: Nat, +a: Nat, +c: Nat, +lo: Gc.Le(32n, a), +h: Gc.Le(Nat.add(c, Nat.add(a, c)), b)) -> Fe.Out(b, a, c):
  +ca = {K.le.trans(Nat.add(c, a), Nat.add(c, Nat.add(a, c)), b, L.lin([a, c], L.P{L.V{1n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}), h) : Gc.Le(Nat.add(c, a), b)}
  +ab = {K.le.trans(a, Nat.add(c, a), b, L.le.up(c, a), ca) : Gc.Le(a, b)}
  (Me.ne.lt(31n, b, K.le.trans(32n, a, b, lo, ab)), (Inr{ca}, Inr{h}))

def out.low(+b: Nat, +a: Nat, +c: Nat, +lo: Gc.Le(32n, a), +h: Gc.Le(1n+b, 31n)) -> Fe.Out(b, a, c):
  +ba = {K.le.trans(1n+b, 32n, a, K.le.trans(1n+b, 31n, 32n, h, {==}), lo) : Gc.Le(1n+b, a)}
  (Me.ne.gt(31n, b, h), (Inl{ba}, Inl{K.le.trans(1n+b, a, Nat.add(a, c), ba, K.le.add(a, c))}))

# Memories
# --------

def words.set(k: Nat, +m: T.Mem(), +b: Nat, +w: Nt.Wd, +e: Nat, +lt: Gc.Le(1n+b, e)) -> {Hp.Mem.words(k, Nt.Wds.set(m, b, w), e) == Hp.Mem.words(k, m, e) : T.Mem()}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +n = {Nt.Wds.set(m, b, w) : T.Mem()}
      %Equal.sym(Nt.Wd, Nt.Mem.get(n, e), Nt.Mem.get(m, e), Me.get.other(m, b, e, w, Me.ne.lt(b, e, lt))) : {Con{_, Hp.Mem.words(p, n, 1n+e)} == Con{Nt.Mem.get(m, e), Hp.Mem.words(p, m, 1n+e)} : T.Mem()}
      Equal.cong(T.Mem(), T.Mem(), r => Con{Nt.Mem.get(m, e), r}, Hp.Mem.words(p, n, 1n+e), Hp.Mem.words(p, m, 1n+e), words.set(p, m, b, w, 1n+e, K.le.trans(1n+b, e, 1n+e, lt, L.le.up(1n, e))))

def words.free(k: Nat, +t: Bool, +xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat, +i: Nat, +e: Nat, +lt: {Nat.is_lt(i, T.Len(xs)) == t : Bool}, +hc: Gc.Le(T.Len(xs), c), +lo: Gc.Le(32n, a), +h: Gc.Le(Nat.add(c, Nat.add(a, c)), e)) ->
  {Hp.Mem.words(k, Fe.Free.mem(t, xs, m, a, c, i), e) == Hp.Mem.words(k, m, e) : T.Mem()}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +n = {Fe.Free.mem(t, xs, m, a, c, i) : T.Mem()}
      %Equal.sym(Nt.Wd, Nt.Mem.get(n, e), Nt.Mem.get(m, e), Fe.free.same(t, xs, m, a, c, i, e, lt, hc, out.of(e, a, c, lo, h))) : {Con{_, Hp.Mem.words(p, n, 1n+e)} == Con{Nt.Mem.get(m, e), Hp.Mem.words(p, m, 1n+e)} : T.Mem()}
      Equal.cong(T.Mem(), T.Mem(), r => Con{Nt.Mem.get(m, e), r}, Hp.Mem.words(p, n, 1n+e), Hp.Mem.words(p, m, 1n+e),
        words.free(p, t, xs, m, a, c, i, 1n+e, lt, hc, lo, K.le.trans(Nat.add(c, Nat.add(a, c)), e, 1n+e, h, L.le.up(1n, e))))

def row.words(+xs: S.Bytes(), +m: T.Mem(), +n: T.Mem(), +e: Nat, +a: Nat, +c: Nat, +end: Nat, +g: Hp.Eng, h: Row(xs, m, e, a, c, end, g), +same: {Hp.Mem.words(Nt.Byte.words(By.len(xs)), n, e) == Hp.Mem.words(Nt.Byte.words(By.len(xs)), m, e) : T.Mem()}) -> Row(xs, n, e, a, c, end, g):
  match h:
    case Tuple{room, Tuple{ws, past}}:
      (room, (Equal.trans(T.Mem(), Hp.Mem.words(Nt.Byte.words(By.len(xs)), n, e), Hp.Mem.words(Nt.Byte.words(By.len(xs)), m, e), Nt.Bytes.words(xs), same, ws), past))

# a word below 31 has nothing to do with the table
def table.low(+xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat, +b: Nat, +w: Nt.Wd, +lo: Gc.Le(32n, a), +lt: Gc.Le(1n+b, 31n), t: T.Table(xs, m, a, c)) -> T.Table(xs, Nt.Wds.set(m, b, w), a, c):
  match t:
    case Tuple{hu, Tuple{hc, h}}:
      +ba = {K.le.trans(1n+b, 32n, a, K.le.trans(1n+b, 31n, 32n, lt, {==}), lo) : Gc.Le(1n+b, a)}
      (Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, b, w), 31n), Nt.Mem.get(m, 31n), Nt.Wd.num{T.Len(xs)}, Me.get.other(m, b, 31n, w, Me.ne.lt(b, 31n, lt)), hu),
        (hc, T.has.keep(xs, m, b, w, a, Nat.add(a, c), Inl{ba}, Inl{K.le.trans(1n+b, a, Nat.add(a, c), ba, K.le.add(a, c))}, h)))

# Cells
# -----

# the slot of the cell v
def Cell(+v: U32) -> Nat:
  1n+Nat.mul(2n, U32.to_nat(v))

# the machine has a number for it
def Small(+v: U32) -> Data:
  Gc.And({Nt.Nat.fits(Nat.mul(2n, U32.to_nat(v))) == True{} : Bool}, {Nt.Nat.fits(Cell(v)) == True{} : Bool})

def Smalls(ns: List<&2, U32>) -> Data:
  match ns:
    case Nil{}:
      Unit
    case Con{v, rest}:
      Gc.And(Small(v), Smalls(rest))

# a cell that has a slot is small
def small.of(+v: U32, +c: Nat, +end: Nat, +cap: Ft.Cap(Gc.Pages.most(), end), +h: Gc.Le(1n+Cell(v), c), +le: Gc.Le(c, end)) -> Small(v):
  +all = {K.le.trans(1n+Cell(v), c, end, h, le) : Gc.Le(1n+Cell(v), end)}
  (R.fits(Nat.mul(2n, U32.to_nat(v)), end, cap, K.le.trans(Cell(v), 1n+Cell(v), end, L.le.up(1n, Cell(v)), all)), R.fits(Cell(v), end, cap, all))

def num.run(+w: Word(32n), +y: Nt.Wd) -> {Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{w}, y) == Some{Nt.Wd.num{U32.to_nat(U32{w})}} : Maybe<&2, Nt.Wd>}:
  +k = U32.to_nat(U32{w})
  O.fit.yes(Nt.Wd.num{k}, Nt.Nat.fits(k), (%Equal.sym(U32, U32.from_nat(k), U32{w}, Ub.back(U32{w})) : {Nat.is_eq(U32.to_nat(_), k) == True{} : Bool}; K.eq.refl(k)))

def cell.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, v: U32, +he: {Nt.State.exp(R.St(m, r, g), e, ls) == Some{S.Wd.u32(v)} : Maybe<&2, Nt.Wd>}, h: Small(v)) -> R.Num(m, r, g, ls, Ss.Slot.cell(e), Cell(v)):
  match v h:
    case U32{+w} Tuple{+f, +f1}:
      +k = U32.to_nat(U32{w})
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), e, ls), Some{Nt.Wd.u32{w}}, he) :
        {Nt.Exp.op.run(Nt.Op.add{}, Nt.Exp.op.run(Nt.Op.mul{}, Nt.Exp.op.run(Nt.Op.num{}, _, Nt.State.exp(R.St(m, r, g), Sl.Exp.any(), ls)), Some{Nt.Wd.num{2n}}), Some{Nt.Wd.num{1n}}) == Some{Nt.Wd.num{Cell(U32{w})}} : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{w}, Nt.Wd.none{}), Some{Nt.Wd.num{k}}, num.run(w, Nt.Wd.none{})) :
        {Nt.Exp.op.run(Nt.Op.add{}, Nt.Exp.op.run(Nt.Op.mul{}, _, Some{Nt.Wd.num{2n}}), Some{Nt.Wd.num{1n}}) == Some{Nt.Wd.num{Cell(U32{w})}} : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{k}, Nt.Wd.num{2n}), Some{Nt.Wd.num{Nat.mul(2n, k)}}, Ao.mul(k, 2n, f)) :
        {Nt.Exp.op.run(Nt.Op.add{}, _, Some{Nt.Wd.num{1n}}) == Some{Nt.Wd.num{Cell(U32{w})}} : Maybe<&2, Nt.Wd>}
      O.add(Nat.mul(2n, k), 1n, f1)

# Evict
# -----

def Evict.slots(ns: List<&2, U32>, +xs: T.Slots()) -> T.Slots():
  match ns:
    case Nil{}:
      xs
    case Con{+v, rest}:
      Evict.slots(rest, Fe.Free(Nat.is_lt(Cell(v), T.Len(xs)), xs, Cell(v)))

# the memory after the field of v, and after its slot is free
def Read.mem(+v: U32, +bs: S.Bytes(), +m: T.Mem()) -> T.Mem():
  Nt.Wds.set(m, 24n, Nt.Wd.num{By.len(S.Plus(bs, S.Field(v)))})

def Step.mem(+v: U32, +bs: S.Bytes(), +xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat) -> T.Mem():
  Fe.Free.mem(Nat.is_lt(Cell(v), T.Len(xs)), xs, Read.mem(v, bs, m), a, c, Cell(v))

def Evict.mem(ns: List<&2, U32>, +bs: S.Bytes(), +xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat) -> T.Mem():
  match ns:
    case Nil{}:
      m
    case Con{+v, rest}:
      Evict.mem(rest, S.Plus(bs, S.Field(v)), Fe.Free(Nat.is_lt(Cell(v), T.Len(xs)), xs, Cell(v)), Step.mem(v, bs, xs, m, a, c), a, c)

def table.few(+xs: T.Slots(), -m: T.Mem(), +a: Nat, +c: Nat, t: T.Table(xs, m, a, c)) -> Gc.Le(T.Len(xs), c):
  match t:
    case Tuple{_, Tuple{hc, _}}:
      hc

def step.table(+v: U32, +bs: S.Bytes(), +xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat, +lo: Gc.Le(32n, a), t: T.Table(xs, m, a, c)) ->
  T.Table(Fe.Free(Nat.is_lt(Cell(v), T.Len(xs)), xs, Cell(v)), Step.mem(v, bs, xs, m, a, c), a, c):
  Fe.free.table(Nat.is_lt(Cell(v), T.Len(xs)), xs, Read.mem(v, bs, m), a, c, Cell(v), lo, {==}, table.low(xs, m, a, c, 24n, Nt.Wd.num{By.len(S.Plus(bs, S.Field(v)))}, lo, {==}, t))

def step.next(+v: U32, +bs: S.Bytes(), +xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat, +lo: Gc.Le(32n, a), +hc: Gc.Le(T.Len(xs), c)) ->
  {Nt.Mem.get(Step.mem(v, bs, xs, m, a, c), 24n) == Nt.Wd.num{By.len(S.Plus(bs, S.Field(v)))} : Nt.Wd}:
  +w = {Nt.Wd.num{By.len(S.Plus(bs, S.Field(v)))} : Nt.Wd}
  +n = {Read.mem(v, bs, m) : T.Mem()}
  Equal.trans(Nt.Wd, Nt.Mem.get(Step.mem(v, bs, xs, m, a, c), 24n), Nt.Mem.get(n, 24n), w, Fe.free.same(Nat.is_lt(Cell(v), T.Len(xs)), xs, n, a, c, Cell(v), 24n, {==}, hc, out.low(24n, a, c, lo, {==})), Me.get.same(m, 24n, w))

def step.row(+v: U32, +bs: S.Bytes(), +cs: S.Bytes(), +xs: T.Slots(), +m: T.Mem(), +e: Nat, +a: Nat, +c: Nat, +end: Nat, +g: Hp.Eng, +lo: Gc.Le(32n, a), +hc: Gc.Le(T.Len(xs), c), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), e),
  +h: Row(S.Plus(bs, Name(v, cs)), m, e, a, c, end, g)) -> Row(S.Plus(S.Plus(bs, S.Field(v)), cs), Step.mem(v, bs, xs, m, a, c), e, a, c, end, g):
  +zs = S.Plus(S.Plus(bs, S.Field(v)), cs)
  +k = Nt.Byte.words(By.len(zs))
  +n = {Read.mem(v, bs, m) : T.Mem()}
  +ea = {K.le.trans(a, Nat.add(c, Nat.add(a, c)), e, L.lin([a, c], L.V{0n}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}), past) : Gc.Le(a, e)}
  row.words(zs, m, Step.mem(v, bs, xs, m, a, c), e, a, c, end, g, row.next(v, bs, cs, m, e, a, c, end, g, h),
    Equal.trans(T.Mem(), Hp.Mem.words(k, Step.mem(v, bs, xs, m, a, c), e), Hp.Mem.words(k, n, e), Hp.Mem.words(k, m, e), words.free(k, Nat.is_lt(Cell(v), T.Len(xs)), xs, n, a, c, Cell(v), e, {==}, hc, lo, past),
      words.set(k, m, 24n, Nt.Wd.num{By.len(S.Plus(bs, S.Field(v)))}, e, K.le.trans(25n, 32n, e, {==}, K.le.trans(32n, a, e, lo, ea)))))

# the functions that evict calls
def Found(+b: Nat, +cd: Nat, +bl: Nat, +sl: Nat, +a: Nat, +c: Nat, +fs: R.Funs()) -> Data:
  Gc.And({Nt.Fun.find(fs, Nt.Fn.rt{Cm.Code.evict(b)}) == Some{Cm.Fun.evict(Cm.Ways{b, cd, bl, sl, Ss.Slots{a, c}})} : Maybe<&2, Nt.Fun>},
    Gc.And({Nt.Fun.find(fs, Nt.Fn.rt{Cd.Code.field.read(cd)}) == Some{Cd.Fun.field.read(cd)} : Maybe<&2, Nt.Fun>},
      Gc.And({Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.free(sl)}) == Some{Ss.Fun.free(sl, Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>}, {Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.trim(sl)}) == Some{Ss.Fun.trim(sl, Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>})))

def len(ns: List<&2, U32>) -> Nat:
  List.length(&2, U32, ns)

def Evict.args(+e: Nat, +bs: S.Bytes(), +n: Nat) -> T.Mem():
  [Nt.Wd.adr{e}, Nt.Wd.num{By.len(bs)}, Nt.Wd.num{n}]

def next.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(32n, end), +w: Nt.Wd, +ls: T.Mem(), +h: {Nt.Mem.get(m, 24n) == w : Nt.Wd}) ->
  {Nt.State.exp(R.St(m, r, g), Cm.Exp.next(), ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  %h : {Nt.State.exp(R.St(m, r, g), Cm.Exp.next(), ls) == Some{_} : Maybe<&2, Nt.Wd>}
  O.load(m, Hp.Eng.pages(g), end, 24n, 0n, e, K.le.trans(25n, 32n, end, {==}, le))

def less.one(+n: Nat, +f: {Nt.Nat.fits(n) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+n}, Nt.Wd.num{1n}) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}:
  %K.sub.zero(n) : {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+n}, Nt.Wd.num{1n}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  O.sub(1n+n, 1n, K.le.of_zero(n), (%Equal.sym(Nat, Nat.sub(n, 0n), n, K.sub.zero(n)) : {Nt.Nat.fits(_) == True{} : Bool}; f))

def some.steps(+n: Nat, +k: Nat) -> Gc.Le(1n, Nat.add(n, 1n+k)):
  K.le.trans(1n, 1n+k, Nat.add(n, 1n+k), K.le.of_zero(k), L.le.up(n, 1n+k))

def one.arg(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +i: Nt.Exp, +k: Nat, +h: R.Num(m, r, g, ls, i, k)) -> {Nt.State.exps(R.St(m, r, g), [i], ls) == Some{[Nt.Wd.num{k}]} : Maybe<&2, T.Mem()>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), i, ls), Some{Nt.Wd.num{k}}, h) : {Nt.Wds.cons(_, Some{Nil{}}) == Some{[Nt.Wd.num{k}]} : Maybe<&2, T.Mem()>}
  {==}

def evict.args(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(32n, end), +w: Nt.Wd, +p: Nt.Wd, +x: Nt.Wd, +n: Nat, +v: Nt.Wd, +z: Nt.Wd, +f: {Nt.Nat.fits(n) == True{} : Bool}, +h: {Nt.Mem.get(m, 24n) == w : Nt.Wd}) ->
  {Nt.State.exps(R.St(m, r, g), [Rt.L(0n), Cm.Exp.next(), Rt.Sub(Rt.L(2n), Rt.N(1n))], [p, x, Nt.Wd.num{1n+n}, v, z]) == Some{[p, w, Nt.Wd.num{n}]} : Maybe<&2, T.Mem()>}:
  +ls = {[p, x, Nt.Wd.num{1n+n}, v, z] : T.Mem()}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Cm.Exp.next(), ls), Some{w}, next.exp(m, r, g, end, e, le, w, ls, h)) :
    {Nt.Wds.cons(Some{p}, Nt.Wds.cons(_, Nt.Wds.cons(Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+n}, Nt.Wd.num{1n}), Some{Nil{}}))) == Some{[p, w, Nt.Wd.num{n}]} : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+n}, Nt.Wd.num{1n}), Some{Nt.Wd.num{n}}, less.one(n, f)) : {Nt.Wds.cons(Some{p}, Nt.Wds.cons(Some{w}, Nt.Wds.cons(_, Some{Nil{}}))) == Some{[p, w, Nt.Wd.num{n}]} : Maybe<&2, T.Mem()>}
  {==}

# FACT: evict frees the slots of the cells ns, and gives the place after them
def evict.run(ns: List<&2, U32>, q: Nat, +bs: S.Bytes(), +cs: S.Bytes(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +e: Nat, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +b: Nat, +cd: Nat, +bl: Nat, +sl: Nat, +fs: R.Funs(),
  +fd: Found(b, cd, bl, sl, a, c, fs), +row: Row(S.Plus(bs, Names(ns, cs)), m, e, a, c, end, g), +t: T.Table(xs, m, a, c), small: Smalls(ns), +fits: Gc.Le(1n+len(ns), end), +steps: Gc.Le(Nat.add(len(ns), 8n+c), q)) ->
  {Gc.Fn.run(q, Nt.Fn.rt{Cm.Code.evict(b)}, Evict.args(e, bs, len(ns)), R.St(m, r, g), fs) == Nt.Res.ret{Nt.Wd.num{By.len(End(ns, bs))}, R.St(Evict.mem(ns, bs, xs, m, a, c), r, g)} : Nt.Res}:
  match ns q p fd row small:
    case ns 0n _ _ _ _:
      K.ff({Gc.Fn.run(0n, Nt.Fn.rt{Cm.Code.evict(b)}, Evict.args(e, bs, len(ns)), R.St(m, r, g), fs) == Nt.Res.ret{Nt.Wd.num{By.len(End(ns, bs))}, R.St(Evict.mem(ns, bs, xs, m, a, c), r, g)} : Nt.Res}, K.le.trans(1n, Nat.add(len(ns), 8n+c), 0n, some.steps(len(ns), 7n+c), steps))
    case Nil{} 1n+(+u) _ Tuple{+fe, _} _ _:
      Do.fun.run(Cm.Fun.evict(Cm.Ways{b, cd, bl, sl, Ss.Slots{a, c}}), u, Evict.args(e, bs, 0n), R.St(m, r, g), fs, Nt.Res.ret{Nt.Wd.num{By.len(bs)}, R.St(m, r, g)}, fe, {==}, Inl{({==}, (Nt.Wd.num{By.len(bs)}, ({==}, {==})))})
    case Con{+v, +rest} 1n+(+u) Tuple{+eq, Tuple{+cap, Tuple{+lo, +le}}} Tuple{+fe, Tuple{+fr, Tuple{+ff, +ft}}} Tuple{+room, Tuple{+ws, +past}} Tuple{+sv, +sr}:
      +n = len(rest)
      +ls = Evict.args(e, bs, 1n+n)
      +ys = Names(rest, cs)
      +low = {R.low.end(a, c, end, lo, le) : Gc.Le(32n, end)}
      +hc = {table.few(xs, m, a, c, t) : Gc.Le(T.Len(xs), c)}
      +m1 = {Read.mem(v, bs, m) : T.Mem()}
      +m2 = {Step.mem(v, bs, xs, m, a, c) : T.Mem()}
      +bs2 = S.Plus(bs, S.Field(v))
      +lt = Nat.is_lt(Cell(v), T.Len(xs))
      +xs2 = {Fe.Free(lt, xs, Cell(v)) : T.Slots()}
      +w = {Nt.Wd.num{By.len(bs2)} : Nt.Wd}
      +z = {Nt.Res.ret{Nt.Wd.num{By.len(End(rest, bs2))}, R.St(Evict.mem(rest, bs2, xs2, m2, a, c), r, g)} : Nt.Res}
      +nf = {R.fits(n, end, cap, K.le.trans(1n+n, 2n+n, end, L.le.up(1n, 1n+n), fits)) : {Nt.Nat.fits(n) == True{} : Bool}}
      +su = {steps : Gc.Le(Nat.add(n, 8n+c), u)}
      +sc = {K.le.trans(8n+c, Nat.add(n, 8n+c), u, L.le.up(n, 8n+c), su) : Gc.Le(8n+c, u)}
      Do.fun.run(Cm.Fun.evict(Cm.Ways{b, cd, bl, sl, Ss.Slots{a, c}}), u, ls, R.St(m, r, g), fs, z, fe, {==},
        Inr{({==}, ([Nt.Wd.adr{e}, Nt.Wd.num{By.len(bs)}, S.Wd.u32(0), S.Wd.u32(1)], (S.Wd.u32(v), (R.St(m1, r, g), ({==}, (
          S.field.read(fs, cd, fr, m, r, g, e, end, bs, v, ys, (%name.app(v, ys) : S.Room(S.Plus(bs, _), e, end, g); room), (%name.app(v, ys) : By.words(S.Plus(bs, _), m, e); ws), K.le.trans(25n, 32n, end, {==}, low), u, K.le.trans(5n, 8n+c, u, K.le.of_zero(3n+c), sc)),
          ([Nt.Wd.num{Cell(v)}], (Nt.Wd.num{0n}, (R.St(m2, r, g), (one.arg(m1, r, g, Nt.Wds.snoc(ls, S.Wd.u32(v)), Ss.Slot.cell(Rt.L(3n)), Cell(v), cell.exp(m1, r, g, Nt.Wds.snoc(ls, S.Wd.u32(v)), Rt.L(3n), v, {==}, sv)), (
            Fe.free.run(lt, u, sl, xs, m1, r, g, a, c, end, (eq, (cap, (lo, le))), fs, ff, ft, Cell(v), {==}, table.low(xs, m, a, c, 24n, w, lo, {==}, t), K.le.trans(2n+T.Len(xs), 8n+c, u, K.le.trans(2n+T.Len(xs), 2n+c, 8n+c, hc, L.le.up(6n, c)), sc)),
            ([Nt.Wd.adr{e}, w, Nt.Wd.num{n}], (evict.args(m2, r, g, end, eq, low, w, Nt.Wd.adr{e}, Nt.Wd.num{By.len(bs)}, n, S.Wd.u32(v), Nt.Wd.num{0n}, nf, step.next(v, bs, xs, m, a, c, lo, hc)),
              evict.run(rest, u, bs2, cs, xs2, m2, r, g, e, a, c, end, (eq, (cap, (lo, le))), b, cd, bl, sl, fs, (fe, (fr, (ff, ft))), step.row(v, bs, ys, xs, m, e, a, c, end, g, lo, hc, past, (room, (ws, past))), step.table(v, bs, xs, m, a, c, lo, t), sr,
                K.le.trans(1n+n, 2n+n, end, L.le.up(1n, 1n+n), fits), su))))))))))))))})

# FACT: the table after it
def evict.table(ns: List<&2, U32>, +bs: S.Bytes(), +xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat, +lo: Gc.Le(32n, a), +t: T.Table(xs, m, a, c)) -> T.Table(Evict.slots(ns, xs), Evict.mem(ns, bs, xs, m, a, c), a, c):
  match ns:
    case Nil{}:
      t
    case Con{+v, +rest}:
      evict.table(rest, S.Plus(bs, S.Field(v)), Fe.Free(Nat.is_lt(Cell(v), T.Len(xs)), xs, Cell(v)), Step.mem(v, bs, xs, m, a, c), a, c, lo, step.table(v, bs, xs, m, a, c, lo, t))

# whether j is the slot of one of the cells
def Is.one(ns: List<&2, U32>, +j: Nat) -> Bool:
  match ns:
    case Nil{}:
      False{}
    case Con{+v, rest}:
      Nat.is_eq(Cell(v), j) || Is.one(rest, j)

def pick.or(b: Bool, d: Bool, +y: T.Slot()) -> {T.Pick(d, None{}, T.Pick(b, None{}, y)) == T.Pick(b || d, None{}, y) : T.Slot()}:
  match b d:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# FACT: a slot of these cells is free, and any other has what it had
def evict.at(ns: List<&2, U32>, +xs: T.Slots(), +j: Nat) -> {T.At(Evict.slots(ns, xs), j) == T.Pick(Is.one(ns, j), None{}, T.At(xs, j)) : T.Slot()}:
  match ns:
    case Nil{}:
      {==}
    case Con{+v, +rest}:
      +lt = Nat.is_lt(Cell(v), T.Len(xs))
      +ys = {Fe.Free(lt, xs, Cell(v)) : T.Slots()}
      +d = Is.one(rest, j)
      +e = Nat.is_eq(Cell(v), j)
      Equal.trans(T.Slot(), T.At(Evict.slots(rest, ys), j), T.Pick(d, None{}, T.At(ys, j)), T.Pick(e || d, None{}, T.At(xs, j)), evict.at(rest, ys, j),
        (%Equal.sym(T.Slot(), T.At(ys, j), T.Pick(e, None{}, T.At(xs, j)), Fe.at.free(lt, xs, Cell(v), j, {==})) : {T.Pick(d, None{}, _) == T.Pick(e || d, None{}, T.At(xs, j)) : T.Slot()}; pick.or(e, d, T.At(xs, j))))
