# Link: lists of numbers
# ======================
#
# The linker's lists of what is at the numbers, against those of the statements
# (../numbers.bend): the bytes that the module has for them, and the sizes of these.

import Base
import ../../../Shared/shared.bend as Sd
import ../../shared/bytes.bend as By
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_order.bend as O
import ./num_func.bend as F
import ./num_cells.bend as C
import ./num_bytes.bend as B
import ./lab_nums.bend as Ln

def Ss() -> Data:
  List<&2, Lk.Slot>

def Ns() -> Data:
  List<&2, Nb.Slot>

# how many numbers
def Len(ss: Ss()) -> Nat:
  List.length(&2, Lk.Slot, ss)

def U(n: Nat) -> U32:
  U32.from_nat(n)

# each function of ss is made of a home, a number and a body
def Owned(ss: Ss()) -> Data:
  C.Slots.All(ss, f => F.Own(f))

def of.len(ss: Ss(), +ns: Ns()) -> {List.length(&2, Nb.Slot, Nb.Slots.of(ss, ns)) == Nat.add(Len(ss), List.length(&2, Nb.Slot, ns)) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nb.Slot, Nb.Slots.of(rest, ns)), Nat.add(Len(rest), List.length(&2, Nb.Slot, ns)), of.len(rest, ns))

# Types
# -----

# FACT
def types(ss: Ss(), +ns: Ns(), +r: B.Bs()) -> {Lk.Slots.types(ss, B.Then(Nb.Slots.types(ns), r)) == B.Then(Nb.Slots.types(Nb.Slots.of(ss, ns)), r) : B.Bs()}:
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      Equal.trans(B.Bs(), By.Uleb(0, Lk.Slots.types(rest, B.Then(Nb.Slots.types(ns), r))), By.Uleb(0, B.Then(Nb.Slots.types(Nb.Slots.of(rest, ns)), r)), B.Then(By.Uleb(0, Nb.Slots.types(Nb.Slots.of(rest, ns))), r),
        Equal.cong(B.Bs(), B.Bs(), l => By.Uleb(0, l), Lk.Slots.types(rest, B.Then(Nb.Slots.types(ns), r)), B.Then(Nb.Slots.types(Nb.Slots.of(rest, ns)), r), types(rest, ns, r)),
        Equal.sym(B.Bs(), B.Then(By.Uleb(0, Nb.Slots.types(Nb.Slots.of(rest, ns))), r), By.Uleb(0, B.Then(Nb.Slots.types(Nb.Slots.of(rest, ns)), r)), B.uleb.app(0, Nb.Slots.types(Nb.Slots.of(rest, ns)), r)))
    case Con{Lk.Slot.fn{Lk.Func{_, _, _, _, _, _, _, Ob.Body{+t, _, _}}}, +rest}:
      Equal.trans(B.Bs(), By.Uleb(t, Lk.Slots.types(rest, B.Then(Nb.Slots.types(ns), r))), By.Uleb(t, B.Then(Nb.Slots.types(Nb.Slots.of(rest, ns)), r)), B.Then(By.Uleb(t, Nb.Slots.types(Nb.Slots.of(rest, ns))), r),
        Equal.cong(B.Bs(), B.Bs(), l => By.Uleb(t, l), Lk.Slots.types(rest, B.Then(Nb.Slots.types(ns), r)), B.Then(Nb.Slots.types(Nb.Slots.of(rest, ns)), r), types(rest, ns, r)),
        Equal.sym(B.Bs(), B.Then(By.Uleb(t, Nb.Slots.types(Nb.Slots.of(rest, ns))), r), By.Uleb(t, B.Then(Nb.Slots.types(Nb.Slots.of(rest, ns)), r)), B.uleb.app(t, Nb.Slots.types(Nb.Slots.of(rest, ns)), r)))

# one more
def step.size(+x: U32, +r: B.Bs(), +n: Nat, +m: Nat, h: {B.Size(r) == Nat.add(n, m) : Nat}) -> {B.Size(By.Uleb(x, r)) == Nat.add(Nat.add(Lk.Uleb.room(x), n), m) : Nat}:
  Equal.trans(Nat, B.Size(By.Uleb(x, r)), Nat.add(Lk.Uleb.room(x), B.Size(r)), Nat.add(Nat.add(Lk.Uleb.room(x), n), m), B.uleb.size(x, r),
    (%Equal.sym(Nat, B.Size(r), Nat.add(n, m), h) : {Nat.add(Lk.Uleb.room(x), _) == Nat.add(Nat.add(Lk.Uleb.room(x), n), m) : Nat}; Equal.sym(Nat, Nat.add(Nat.add(Lk.Uleb.room(x), n), m), Nat.add(Lk.Uleb.room(x), Nat.add(n, m)), K.add.assoc(Lk.Uleb.room(x), n, m))))

# FACT
def types.size(ss: Ss(), +ns: Ns()) -> {B.Size(Nb.Slots.types(Nb.Slots.of(ss, ns))) == Nat.add(Lk.Slots.types.size(ss), B.Size(Nb.Slots.types(ns))) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      step.size(0, Nb.Slots.types(Nb.Slots.of(rest, ns)), Lk.Slots.types.size(rest), B.Size(Nb.Slots.types(ns)), types.size(rest, ns))
    case Con{Lk.Slot.fn{Lk.Func{_, _, _, _, _, _, _, Ob.Body{+t, _, _}}}, +rest}:
      step.size(t, Nb.Slots.types(Nb.Slots.of(rest, ns)), Lk.Slots.types.size(rest), B.Size(Nb.Slots.types(ns)), types.size(rest, ns))

# Numbers
# -------

# the k numbers from n on, then r
def Up(k: Nat, +n: Nat, r: B.Bs()) -> B.Bs():
  match k:
    case 0n:
      r
    case 1n+j:
      By.Uleb.nat(n, Up(j, 1n+n, r))

# FACT
def entries(ss: Ss(), +n: Nat, +r: B.Bs()) -> {Lk.Slots.entries(ss, U(n), r) == Up(Len(ss), n, r) : B.Bs()}:
  match ss:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(B.Bs(), B.Bs(), l => By.Uleb.nat(n, l), Lk.Slots.entries(rest, U(1n+n), r), Up(Len(rest), 1n+n, r), entries(rest, 1n+n, r))

def up.add(k: Nat, +j: Nat, +n: Nat, +r: B.Bs()) -> {Up(Nat.add(k, j), n, r) == Up(k, n, Up(j, Nat.add(n, k), r)) : B.Bs()}:
  match k:
    case 0n:
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {Up(j, n, r) == Up(j, _, r) : B.Bs()}
      {==}
    case 1n++i:
      %Equal.sym(Nat, Nat.add(n, 1n+i), 1n+Nat.add(n, i), K.add.succ(n, i)) : {By.Uleb.nat(n, Up(Nat.add(i, j), 1n+n, r)) == By.Uleb.nat(n, Up(i, 1n+n, Up(j, _, r))) : B.Bs()}
      Equal.cong(B.Bs(), B.Bs(), l => By.Uleb.nat(n, l), Up(Nat.add(i, j), 1n+n, r), Up(i, 1n+n, Up(j, 1n+Nat.add(n, i), r)), up.add(i, j, 1n+n, r))

# FACT: the numbers below k
def counts(k: Nat, +r: B.Bs()) -> {Md.Counts(k, r) == Up(k, 0n, r) : B.Bs()}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(B.Bs(), Md.Counts(p, By.Uleb.nat(p, r)), Up(p, 0n, By.Uleb.nat(p, r)), Up(1n+p, 0n, r), counts(p, By.Uleb.nat(p, r)),
        (%K.add.comm(p, 1n) : {Up(p, 0n, By.Uleb.nat(p, r)) == Up(_, 0n, r) : B.Bs()}; Equal.sym(B.Bs(), Up(Nat.add(p, 1n), 0n, r), Up(p, 0n, By.Uleb.nat(p, r)), up.add(p, 1n, 0n, r))))

# FACT
def entries.size(ss: Ss(), +n: Nat, +r: B.Bs()) -> {B.Size(Up(Len(ss), n, r)) == Nat.add(Lk.Slots.entries.size(ss, U(n)), B.Size(r)) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      step.size(U(n), Up(Len(rest), 1n+n, r), Lk.Slots.entries.size(rest, U(1n+n)), B.Size(r), entries.size(rest, 1n+n, r))

def up.app(k: Nat, +n: Nat, +r: B.Bs(), +s: B.Bs()) -> {B.Then(Up(k, n, r), s) == Up(k, n, B.Then(r, s)) : B.Bs()}:
  match k:
    case 0n:
      {==}
    case 1n++j:
      Equal.trans(B.Bs(), B.Then(By.Uleb.nat(n, Up(j, 1n+n, r)), s), By.Uleb.nat(n, B.Then(Up(j, 1n+n, r), s)), By.Uleb.nat(n, Up(j, 1n+n, B.Then(r, s))), B.nat.app(n, Up(j, 1n+n, r), s),
        Equal.cong(B.Bs(), B.Bs(), l => By.Uleb.nat(n, l), B.Then(Up(j, 1n+n, r), s), Up(j, 1n+n, B.Then(r, s)), up.app(j, 1n+n, r, s)))

# Names
# -----

def name.then(+i: U32, +m: Nat, +h: Nt.Home, +ds: List<&2, U32>, +x: B.Bs(), +r: B.Bs()) -> {B.Then(By.Uleb(i, By.Uleb.nat(m, Lk.Home.name(h, ds, x))), r) == By.Uleb(i, By.Uleb.nat(m, Lk.Home.name(h, ds, B.Then(x, r)))) : B.Bs()}:
  +y = Lk.Home.name(h, ds, x)
  Equal.trans(B.Bs(), B.Then(By.Uleb(i, By.Uleb.nat(m, y)), r), By.Uleb(i, B.Then(By.Uleb.nat(m, y), r)), By.Uleb(i, By.Uleb.nat(m, Lk.Home.name(h, ds, B.Then(x, r)))), B.uleb.app(i, By.Uleb.nat(m, y), r),
    Equal.cong(B.Bs(), B.Bs(), l => By.Uleb(i, l), B.Then(By.Uleb.nat(m, y), r), By.Uleb.nat(m, Lk.Home.name(h, ds, B.Then(x, r))), Equal.trans(B.Bs(), B.Then(By.Uleb.nat(m, y), r), By.Uleb.nat(m, B.Then(y, r)), By.Uleb.nat(m, Lk.Home.name(h, ds, B.Then(x, r))), B.nat.app(m, y, r),
      Equal.cong(B.Bs(), B.Bs(), l => By.Uleb.nat(m, l), B.Then(y, r), Lk.Home.name(h, ds, B.Then(x, r)), B.name.app(h, ds, x, r)))))

# how many bytes the name of the function u of h has
def Long(+h: Nt.Home, u: Nat) -> Nat:
  Nat.add(List.length(&2, U32, Nb.Digits.of(u)), Lk.Home.length(h))

def names.fn(+h: Nt.Home, +u: Nat, +n: Nat, +x: B.Bs(), +ms: Ns(), +r: B.Bs(), ih: {x == B.Then(Nb.Slots.names(ms, U(1n+n)), r) : B.Bs()}) ->
  {By.Uleb(U(n), By.Uleb.nat(Long(h, u), Lk.Home.name(h, Nb.Digits.of(u), x))) == B.Then(By.Uleb(U(n), Nb.Name.bytes(h, Nb.Digits.of(u), Nb.Slots.names(ms, U(1n+n)))), r) : B.Bs()}:
  %Equal.sym(B.Bs(), x, B.Then(Nb.Slots.names(ms, U(1n+n)), r), ih) : {By.Uleb(U(n), By.Uleb.nat(Long(h, u), Lk.Home.name(h, Nb.Digits.of(u), _))) == B.Then(By.Uleb(U(n), Nb.Name.bytes(h, Nb.Digits.of(u), Nb.Slots.names(ms, U(1n+n)))), r) : B.Bs()}
  Equal.sym(B.Bs(), B.Then(By.Uleb(U(n), By.Uleb.nat(Long(h, u), Lk.Home.name(h, Nb.Digits.of(u), Nb.Slots.names(ms, U(1n+n))))), r), By.Uleb(U(n), By.Uleb.nat(Long(h, u), Lk.Home.name(h, Nb.Digits.of(u), B.Then(Nb.Slots.names(ms, U(1n+n)), r)))),
    name.then(U(n), Long(h, u), h, Nb.Digits.of(u), Nb.Slots.names(ms, U(1n+n)), r))

# FACT
def names(ss: Ss(), +n: Nat, +ns: Ns(), +r: B.Bs(), o: Owned(ss)) -> {Lk.Slots.names(ss, U(n), B.Then(Nb.Slots.names(ns, U(Nat.add(n, Len(ss)))), r)) == B.Then(Nb.Slots.names(Nb.Slots.of(ss, ns), U(n)), r) : B.Bs()}:
  match ss:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {B.Then(Nb.Slots.names(ns, U(_)), r) == B.Then(Nb.Slots.names(ns, U(n)), r) : B.Bs()}
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      (_, k) = o
      %Equal.sym(Nat, Nat.add(n, 1n+Len(rest)), 1n+Nat.add(n, Len(rest)), K.add.succ(n, Len(rest))) :
        {Lk.Slots.names(rest, U(1n+n), B.Then(Nb.Slots.names(ns, U(_)), r)) == B.Then(Nb.Slots.names(Nb.Slots.of(rest, ns), U(1n+n)), r) : B.Bs()}
      names(rest, 1n+n, ns, r, k)
    case Con{Lk.Slot.fn{+f}, +rest}:
      (e, k) = o
      %Equal.sym(Nat, Nat.add(n, 1n+Len(rest)), 1n+Nat.add(n, Len(rest)), K.add.succ(n, Len(rest))) :
        {Lk.Slots.names(Con{Lk.Slot.fn{f}, rest}, U(n), B.Then(Nb.Slots.names(ns, U(_)), r)) == B.Then(Nb.Slots.names(Nb.Slots.of(Con{Lk.Slot.fn{f}, rest}, ns), U(n)), r) : B.Bs()}
      %Equal.sym(Lk.Func, f, F.Fn(F.H(f), F.U(f), F.B(f)), F.own.eq(f, e)) :
        {Lk.Slots.names(Con{Lk.Slot.fn{_}, rest}, U(n), B.Then(Nb.Slots.names(ns, U(1n+Nat.add(n, Len(rest)))), r)) == B.Then(Nb.Slots.names(Nb.Slots.of(Con{Lk.Slot.fn{_}, rest}, ns), U(n)), r) : B.Bs()}
      names.fn(F.H(f), F.U(f), n, Lk.Slots.names(rest, U(1n+n), B.Then(Nb.Slots.names(ns, U(1n+Nat.add(n, Len(rest)))), r)), Nb.Slots.of(rest, ns), r, names(rest, 1n+n, ns, r, k))

def names.size.fn(+h: Nt.Home, +u: Nat, +i: U32, +x: B.Bs(), +a: Nat, +b: Nat, ih: {B.Size(x) == Nat.add(a, b) : Nat}) ->
  {B.Size(By.Uleb(i, By.Uleb.nat(Long(h, u), Lk.Home.name(h, Nb.Digits.of(u), x)))) == Nat.add(Nat.add(Nat.add(Lk.Uleb.room(i), Lk.Sized.room(Long(h, u))), a), b) : Nat}:
  +m = Long(h, u)
  +p = Lk.Uleb.room(i)
  +q = Lk.Uleb.room(U(m))
  +y = Lk.Home.name(h, Nb.Digits.of(u), x)
  %Equal.sym(Nat, B.Size(By.Uleb(i, By.Uleb.nat(m, y))), Nat.add(p, B.Size(By.Uleb.nat(m, y))), B.uleb.size(i, By.Uleb.nat(m, y))) : {_ == Nat.add(Nat.add(Nat.add(p, Nat.add(q, m)), a), b) : Nat}
  %Equal.sym(Nat, B.Size(By.Uleb.nat(m, y)), Nat.add(q, B.Size(y)), B.uleb.size(U(m), y)) : {Nat.add(p, _) == Nat.add(Nat.add(Nat.add(p, Nat.add(q, m)), a), b) : Nat}
  %Equal.sym(Nat, B.Size(y), Nat.add(m, B.Size(x)), B.name.size(h, Nb.Digits.of(u), x)) : {Nat.add(p, Nat.add(q, _)) == Nat.add(Nat.add(Nat.add(p, Nat.add(q, m)), a), b) : Nat}
  %Equal.sym(Nat, B.Size(x), Nat.add(a, b), ih) : {Nat.add(p, Nat.add(q, Nat.add(m, _))) == Nat.add(Nat.add(Nat.add(p, Nat.add(q, m)), a), b) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(Nat.add(p, Nat.add(q, m)), a), b), Nat.add(Nat.add(p, Nat.add(q, m)), Nat.add(a, b)), K.add.assoc(Nat.add(p, Nat.add(q, m)), a, b)) : {Nat.add(p, Nat.add(q, Nat.add(m, Nat.add(a, b)))) == _ : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(p, Nat.add(q, m)), Nat.add(a, b)), Nat.add(p, Nat.add(Nat.add(q, m), Nat.add(a, b))), K.add.assoc(p, Nat.add(q, m), Nat.add(a, b))) : {Nat.add(p, Nat.add(q, Nat.add(m, Nat.add(a, b)))) == _ : Nat}
  Equal.cong(Nat, Nat, z => Nat.add(p, z), Nat.add(q, Nat.add(m, Nat.add(a, b))), Nat.add(Nat.add(q, m), Nat.add(a, b)), Equal.sym(Nat, Nat.add(Nat.add(q, m), Nat.add(a, b)), Nat.add(q, Nat.add(m, Nat.add(a, b))), K.add.assoc(q, m, Nat.add(a, b))))

# FACT
def names.size(ss: Ss(), +n: Nat, +ns: Ns(), o: Owned(ss)) -> {B.Size(Nb.Slots.names(Nb.Slots.of(ss, ns), U(n))) == Nat.add(Lk.Slots.names.size(ss, U(n)), B.Size(Nb.Slots.names(ns, U(Nat.add(n, Len(ss)))))) : Nat}:
  match ss:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {B.Size(Nb.Slots.names(ns, U(n))) == B.Size(Nb.Slots.names(ns, U(_))) : Nat}
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      (_, k) = o
      %Equal.sym(Nat, Nat.add(n, 1n+Len(rest)), 1n+Nat.add(n, Len(rest)), K.add.succ(n, Len(rest))) :
        {B.Size(Nb.Slots.names(Nb.Slots.of(rest, ns), U(1n+n))) == Nat.add(Lk.Slots.names.size(rest, U(1n+n)), B.Size(Nb.Slots.names(ns, U(_)))) : Nat}
      names.size(rest, 1n+n, ns, k)
    case Con{Lk.Slot.fn{+f}, +rest}:
      (e, k) = o
      %Equal.sym(Nat, Nat.add(n, 1n+Len(rest)), 1n+Nat.add(n, Len(rest)), K.add.succ(n, Len(rest))) :
        {B.Size(Nb.Slots.names(Nb.Slots.of(Con{Lk.Slot.fn{f}, rest}, ns), U(n))) == Nat.add(Lk.Slots.names.size(Con{Lk.Slot.fn{f}, rest}, U(n)), B.Size(Nb.Slots.names(ns, U(_)))) : Nat}
      %Equal.sym(Lk.Func, f, F.Fn(F.H(f), F.U(f), F.B(f)), F.own.eq(f, e)) :
        {B.Size(Nb.Slots.names(Nb.Slots.of(Con{Lk.Slot.fn{_}, rest}, ns), U(n))) == Nat.add(Lk.Slots.names.size(Con{Lk.Slot.fn{_}, rest}, U(n)), B.Size(Nb.Slots.names(ns, U(1n+Nat.add(n, Len(rest)))))) : Nat}
      names.size.fn(F.H(f), F.U(f), U(n), Nb.Slots.names(Nb.Slots.of(rest, ns), U(1n+n)), Lk.Slots.names.size(rest, U(1n+n)), B.Size(Nb.Slots.names(ns, U(1n+Nat.add(n, Len(rest))))), names.size(rest, 1n+n, ns, k))

# Code
# ----

# the names in the code of f stand for the same as in the statement
def Rows(rt: Ob.Obj, ps: List<&2, Nb.Part>, l: Lk.Linked, ts: Lk.Homes<Ob.Rows>, t0: Ob.Rows, f: Lk.Func) -> Data:
  match f:
    case Lk.Func{_, +h, +u, a, _, _, _, +b}:
      {Lk.Homes.row(h, a, ts, t0) == Nb.Slot.rows(Nb.Slot.fn{h, u, b}, rt, ps, l) : Ob.Rows}

# FACT
def code(ss: Ss(), +ns: Ns(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +ts: Lk.Homes<Ob.Rows>, +t0: Ob.Rows, +r: B.Bs(), h: C.Slots.All(ss, f => Rows(rt, ps, l, ts, t0, f))) ->
  {Lk.Slots.code(ss, ts, t0, Nb.Slots.code(ns, rt, ps, l, r)) == Nb.Slots.code(Nb.Slots.of(ss, ns), rt, ps, l, r) : B.Bs()}:
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      (_, k) = h
      Equal.cong(B.Bs(), B.Bs(), x => Ob.Body.bytes(Ob.Body.filler(), Lk.Rows.none(), x), Lk.Slots.code(rest, ts, t0, Nb.Slots.code(ns, rt, ps, l, r)), Nb.Slots.code(Nb.Slots.of(rest, ns), rt, ps, l, r), code(rest, ns, rt, ps, l, ts, t0, r, k))
    case Con{Lk.Slot.fn{Lk.Func{_, +hm, +u, +a, _, _, _, +b}}, +rest}:
      (e, k) = h
      %e : {Ob.Body.bytes(b, Lk.Homes.row(hm, a, ts, t0), Lk.Slots.code(rest, ts, t0, Nb.Slots.code(ns, rt, ps, l, r))) == Ob.Body.bytes(b, _, Nb.Slots.code(Nb.Slots.of(rest, ns), rt, ps, l, r)) : B.Bs()}
      Equal.cong(B.Bs(), B.Bs(), x => Ob.Body.bytes(b, Lk.Homes.row(hm, a, ts, t0), x), Lk.Slots.code(rest, ts, t0, Nb.Slots.code(ns, rt, ps, l, r)), Nb.Slots.code(Nb.Slots.of(rest, ns), rt, ps, l, r), code(rest, ns, rt, ps, l, ts, t0, r, k))

def size.fn(+h: Nt.Home, +u: Nat, +b: Ob.Body, +rest: Ss(), +ns: Ns(), ih: {Nb.Slots.size(Nb.Slots.of(rest, ns)) == Nat.add(Lk.Slots.size(rest), Nb.Slots.size(ns)) : Nat}) ->
  {Nat.add(Ob.Body.room(b), Nb.Slots.size(Nb.Slots.of(rest, ns))) == Nat.add(Nat.add(Lk.Body.room(b), Lk.Slots.size(rest)), Nb.Slots.size(ns)) : Nat}:
  %B.body.room(b) : {Nat.add(_, Nb.Slots.size(Nb.Slots.of(rest, ns))) == Nat.add(Nat.add(Lk.Body.room(b), Lk.Slots.size(rest)), Nb.Slots.size(ns)) : Nat}
  %Equal.sym(Nat, Nb.Slots.size(Nb.Slots.of(rest, ns)), Nat.add(Lk.Slots.size(rest), Nb.Slots.size(ns)), ih) : {Nat.add(Lk.Body.room(b), _) == Nat.add(Nat.add(Lk.Body.room(b), Lk.Slots.size(rest)), Nb.Slots.size(ns)) : Nat}
  Equal.sym(Nat, Nat.add(Nat.add(Lk.Body.room(b), Lk.Slots.size(rest)), Nb.Slots.size(ns)), Nat.add(Lk.Body.room(b), Nat.add(Lk.Slots.size(rest), Nb.Slots.size(ns))), K.add.assoc(Lk.Body.room(b), Lk.Slots.size(rest), Nb.Slots.size(ns)))

# FACT
def size(ss: Ss(), +ns: Ns(), o: Owned(ss)) -> {Nb.Slots.size(Nb.Slots.of(ss, ns)) == Nat.add(Lk.Slots.size(ss), Nb.Slots.size(ns)) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      (_, k) = o
      Equal.cong(Nat, Nat, n => 4n+n, Nb.Slots.size(Nb.Slots.of(rest, ns)), Nat.add(Lk.Slots.size(rest), Nb.Slots.size(ns)), size(rest, ns, k))
    case Con{Lk.Slot.fn{+f}, +rest}:
      (e, k) = o
      %Equal.sym(Lk.Func, f, F.Fn(F.H(f), F.U(f), F.B(f)), F.own.eq(f, e)) :
        {Nb.Slots.size(Nb.Slots.of(Con{Lk.Slot.fn{_}, rest}, ns)) == Nat.add(Lk.Slots.size(Con{Lk.Slot.fn{_}, rest}), Nb.Slots.size(ns)) : Nat}
      size.fn(F.H(f), F.U(f), F.B(f), rest, ns, size(rest, ns, k))

# The larger of two
# -----------------

def pick.lt(c: Cmp, -a: U32, -b: U32, h: {c == LT{} : Cmp}) -> {Bool.pick(U32, Cmp.is_lt(c), b, a) == b : U32}:
  %Equal.sym(Cmp, c, LT{}, h) : {Bool.pick(U32, Cmp.is_lt(_), b, a) == b : U32}
  {==}

def pick.no(c: Cmp, -a: U32, -b: U32, h: {Cmp.is_lt(c) == False{} : Bool}) -> {Bool.pick(U32, Cmp.is_lt(c), b, a) == a : U32}:
  %Equal.sym(Bool, Cmp.is_lt(c), False{}, h) : {Bool.pick(U32, _, b, a) == a : U32}
  {==}

def max.is(a: U32, b: U32) -> {U32.max(a, b) == Bool.pick(U32, Cmp.is_lt(U32.cmp(a, b)), b, a) : U32}:
  match a b:
    case U32{_} U32{_}:
      {==}

def max.lt(+a: U32, +b: U32, h: {U32.cmp(a, b) == LT{} : Cmp}) -> {U32.max(a, b) == b : U32}:
  Equal.trans(U32, U32.max(a, b), Bool.pick(U32, Cmp.is_lt(U32.cmp(a, b)), b, a), b, max.is(a, b), pick.lt(U32.cmp(a, b), a, b, h))

def max.no(+a: U32, +b: U32, h: {Cmp.is_lt(U32.cmp(a, b)) == False{} : Bool}) -> {U32.max(a, b) == a : U32}:
  Equal.trans(U32, U32.max(a, b), Bool.pick(U32, Cmp.is_lt(U32.cmp(a, b)), b, a), a, max.is(a, b), pick.no(U32.cmp(a, b), a, b, h))

def no.lt(c: Cmp, -d: Cmp, e: {c == d : Cmp}, h: {Cmp.is_lt(d) == False{} : Bool}) -> {Cmp.is_lt(c) == False{} : Bool}:
  %Equal.sym(Cmp, c, d, e) : {Cmp.is_lt(_) == False{} : Bool}
  h

def back(+a: U32, +b: U32, -c: Cmp, h: {U32.cmp(a, b) == c : Cmp}) -> {U32.cmp(b, a) == O.flip(c) : Cmp}:
  %h : {U32.cmp(b, a) == O.flip(_) : Cmp}
  O.u32.flip(a, b)

def max.comm.if(c: Cmp, +a: U32, +b: U32, +h: {U32.cmp(a, b) == c : Cmp}) -> {U32.max(a, b) == U32.max(b, a) : U32}:
  match c:
    case LT{}:
      Equal.trans(U32, U32.max(a, b), b, U32.max(b, a), max.lt(a, b, h), Equal.sym(U32, U32.max(b, a), b, max.no(b, a, no.lt(U32.cmp(b, a), GT{}, back(a, b, LT{}, h), {==}))))
    case EQ{}:
      %O.u32.eq(a, b, h) : {U32.max(a, _) == U32.max(_, a) : U32}
      {==}
    case GT{}:
      Equal.trans(U32, U32.max(a, b), a, U32.max(b, a), max.no(a, b, no.lt(U32.cmp(a, b), GT{}, h, {==})), Equal.sym(U32, U32.max(b, a), a, max.lt(b, a, back(a, b, GT{}, h))))

def max.comm(+a: U32, +b: U32) -> {U32.max(a, b) == U32.max(b, a) : U32}:
  max.comm.if(U32.cmp(a, b), a, b, {==})

def max.self(+a: U32) -> {U32.max(a, a) == a : U32}:
  max.no(a, a, no.lt(U32.cmp(a, a), EQ{}, O.u32.refl(a), {==}))

def max.twice.if(b: Bool, +a: U32, +c: U32, +h: {Cmp.is_lt(U32.cmp(a, c)) == b : Bool}, e: {b == True{} : Bool} -> {U32.max(a, c) == c : U32}) -> {U32.max(a, U32.max(a, c)) == U32.max(a, c) : U32}:
  match b:
    case True{}:
      Equal.cong(U32, U32, x => U32.max(a, x), U32.max(a, c), c, e({==}))
    case False{}:
      %Equal.sym(U32, U32.max(a, c), a, max.no(a, c, h)) : {U32.max(a, _) == _ : U32}
      max.self(a)

def cmp.lt(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {c == LT{} : Cmp}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      K.ff({EQ{} == LT{} : Cmp}, h)
    case GT{}:
      K.ff({GT{} == LT{} : Cmp}, h)

def max.twice(+a: U32, +c: U32) -> {U32.max(a, U32.max(a, c)) == U32.max(a, c) : U32}:
  max.twice.if(Cmp.is_lt(U32.cmp(a, c)), a, c, {==}, h => max.lt(a, c, cmp.lt(U32.cmp(a, c), h)))

def max.assoc.if(p: Cmp, q: Cmp, +a: U32, +b: U32, +c: U32, +hp: {U32.cmp(a, b) == p : Cmp}, +hq: {U32.cmp(b, c) == q : Cmp}) -> {U32.max(U32.max(a, b), c) == U32.max(a, U32.max(b, c)) : U32}:
  match p q:
    case LT{} LT{}:
      %Equal.sym(U32, U32.max(a, b), b, max.lt(a, b, hp)) : {U32.max(_, c) == U32.max(a, U32.max(b, c)) : U32}
      %Equal.sym(U32, U32.max(b, c), c, max.lt(b, c, hq)) : {_ == U32.max(a, _) : U32}
      Equal.sym(U32, U32.max(a, c), c, max.lt(a, c, O.u32.trans(a, b, c, hp, hq)))
    case LT{} EQ{}:
      %Equal.sym(U32, U32.max(a, b), b, max.lt(a, b, hp)) : {U32.max(_, c) == U32.max(a, U32.max(b, c)) : U32}
      %Equal.sym(U32, U32.max(b, c), b, max.no(b, c, no.lt(U32.cmp(b, c), EQ{}, hq, {==}))) : {_ == U32.max(a, _) : U32}
      Equal.sym(U32, U32.max(a, b), b, max.lt(a, b, hp))
    case LT{} GT{}:
      %Equal.sym(U32, U32.max(a, b), b, max.lt(a, b, hp)) : {U32.max(_, c) == U32.max(a, U32.max(b, c)) : U32}
      %Equal.sym(U32, U32.max(b, c), b, max.no(b, c, no.lt(U32.cmp(b, c), GT{}, hq, {==}))) : {_ == U32.max(a, _) : U32}
      Equal.sym(U32, U32.max(a, b), b, max.lt(a, b, hp))
    case EQ{} _:
      %O.u32.eq(a, b, hp) : {U32.max(U32.max(a, _), c) == U32.max(a, U32.max(_, c)) : U32}
      %Equal.sym(U32, U32.max(a, a), a, max.self(a)) : {U32.max(_, c) == U32.max(a, U32.max(a, c)) : U32}
      Equal.sym(U32, U32.max(a, U32.max(a, c)), U32.max(a, c), max.twice(a, c))
    case GT{} LT{}:
      %Equal.sym(U32, U32.max(a, b), a, max.no(a, b, no.lt(U32.cmp(a, b), GT{}, hp, {==}))) : {U32.max(_, c) == U32.max(a, U32.max(b, c)) : U32}
      %Equal.sym(U32, U32.max(b, c), c, max.lt(b, c, hq)) : {U32.max(a, c) == U32.max(a, _) : U32}
      {==}
    case GT{} EQ{}:
      %O.u32.eq(b, c, hq) : {U32.max(U32.max(a, b), _) == U32.max(a, U32.max(b, _)) : U32}
      %Equal.sym(U32, U32.max(b, b), b, max.self(b)) : {U32.max(U32.max(a, b), b) == U32.max(a, _) : U32}
      %Equal.sym(U32, U32.max(a, b), a, max.no(a, b, no.lt(U32.cmp(a, b), GT{}, hp, {==}))) : {U32.max(_, b) == _ : U32}
      max.no(a, b, no.lt(U32.cmp(a, b), GT{}, hp, {==}))
    case GT{} GT{}:
      %Equal.sym(U32, U32.max(a, b), a, max.no(a, b, no.lt(U32.cmp(a, b), GT{}, hp, {==}))) : {U32.max(_, c) == U32.max(a, U32.max(b, c)) : U32}
      %Equal.sym(U32, U32.max(b, c), b, max.no(b, c, no.lt(U32.cmp(b, c), GT{}, hq, {==}))) : {U32.max(a, c) == U32.max(a, _) : U32}
      %Equal.sym(U32, U32.max(a, b), a, max.no(a, b, no.lt(U32.cmp(a, b), GT{}, hp, {==}))) : {U32.max(a, c) == _ : U32}
      max.no(a, c, no.lt(U32.cmp(a, c), GT{}, back(c, a, LT{}, O.u32.trans(c, b, a, back(b, c, GT{}, hq), back(a, b, GT{}, hp))), {==}))

def max.assoc(+a: U32, +b: U32, +c: U32) -> {U32.max(U32.max(a, b), c) == U32.max(a, U32.max(b, c)) : U32}:
  max.assoc.if(U32.cmp(a, b), U32.cmp(b, c), a, b, c, {==}, {==})

def zero.least(x: U32) -> {Cmp.is_lt(U32.cmp(x, 0)) == False{} : Bool}:
  match x:
    case U32{+w}:
      Ln.not.zero(32n, w)

def max.zero.if(c: Cmp, +x: U32, +h: {U32.cmp(0, x) == c : Cmp}) -> {U32.max(0, x) == x : U32}:
  match c:
    case LT{}:
      max.lt(0, x, h)
    case EQ{}:
      %O.u32.eq(0, x, h) : {U32.max(0, _) == _ : U32}
      {==}
    case GT{}:
      K.ft({U32.max(0, x) == x : U32}, (%back(0, x, GT{}, h) : {Cmp.is_lt(_) == False{} : Bool}; zero.least(x)))

def max.zero(+x: U32) -> {U32.max(0, x) == x : U32}:
  max.zero.if(U32.cmp(0, x), x, {==})

# FACT: the largest type
def top(ss: Ss(), +ns: Ns(), +x: U32) -> {Nb.Slots.top(Nb.Slots.of(ss, ns), x) == Nb.Slots.top(ns, U32.max(Lk.Slots.top(ss), x)) : U32}:
  match ss:
    case Nil{}:
      %Equal.sym(U32, U32.max(0, x), x, max.zero(x)) : {Nb.Slots.top(ns, x) == Nb.Slots.top(ns, _) : U32}
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      %Equal.sym(U32, U32.max(0, x), x, max.zero(x)) : {Nb.Slots.top(Nb.Slots.of(rest, ns), _) == Nb.Slots.top(ns, U32.max(Lk.Slots.top(rest), x)) : U32}
      top(rest, ns, x)
    case Con{Lk.Slot.fn{Lk.Func{_, _, _, _, _, _, _, Ob.Body{+t, _, _}}}, +rest}:
      +m = Lk.Slots.top(rest)
      Equal.trans(U32, Nb.Slots.top(Nb.Slots.of(rest, ns), U32.max(t, x)), Nb.Slots.top(ns, U32.max(m, U32.max(t, x))), Nb.Slots.top(ns, U32.max(U32.max(t, m), x)), top(rest, ns, U32.max(t, x)),
        Equal.cong(U32, U32, y => Nb.Slots.top(ns, y), U32.max(m, U32.max(t, x)), U32.max(U32.max(t, m), x),
          Equal.trans(U32, U32.max(m, U32.max(t, x)), U32.max(U32.max(m, t), x), U32.max(U32.max(t, m), x), Equal.sym(U32, U32.max(U32.max(m, t), x), U32.max(m, U32.max(t, x)), max.assoc(m, t, x)),
            Equal.cong(U32, U32, y => U32.max(y, x), U32.max(m, t), U32.max(t, m), max.comm(m, t)))))

# How many functions there are
# ----------------------------

def Fill(ss: Ss()) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{Lk.Slot.free{}, rest}:
      Fill(rest)
    case Con{Lk.Slot.fn{_}, rest}:
      1n+Fill(rest)

# FACT
def count(ss: Ss(), +ns: Ns()) -> {Nb.Slots.count(Nb.Slots.of(ss, ns)) == Nat.add(Fill(ss), Nb.Slots.count(ns)) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      count(rest, ns)
    case Con{Lk.Slot.fn{Lk.Func{_, _, _, _, _, _, _, _}}, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Nb.Slots.count(Nb.Slots.of(rest, ns)), Nat.add(Fill(rest), Nb.Slots.count(ns)), count(rest, ns))

# What is at a number
# -------------------

# FACT: at a number of ss is what ss says
def get.here(ss: Ss(), +ns: Ns(), i: Nat, +s: Lk.Slot, h: {List.get(&2, Lk.Slot, ss, i) == Some{s} : Maybe<&2, Lk.Slot>}) -> {List.get(&2, Nb.Slot, Nb.Slots.of(ss, ns), i) == Some{Nb.Slot.of(s)} : Maybe<&2, Nb.Slot>}:
  match ss i:
    case Nil{} _:
      K.none.some(Lk.Slot, {List.get(&2, Nb.Slot, ns, i) == Some{Nb.Slot.of(s)} : Maybe<&2, Nb.Slot>}, s, h)
    case Con{+t, _} 0n:
      Equal.cong(Lk.Slot, Maybe<&2, Nb.Slot>, x => Some{Nb.Slot.of(x)}, t, s, K.some.inj(Lk.Slot, t, s, h))
    case Con{_, +rest} 1n++j:
      get.here(rest, ns, j, s, h)

# FACT: past them is what comes after
def get.past(ss: Ss(), +ns: Ns(), +j: Nat) -> {List.get(&2, Nb.Slot, Nb.Slots.of(ss, ns), Nat.add(Len(ss), j)) == List.get(&2, Nb.Slot, ns, j) : Maybe<&2, Nb.Slot>}:
  match ss:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      get.past(rest, ns, j)
