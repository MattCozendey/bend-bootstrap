# Link: lists of numbers
# ======================
#
# The linker's lists of what is at the numbers, against those of the statements
# (../numbers.bend): the bytes that the module has for them, and the sizes of these.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../shared/bytes.bend as By
import ../../../../Shared/proofs/kit.bend as K
import ../../../Native/impl.bend as Nt
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Np
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_func.bend as F
import ./num_cells.bend as C
import ./num_bytes.bend as B
import ./num_long.bend as Lo
import ./num_digits.bend as Dg
import ../../../../Shared/proofs/order.bend as Ord
import ../../../../Shared/proofs/split.bend as Sz
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Shared/proofs/u32.bend as U3
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/numop.bend as Num
import ../../../../Shared/proofs/num.bend as Num2
import ../../../../Incremental/Engine/proofs/terms.bend as Te

def at.fns(+s: Nt.Side, l: Lk.Linked, +k: List<&2, Word(8n)>) -> U32:
  Ob.Fns.at(Lk.Member.fns(Nm.Trie.find(Lk.Member, Te.side.members(s, l), Lk.Home.hash(Nt.Home.def{s, k}), Lk.Home.hash(Nt.Home.def{s, k}), k)), 0n)

def Ss() -> Data:
  List<&2, Lk.Slot>

def Ns() -> Data:
  List<&2, Nb.Slot>

# how many numbers
def Len(ss: Ss()) -> Nat:
  List.length(&2, Lk.Slot, ss)

# each function of ss is made of a home, a number and a body
def Owned(ss: Ss()) -> Data:
  C.Slots.All(ss, f => F.Own(f))

def of.len(ss: Ss(), +ns: Ns()) -> {List.length(&2, Nb.Slot, Nb.Slots.of(ss, ns)) == Nat.add(Len(ss), List.length(&2, Nb.Slot, ns)) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %of.len(rest, ns) : {1n+List.length(&2, Nb.Slot, Nb.Slots.of(rest, ns)) == 1n+_ : Nat}
      {==}

# Types
# -----

# FACT
def types(ss: Ss(), +ns: Ns(), +r: B.Bs()) -> {Lk.Slots.types(ss, B.Then(Nb.Slots.types(ns), r)) == B.Then(Nb.Slots.types(Nb.Slots.of(ss, ns)), r) : B.Bs()}:
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      -t2 = By.Uleb(0, Lk.Slots.types(rest, B.Then(Nb.Slots.types(ns), r)))
      +t1 = Nb.Slots.types(Nb.Slots.of(rest, ns))
      %Equal.sym(B.Bs(), B.Then(By.Uleb(0, t1), r), By.Uleb(0, B.Then(t1, r)), B.uleb.app(0, t1, r)) : {t2 == _ : B.Bs()}
      %types(rest, ns, r) : {t2 == By.Uleb(0, _) : B.Bs()}
      {==}
    case Con{Lk.Slot.fn{Lk.Func{_, _, _, _, _, _, _, Ob.Body{+t, _, _}}}, +rest}:
      -t4 = By.Uleb(t, Lk.Slots.types(rest, B.Then(Nb.Slots.types(ns), r)))
      +t3 = Nb.Slots.types(Nb.Slots.of(rest, ns))
      %Equal.sym(B.Bs(), B.Then(By.Uleb(t, t3), r), By.Uleb(t, B.Then(t3, r)), B.uleb.app(t, t3, r)) : {t4 == _ : B.Bs()}
      %types(rest, ns, r) : {t4 == By.Uleb(t, _) : B.Bs()}
      {==}

# one more
def step.size(+x: U32, +r: B.Bs(), +n: Nat, +m: Nat, h: {Sd.Name.len(r) == Nat.add(n, m) : Nat}) -> {Sd.Name.len(By.Uleb(x, r)) == Nat.add(Nat.add(Lk.Uleb.room(x), n), m) : Nat}:
  -t1 = Nat.add(Nat.add(Lk.Uleb.room(x), n), m)
  Equal.trans(Nat, Sd.Name.len(By.Uleb(x, r)), Nat.add(Lk.Uleb.room(x), Sd.Name.len(r)), t1, B.uleb.size(x, r),
    (%Equal.sym(Nat, Sd.Name.len(r), Nat.add(n, m), h) : {Nat.add(Lk.Uleb.room(x), _) == t1 : Nat}; Equal.sym(Nat, t1, Nat.add(Lk.Uleb.room(x), Nat.add(n, m)), K.add.assoc(Lk.Uleb.room(x), n, m))))

# FACT
def types.size(ss: Ss(), +ns: Ns()) -> {Sd.Name.len(Nb.Slots.types(Nb.Slots.of(ss, ns))) == Nat.add(Lk.Slots.types.size(ss), Sd.Name.len(Nb.Slots.types(ns))) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      step.size(0, Nb.Slots.types(Nb.Slots.of(rest, ns)), Lk.Slots.types.size(rest), Sd.Name.len(Nb.Slots.types(ns)), types.size(rest, ns))
    case Con{Lk.Slot.fn{Lk.Func{_, _, _, _, _, _, _, Ob.Body{+t, _, _}}}, +rest}:
      step.size(t, Nb.Slots.types(Nb.Slots.of(rest, ns)), Lk.Slots.types.size(rest), Sd.Name.len(Nb.Slots.types(ns)), types.size(rest, ns))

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
def entries(ss: Ss(), +n: Nat, +r: B.Bs()) -> {Lk.Slots.entries(ss, Su.U(n), r) == Up(Len(ss), n, r) : B.Bs()}:
  match ss:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %entries(rest, 1n+n, r) : {By.Uleb.nat(n, Lk.Slots.entries(rest, Su.U(1n+n), r)) == By.Uleb.nat(n, _) : B.Bs()}
      {==}

def up.add(k: Nat, +j: Nat, +n: Nat, +r: B.Bs()) -> {Up(Nat.add(k, j), n, r) == Up(k, n, Up(j, Nat.add(n, k), r)) : B.Bs()}:
  match k:
    case 0n:
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {Up(j, n, r) == Up(j, _, r) : B.Bs()}
      {==}
    case 1n++i:
      %Equal.sym(Nat, Nat.add(n, 1n+i), 1n+Nat.add(n, i), K.add.succ(n, i)) : {By.Uleb.nat(n, Up(Nat.add(i, j), 1n+n, r)) == By.Uleb.nat(n, Up(i, 1n+n, Up(j, _, r))) : B.Bs()}
      %up.add(i, j, 1n+n, r) : {By.Uleb.nat(n, Up(Nat.add(i, j), 1n+n, r)) == By.Uleb.nat(n, _) : B.Bs()}
      {==}

# FACT: the numbers below k
def counts(k: Nat, +r: B.Bs()) -> {Md.Counts(k, r) == Up(k, 0n, r) : B.Bs()}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      +t1 = By.Uleb.nat(p, r)
      Equal.trans(B.Bs(), Md.Counts(p, t1), Up(p, 0n, t1), Up(1n+p, 0n, r), counts(p, t1),
        (%K.add.comm(p, 1n) : {Up(p, 0n, t1) == Up(_, 0n, r) : B.Bs()}; Equal.sym(B.Bs(), Up(Nat.add(p, 1n), 0n, r), Up(p, 0n, t1), up.add(p, 1n, 0n, r))))

# FACT
def entries.size(ss: Ss(), +n: Nat, +r: B.Bs()) -> {Sd.Name.len(Up(Len(ss), n, r)) == Nat.add(Lk.Slots.entries.size(ss, Su.U(n)), Sd.Name.len(r)) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      step.size(Su.U(n), Up(Len(rest), 1n+n, r), Lk.Slots.entries.size(rest, Su.U(1n+n)), Sd.Name.len(r), entries.size(rest, 1n+n, r))

def up.app(k: Nat, +n: Nat, +r: B.Bs(), +s: B.Bs()) -> {B.Then(Up(k, n, r), s) == Up(k, n, B.Then(r, s)) : B.Bs()}:
  match k:
    case 0n:
      {==}
    case 1n++j:
      %up.app(j, 1n+n, r, s) : {B.Then(By.Uleb.nat(n, Up(j, 1n+n, r)), s) == By.Uleb.nat(n, _) : B.Bs()}
      B.nat.app(n, Up(j, 1n+n, r), s)
# Names
# -----


# how many bytes the name of the function u of h has
def Long(+h: Nt.Home, u: Nat) -> Nat:
  Nat.add(List.length(&2, U32, Nb.Digits.of(u)), Lk.Home.length(h))

def full.then(+h: Nt.Home, +u: Nat, +x: B.Bs(), +r: B.Bs()) -> {B.Then(Nb.Name.bytes(h, Nb.Digits.of(u), x), r) == Nb.Name.bytes(h, Nb.Digits.of(u), B.Then(x, r)) : B.Bs()}:
  +y = Lk.Home.name(h, Nb.Digits.of(u), x)
  %B.name.app(h, Nb.Digits.of(u), x, r) : {B.Then(By.Uleb.nat(Long(h, u), y), r) == By.Uleb.nat(Long(h, u), _) : B.Bs()}
  B.nat.app(Long(h, u), y, r)

# FACT
def names(ss: Ss(), +n: Nat, +ns: Ns(), +r: B.Bs(), o: Owned(ss)) -> {Lk.Slots.names(ss, Su.U(n), B.Then(Nb.Slots.names(ns, Su.U(Nat.add(n, Len(ss)))), r)) == B.Then(Nb.Slots.names(Nb.Slots.of(ss, ns), Su.U(n)), r) : B.Bs()}:
  match ss:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {B.Then(Nb.Slots.names(ns, Su.U(_)), r) == B.Then(Nb.Slots.names(ns, Su.U(n)), r) : B.Bs()}
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      (_, k) = o
      %Equal.sym(Nat, Nat.add(n, 1n+Len(rest)), 1n+Nat.add(n, Len(rest)), K.add.succ(n, Len(rest))) :
        {Lk.Slots.names(rest, Su.U(1n+n), B.Then(Nb.Slots.names(ns, Su.U(_)), r)) == B.Then(Nb.Slots.names(Nb.Slots.of(rest, ns), Su.U(1n+n)), r) : B.Bs()}
      names(rest, 1n+n, ns, r, k)
    case Con{Lk.Slot.fn{+f}, +rest}:
      (e, k) = o
      -t4 = B.Then(Nb.Slots.names(ns, Su.U(1n+Nat.add(n, Len(rest)))), r)
      +t2 = Nb.Digits.of(F.U(f))
      +t1 = Nb.Slots.names(Nb.Slots.of(rest, ns), Su.U(1n+n))
      %Equal.sym(Nat, Nat.add(n, 1n+Len(rest)), 1n+Nat.add(n, Len(rest)), K.add.succ(n, Len(rest))) :
        {Lk.Slots.names(ss, Su.U(n), B.Then(Nb.Slots.names(ns, Su.U(_)), r)) == B.Then(Nb.Slots.names(Nb.Slots.of(ss, ns), Su.U(n)), r) : B.Bs()}
      %Equal.sym(Lk.Func, f, F.Fn(F.H(f), F.U(f), F.B(f)), F.own.eq(f, e)) :
        {Lk.Slots.names(Con{Lk.Slot.fn{_}, rest}, Su.U(n), t4) == B.Then(Nb.Slots.names(Nb.Slots.of(Con{Lk.Slot.fn{_}, rest}, ns), Su.U(n)), r) : B.Bs()}
      (%Equal.sym(B.Bs(), Lk.Slots.names(rest, Su.U(1n+n), t4), B.Then(t1, r), names(rest, 1n+n, ns, r, k)) : {By.Uleb(Su.U(n), By.Uleb.nat(Long(F.H(f), F.U(f)), Lk.Home.name(F.H(f), t2, _))) == B.Then(By.Uleb(Su.U(n), Nb.Name.bytes(F.H(f), t2, t1)), r) : B.Bs()}; Equal.sym(B.Bs(), B.Then(By.Uleb(Su.U(n), By.Uleb.nat(Long(F.H(f), F.U(f)), Lk.Home.name(F.H(f), t2, t1))), r), By.Uleb(Su.U(n), By.Uleb.nat(Long(F.H(f), F.U(f)), Lk.Home.name(F.H(f), t2, B.Then(t1, r)))), (+y = Lk.Home.name(F.H(f), t2, t1); +t3 = By.Uleb.nat(Long(F.H(f), F.U(f)), y); %B.name.app(F.H(f), t2, t1, r) : {B.Then(By.Uleb(Su.U(n), t3), r) == By.Uleb(Su.U(n), By.Uleb.nat(Long(F.H(f), F.U(f)), _)) : B.Bs()}; %B.nat.app(Long(F.H(f), F.U(f)), y, r) : {B.Then(By.Uleb(Su.U(n), t3), r) == By.Uleb(Su.U(n), _) : B.Bs()}; B.uleb.app(Su.U(n), t3, r))))

# how many bytes the full names of ss are, with the numbers from i on
def Exact(ss: Ss(), +i: U32) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{Lk.Slot.fn{Lk.Func{_, _, _, _, _, m, _, _}}, rest}:
      Nat.add(Nat.add(Lk.Uleb.room(i), Lk.Sized.room(m)), Exact(rest, U32.inc(i)))
    case Con{Lk.Slot.free{}, rest}:
      Exact(rest, U32.inc(i))

# FACT: the linker counts them up to 2^26
def names.long(ss: Ss(), +i: U32) -> {Lk.Slots.names.size(ss, i) == Lk.Long.of(Exact(ss, i)) : U32}:
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.fn{Lk.Func{_, _, _, _, _, +m, _, _}}, +rest}:
      +x = Nat.add(Lk.Uleb.room(i), Lk.Sized.room(m))
      %Equal.sym(U32, Lk.Slots.names.size(rest, U32.inc(i)), Lk.Long.of(Exact(rest, U32.inc(i))), names.long(rest, U32.inc(i))) : {Lk.Long.add(Lk.Long.of(x), _) == Lk.Long.of(Nat.add(x, Exact(rest, U32.inc(i)))) : U32}
      Lo.add(x, Exact(rest, U32.inc(i)))
    case Con{Lk.Slot.free{}, +rest}:
      names.long(rest, U32.inc(i))

def names.size.fn(+h: Nt.Home, +u: Nat, +i: U32, +x: B.Bs(), +a: Nat, +b: Nat, ih: {Sd.Name.len(x) == Nat.add(a, b) : Nat}) ->
  {Sd.Name.len(By.Uleb(i, By.Uleb.nat(Long(h, u), Lk.Home.name(h, Nb.Digits.of(u), x)))) == Nat.add(Nat.add(Nat.add(Lk.Uleb.room(i), Lk.Sized.room(Long(h, u))), a), b) : Nat}:
  +m = Long(h, u)
  +p = Lk.Uleb.room(i)
  +q = Lk.Uleb.room(Su.U(m))
  -t3 = Nat.add(Nat.add(p, Nat.add(q, m)), Nat.add(a, b))
  -t2 = Nat.add(q, Nat.add(m, Nat.add(a, b)))
  -t1 = Nat.add(Nat.add(Nat.add(p, Nat.add(q, m)), a), b)
  +y = Lk.Home.name(h, Nb.Digits.of(u), x)
  +t4 = By.Uleb.nat(m, y)
  %Equal.sym(Nat, Sd.Name.len(By.Uleb(i, t4)), Nat.add(p, Sd.Name.len(t4)), B.uleb.size(i, t4)) : {_ == t1 : Nat}
  %Equal.sym(Nat, Sd.Name.len(t4), Nat.add(q, Sd.Name.len(y)), B.uleb.size(Su.U(m), y)) : {Nat.add(p, _) == t1 : Nat}
  %Equal.sym(Nat, Sd.Name.len(y), Nat.add(m, Sd.Name.len(x)), B.name.size(h, Nb.Digits.of(u), x)) : {Nat.add(p, Nat.add(q, _)) == t1 : Nat}
  %Equal.sym(Nat, Sd.Name.len(x), Nat.add(a, b), ih) : {Nat.add(p, Nat.add(q, Nat.add(m, _))) == t1 : Nat}
  %Equal.sym(Nat, t1, t3, K.add.assoc(Nat.add(p, Nat.add(q, m)), a, b)) : {Nat.add(p, t2) == _ : Nat}
  %Equal.sym(Nat, t3, Nat.add(p, Nat.add(Nat.add(q, m), Nat.add(a, b))), K.add.assoc(p, Nat.add(q, m), Nat.add(a, b))) : {Nat.add(p, t2) == _ : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(q, m), Nat.add(a, b)), t2, K.add.assoc(q, m, Nat.add(a, b))) : {Nat.add(p, t2) == Nat.add(p, _) : Nat}
  {==}

# FACT: how many bytes the names have
def names.size(ss: Ss(), +n: Nat, +ns: Ns(), o: Owned(ss)) -> {Sd.Name.len(Nb.Slots.names(Nb.Slots.of(ss, ns), Su.U(n))) == Nat.add(Exact(ss, Su.U(n)), Sd.Name.len(Nb.Slots.names(ns, Su.U(Nat.add(n, Len(ss)))))) : Nat}:
  match ss:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {Sd.Name.len(Nb.Slots.names(ns, Su.U(n))) == Sd.Name.len(Nb.Slots.names(ns, Su.U(_))) : Nat}
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      (_, k) = o
      %Equal.sym(Nat, Nat.add(n, 1n+Len(rest)), 1n+Nat.add(n, Len(rest)), K.add.succ(n, Len(rest))) :
        {Sd.Name.len(Nb.Slots.names(Nb.Slots.of(rest, ns), Su.U(1n+n))) == Nat.add(Exact(rest, Su.U(1n+n)), Sd.Name.len(Nb.Slots.names(ns, Su.U(_)))) : Nat}
      names.size(rest, 1n+n, ns, k)
    case Con{Lk.Slot.fn{+f}, +rest}:
      (e, k) = o
      +t1 = Nb.Slots.names(ns, Su.U(1n+Nat.add(n, Len(rest))))
      %Equal.sym(Nat, Nat.add(n, 1n+Len(rest)), 1n+Nat.add(n, Len(rest)), K.add.succ(n, Len(rest))) :
        {Sd.Name.len(Nb.Slots.names(Nb.Slots.of(ss, ns), Su.U(n))) == Nat.add(Exact(ss, Su.U(n)), Sd.Name.len(Nb.Slots.names(ns, Su.U(_)))) : Nat}
      %Equal.sym(Lk.Func, f, F.Fn(F.H(f), F.U(f), F.B(f)), F.own.eq(f, e)) :
        {Sd.Name.len(Nb.Slots.names(Nb.Slots.of(Con{Lk.Slot.fn{_}, rest}, ns), Su.U(n))) == Nat.add(Exact(Con{Lk.Slot.fn{_}, rest}, Su.U(n)), Sd.Name.len(t1)) : Nat}
      names.size.fn(F.H(f), F.U(f), Su.U(n), Nb.Slots.names(Nb.Slots.of(rest, ns), Su.U(1n+n)), Exact(rest, Su.U(1n+n)), Sd.Name.len(t1), names.size(rest, 1n+n, ns, k))

# Short names
# -----------

def Short(+h: Nt.Home, +u: Nat, +l: Lk.Linked) -> Maybe<&2, List<&2, U32>>:
  Lk.Short.digits(h, u, Lk.Home.hash(h), Lk.Linked.members(l))

# the digits ds with how many they are, then x
def Sized(+ds: List<&2, U32>, +x: B.Bs()) -> B.Bs():
  By.Uleb.nat(List.length(&2, U32, ds), Lk.Digits.put(ds, x))

def short.name(h: Nt.Home, u: Nat, +l: Lk.Linked, +x: B.Bs()) -> {Lk.Short.name(Short(h, u, l), h, Nb.Digits.of(u), Long(h, u), x) == Nb.Name.short(h, u, l, x) : B.Bs()}:
  match h u:
    case _ 0n:
      {==}
    case Nt.Home.rt{} 1n+_:
      {==}
    case Nt.Home.def{+s, +k} 1n+v:
      -t3 = Lk.Bits.digits(32n, at.fns(s, l, k))
      +t1: Nt.Home = Nt.Home.def{s, k}
      +t4 = Nb.Num.fn(l, t1, 0n)
      -t2 = Nb.Name.short(t1, 1n+v, l, x)
      %Equal.sym(Maybe<&2, List<&2, U32>>, Short(t1, 1n+v, l), Some{t3}, {==}) : {Lk.Short.name(_, t1, Nb.Digits.of(1n+v), Long(t1, 1n+v), x) == t2 : B.Bs()}
      %Equal.sym(B.Bs(), Lk.Short.name(Some{t3}, t1, Nb.Digits.of(1n+v), Long(t1, 1n+v), x), Sized(t3, x), {==}) : {_ == t2 : B.Bs()}
      %Equal.sym(U32, at.fns(s, l, k), t4, Np.to.get(Lk.Member, m => {at.fns(s, l, k) == Ob.Fns.at(Lk.Member.fns(m), 0n) : U32}, k, Te.side.members(s, l), {==})) : {Sized(Lk.Bits.digits(32n, _), x) == t2 : B.Bs()}
      %Equal.sym(List<&2, U32>, Lk.Bits.digits(32n, t4), Nb.Digits.of(U32.to_nat(t4)), (+n = U32.to_nat(t4); +f = Dou.fits.u32(t4); %Dg.bits(32n, n, f, f) : {Lk.Bits.digits(32n, t4) == _ : List<&2, U32>}; %Equal.sym(U32, U32.from_nat(n), t4, {\{U32: +w => (%Num.inc.to(32n, w) : {U32.from_nat(Num2.to(32n, w)) == U32{_} : U32}; Num2.u32.from(Num2.to(32n, w))); \{}} : @x2: U32 -> {U32.from_nat(U32.to_nat(x2)) == x2 : U32}}(t4)) : {Lk.Bits.digits(32n, t4) == Lk.Bits.digits(32n, _) : List<&2, U32>}; {==})) : {Sized(_, x) == t2 : B.Bs()}
      {==}

# FACT
def short(ss: Ss(), +n: Nat, +ns: Ns(), +l: Lk.Linked, +r: B.Bs(), o: Owned(ss)) -> {Lk.Slots.short(ss, Su.U(n), Lk.Linked.members(l), B.Then(Nb.Slots.short(ns, Su.U(Nat.add(n, Len(ss))), l), r)) == B.Then(Nb.Slots.short(Nb.Slots.of(ss, ns), Su.U(n), l), r) : B.Bs()}:
  match ss:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {B.Then(Nb.Slots.short(ns, Su.U(_), l), r) == B.Then(Nb.Slots.short(ns, Su.U(n), l), r) : B.Bs()}
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      (_, k) = o
      %Equal.sym(Nat, Nat.add(n, 1n+Len(rest)), 1n+Nat.add(n, Len(rest)), K.add.succ(n, Len(rest))) :
        {Lk.Slots.short(rest, Su.U(1n+n), Lk.Linked.members(l), B.Then(Nb.Slots.short(ns, Su.U(_), l), r)) == B.Then(Nb.Slots.short(Nb.Slots.of(rest, ns), Su.U(1n+n), l), r) : B.Bs()}
      short(rest, 1n+n, ns, l, r, k)
    case Con{Lk.Slot.fn{+f}, +rest}:
      (e, k) = o
      -t3 = B.Then(Nb.Slots.short(ns, Su.U(1n+Nat.add(n, Len(rest))), l), r)
      %Equal.sym(Nat, Nat.add(n, 1n+Len(rest)), 1n+Nat.add(n, Len(rest)), K.add.succ(n, Len(rest))) :
        {Lk.Slots.short(ss, Su.U(n), Lk.Linked.members(l), B.Then(Nb.Slots.short(ns, Su.U(_), l), r)) == B.Then(Nb.Slots.short(Nb.Slots.of(ss, ns), Su.U(n), l), r) : B.Bs()}
      %Equal.sym(Lk.Func, f, F.Fn(F.H(f), F.U(f), F.B(f)), F.own.eq(f, e)) :
        {Lk.Slots.short(Con{Lk.Slot.fn{_}, rest}, Su.U(n), Lk.Linked.members(l), t3) == B.Then(Nb.Slots.short(Nb.Slots.of(Con{Lk.Slot.fn{_}, rest}, ns), Su.U(n), l), r) : B.Bs()}
      (+y = Nb.Slots.short(Nb.Slots.of(rest, ns), Su.U(1n+n), l); +t2 = Nb.Name.short(F.H(f), F.U(f), l, y); -t1 = B.Then(By.Uleb(Su.U(n), t2), r); %Equal.sym(B.Bs(), Lk.Slots.short(rest, Su.U(1n+n), Lk.Linked.members(l), t3), B.Then(y, r), short(rest, 1n+n, ns, l, r, k)) : {By.Uleb(Su.U(n), Lk.Short.name(Short(F.H(f), F.U(f), l), F.H(f), Nb.Digits.of(F.U(f)), Long(F.H(f), F.U(f)), _)) == t1 : B.Bs()}; %Equal.sym(B.Bs(), Lk.Short.name(Short(F.H(f), F.U(f), l), F.H(f), Nb.Digits.of(F.U(f)), Long(F.H(f), F.U(f)), B.Then(y, r)), Nb.Name.short(F.H(f), F.U(f), l, B.Then(y, r)), short.name(F.H(f), F.U(f), l, B.Then(y, r))) : {By.Uleb(Su.U(n), _) == t1 : B.Bs()}; %{\{Nt.Home.rt: \{Zero: full.then(Nt.Home.rt{}, 0n, y, r); \{Succ: v => full.then(Nt.Home.rt{}, 1n+v, y, r); \{}}}; \{Nt.Home.def: +s => +k2 => \{Zero: full.then(Nt.Home.def{s, k2}, 0n, y, r); \{Succ: _ => (+ds = Nb.Digits.of(U32.to_nat(Nb.Num.fn(l, Nt.Home.def{s, k2}, 0n))); +m = List.length(&2, U32, ds); (%B.digits.app(ds, y, r) : {B.Then(By.Uleb.nat(m, Lk.Digits.put(ds, y)), r) == By.Uleb.nat(m, _) : B.Bs()}; B.nat.app(m, Lk.Digits.put(ds, y), r))); \{}}}; \{}}} : @h2: Nt.Home -> @u2: Nat -> {B.Then(Nb.Name.short(h2, u2, l, y), r) == Nb.Name.short(h2, u2, l, B.Then(y, r)) : B.Bs()}}(F.H(f), F.U(f)) : {By.Uleb(Su.U(n), _) == t1 : B.Bs()}; Equal.sym(B.Bs(), t1, By.Uleb(Su.U(n), B.Then(t2, r)), B.uleb.app(Su.U(n), t2, r)))

def short.size.fn(+h: Nt.Home, +u: Nat, +l: Lk.Linked, +i: U32, +x: B.Bs(), +a: Nat, +b: Nat, ih: {Sd.Name.len(x) == Nat.add(a, b) : Nat}) ->
  {Sd.Name.len(By.Uleb(i, Nb.Name.short(h, u, l, x))) == Nat.add(Nat.add(Nat.add(Lk.Uleb.room(i), Lk.Short.size(Short(h, u, l), Long(h, u))), a), b) : Nat}:
  +t6 = Nb.Digits.of(u)
  +t5 = Nb.Name.short(h, u, l, x)
  +p = Lk.Uleb.room(i)
  +q = Lk.Short.size(Short(h, u, l), Long(h, u))
  -t1 = Nat.add(Nat.add(Nat.add(p, q), a), b)
  %Equal.sym(Nat, Sd.Name.len(By.Uleb(i, t5)), Nat.add(p, Sd.Name.len(t5)), B.uleb.size(i, t5)) : {_ == t1 : Nat}
  %short.name(h, u, l, x) : {Nat.add(p, Sd.Name.len(_)) == t1 : Nat}
  %Equal.sym(Nat, Sd.Name.len(Lk.Short.name(Short(h, u, l), h, t6, Long(h, u), x)), Nat.add(q, Sd.Name.len(x)), Sz.maybe(List<&2, U32>, Short(h, u, l), q2 => {Sd.Name.len(Lk.Short.name(q2, h, t6, Long(h, u), x)) == Nat.add(Lk.Short.size(q2, Long(h, u)), Sd.Name.len(x)) : Nat}, (+m = Long(h, u); -t2 = Nat.add(Nat.add(Lk.Uleb.room(Su.U(m)), m), Sd.Name.len(x)); +y = Lk.Home.name(h, t6, x); Equal.trans(Nat, Sd.Name.len(By.Uleb.nat(m, y)), Nat.add(Lk.Uleb.room(Su.U(m)), Sd.Name.len(y)), t2, B.uleb.size(Su.U(m), y), (%Equal.sym(Nat, Sd.Name.len(y), Nat.add(m, Sd.Name.len(x)), B.name.size(h, t6, x)) : {Nat.add(Lk.Uleb.room(Su.U(m)), _) == t2 : Nat}; Equal.sym(Nat, t2, Nat.add(Lk.Uleb.room(Su.U(m)), Nat.add(m, Sd.Name.len(x))), K.add.assoc(Lk.Uleb.room(Su.U(m)), m, Sd.Name.len(x)))))), +es => (+t4 = Lk.Digits.put(es, x); (+m = List.length(&2, U32, es); -t3 = Nat.add(Nat.add(Lk.Uleb.room(Su.U(m)), m), Sd.Name.len(x)); Equal.trans(Nat, Sd.Name.len(By.Uleb.nat(m, t4)), Nat.add(Lk.Uleb.room(Su.U(m)), Sd.Name.len(t4)), t3, B.uleb.size(Su.U(m), t4), (%Equal.sym(Nat, Sd.Name.len(t4), Nat.add(m, Sd.Name.len(x)), B.digits.size(es, x)) : {Nat.add(Lk.Uleb.room(Su.U(m)), _) == t3 : Nat}; Equal.sym(Nat, t3, Nat.add(Lk.Uleb.room(Su.U(m)), Nat.add(m, Sd.Name.len(x))), K.add.assoc(Lk.Uleb.room(Su.U(m)), m, Sd.Name.len(x))))))))) : {Nat.add(p, _) == t1 : Nat}
  %Equal.sym(Nat, Sd.Name.len(x), Nat.add(a, b), ih) : {Nat.add(p, Nat.add(q, _)) == t1 : Nat}
  %Equal.sym(Nat, t1, Nat.add(Nat.add(p, q), Nat.add(a, b)), K.add.assoc(Nat.add(p, q), a, b)) : {Nat.add(p, Nat.add(q, Nat.add(a, b))) == _ : Nat}
  Equal.sym(Nat, Nat.add(Nat.add(p, q), Nat.add(a, b)), Nat.add(p, Nat.add(q, Nat.add(a, b))), K.add.assoc(p, q, Nat.add(a, b)))

# FACT: how many bytes the short names have
def short.size(ss: Ss(), +n: Nat, +ns: Ns(), +l: Lk.Linked, o: Owned(ss)) -> {Sd.Name.len(Nb.Slots.short(Nb.Slots.of(ss, ns), Su.U(n), l)) == Nat.add(Lk.Slots.short.size(ss, Su.U(n), Lk.Linked.members(l)), Sd.Name.len(Nb.Slots.short(ns, Su.U(Nat.add(n, Len(ss))), l))) : Nat}:
  match ss:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {Sd.Name.len(Nb.Slots.short(ns, Su.U(n), l)) == Sd.Name.len(Nb.Slots.short(ns, Su.U(_), l)) : Nat}
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      (_, k) = o
      %Equal.sym(Nat, Nat.add(n, 1n+Len(rest)), 1n+Nat.add(n, Len(rest)), K.add.succ(n, Len(rest))) :
        {Sd.Name.len(Nb.Slots.short(Nb.Slots.of(rest, ns), Su.U(1n+n), l)) == Nat.add(Lk.Slots.short.size(rest, Su.U(1n+n), Lk.Linked.members(l)), Sd.Name.len(Nb.Slots.short(ns, Su.U(_), l))) : Nat}
      short.size(rest, 1n+n, ns, l, k)
    case Con{Lk.Slot.fn{+f}, +rest}:
      (e, k) = o
      +t1 = Nb.Slots.short(ns, Su.U(1n+Nat.add(n, Len(rest))), l)
      %Equal.sym(Nat, Nat.add(n, 1n+Len(rest)), 1n+Nat.add(n, Len(rest)), K.add.succ(n, Len(rest))) :
        {Sd.Name.len(Nb.Slots.short(Nb.Slots.of(ss, ns), Su.U(n), l)) == Nat.add(Lk.Slots.short.size(ss, Su.U(n), Lk.Linked.members(l)), Sd.Name.len(Nb.Slots.short(ns, Su.U(_), l))) : Nat}
      %Equal.sym(Lk.Func, f, F.Fn(F.H(f), F.U(f), F.B(f)), F.own.eq(f, e)) :
        {Sd.Name.len(Nb.Slots.short(Nb.Slots.of(Con{Lk.Slot.fn{_}, rest}, ns), Su.U(n), l)) == Nat.add(Lk.Slots.short.size(Con{Lk.Slot.fn{_}, rest}, Su.U(n), Lk.Linked.members(l)), Sd.Name.len(t1)) : Nat}
      short.size.fn(F.H(f), F.U(f), l, Su.U(n), Nb.Slots.short(Nb.Slots.of(rest, ns), Su.U(1n+n), l), Lk.Slots.short.size(rest, Su.U(1n+n), Lk.Linked.members(l)), Sd.Name.len(t1), short.size(rest, 1n+n, ns, l, k))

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
      %code(rest, ns, rt, ps, l, ts, t0, r, k) : {Ob.Body.bytes(Ob.Body.filler(), Lk.Rows.none(), Lk.Slots.code(rest, ts, t0, Nb.Slots.code(ns, rt, ps, l, r))) == Ob.Body.bytes(Ob.Body.filler(), Lk.Rows.none(), _) : B.Bs()}
      {==}
    case Con{Lk.Slot.fn{Lk.Func{_, +hm, _, +a, _, _, _, +b}}, +rest}:
      (e, k) = h
      -t1 = Ob.Body.bytes(b, Lk.Homes.row(hm, a, ts, t0), Lk.Slots.code(rest, ts, t0, Nb.Slots.code(ns, rt, ps, l, r)))
      %e : {t1 == Ob.Body.bytes(b, _, Nb.Slots.code(Nb.Slots.of(rest, ns), rt, ps, l, r)) : B.Bs()}
      %code(rest, ns, rt, ps, l, ts, t0, r, k) : {t1 == Ob.Body.bytes(b, Lk.Homes.row(hm, a, ts, t0), _) : B.Bs()}
      {==}

# FACT
def size(ss: Ss(), +ns: Ns(), o: Owned(ss)) -> {Nb.Slots.size(Nb.Slots.of(ss, ns)) == Nat.add(Lk.Slots.size(ss), Nb.Slots.size(ns)) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      (_, k) = o
      %size(rest, ns, k) : {4n+Nb.Slots.size(Nb.Slots.of(rest, ns)) == 4n+_ : Nat}
      {==}
    case Con{Lk.Slot.fn{+f}, +rest}:
      (e, k) = o
      -t2 = Nat.add(Lk.Slots.size(rest), Nb.Slots.size(ns))
      -t1 = Nat.add(Nat.add(Lk.Body.room(F.B(f)), Lk.Slots.size(rest)), Nb.Slots.size(ns))
      %Equal.sym(Lk.Func, f, F.Fn(F.H(f), F.U(f), F.B(f)), F.own.eq(f, e)) :
        {Nb.Slots.size(Nb.Slots.of(Con{Lk.Slot.fn{_}, rest}, ns)) == Nat.add(Lk.Slots.size(Con{Lk.Slot.fn{_}, rest}), Nb.Slots.size(ns)) : Nat}
      (%B.body.room(F.B(f)) : {Nat.add(_, Nb.Slots.size(Nb.Slots.of(rest, ns))) == t1 : Nat}; %Equal.sym(Nat, Nb.Slots.size(Nb.Slots.of(rest, ns)), t2, size(rest, ns, k)) : {Nat.add(Lk.Body.room(F.B(f)), _) == t1 : Nat}; Equal.sym(Nat, t1, Nat.add(Lk.Body.room(F.B(f)), t2), K.add.assoc(Lk.Body.room(F.B(f)), Lk.Slots.size(rest), Nb.Slots.size(ns))))

def max.lt(+a: U32, +b: U32, h: {U32.cmp(a, b) == LT{} : Cmp}) -> {U32.max(a, b) == b : U32}:
  Equal.trans(U32, U32.max(a, b), Bool.pick(U32, Cmp.is_lt(U32.cmp(a, b)), b, a), b, U3.max.is(a, b), (%Equal.sym(Cmp, U32.cmp(a, b), LT{}, h) : {Bool.pick(U32, Cmp.is_lt(_), b, a) == b : U32}; {==}))

def max.no(+a: U32, +b: U32, h: K.No(Cmp.is_lt(U32.cmp(a, b)))) -> {U32.max(a, b) == a : U32}:
  Equal.trans(U32, U32.max(a, b), Bool.pick(U32, Cmp.is_lt(U32.cmp(a, b)), b, a), a, U3.max.is(a, b), (%Equal.sym(Bool, Cmp.is_lt(U32.cmp(a, b)), False{}, h) : {Bool.pick(U32, _, b, a) == a : U32}; {==}))

def no.lt(c: Cmp, -d: Cmp, e: {c == d : Cmp}, h: K.No(Cmp.is_lt(d))) -> K.No(Cmp.is_lt(c)):
  %Equal.sym(Cmp, c, d, e) : K.No(Cmp.is_lt(_))
  h

def back(+a: U32, +b: U32, -c: Cmp, h: {U32.cmp(a, b) == c : Cmp}) -> {U32.cmp(b, a) == Ord.flip(c) : Cmp}:
  %h : {U32.cmp(b, a) == Ord.flip(_) : Cmp}
  Ord.u32.flip(a, b)

def max.comm(+a: U32, +b: U32) -> {U32.max(a, b) == U32.max(b, a) : U32}:
  Sz.cmp.of(U32.cmp(a, b), c => {U32.max(a, b) == U32.max(b, a) : U32}, +h => (%Equal.sym(U32, U32.max(b, a), b, max.no(b, a, no.lt(U32.cmp(b, a), GT{}, back(a, b, LT{}, h), {==}))) : {U32.max(a, b) == _ : U32}; max.lt(a, b, h)), +h => (%Ord.u32.eq(a, b, h) : {U32.max(a, _) == U32.max(_, a) : U32}; {==}), +h => (%Equal.sym(U32, U32.max(b, a), a, max.lt(b, a, back(a, b, GT{}, h))) : {U32.max(a, b) == _ : U32}; max.no(a, b, no.lt(U32.cmp(a, b), GT{}, h, {==}))))

def max.self(+a: U32) -> {U32.max(a, a) == a : U32}:
  max.no(a, a, no.lt(U32.cmp(a, a), EQ{}, Ord.u32.refl(a), {==}))

def max.assoc(+a: U32, +b: U32, +c: U32) -> {U32.max(U32.max(a, b), c) == U32.max(a, U32.max(b, c)) : U32}:
  -t4 = U32.max(a, U32.max(a, c))
  -t1 = U32.max(a, U32.max(b, c))
  {\{LT: \{LT: +hp2 => +hq2 => (%Equal.sym(U32, U32.max(a, b), b, max.lt(a, b, hp2)) : {U32.max(_, c) == t1 : U32}; %Equal.sym(U32, U32.max(b, c), c, max.lt(b, c, hq2)) : {_ == U32.max(a, _) : U32}; Equal.sym(U32, U32.max(a, c), c, max.lt(a, c, Ord.u32.trans(a, b, c, hp2, hq2)))); \{EQ: +hp2 => hq2 => (%Equal.sym(U32, U32.max(a, b), b, max.lt(a, b, hp2)) : {U32.max(_, c) == t1 : U32}; %Equal.sym(U32, U32.max(b, c), b, max.no(b, c, no.lt(U32.cmp(b, c), EQ{}, hq2, {==}))) : {_ == U32.max(a, _) : U32}; Equal.sym(U32, U32.max(a, b), b, max.lt(a, b, hp2))); \{GT: +hp2 => hq2 => (%Equal.sym(U32, U32.max(a, b), b, max.lt(a, b, hp2)) : {U32.max(_, c) == t1 : U32}; %Equal.sym(U32, U32.max(b, c), b, max.no(b, c, no.lt(U32.cmp(b, c), GT{}, hq2, {==}))) : {_ == U32.max(a, _) : U32}; Equal.sym(U32, U32.max(a, b), b, max.lt(a, b, hp2))); \{}}}}; \{EQ: _ => hp2 => hq2 => (%Ord.u32.eq(a, b, hp2) : {U32.max(U32.max(a, _), c) == U32.max(a, U32.max(_, c)) : U32}; %Equal.sym(U32, U32.max(a, a), a, max.self(a)) : {U32.max(_, c) == t4 : U32}; Equal.sym(U32, t4, U32.max(a, c), Sz.bool.of(Cmp.is_lt(U32.cmp(a, c)), b2 => @e: (K.Yes(b2) -> {U32.max(a, c) == c : U32}) -> {t4 == U32.max(a, c) : U32}, +h2 => e => Equal.cong(U32, U32, x => U32.max(a, x), U32.max(a, c), c, e({==})), h2 => e => (%Equal.sym(U32, U32.max(a, c), a, max.no(a, c, h2)) : {U32.max(a, _) == _ : U32}; max.self(a)))(h => max.lt(a, c, Sz.cmp(U32.cmp(a, c), c2 => @h3: K.Yes(Cmp.is_lt(c2)) -> {c2 == LT{} : Cmp}, h3 => {==}, h3 => K.ff({EQ{} == LT{} : Cmp}, h3), h3 => K.ff({GT{} == LT{} : Cmp}, h3))(h))))); \{GT: \{LT: hp2 => hq2 => (%Equal.sym(U32, U32.max(a, b), a, max.no(a, b, no.lt(U32.cmp(a, b), GT{}, hp2, {==}))) : {U32.max(_, c) == t1 : U32}; %Equal.sym(U32, U32.max(b, c), c, max.lt(b, c, hq2)) : {U32.max(a, c) == U32.max(a, _) : U32}; {==}); \{EQ: +hp2 => hq2 => (+t2 = max.no(a, b, no.lt(U32.cmp(a, b), GT{}, hp2, {==})); (%Ord.u32.eq(b, c, hq2) : {U32.max(U32.max(a, b), _) == U32.max(a, U32.max(b, _)) : U32}; %Equal.sym(U32, U32.max(b, b), b, max.self(b)) : {U32.max(U32.max(a, b), b) == U32.max(a, _) : U32}; %Equal.sym(U32, U32.max(a, b), a, t2) : {U32.max(_, b) == _ : U32}; t2)); \{GT: +hp2 => +hq2 => (+t3 = max.no(a, b, no.lt(U32.cmp(a, b), GT{}, hp2, {==})); (%Equal.sym(U32, U32.max(a, b), a, t3) : {U32.max(_, c) == t1 : U32}; %Equal.sym(U32, U32.max(b, c), b, max.no(b, c, no.lt(U32.cmp(b, c), GT{}, hq2, {==}))) : {U32.max(a, c) == U32.max(a, _) : U32}; %Equal.sym(U32, U32.max(a, b), a, t3) : {U32.max(a, c) == _ : U32}; max.no(a, c, no.lt(U32.cmp(a, c), GT{}, back(c, a, LT{}, Ord.u32.trans(c, b, a, back(b, c, GT{}, hq2), back(a, b, GT{}, hp2))), {==})))); \{}}}}; \{}}}} : @p2: Cmp -> @q2: Cmp -> @+hp2: {U32.cmp(a, b) == p2 : Cmp} -> @+hq2: {U32.cmp(b, c) == q2 : Cmp} -> {U32.max(U32.max(a, b), c) == t1 : U32}}(U32.cmp(a, b), U32.cmp(b, c), {==}, {==})

def max.zero(+x: U32) -> {U32.max(0, x) == x : U32}:
  Sz.cmp.of(U32.cmp(0, x), c => {U32.max(0, x) == x : U32}, +h => max.lt(0, x, h), +h => (%Ord.u32.eq(0, x, h) : {U32.max(0, _) == _ : U32}; {==}), h => K.ft({U32.max(0, x) == x : U32}, (%back(0, x, GT{}, h) : K.No(Cmp.is_lt(_)); {\{U32: w => W.lt.zero(32n, w); \{}} : @x2: U32 -> K.No(Cmp.is_lt(U32.cmp(x2, 0)))}(x))))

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
      -t1 = Nb.Slots.top(Nb.Slots.of(rest, ns), U32.max(t, x))
      +m = Lk.Slots.top(rest)
      %max.comm(m, t) : {t1 == Nb.Slots.top(ns, U32.max(_, x)) : U32}
      %Equal.sym(U32, U32.max(U32.max(m, t), x), U32.max(m, U32.max(t, x)), max.assoc(m, t, x)) : {t1 == Nb.Slots.top(ns, _) : U32}
      top(rest, ns, U32.max(t, x))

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
      %count(rest, ns) : {1n+Nb.Slots.count(Nb.Slots.of(rest, ns)) == 1n+_ : Nat}
      {==}

# What is at a number
# -------------------
