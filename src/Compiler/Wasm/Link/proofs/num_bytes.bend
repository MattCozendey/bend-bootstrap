# Link: writers of bytes
# ======================
#
# What writes some bytes before r writes the same ones before r and s. And the sizes that
# the linker keeps are those of the bytes that it writes.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../shared/leb.bend as Lb
import ../../shared/bytes.bend as By
import ../../../../Shared/proofs/kit.bend as K
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../../Runtime/impl.bend as Rt
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ../../../../Shared/proofs/split.bend as Sz
import ./terms.bend as Te

def Bs() -> Data:
  List<&2, Word(8n)>

def Then(xs: Bs(), ys: Bs()) -> Bs():
  List.append(&2, Word(8n), xs, ys)

def then.is(+xs: Bs(), +ys: Bs()) -> {List.append(&2, Word(8n), xs, ys) == Then(xs, ys) : Bs()}:
  {==}

def app.assoc(xs: Bs(), +ys: Bs(), +zs: Bs()) -> {Then(Then(xs, ys), zs) == Then(xs, Then(ys, zs)) : Bs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %app.assoc(rest, ys, zs) : {Con{x, Then(Then(rest, ys), zs)} == Con{x, _} : Bs()}
      {==}

def app.len(xs: Bs(), +ys: Bs()) -> {Sd.Name.len(Then(xs, ys)) == Nat.add(Sd.Name.len(xs), Sd.Name.len(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %app.len(rest, ys) : {1n+Sd.Name.len(Then(rest, ys)) == 1n+_ : Nat}
      {==}

# Lists of bytes, numbers
# -----------------------

def puts.app(bs: List<&2, U32>, +r: Bs(), +s: Bs()) -> {Then(By.Puts(bs, r), s) == By.Puts(bs, Then(r, s)) : Bs()}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %puts.app(rest, r, s) : {By.Put(b, Then(By.Puts(rest, r), s)) == By.Put(b, _) : Bs()}
      {==}

def unsigned.if(+p: Nat, last: Bool, +x: U32, +r: Bs()) -> {Lb.Leb.if(~Word(8n), ~By.Put, last, U32.and(x, 127), r, s => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), s)) == Lb.Leb.unsigned.at(~Word(8n), ~By.Put, 1n+p, last, x, r) : Bs()}:
  match last:
    case True{}:
      {==}
    case False{}:
      {==}

def leb.app(n: Nat, +x: U32, +r: Bs(), +s: Bs()) -> {Then(Lb.Leb.unsigned.go(~Word(8n), ~By.Put, n, x, r), s) == Lb.Leb.unsigned.go(~Word(8n), ~By.Put, n, x, Then(r, s)) : Bs()}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      -t1 = U32.and(x, 127)
      %unsigned.if(p, U32.is_lt(x, 128), x, r) : {Then(_, s) == Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 1n+p, x, Then(r, s)) : Bs()}
      %unsigned.if(p, U32.is_lt(x, 128), x, Then(r, s)) : {Then(Lb.Leb.if(~Word(8n), ~By.Put, U32.is_lt(x, 128), t1, r, t => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), t)), s) == _ : Bs()}
      Sz.bool(U32.is_lt(x, 128), last => {Then(Lb.Leb.if(~Word(8n), ~By.Put, last, t1, r, t => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), t)), s) == Lb.Leb.if(~Word(8n), ~By.Put, last, t1, Then(r, s), t => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), t)) : Bs()}, {==}, (%leb.app(p, U32.shrn(x, 7n), r, s) : {By.Put(U32.or(t1, 128), Then(Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), r), s)) == By.Put(U32.or(t1, 128), _) : Bs()}; {==}))

def uleb.app(+x: U32, +r: Bs(), +s: Bs()) -> {Then(By.Uleb(x, r), s) == By.Uleb(x, Then(r, s)) : Bs()}:
  leb.app(5n, x, r, s)

def nat.app(+n: Nat, +r: Bs(), +s: Bs()) -> {Then(By.Uleb.nat(n, r), s) == By.Uleb.nat(n, Then(r, s)) : Bs()}:
  uleb.app(U32.from_nat(n), r, s)

# Pieces of the module
# --------------------

def section.app(+id: U32, +c: Bs(), +r: Bs(), +s: Bs()) -> {Then(Md.Section(id, c, r), s) == Md.Section(id, c, Then(r, s)) : Bs()}:
  -t1 = By.Put(id, Then(By.Uleb.nat(Sd.Name.len(c), Then(c, r)), s))
  %app.assoc(c, r, s) : {t1 == By.Put(id, By.Uleb.nat(Sd.Name.len(c), _)) : Bs()}
  %nat.app(Sd.Name.len(c), Then(c, r), s) : {t1 == By.Put(id, _) : Bs()}
  {==}

# two numbers in a row
def nats.app(+m: Nat, +n: Nat, +r: Bs(), +s: Bs()) -> {Then(By.Uleb.nat(m, By.Uleb.nat(n, r)), s) == By.Uleb.nat(m, By.Uleb.nat(n, Then(r, s))) : Bs()}:
  %nat.app(n, r, s) : {Then(By.Uleb.nat(m, By.Uleb.nat(n, r)), s) == By.Uleb.nat(m, _) : Bs()}
  nat.app(m, By.Uleb.nat(n, r), s)

# four sections, then x
def four.app(+a: Bs(), +b: Bs(), +c: Bs(), +d: Bs(), +x: Bs(), +y: Bs(), +s: Bs(), h: {Then(x, s) == y : Bs()}) -> {Then(Md.Section(4, a, Md.Section(5, b, Md.Section(6, c, Md.Section(7, d, x)))), s) == Md.Section(4, a, Md.Section(5, b, Md.Section(6, c, Md.Section(7, d, y)))) : Bs()}:
  +t2 = Md.Section(6, c, Md.Section(7, d, x))
  -t1 = Then(Md.Section(4, a, Md.Section(5, b, t2)), s)
  %h : {t1 == Md.Section(4, a, Md.Section(5, b, Md.Section(6, c, Md.Section(7, d, _)))) : Bs()}
  %section.app(7, d, x, s) : {t1 == Md.Section(4, a, Md.Section(5, b, Md.Section(6, c, _))) : Bs()}
  %section.app(6, c, Md.Section(7, d, x), s) : {t1 == Md.Section(4, a, Md.Section(5, b, _)) : Bs()}
  %section.app(5, b, t2, s) : {t1 == Md.Section(4, a, _) : Bs()}
  section.app(4, a, Md.Section(5, b, t2), s)

# Module.table and Module.bytes, unfolded once: Bend compares no byte of the start of the module
def table.is(+n: Nat, +alloc: Nat, +run: Nat, +z: Nat, +r: Bs()) ->
  {Md.Section(4, By.Puts([1, 112, 0], By.Uleb.nat(n, Nil{})), Md.Section(5, Te.Puts.nat(), Md.Section(6, Te.content.start(), Md.Section(7, Md.Exports.content(alloc, run),
    By.Put(9, By.Uleb.nat(Nat.add(5n, Nat.add(Ob.Uleb.size(n), z)), By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, r)))))))) == Md.Module.table(n, alloc, run, z, r) : List<&2, Word(8n)>}:
  K.heads.eq(Word(8n), Md.Section(4, By.Puts([1, 112, 0], By.Uleb.nat(n, Nil{})), Md.Section(5, Te.Puts.nat(), Md.Section(6, Te.content.start(), Md.Section(7, Md.Exports.content(alloc, run),
    By.Put(9, By.Uleb.nat(Nat.add(5n, Nat.add(Ob.Uleb.size(n), z)), By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, r)))))))), Md.Module.table(n, alloc, run, z, r), {==})

def room.go(n: Nat, +x: U32, +r: Bs()) -> {Sd.Name.len(Lb.Leb.unsigned.go(~Word(8n), ~By.Put, n, x, r)) == Nat.add(Lk.Uleb.room.go(n, x), Sd.Name.len(r)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %unsigned.if(p, U32.is_lt(x, 128), x, r) : {Sd.Name.len(_) == Nat.add(Lk.Uleb.room.go(1n+p, x), Sd.Name.len(r)) : Nat}
      Sz.bool(U32.is_lt(x, 128), last => {Sd.Name.len(Lb.Leb.if(~Word(8n), ~By.Put, last, U32.and(x, 127), r, t => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), t))) == Nat.add(Lk.Room.if(last, u => Lk.Uleb.room.go(p, U32.shrn(x, 7n))), Sd.Name.len(r)) : Nat}, {==}, (%room.go(p, U32.shrn(x, 7n), r) : {1n+Sd.Name.len(Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), r)) == 1n+_ : Nat}; {==}))

# FACT: how many bytes a number has
def uleb.size(+x: U32, +r: Bs()) -> {Sd.Name.len(By.Uleb(x, r)) == Nat.add(Lk.Uleb.room(x), Sd.Name.len(r)) : Nat}:
  room.go(5n, x, r)

def Us() -> Data:
  List<&2, U32>

def us.go(n: Nat, +x: U32, +r: Us()) -> {List.length(&2, U32, Lb.Leb.unsigned.go(~U32, ~Ob.Byte.put, n, x, r)) == Nat.add(Lk.Uleb.room.go(n, x), List.length(&2, U32, r)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Sz.bool(U32.is_lt(x, 128), last => {Lb.Leb.if(~U32, ~Ob.Byte.put, last, U32.and(x, 127), r, s => Lb.Leb.unsigned.go(~U32, ~Ob.Byte.put, p, U32.shrn(x, 7n), s)) == Lb.Leb.unsigned.at(~U32, ~Ob.Byte.put, 1n+p, last, x, r) : List<&2, U32>}, {==}, {==}) : {List.length(&2, U32, _) == Nat.add(Lk.Uleb.room.go(1n+p, x), List.length(&2, U32, r)) : Nat}
      Sz.bool(U32.is_lt(x, 128), last2 => {List.length(&2, U32, Lb.Leb.if(~U32, ~Ob.Byte.put, last2, U32.and(x, 127), r, t => Lb.Leb.unsigned.go(~U32, ~Ob.Byte.put, p, U32.shrn(x, 7n), t))) == Nat.add(Lk.Room.if(last2, u => Lk.Uleb.room.go(p, U32.shrn(x, 7n))), List.length(&2, U32, r)) : Nat}, {==}, (%us.go(p, U32.shrn(x, 7n), r) : {1n+List.length(&2, U32, Lb.Leb.unsigned.go(~U32, ~Ob.Byte.put, p, U32.shrn(x, 7n), r)) == 1n+_ : Nat}; {==}))

# FACT: the size of a function
def body.room(b: Ob.Body) -> {Lk.Body.room(b) == Ob.Body.room(b) : Nat}:
  match b:
    case Ob.Body{_, +m, _}:
      %Equal.sym(Nat, Ob.Uleb.size(m), Lk.Uleb.room(U32.from_nat(m)), (%K.add.zero(Lk.Uleb.room(U32.from_nat(m))) : {Ob.Uleb.size(m) == _ : Nat}; us.go(5n, U32.from_nat(m), Nil{}))) : {Nat.add(Lk.Uleb.room(U32.from_nat(m)), m) == Nat.add(_, m) : Nat}
      {==}

# Names
# -----

def digits.app(ds: Us(), +r: Bs(), +s: Bs()) -> {Then(Lk.Digits.put(ds, r), s) == Lk.Digits.put(ds, Then(r, s)) : Bs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      digits.app(rest, By.Put(d, r), s)

# FACT: the name of a function, then s
def name.app(h: Nt.Home, +ds: Us(), +r: Bs(), +s: Bs()) -> {Then(Lk.Home.name(h, ds, r), s) == Lk.Home.name(h, ds, Then(r, s)) : Bs()}:
  match h:
    case Nt.Home.def{+t, +k}:
      +t1 = By.Put(Lk.Side.sign(t), Lk.Digits.put(ds, r))
      %digits.app(ds, r, s) : {Then(Then(k, t1), s) == Then(k, By.Put(Lk.Side.sign(t), _)) : Bs()}
      app.assoc(k, t1, s)
    case Nt.Home.rt{}:
      %digits.app(ds, By.Put(41, r), s) : {Then(By.Puts([114, 116, 40], Lk.Digits.put(ds, By.Put(41, r))), s) == By.Puts([114, 116, 40], _) : Bs()}
      puts.app([114, 116, 40], Lk.Digits.put(ds, By.Put(41, r)), s)

def digits.size(ds: Us(), +r: Bs()) -> {Sd.Name.len(Lk.Digits.put(ds, r)) == Nat.add(List.length(&2, U32, ds), Sd.Name.len(r)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %K.add.succ(List.length(&2, U32, rest), Sd.Name.len(r)) : {Sd.Name.len(Lk.Digits.put(rest, By.Put(d, r))) == _ : Nat}
      digits.size(rest, By.Put(d, r))

# FACT: how many bytes a name has
def name.size(h: Nt.Home, +ds: Us(), +r: Bs()) -> {Sd.Name.len(Lk.Home.name(h, ds, r)) == Nat.add(Nat.add(List.length(&2, U32, ds), Lk.Home.length(h)), Sd.Name.len(r)) : Nat}:
  match h:
    case Nt.Home.def{+t, +k}:
      +t3 = Lk.Digits.put(ds, r)
      +d = List.length(&2, U32, ds)
      +n = Sd.Name.len(k)
      +m = Sd.Name.len(r)
      -t2 = Nat.add(Nat.add(d, 1n+n), m)
      -t1 = Nat.add(n, Nat.add(d, m))
      Equal.trans(Nat, Sd.Name.len(Then(k, By.Put(Lk.Side.sign(t), t3))), Nat.add(n, 1n+Sd.Name.len(t3)), t2, app.len(k, By.Put(Lk.Side.sign(t), t3)),
        (%Equal.sym(Nat, Sd.Name.len(t3), Nat.add(d, m), digits.size(ds, r)) : {Nat.add(n, 1n+_) == t2 : Nat};
         (%Equal.sym(Nat, Nat.add(n, 1n+Nat.add(d, m)), 1n+t1, K.add.succ(n, Nat.add(d, m))) : {_ == t2 : Nat};
          (%Equal.sym(Nat, Nat.add(d, 1n+n), 1n+Nat.add(d, n), K.add.succ(d, n)) : {1n+t1 == Nat.add(_, m) : Nat};
           (%Equal.sym(Nat, Nat.add(Nat.add(d, n), m), Nat.add(d, Nat.add(n, m)), K.add.assoc(d, n, m)) : {1n+t1 == 1n+_ : Nat}; %K.add.swap(d, n, m) : {1n+t1 == 1n+_ : Nat}; {==})))))
    case Nt.Home.rt{}:
      +d = List.length(&2, U32, ds)
      +m = Sd.Name.len(r)
      Equal.trans(Nat, 3n+Sd.Name.len(Lk.Digits.put(ds, By.Put(41, r))), 3n+Nat.add(d, 1n+m), Nat.add(Nat.add(d, 4n), m), (%digits.size(ds, By.Put(41, r)) : {3n+Sd.Name.len(Lk.Digits.put(ds, By.Put(41, r))) == 3n+_ : Nat}; {==}),
        (%Equal.sym(Nat, Nat.add(d, 1n+m), 1n+Nat.add(d, m), K.add.succ(d, m)) : {3n+_ == Nat.add(Nat.add(d, 4n), m) : Nat};
         (%Equal.sym(Nat, Nat.add(d, 4n), Nat.add(4n, d), K.add.comm(d, 4n)) : {4n+Nat.add(d, m) == Nat.add(_, m) : Nat}; {==})))
