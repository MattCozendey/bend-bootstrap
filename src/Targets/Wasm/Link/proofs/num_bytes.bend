# Link: writers of bytes
# ======================
#
# What writes some bytes before r writes the same ones before r and s. And the sizes that
# the linker keeps are those of the bytes that it writes.

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/shared.bend as Sd
import ../../shared/leb.bend as Lb
import ../../shared/bytes.bend as By
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../impl.bend as Lk
import ../numbers.bend as Nb

def Bs() -> Data:
  List<&2, Word(8n)>

def Then(xs: Bs(), ys: Bs()) -> Bs():
  List.append(&2, Word(8n), xs, ys)

def Size(xs: Bs()) -> Nat:
  List.length(&2, Word(8n), xs)

def then.is(+xs: Bs(), +ys: Bs()) -> {List.append(&2, Word(8n), xs, ys) == Then(xs, ys) : Bs()}:
  {==}

def app.assoc(xs: Bs(), +ys: Bs(), +zs: Bs()) -> {Then(Then(xs, ys), zs) == Then(xs, Then(ys, zs)) : Bs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Bs(), Bs(), l => Con{x, l}, Then(Then(rest, ys), zs), Then(rest, Then(ys, zs)), app.assoc(rest, ys, zs))

def app.len(xs: Bs(), +ys: Bs()) -> {Size(Then(xs, ys)) == Nat.add(Size(xs), Size(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Size(Then(rest, ys)), Nat.add(Size(rest), Size(ys)), app.len(rest, ys))

# Lists of bytes, numbers
# -----------------------

def puts.app(bs: List<&2, U32>, +r: Bs(), +s: Bs()) -> {Then(By.Puts(bs, r), s) == By.Puts(bs, Then(r, s)) : Bs()}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.cong(Bs(), Bs(), l => By.Put(b, l), Then(By.Puts(rest, r), s), By.Puts(rest, Then(r, s)), puts.app(rest, r, s))

def unsigned.if(+p: Nat, last: Bool, +x: U32, +r: Bs()) -> {Lb.Leb.if(~Word(8n), ~By.Put, last, U32.and(x, 127), r, s => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), s)) == Lb.Leb.unsigned.at(~Word(8n), ~By.Put, 1n+p, last, x, r) : Bs()}:
  match last:
    case True{}:
      {==}
    case False{}:
      {==}

def objs.if(+p: Nat, last: Bool, +x: U32, +r: List<&2, U32>) -> {Lb.Leb.if(~U32, ~Ob.Byte.put, last, U32.and(x, 127), r, s => Lb.Leb.unsigned.go(~U32, ~Ob.Byte.put, p, U32.shrn(x, 7n), s)) == Lb.Leb.unsigned.at(~U32, ~Ob.Byte.put, 1n+p, last, x, r) : List<&2, U32>}:
  match last:
    case True{}:
      {==}
    case False{}:
      {==}

def leb.if(last: Bool, +b: U32, +r: Bs(), +s: Bs(), -more: Bs() -> Bs(), h: {Then(more(r), s) == more(Then(r, s)) : Bs()}) ->
  {Then(Lb.Leb.if(~Word(8n), ~By.Put, last, b, r, more), s) == Lb.Leb.if(~Word(8n), ~By.Put, last, b, Then(r, s), more) : Bs()}:
  match last:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Bs(), Bs(), l => By.Put(U32.or(b, 128), l), Then(more(r), s), more(Then(r, s)), h)

def leb.app(n: Nat, +x: U32, +r: Bs(), +s: Bs()) -> {Then(Lb.Leb.unsigned.go(~Word(8n), ~By.Put, n, x, r), s) == Lb.Leb.unsigned.go(~Word(8n), ~By.Put, n, x, Then(r, s)) : Bs()}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %unsigned.if(p, U32.is_lt(x, 128), x, r) : {Then(_, s) == Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 1n+p, x, Then(r, s)) : Bs()}
      %unsigned.if(p, U32.is_lt(x, 128), x, Then(r, s)) : {Then(Lb.Leb.if(~Word(8n), ~By.Put, U32.is_lt(x, 128), U32.and(x, 127), r, t => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), t)), s) == _ : Bs()}
      leb.if(U32.is_lt(x, 128), U32.and(x, 127), r, s, t => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), t), leb.app(p, U32.shrn(x, 7n), r, s))

def uleb.app(+x: U32, +r: Bs(), +s: Bs()) -> {Then(By.Uleb(x, r), s) == By.Uleb(x, Then(r, s)) : Bs()}:
  leb.app(5n, x, r, s)

def nat.app(+n: Nat, +r: Bs(), +s: Bs()) -> {Then(By.Uleb.nat(n, r), s) == By.Uleb.nat(n, Then(r, s)) : Bs()}:
  uleb.app(U32.from_nat(n), r, s)

# Pieces of the module
# --------------------

def section.app(+id: U32, +c: Bs(), +r: Bs(), +s: Bs()) -> {Then(Md.Section(id, c, r), s) == Md.Section(id, c, Then(r, s)) : Bs()}:
  Equal.cong(Bs(), Bs(), l => By.Put(id, l), Then(By.Uleb.nat(Md.Bytes.size(c), Then(c, r)), s), By.Uleb.nat(Md.Bytes.size(c), Then(c, Then(r, s))),
    Equal.trans(Bs(), Then(By.Uleb.nat(Md.Bytes.size(c), Then(c, r)), s), By.Uleb.nat(Md.Bytes.size(c), Then(Then(c, r), s)), By.Uleb.nat(Md.Bytes.size(c), Then(c, Then(r, s))),
      nat.app(Md.Bytes.size(c), Then(c, r), s), Equal.cong(Bs(), Bs(), l => By.Uleb.nat(Md.Bytes.size(c), l), Then(Then(c, r), s), Then(c, Then(r, s)), app.assoc(c, r, s))))

# two numbers in a row
def nats.app(+m: Nat, +n: Nat, +r: Bs(), +s: Bs()) -> {Then(By.Uleb.nat(m, By.Uleb.nat(n, r)), s) == By.Uleb.nat(m, By.Uleb.nat(n, Then(r, s))) : Bs()}:
  Equal.trans(Bs(), Then(By.Uleb.nat(m, By.Uleb.nat(n, r)), s), By.Uleb.nat(m, Then(By.Uleb.nat(n, r), s)), By.Uleb.nat(m, By.Uleb.nat(n, Then(r, s))), nat.app(m, By.Uleb.nat(n, r), s),
    Equal.cong(Bs(), Bs(), l => By.Uleb.nat(m, l), Then(By.Uleb.nat(n, r), s), By.Uleb.nat(n, Then(r, s)), nat.app(n, r, s)))

# a section, then the byte b and two numbers
def head.app(+hs: List<&2, U32>, +id: U32, +c: Bs(), +b: U32, +m: Nat, +n: Nat, +r: Bs(), +s: Bs()) ->
  {Then(By.Puts(hs, Md.Section(id, c, By.Put(b, By.Uleb.nat(m, By.Uleb.nat(n, r))))), s) == By.Puts(hs, Md.Section(id, c, By.Put(b, By.Uleb.nat(m, By.Uleb.nat(n, Then(r, s)))))) : Bs()}:
  +x = By.Put(b, By.Uleb.nat(m, By.Uleb.nat(n, r)))
  Equal.trans(Bs(), Then(By.Puts(hs, Md.Section(id, c, x)), s), By.Puts(hs, Then(Md.Section(id, c, x), s)), By.Puts(hs, Md.Section(id, c, By.Put(b, By.Uleb.nat(m, By.Uleb.nat(n, Then(r, s)))))),
    puts.app(hs, Md.Section(id, c, x), s), Equal.cong(Bs(), Bs(), l => By.Puts(hs, l), Then(Md.Section(id, c, x), s), Md.Section(id, c, By.Put(b, By.Uleb.nat(m, By.Uleb.nat(n, Then(r, s))))),
      Equal.trans(Bs(), Then(Md.Section(id, c, x), s), Md.Section(id, c, Then(x, s)), Md.Section(id, c, By.Put(b, By.Uleb.nat(m, By.Uleb.nat(n, Then(r, s))))), section.app(id, c, x, s),
        Equal.cong(Bs(), Bs(), l => Md.Section(id, c, By.Put(b, l)), Then(By.Uleb.nat(m, By.Uleb.nat(n, r)), s), By.Uleb.nat(m, By.Uleb.nat(n, Then(r, s))), nats.app(m, n, r, s)))))

# FACT: all up to the types, then s
def start.app(+top: Nat, +n: Nat, +tz: Nat, +s: Bs()) -> {Then(Md.Module.start(top, n, tz, Nil{}), s) == Md.Module.start(top, n, tz, s) : Bs()}:
  head.app([0, 97, 115, 109, 1, 0, 0, 0], 1, Md.Types.content(top), 3, Nat.add(Ob.Uleb.size(n), tz), n, Nil{}, s)

def code.app(+n: Nat, +size: Nat, +s: Bs()) -> {Then(Md.Module.code(n, size, Nil{}), s) == Md.Module.code(n, size, s) : Bs()}:
  Equal.cong(Bs(), Bs(), l => By.Put(10, l), Then(By.Uleb.nat(Nat.add(Ob.Uleb.size(n), size), By.Uleb.nat(n, Nil{})), s), By.Uleb.nat(Nat.add(Ob.Uleb.size(n), size), By.Uleb.nat(n, s)), nats.app(Nat.add(Ob.Uleb.size(n), size), n, Nil{}, s))

# the end of the sections from the table on
def last.app(+m: Nat, +n: Nat, +s: Bs()) -> {Then(By.Put(9, By.Uleb.nat(m, By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, Nil{})))), s) == By.Put(9, By.Uleb.nat(m, By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, s)))) : Bs()}:
  +x = By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, Nil{}))
  Equal.cong(Bs(), Bs(), l => By.Put(9, l), Then(By.Uleb.nat(m, x), s), By.Uleb.nat(m, By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, s))),
    Equal.trans(Bs(), Then(By.Uleb.nat(m, x), s), By.Uleb.nat(m, Then(x, s)), By.Uleb.nat(m, By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, s))), nat.app(m, x, s),
      Equal.cong(Bs(), Bs(), l => By.Uleb.nat(m, l), Then(x, s), By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, s)),
        Equal.trans(Bs(), Then(x, s), By.Puts([1, 0, 65, 0, 11], Then(By.Uleb.nat(n, Nil{}), s)), By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, s)), puts.app([1, 0, 65, 0, 11], By.Uleb.nat(n, Nil{}), s),
          Equal.cong(Bs(), Bs(), l => By.Puts([1, 0, 65, 0, 11], l), Then(By.Uleb.nat(n, Nil{}), s), By.Uleb.nat(n, s), nat.app(n, Nil{}, s))))))

# four sections, then x
def four.app(+a: Bs(), +b: Bs(), +c: Bs(), +d: Bs(), +x: Bs(), +y: Bs(), +s: Bs(), h: {Then(x, s) == y : Bs()}) -> {Then(Md.Section(4, a, Md.Section(5, b, Md.Section(6, c, Md.Section(7, d, x)))), s) == Md.Section(4, a, Md.Section(5, b, Md.Section(6, c, Md.Section(7, d, y)))) : Bs()}:
  %h : {Then(Md.Section(4, a, Md.Section(5, b, Md.Section(6, c, Md.Section(7, d, x)))), s) == Md.Section(4, a, Md.Section(5, b, Md.Section(6, c, Md.Section(7, d, _)))) : Bs()}
  %section.app(7, d, x, s) : {Then(Md.Section(4, a, Md.Section(5, b, Md.Section(6, c, Md.Section(7, d, x)))), s) == Md.Section(4, a, Md.Section(5, b, Md.Section(6, c, _))) : Bs()}
  %section.app(6, c, Md.Section(7, d, x), s) : {Then(Md.Section(4, a, Md.Section(5, b, Md.Section(6, c, Md.Section(7, d, x)))), s) == Md.Section(4, a, Md.Section(5, b, _)) : Bs()}
  %section.app(5, b, Md.Section(6, c, Md.Section(7, d, x)), s) : {Then(Md.Section(4, a, Md.Section(5, b, Md.Section(6, c, Md.Section(7, d, x)))), s) == Md.Section(4, a, _) : Bs()}
  section.app(4, a, Md.Section(5, b, Md.Section(6, c, Md.Section(7, d, x))), s)

# Module.table and Module.bytes, unfolded once: Bend compares no byte of the start of the module
def table.is(+n: Nat, +alloc: Nat, +run: Nat, +z: Nat, +r: Bs()) ->
  {Md.Section(4, By.Puts([1, 112, 0], By.Uleb.nat(n, Nil{})), Md.Section(5, By.Puts([2, 0], By.Uleb.nat(Rt.Start.pages(~Tune.layout()), By.Puts([0, 1], Nil{}))), Md.Section(6, Md.Globals.content(Md.Regs.start(Tune.layout())), Md.Section(7, Md.Exports.content(alloc, run),
    By.Put(9, By.Uleb.nat(Nat.add(5n, Nat.add(Ob.Uleb.size(n), z)), By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, r)))))))) == Md.Module.table(n, alloc, run, z, r) : List<&2, Word(8n)>}:
  K.heads.eq(Word(8n), Md.Section(4, By.Puts([1, 112, 0], By.Uleb.nat(n, Nil{})), Md.Section(5, By.Puts([2, 0], By.Uleb.nat(Rt.Start.pages(~Tune.layout()), By.Puts([0, 1], Nil{}))), Md.Section(6, Md.Globals.content(Md.Regs.start(Tune.layout())), Md.Section(7, Md.Exports.content(alloc, run),
    By.Put(9, By.Uleb.nat(Nat.add(5n, Nat.add(Ob.Uleb.size(n), z)), By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, r)))))))), Md.Module.table(n, alloc, run, z, r), {==})

def tables.is(+n: Nat, +alloc: Nat, +run: Nat, +r: Bs()) ->
  {Md.Module.table(n, alloc, run, Md.Bytes.size(Md.Counts(n, Nil{})), List.append(&2, Word(8n), Md.Counts(n, Nil{}), r)) == Md.Module.tables(n, alloc, run, r) : List<&2, Word(8n)>}:
  K.heads.eq(Word(8n), Md.Module.table(n, alloc, run, Md.Bytes.size(Md.Counts(n, Nil{})), List.append(&2, Word(8n), Md.Counts(n, Nil{}), r)), Md.Module.tables(n, alloc, run, r), {==})

def bytes.is(+top: Nat, +n: Nat, +ts: Bs(), +alloc: Nat, +run: Nat, +size: Nat, +code: Bs()) ->
  {Md.Module.start(top, n, Md.Bytes.size(ts), List.append(&2, Word(8n), ts, Md.Module.tables(n, alloc, run, Md.Module.code(n, size, code)))) == Md.Module.bytes(top, n, ts, alloc, run, size, code) : List<&2, Word(8n)>}:
  K.heads.eq(Word(8n), Md.Module.start(top, n, Md.Bytes.size(ts), List.append(&2, Word(8n), ts, Md.Module.tables(n, alloc, run, Md.Module.code(n, size, code)))), Md.Module.bytes(top, n, ts, alloc, run, size, code), {==})

# FACT: the sections up to the entries of the table, then s
def table.app(+n: Nat, +alloc: Nat, +run: Nat, +z: Nat, +s: Bs()) -> {Then(Md.Module.table(n, alloc, run, z, Nil{}), s) == Md.Module.table(n, alloc, run, z, s) : Bs()}:
  +m = Nat.add(5n, Nat.add(Ob.Uleb.size(n), z))
  %table.is(n, alloc, run, z, s) : {Then(Md.Module.table(n, alloc, run, z, Nil{}), s) == _ : Bs()}
  %table.is(n, alloc, run, z, Nil{}) :
    {Then(_, s) == Md.Section(4, By.Puts([1, 112, 0], By.Uleb.nat(n, Nil{})), Md.Section(5, By.Puts([2, 0], By.Uleb.nat(Rt.Start.pages(~Tune.layout()), By.Puts([0, 1], Nil{}))), Md.Section(6, Md.Globals.content(Md.Regs.start(Tune.layout())), Md.Section(7, Md.Exports.content(alloc, run),
      By.Put(9, By.Uleb.nat(m, By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, s)))))))) : Bs()}
  four.app(By.Puts([1, 112, 0], By.Uleb.nat(n, Nil{})), By.Puts([2, 0], By.Uleb.nat(Rt.Start.pages(~Tune.layout()), By.Puts([0, 1], Nil{}))), Md.Globals.content(Md.Regs.start(Tune.layout())), Md.Exports.content(alloc, run),
    By.Put(9, By.Uleb.nat(m, By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, Nil{})))), By.Put(9, By.Uleb.nat(m, By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, s)))), s, last.app(m, n, s))

# Sizes of numbers
# ----------------

def room.if(last: Bool, -b: U32, +r: Bs(), -more: Bs() -> Bs(), +n: Nat, h: {Size(more(r)) == Nat.add(n, Size(r)) : Nat}) -> {Size(Lb.Leb.if(~Word(8n), ~By.Put, last, b, r, more)) == Nat.add(Lk.Room.if(last, u => n), Size(r)) : Nat}:
  match last:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Nat, Nat, m => 1n+m, Size(more(r)), Nat.add(n, Size(r)), h)

def room.go(n: Nat, +x: U32, +r: Bs()) -> {Size(Lb.Leb.unsigned.go(~Word(8n), ~By.Put, n, x, r)) == Nat.add(Lk.Uleb.room.go(n, x), Size(r)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %unsigned.if(p, U32.is_lt(x, 128), x, r) : {Size(_) == Nat.add(Lk.Uleb.room.go(1n+p, x), Size(r)) : Nat}
      room.if(U32.is_lt(x, 128), U32.and(x, 127), r, t => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), t), Lk.Uleb.room.go(p, U32.shrn(x, 7n)), room.go(p, U32.shrn(x, 7n), r))

# FACT: how many bytes a number has
def uleb.size(+x: U32, +r: Bs()) -> {Size(By.Uleb(x, r)) == Nat.add(Lk.Uleb.room(x), Size(r)) : Nat}:
  room.go(5n, x, r)

def Us() -> Data:
  List<&2, U32>

def us.if(last: Bool, -b: U32, +r: Us(), -more: Us() -> Us(), +n: Nat, h: {List.length(&2, U32, more(r)) == Nat.add(n, List.length(&2, U32, r)) : Nat}) -> {List.length(&2, U32, Lb.Leb.if(~U32, ~Ob.Byte.put, last, b, r, more)) == Nat.add(Lk.Room.if(last, u => n), List.length(&2, U32, r)) : Nat}:
  match last:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, U32, more(r)), Nat.add(n, List.length(&2, U32, r)), h)

def us.go(n: Nat, +x: U32, +r: Us()) -> {List.length(&2, U32, Lb.Leb.unsigned.go(~U32, ~Ob.Byte.put, n, x, r)) == Nat.add(Lk.Uleb.room.go(n, x), List.length(&2, U32, r)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %objs.if(p, U32.is_lt(x, 128), x, r) : {List.length(&2, U32, _) == Nat.add(Lk.Uleb.room.go(1n+p, x), List.length(&2, U32, r)) : Nat}
      us.if(U32.is_lt(x, 128), U32.and(x, 127), r, t => Lb.Leb.unsigned.go(~U32, ~Ob.Byte.put, p, U32.shrn(x, 7n), t), Lk.Uleb.room.go(p, U32.shrn(x, 7n)), us.go(p, U32.shrn(x, 7n), r))

# FACT: the object's size of a number is the linker's
def object.size(+n: Nat) -> {Ob.Uleb.size(n) == Lk.Uleb.room(U32.from_nat(n)) : Nat}:
  Equal.trans(Nat, Ob.Uleb.size(n), Nat.add(Lk.Uleb.room(U32.from_nat(n)), 0n), Lk.Uleb.room(U32.from_nat(n)), us.go(5n, U32.from_nat(n), Nil{}), K.add.zero(Lk.Uleb.room(U32.from_nat(n))))

# FACT: the size of a function
def body.room(b: Ob.Body) -> {Lk.Body.room(b) == Ob.Body.room(b) : Nat}:
  match b:
    case Ob.Body{_, +m, _}:
      Equal.cong(Nat, Nat, n => Nat.add(n, m), Lk.Uleb.room(U32.from_nat(m)), Ob.Uleb.size(m), Equal.sym(Nat, Ob.Uleb.size(m), Lk.Uleb.room(U32.from_nat(m)), object.size(m)))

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
      Equal.trans(Bs(), Then(Then(k, By.Put(Lk.Side.sign(t), Lk.Digits.put(ds, r))), s), Then(k, Then(By.Put(Lk.Side.sign(t), Lk.Digits.put(ds, r)), s)), Then(k, By.Put(Lk.Side.sign(t), Lk.Digits.put(ds, Then(r, s)))),
        app.assoc(k, By.Put(Lk.Side.sign(t), Lk.Digits.put(ds, r)), s), Equal.cong(Bs(), Bs(), l => Then(k, By.Put(Lk.Side.sign(t), l)), Then(Lk.Digits.put(ds, r), s), Lk.Digits.put(ds, Then(r, s)), digits.app(ds, r, s)))
    case Nt.Home.rt{}:
      Equal.trans(Bs(), Then(By.Puts([114, 116, 40], Lk.Digits.put(ds, By.Put(41, r))), s), By.Puts([114, 116, 40], Then(Lk.Digits.put(ds, By.Put(41, r)), s)), By.Puts([114, 116, 40], Lk.Digits.put(ds, By.Put(41, Then(r, s)))),
        puts.app([114, 116, 40], Lk.Digits.put(ds, By.Put(41, r)), s), Equal.cong(Bs(), Bs(), l => By.Puts([114, 116, 40], l), Then(Lk.Digits.put(ds, By.Put(41, r)), s), Lk.Digits.put(ds, By.Put(41, Then(r, s))), digits.app(ds, By.Put(41, r), s)))

def digits.size(ds: Us(), +r: Bs()) -> {Size(Lk.Digits.put(ds, r)) == Nat.add(List.length(&2, U32, ds), Size(r)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      Equal.trans(Nat, Size(Lk.Digits.put(rest, By.Put(d, r))), Nat.add(List.length(&2, U32, rest), 1n+Size(r)), 1n+Nat.add(List.length(&2, U32, rest), Size(r)), digits.size(rest, By.Put(d, r)), K.add.succ(List.length(&2, U32, rest), Size(r)))

# FACT: how many bytes a name has
def name.size(h: Nt.Home, +ds: Us(), +r: Bs()) -> {Size(Lk.Home.name(h, ds, r)) == Nat.add(Nat.add(List.length(&2, U32, ds), Lk.Home.length(h)), Size(r)) : Nat}:
  match h:
    case Nt.Home.def{+t, +k}:
      +d = List.length(&2, U32, ds)
      +n = Size(k)
      +m = Size(r)
      Equal.trans(Nat, Size(Then(k, By.Put(Lk.Side.sign(t), Lk.Digits.put(ds, r)))), Nat.add(n, 1n+Size(Lk.Digits.put(ds, r))), Nat.add(Nat.add(d, 1n+n), m), app.len(k, By.Put(Lk.Side.sign(t), Lk.Digits.put(ds, r))),
        (%Equal.sym(Nat, Size(Lk.Digits.put(ds, r)), Nat.add(d, m), digits.size(ds, r)) : {Nat.add(n, 1n+_) == Nat.add(Nat.add(d, 1n+n), m) : Nat};
         (%Equal.sym(Nat, Nat.add(n, 1n+Nat.add(d, m)), 1n+Nat.add(n, Nat.add(d, m)), K.add.succ(n, Nat.add(d, m))) : {_ == Nat.add(Nat.add(d, 1n+n), m) : Nat};
          (%Equal.sym(Nat, Nat.add(d, 1n+n), 1n+Nat.add(d, n), K.add.succ(d, n)) : {1n+Nat.add(n, Nat.add(d, m)) == Nat.add(_, m) : Nat};
           Equal.cong(Nat, Nat, x => 1n+x, Nat.add(n, Nat.add(d, m)), Nat.add(Nat.add(d, n), m), Equal.trans(Nat, Nat.add(n, Nat.add(d, m)), Nat.add(d, Nat.add(n, m)), Nat.add(Nat.add(d, n), m), K.add.swap(d, n, m), Equal.sym(Nat, Nat.add(Nat.add(d, n), m), Nat.add(d, Nat.add(n, m)), K.add.assoc(d, n, m))))))))
    case Nt.Home.rt{}:
      +d = List.length(&2, U32, ds)
      +m = Size(r)
      Equal.trans(Nat, 3n+Size(Lk.Digits.put(ds, By.Put(41, r))), 3n+Nat.add(d, 1n+m), Nat.add(Nat.add(d, 4n), m), Equal.cong(Nat, Nat, x => 3n+x, Size(Lk.Digits.put(ds, By.Put(41, r))), Nat.add(d, 1n+m), digits.size(ds, By.Put(41, r))),
        (%Equal.sym(Nat, Nat.add(d, 1n+m), 1n+Nat.add(d, m), K.add.succ(d, m)) : {3n+_ == Nat.add(Nat.add(d, 4n), m) : Nat};
         (%Equal.sym(Nat, Nat.add(d, 4n), Nat.add(4n, d), K.add.comm(d, 4n)) : {4n+Nat.add(d, m) == Nat.add(_, m) : Nat}; {==})))
