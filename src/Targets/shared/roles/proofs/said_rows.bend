# roles: bytes that fill whole words
# ==================================
#
# A block is a row of words of 8 bytes, and a message can come right after it: then each of the two is at the address of a word.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_input.bend as In
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ./field_spec.bend as S
import ./slots_table.bend as T

# the bytes bs are k words
def Eights(bs: S.Bytes(), k: Nat) -> Data:
  match bs k:
    case Nil{} 0n:
      Unit
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, rest}}}}}}}} 1n+p:
      Eights(rest, p)
    case _ _:
      Empty

def Whole(+bs: S.Bytes()) -> Data:
  Hp.Ex(Nat, k => Eights(bs, k))

def whole.next(-x0: Word(8n), -x1: Word(8n), -x2: Word(8n), -x3: Word(8n), -x4: Word(8n), -x5: Word(8n), -x6: Word(8n), -x7: Word(8n), -rest: S.Bytes(), h: Whole(rest)) -> Whole(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, rest}}}}}}}}):
  (+k, e) = h
  (1n+k, e)

def no.cells(-G: Data, e: {False{} == True{} : Bool}) -> G:
  K.ff(G, e)

def map.some(m: Maybe<&2, B.Cells()>, +w: B.Cell, h: {Maybe.is_some(&2, B.Cells(), Maybe.map(&2, B.Cells(), B.Cells(), ws => Con{w, ws}, m)) == True{} : Bool}) -> {Maybe.is_some(&2, B.Cells(), m) == True{} : Bool}:
  match m h:
    case Some{_} _:
      {==}
    case None{} e:
      e

# LEMMA: the bytes that the law reads as words are whole words
def cells.whole(bs: S.Bytes(), h: {Maybe.is_some(&2, B.Cells(), B.Cells.of(bs)) == True{} : Bool}) -> Whole(bs):
  match bs h:
    case Nil{} _:
      (0n, Unit{})
    case Con{+x0, Nil{}} e:
      no.cells(Whole([x0]), e)
    case Con{+x0, Con{+x1, Nil{}}} e:
      no.cells(Whole([x0, x1]), e)
    case Con{+x0, Con{+x1, Con{+x2, Nil{}}}} e:
      no.cells(Whole([x0, x1, x2]), e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Nil{}}}}} e:
      no.cells(Whole([x0, x1, x2, x3]), e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Nil{}}}}}} e:
      no.cells(Whole([x0, x1, x2, x3, x4]), e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Nil{}}}}}}} e:
      no.cells(Whole([x0, x1, x2, x3, x4, x5]), e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Nil{}}}}}}}} e:
      no.cells(Whole([x0, x1, x2, x3, x4, x5, x6]), e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Con{+x7, +rest}}}}}}}} e:
      whole.next(x0, x1, x2, x3, x4, x5, x6, x7, rest, cells.whole(rest, map.some(B.Cells.of(rest), B.Cell{B.Bytes.word(x0, x1, x2, x3), B.Bytes.word(x4, x5, x6, x7)}, e)))

def body.some(m: Maybe<&2, B.Cells()>, -ns: B.Names, -kids: B.Vals(), -i: B.Item, h: {B.Body.read(ns, kids, m) == Some{i} : Maybe<&2, B.Item>}) -> {Maybe.is_some(&2, B.Cells(), m) == True{} : Bool}:
  match m h:
    case Some{_} _:
      {==}
    case None{} e:
      K.none.some(B.Item, {False{} == True{} : Bool}, i, e)

# LEMMA: so is a block that means something
def block.whole(+bs: S.Bytes(), +ns: B.Names, +kids: B.Vals(), +i: B.Item, h: {B.Body.is(ns, kids, bs) == Some{i} : Maybe<&2, B.Item>}) -> Whole(bs):
  cells.whole(bs, body.some(B.Cells.of(bs), ns, kids, i, h))

# Places
# ------

def eights.words(bs: S.Bytes(), k: Nat, h: Eights(bs, k)) -> {Nt.Byte.words(By.len(bs)) == k : Nat}:
  match bs k h:
    case Nil{} 0n _:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, +rest}}}}}}}} 1n+(+p) h:
      Equal.cong(Nat, Nat, n => 1n+n, Nt.Byte.words(By.len(rest)), p, eights.words(rest, p, h))
    case Nil{} 1n+(+p) e:
      Empty.absurd({Nt.Byte.words(By.len(Nil{})) == 1n+p : Nat}, e)
    case Con{+x0, Nil{}} +q e:
      Empty.absurd({Nt.Byte.words(By.len(Con{x0, Nil{}})) == q : Nat}, e)
    case Con{+x0, Con{+x1, Nil{}}} +q e:
      Empty.absurd({Nt.Byte.words(By.len(Con{x0, Con{x1, Nil{}}})) == q : Nat}, e)
    case Con{+x0, Con{+x1, Con{+x2, Nil{}}}} +q e:
      Empty.absurd({Nt.Byte.words(By.len(Con{x0, Con{x1, Con{x2, Nil{}}}})) == q : Nat}, e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Nil{}}}}} +q e:
      Empty.absurd({Nt.Byte.words(By.len(Con{x0, Con{x1, Con{x2, Con{x3, Nil{}}}}})) == q : Nat}, e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Nil{}}}}}} +q e:
      Empty.absurd({Nt.Byte.words(By.len(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Nil{}}}}}})) == q : Nat}, e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Nil{}}}}}}} +q e:
      Empty.absurd({Nt.Byte.words(By.len(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Nil{}}}}}}})) == q : Nat}, e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Nil{}}}}}}}} +q e:
      Empty.absurd({Nt.Byte.words(By.len(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Nil{}}}}}}}})) == q : Nat}, e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Con{+x7, +rest}}}}}}}} 0n e:
      Empty.absurd({Nt.Byte.words(By.len(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, rest}}}}}}}})) == 0n : Nat}, e)

# the byte after them is the first one of a word
def eights.place(bs: S.Bytes(), k: Nat, +a: Nat, h: Eights(bs, k)) -> {Nt.Place.of(By.len(bs), a) == Nt.Place{Nat.add(k, a), 0n} : Nt.Place}:
  match bs k h:
    case Nil{} 0n _:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, +rest}}}}}}}} 1n+(+p) h:
      %K.add.succ(p, a) : {Nt.Place.of(By.len(rest), 1n+a) == Nt.Place{_, 0n} : Nt.Place}
      eights.place(rest, p, 1n+a, h)
    case Nil{} 1n+(+p) e:
      Empty.absurd({Nt.Place.of(By.len(Nil{}), a) == Nt.Place{Nat.add(1n+p, a), 0n} : Nt.Place}, e)
    case Con{+x0, Nil{}} +q e:
      Empty.absurd({Nt.Place.of(By.len(Con{x0, Nil{}}), a) == Nt.Place{Nat.add(q, a), 0n} : Nt.Place}, e)
    case Con{+x0, Con{+x1, Nil{}}} +q e:
      Empty.absurd({Nt.Place.of(By.len(Con{x0, Con{x1, Nil{}}}), a) == Nt.Place{Nat.add(q, a), 0n} : Nt.Place}, e)
    case Con{+x0, Con{+x1, Con{+x2, Nil{}}}} +q e:
      Empty.absurd({Nt.Place.of(By.len(Con{x0, Con{x1, Con{x2, Nil{}}}}), a) == Nt.Place{Nat.add(q, a), 0n} : Nt.Place}, e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Nil{}}}}} +q e:
      Empty.absurd({Nt.Place.of(By.len(Con{x0, Con{x1, Con{x2, Con{x3, Nil{}}}}}), a) == Nt.Place{Nat.add(q, a), 0n} : Nt.Place}, e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Nil{}}}}}} +q e:
      Empty.absurd({Nt.Place.of(By.len(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Nil{}}}}}}), a) == Nt.Place{Nat.add(q, a), 0n} : Nt.Place}, e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Nil{}}}}}}} +q e:
      Empty.absurd({Nt.Place.of(By.len(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Nil{}}}}}}}), a) == Nt.Place{Nat.add(q, a), 0n} : Nt.Place}, e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Nil{}}}}}}}} +q e:
      Empty.absurd({Nt.Place.of(By.len(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Nil{}}}}}}}}), a) == Nt.Place{Nat.add(q, a), 0n} : Nt.Place}, e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Con{+x7, +rest}}}}}}}} 0n e:
      Empty.absurd({Nt.Place.of(By.len(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, rest}}}}}}}}), a) == Nt.Place{Nat.add(0n, a), 0n} : Nt.Place}, e)

def eights.app(bs: S.Bytes(), k: Nat, +cs: S.Bytes(), h: Eights(bs, k)) -> {Nt.Bytes.words(S.Plus(bs, cs)) == List.append(&2, Nt.Wd, Nt.Bytes.words(bs), Nt.Bytes.words(cs)) : T.Mem()}:
  match bs k h:
    case Nil{} 0n _:
      {==}
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Con{+x7, +rest}}}}}}}} 1n+(+p) h:
      Equal.cong(T.Mem(), T.Mem(), ws => Con{Nt.Wd.raw{[x0, x1, x2, x3, x4, x5, x6, x7]}, ws}, Nt.Bytes.words(S.Plus(rest, cs)), List.append(&2, Nt.Wd, Nt.Bytes.words(rest), Nt.Bytes.words(cs)), eights.app(rest, p, cs, h))
    case Nil{} 1n+(+p) e:
      Empty.absurd({Nt.Bytes.words(S.Plus(Nil{}, cs)) == List.append(&2, Nt.Wd, Nt.Bytes.words(Nil{}), Nt.Bytes.words(cs)) : T.Mem()}, e)
    case Con{+x0, Nil{}} +q e:
      Empty.absurd({Nt.Bytes.words(S.Plus(Con{x0, Nil{}}, cs)) == List.append(&2, Nt.Wd, Nt.Bytes.words(Con{x0, Nil{}}), Nt.Bytes.words(cs)) : T.Mem()}, e)
    case Con{+x0, Con{+x1, Nil{}}} +q e:
      Empty.absurd({Nt.Bytes.words(S.Plus(Con{x0, Con{x1, Nil{}}}, cs)) == List.append(&2, Nt.Wd, Nt.Bytes.words(Con{x0, Con{x1, Nil{}}}), Nt.Bytes.words(cs)) : T.Mem()}, e)
    case Con{+x0, Con{+x1, Con{+x2, Nil{}}}} +q e:
      Empty.absurd({Nt.Bytes.words(S.Plus(Con{x0, Con{x1, Con{x2, Nil{}}}}, cs)) == List.append(&2, Nt.Wd, Nt.Bytes.words(Con{x0, Con{x1, Con{x2, Nil{}}}}), Nt.Bytes.words(cs)) : T.Mem()}, e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Nil{}}}}} +q e:
      Empty.absurd({Nt.Bytes.words(S.Plus(Con{x0, Con{x1, Con{x2, Con{x3, Nil{}}}}}, cs)) == List.append(&2, Nt.Wd, Nt.Bytes.words(Con{x0, Con{x1, Con{x2, Con{x3, Nil{}}}}}), Nt.Bytes.words(cs)) : T.Mem()}, e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Nil{}}}}}} +q e:
      Empty.absurd({Nt.Bytes.words(S.Plus(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Nil{}}}}}}, cs)) == List.append(&2, Nt.Wd, Nt.Bytes.words(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Nil{}}}}}}), Nt.Bytes.words(cs)) : T.Mem()}, e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Nil{}}}}}}} +q e:
      Empty.absurd({Nt.Bytes.words(S.Plus(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Nil{}}}}}}}, cs)) == List.append(&2, Nt.Wd, Nt.Bytes.words(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Nil{}}}}}}}), Nt.Bytes.words(cs)) : T.Mem()}, e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Nil{}}}}}}}} +q e:
      Empty.absurd({Nt.Bytes.words(S.Plus(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Nil{}}}}}}}}, cs)) == List.append(&2, Nt.Wd, Nt.Bytes.words(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Nil{}}}}}}}}), Nt.Bytes.words(cs)) : T.Mem()}, e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Con{+x7, +rest}}}}}}}} 0n e:
      Empty.absurd({Nt.Bytes.words(S.Plus(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, rest}}}}}}}}, cs)) == List.append(&2, Nt.Wd, Nt.Bytes.words(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, rest}}}}}}}}), Nt.Bytes.words(cs)) : T.Mem()}, e)
# Memory
# ------

def Tail(ws: T.Mem()) -> T.Mem():
  match ws:
    case Con{_, rest}:
      rest
    case Nil{}:
      Nil{}

def tail.eq(-v: Nt.Wd, -w: Nt.Wd, -vs: T.Mem(), -ws: T.Mem(), h: {Con{v, vs} == Con{w, ws} : T.Mem()}) -> {vs == ws : T.Mem()}:
  Equal.cong(T.Mem(), T.Mem(), xs => Tail(xs), Con{v, vs}, Con{w, ws}, h)

def app(xs: T.Mem(), ys: T.Mem()) -> T.Mem():
  List.append(&2, Nt.Wd, xs, ys)

def words.join(+x: Nt.Wd, +rest: T.Mem(), +ys: T.Mem(), +k: Nat, +m: T.Mem(), +a: Nat, e: {Nt.Mem.get(m, a) == x : Nt.Wd}, h: Gc.And({Hp.Mem.words(Me.len(rest), m, 1n+a) == rest : T.Mem()}, {Hp.Mem.words(k, m, Nat.add(Me.len(rest), 1n+a)) == ys : T.Mem()})) ->
  Gc.And({Con{Nt.Mem.get(m, a), Hp.Mem.words(Me.len(rest), m, 1n+a)} == Con{x, rest} : T.Mem()}, {Hp.Mem.words(k, m, 1n+Nat.add(Me.len(rest), a)) == ys : T.Mem()}):
  (one, two) = h
  (Me.words.eq(Nt.Mem.get(m, a), x, Hp.Mem.words(Me.len(rest), m, 1n+a), rest, e, one), (%K.add.succ(Me.len(rest), a) : {Hp.Mem.words(k, m, _) == ys : T.Mem()}; two))

# the words of a row and those after it
def words.split(xs: T.Mem(), +ys: T.Mem(), +k: Nat, +m: T.Mem(), +a: Nat, h: {Hp.Mem.words(Nat.add(Me.len(xs), k), m, a) == app(xs, ys) : T.Mem()}) -> Gc.And({Hp.Mem.words(Me.len(xs), m, a) == xs : T.Mem()}, {Hp.Mem.words(k, m, Nat.add(Me.len(xs), a)) == ys : T.Mem()}):
  match xs h:
    case Nil{} h:
      ({==}, h)
    case Con{+x, +rest} +h:
      +n = Me.len(rest)
      words.join(x, rest, ys, k, m, a, By.first(app(rest, ys), Hp.Mem.words(Nat.add(n, k), m, 1n+a), Nt.Mem.get(m, a), x, h), words.split(rest, ys, k, m, 1n+a, tail.eq(Nt.Mem.get(m, a), x, Hp.Mem.words(Nat.add(n, k), m, 1n+a), app(rest, ys), h)))

def raw.len(+bs: S.Bytes()) -> {Me.len(Nt.Bytes.words(bs)) == Nt.Byte.words(By.len(bs)) : Nat}:
  In.bytes.len(bs)

def len.app(xs: T.Mem(), +ys: T.Mem()) -> {Me.len(app(xs, ys)) == Nat.add(Me.len(xs), Me.len(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Me.len(app(rest, ys)), Nat.add(Me.len(rest), Me.len(ys)), len.app(rest, ys))

def rows.of(+bs: S.Bytes(), +k: Nat, +cs: S.Bytes(), +m: T.Mem(), +a: Nat, +w: Eights(bs, k), +ex: {Me.len(Nt.Bytes.words(bs)) == k : Nat},
  h: Gc.And({Hp.Mem.words(Me.len(Nt.Bytes.words(bs)), m, a) == Nt.Bytes.words(bs) : T.Mem()}, {Hp.Mem.words(Nt.Byte.words(By.len(cs)), m, Nat.add(Me.len(Nt.Bytes.words(bs)), a)) == Nt.Bytes.words(cs) : T.Mem()})) -> Gc.And(By.words(bs, m, a), By.words(cs, m, Nat.add(k, a))):
  (one, two) = h
  ((%raw.len(bs) : {Hp.Mem.words(_, m, a) == Nt.Bytes.words(bs) : T.Mem()}; one), (%ex : {Hp.Mem.words(Nt.Byte.words(By.len(cs)), m, Nat.add(_, a)) == Nt.Bytes.words(cs) : T.Mem()}; two))

# LEMMA: whole words and then other bytes, as two rows
def two.rows(+bs: S.Bytes(), +k: Nat, +cs: S.Bytes(), +m: T.Mem(), +a: Nat, +w: Eights(bs, k), h: By.words(S.Plus(bs, cs), m, a)) -> Gc.And(By.words(bs, m, a), By.words(cs, m, Nat.add(k, a))):
  +xs = {Nt.Bytes.words(bs) : T.Mem()}
  +ys = {Nt.Bytes.words(cs) : T.Mem()}
  +all = S.Plus(bs, cs)
  +j = Nt.Byte.words(By.len(cs))
  +ex = {Equal.trans(Nat, Me.len(xs), Nt.Byte.words(By.len(bs)), k, raw.len(bs), eights.words(bs, k, w)) : {Me.len(xs) == k : Nat}}
  +ea = {eights.app(bs, k, cs, w) : {Nt.Bytes.words(all) == app(xs, ys) : T.Mem()}}
  +en = {Equal.trans(Nat, Nt.Byte.words(By.len(all)), Me.len(app(xs, ys)), Nat.add(Me.len(xs), j), (%ea : {Nt.Byte.words(By.len(all)) == Me.len(_) : Nat}; Equal.sym(Nat, Me.len(Nt.Bytes.words(all)), Nt.Byte.words(By.len(all)), raw.len(all))),
    (%raw.len(cs) : {Me.len(app(xs, ys)) == Nat.add(Me.len(xs), _) : Nat}; len.app(xs, ys))) : {Nt.Byte.words(By.len(all)) == Nat.add(Me.len(xs), j) : Nat}}
  rows.of(bs, k, cs, m, a, w, ex, words.split(xs, ys, j, m, a, (%en : {Hp.Mem.words(_, m, a) == app(xs, ys) : T.Mem()}; %ea : {Hp.Mem.words(Nt.Byte.words(By.len(all)), m, a) == _ : T.Mem()}; h)))

# Bytes that are there already
# ----------------------------

# a word that the host or a role put, and not one of a memory where nothing was written
def Is.put(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.raw{Con{_, _}}:
      True{}
    case _:
      False{}

def All.put(ws: T.Mem()) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{w, rest}:
      Is.put(w) && All.put(rest)

def bytes.put(bs: S.Bytes()) -> {All.put(Nt.Bytes.words(bs)) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, Nil{}}}:
      {==}
    case Con{_, Con{_, Con{_, Nil{}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Nil{}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, +rest}}}}}}}}:
      bytes.put(rest)

def set.same(m: T.Mem(), i: Nat, +w: Nt.Wd, +e: {Nt.Mem.get(m, i) == w : Nt.Wd}, +full: {Is.put(w) == True{} : Bool}) -> {Nt.Wds.set(m, i, w) == m : T.Mem()}:
  match m i e:
    case Nil{} 0n +e:
      K.ff({Nt.Wds.set(Nil{}, 0n, w) == Nil{} : T.Mem()}, (%Equal.sym(Nt.Wd, Nt.Wd.raw{Nil{}}, w, e) : {Is.put(_) == True{} : Bool}; full))
    case Nil{} 1n+(+p) +e:
      K.ff({Nt.Wds.set(Nil{}, 1n+p, w) == Nil{} : T.Mem()}, (%Equal.sym(Nt.Wd, Nt.Wd.raw{Nil{}}, w, e) : {Is.put(_) == True{} : Bool}; full))
    case Con{+x, +rest} 0n +e:
      %e : {Con{_, rest} == Con{x, rest} : T.Mem()}
      {==}
    case Con{+x, +rest} 1n+(+p) +e:
      Equal.cong(T.Mem(), T.Mem(), r => Con{x, r}, Nt.Wds.set(rest, p, w), rest, set.same(rest, p, w, e, full))

def put.same(ws: T.Mem(), +m: T.Mem(), +a: Nat, +h: {Hp.Mem.words(Me.len(ws), m, a) == ws : T.Mem()}, +full: {All.put(ws) == True{} : Bool}) -> {Nt.Mem.put(ws, m, a) == m : T.Mem()}:
  match ws h full:
    case Nil{} _ _:
      {==}
    case Con{+w, +rest} +h +full:
      +n = Me.len(rest)
      %Equal.sym(T.Mem(), Nt.Wds.set(m, a, w), m, set.same(m, a, w, By.first(rest, Hp.Mem.words(n, m, 1n+a), Nt.Mem.get(m, a), w, h), K.and.l(Is.put(w), All.put(rest), full))) : {Nt.Mem.put(rest, _, 1n+a) == m : T.Mem()}
      put.same(rest, m, 1n+a, tail.eq(Nt.Mem.get(m, a), w, Hp.Mem.words(n, m, 1n+a), rest, h), K.and.r(Is.put(w), All.put(rest), full))

# LEMMA: bytes that the memory has are put already
def with.same(+bs: S.Bytes(), +m: T.Mem(), +a: Nat, h: By.words(bs, m, a)) -> {S.Mem.with(bs, m, a) == m : T.Mem()}:
  put.same(Nt.Bytes.words(bs), m, a, (%Equal.sym(Nat, Me.len(Nt.Bytes.words(bs)), Nt.Byte.words(By.len(bs)), raw.len(bs)) : {Hp.Mem.words(_, m, a) == Nt.Bytes.words(bs) : T.Mem()}; h), bytes.put(bs))
