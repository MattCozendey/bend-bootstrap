# roles: what the blocks and the notes of a helper mean
# =====================================================
#
# pack_spec.bend says where the block of each value is, and which notes and entries the message has. FACT reads: the host reads all entries. FACT tells: each
# note that is ready names a block with the value of its call, and a call without a value has the other note.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/arr_half.bend as Hf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../Pair/role.bend as Ro
import ../../../Pair/body.bend as B
import ../../../Pair/proofs/link/tables.bend as Tb
import ./slots_table.bend as T
import ./block_spec.bend as S
import ./block_sense.bend as Se
import ./fits_spec.bend as Fs
import ./said_ask.bend as Sk
import ./said_put.bend as Pt
import ./pack_spec.bend as Ps
import ./read_cell.bend as Rc
import ./talk_held.bend as Th
import ./state.bend as Sa
import ./steps.bend as Sp

# The two lists of calls
# ----------------------

# the word of a call that is done: its value, or the word that no value has
def Value.is(v: Maybe<&2, Fl.Val>, +x: Fl.Val) -> Data:
  match v:
    case Some{+u}: Gc.And({x == u : Fl.Val}, Ss.T(Fl.Val.is_term(u)))
    case None{}: {x == Sa.Fun.val(Nt.Fn.rt{Sl.Rt.done()}) : Fl.Val}

# cs: the calls as the writer has them, ds and vs: as the state of a helper has them
def Same(cs: Ps.Calls(), ds: List<&2, Th.Call>, vs: List<&2, Maybe<&2, Fl.Val>>) -> Data:
  match cs ds vs:
    case Nil{} Nil{} Nil{}: Unit
    case Con{Ps.Call{+t, +x, _}, rest} Con{Th.Call{+k, _}, more} Con{+v, us}: Gc.And({t == k : U32}, Gc.And(Value.is(v, x), Same(rest, more, us)))
    case _ _ _: Empty

# a value with a block has no function in it
def Owned(cs: Ps.Calls(), os: Ps.Outs()) -> Data:
  match cs os:
    case Con{Ps.Call{_, +x, _}, rest} Con{Some{_}, more}: Gc.And({Fs.Val.is_own(x) == True{} : Bool}, Owned(rest, more))
    case Con{_, rest} Con{None{}, more}: Owned(rest, more)
    case _ _: Unit

# FACT: the blocks say so
def owned(cs: Ps.Calls(), os: Ps.Outs(), +m: T.Mem(), +bn: B.Names, +end: Nat, h: Ps.Blocks(cs, os, m, bn, end)) -> Owned(cs, os):
  match cs os h:
    case Con{Ps.Call{_, +x, _}, +rest} Con{Some{Ps.Block{+p, +bs}}, +more} Tuple{Tuple{_, Tuple{_, own}}, h2}: (own, owned(rest, more, m, bn, end, h2))
    case Con{_, +rest} Con{None{}, +more} h2: owned(rest, more, m, bn, end, h2)
    case Nil{} _ _: Unit{}
    case Con{_, _} Nil{} _: Unit{}

# The table after the entries
# ---------------------------

def Key(+k: Nat) -> U32:
  U32.from_nat(k)

def Spot(+p: Nat, +bs: List<&2, Word(8n)>) -> Ro.Spot:
  Ro.Spot{Nat.mul(8n, p), By.len(bs)}

def Item(+x: Fl.Val) -> B.Item:
  B.Item.val{S.Val.sent(x)}

def Put(cs: Ps.Calls(), os: Ps.Outs(), +k: Nat, +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>) -> Ro.Sent:
  match cs os:
    case Con{Ps.Call{_, +x, _}, rest} Con{Some{Ps.Block{+p, +bs}}, more}: Put(rest, more, 1n+k, Ro.Table.put(~B.Item, sent, Key(k), Item(x)), Con{Spot(p, bs), lent})
    case Con{_, rest} Con{None{}, more}: Put(rest, more, k, sent, lent)
    case _ _: Ro.Sent{sent, lent}

# the entries of these calls alone
def Ents(cs: Ps.Calls(), os: Ps.Outs(), +k: Nat) -> List<&2, Ro.Entry>:
  match cs os:
    case Con{_, rest} Con{Some{Ps.Block{+p, +bs}}, more}: Con{Ps.Entry(p, bs, k), Ents(rest, more, 1n+k)}
    case Con{_, rest} Con{None{}, more}: Ents(rest, more, k)
    case _ _: Nil{}

def Cat(+xs: List<&2, Ro.Entry>, +ys: List<&2, Ro.Entry>) -> List<&2, Ro.Entry>:
  List.append(&2, Ro.Entry, xs, ys)

def cat.one(xs: List<&2, Ro.Entry>, +y: Ro.Entry, +zs: List<&2, Ro.Entry>) -> {Cat(Cat(xs, [y]), zs) == Cat(xs, Con{y, zs}) : List<&2, Ro.Entry>}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}: Equal.cong(List<&2, Ro.Entry>, List<&2, Ro.Entry>, l => Con{x, l}, Cat(Cat(rest, [y]), zs), Cat(rest, Con{y, zs}), cat.one(rest, y, zs))

def cat.nil(xs: List<&2, Ro.Entry>) -> {Cat(xs, Nil{}) == xs : List<&2, Ro.Entry>}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}: Equal.cong(List<&2, Ro.Entry>, List<&2, Ro.Entry>, l => Con{x, l}, Cat(rest, Nil{}), rest, cat.nil(rest))

def ents(cs: Ps.Calls(), os: Ps.Outs(), +k: Nat, +es: List<&2, Ro.Entry>) -> {Ps.Entries(cs, os, k, es) == Cat(es, Ents(cs, os, k)) : List<&2, Ro.Entry>}:
  match cs os:
    case Con{_, +rest} Con{Some{Ps.Block{+p, +bs}}, +more}:
      Equal.trans(List<&2, Ro.Entry>, Ps.Entries(rest, more, 1n+k, Cat(es, [Ps.Entry(p, bs, k)])), Cat(Cat(es, [Ps.Entry(p, bs, k)]), Ents(rest, more, 1n+k)), Cat(es, Con{Ps.Entry(p, bs, k), Ents(rest, more, 1n+k)}),
        ents(rest, more, 1n+k, Cat(es, [Ps.Entry(p, bs, k)])), cat.one(es, Ps.Entry(p, bs, k), Ents(rest, more, 1n+k)))
    case Con{_, +rest} Con{None{}, +more}: ents(rest, more, k, es)
    case Nil{} _: Equal.sym(List<&2, Ro.Entry>, Cat(es, Nil{}), es, cat.nil(es))
    case Con{_, _} Nil{}: Equal.sym(List<&2, Ro.Entry>, Cat(es, Nil{}), es, cat.nil(es))

# The host reads them
# -------------------

def Read(+es: List<&2, Ro.Entry>, +bn: B.Names, +x: Sa.Cell, +s: Maybe<&2, Ro.Sent>) -> Maybe<&2, Ro.Sent>:
  Ro.Entries.read(~Sa.Cell, ~Sa.Cell.read, es, bn, x, s)

# the role with the memory m
def At(+prog: Nt.Program, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng) -> Sa.Cell:
  Sa.Cell{prog, Hp.State.of(m, r, g)}

def End(+g: Hp.Eng) -> Nat:
  Nat.mul(Hp.Eng.pages(g), Nt.Page.words())

def reads.go(cs: Ps.Calls(), os: Ps.Outs(), +k: Nat, +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +bn: B.Names, +prog: Nt.Program, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, h: Ps.Blocks(cs, os, m, bn, End(g))) -> {Read(Ents(cs, os, k), bn, At(prog, m, r, g), Some{Ro.Sent{sent, lent}}) == Some{Put(cs, os, k, sent, lent)} : Maybe<&2, Ro.Sent>}:
  match cs os h:
    case Nil{} _ _: {==}
    case Con{Ps.Call{+t, +x, +w}, +rest} Con{Some{Ps.Block{+p, +bs}}, +more} Tuple{Tuple{Tuple{+hw, +hi}, Tuple{+hb, _}}, +h2}:
      Equal.trans(Maybe<&2, Ro.Sent>, Read(Con{Ps.Entry(p, bs, k), Ents(rest, more, 1n+k)}, bn, At(prog, m, r, g), Some{Ro.Sent{sent, lent}}), Read(Ents(rest, more, 1n+k), bn, At(prog, m, r, g), Some{Ro.Sent{Ro.Table.put(~B.Item, sent, Key(k), Item(x)), Con{Spot(p, bs), lent}}}),
        Some{Put(rest, more, 1n+k, Ro.Table.put(~B.Item, sent, Key(k), Item(x)), Con{Spot(p, bs), lent})},
        Rc.entry.read(Ents(rest, more, 1n+k), bn, At(prog, m, r, g), sent, lent, Nat.mul(8n, p), By.len(bs), Key(k), bs, Item(x), Rc.cell.read(bs, p, prog, m, r, g, hw, hi), K.eq.refl(By.len(bs)), hb),
        reads.go(rest, more, 1n+k, Ro.Table.put(~B.Item, sent, Key(k), Item(x)), Con{Spot(p, bs), lent}, bn, prog, m, r, g, h2))
    case Con{Ps.Call{+t, +x, +w}, +rest} Con{None{}, +more} h1: reads.go(rest, more, k, sent, lent, bn, prog, m, r, g, h1)
    case Con{Ps.Call{+t, +x, +w}, +rest} Nil{} _: {==}

# FACT: the host reads all entries of the message, from the talk with the blocks sent
def reads(+cs: Ps.Calls(), +os: Ps.Outs(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +bn: B.Names, +prog: Nt.Program, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, h: Ps.Blocks(cs, os, m, bn, End(g))) -> {Read(Ps.Entries(cs, os, 0n, Nil{}), bn, At(prog, m, r, g), Some{Ro.Sent{sent, lent}}) == Some{Put(cs, os, 0n, sent, lent)} : Maybe<&2, Ro.Sent>}:
  %Equal.sym(List<&2, Ro.Entry>, Ps.Entries(cs, os, 0n, Nil{}), Ents(cs, os, 0n), ents(cs, os, 0n, Nil{})) : {Read(_, bn, At(prog, m, r, g), Some{Ro.Sent{sent, lent}}) == Some{Put(cs, os, 0n, sent, lent)} : Maybe<&2, Ro.Sent>}
  reads.go(cs, os, 0n, sent, lent, bn, prog, m, r, g, h)

# A later key is another one
# --------------------------

def key.fits(+k: Nat, +h: Gc.Le(k, 64n)) -> {Nt.Nat.fits(k) == True{} : Bool}:
  Pt.fits.few(k, 64n, h, ({==}, {==}))

def key.if(c: Bool, +a: Nat, +b: Nat, +lt: Gc.Lt(a, b), +hb: Gc.Le(b, 64n), +e: {U32.is_eq(Key(b), Key(a)) == c : Bool}) -> {c == False{} : Bool}:
  match c e:
    case False{} _: {==}
    case True{} +e1:
      +q = {Equal.trans(Nat, b, U32.to_nat(Key(b)), a, Equal.sym(Nat, U32.to_nat(Key(b)), b, Hf.nat.back(b, key.fits(b, hb))), Equal.trans(Nat, U32.to_nat(Key(b)), U32.to_nat(Key(a)), a, Equal.cong(U32, Nat, u => U32.to_nat(u), Key(b), Key(a), Np.eq.of(Key(b), Key(a), e1)),
        Hf.nat.back(a, key.fits(a, K.le.trans(a, b, 64n, K.lt.weak(a, b, lt), hb))))) : {b == a : Nat}}
      Equal.trans(Bool, True{}, Nat.is_eq(a, a), False{}, Equal.sym(Bool, Nat.is_eq(a, a), True{}, K.eq.refl(a)), K.lt.ne(a, a, (%q : Gc.Lt(a, _); lt)))

def key.ne(+a: Nat, +b: Nat, +lt: Gc.Lt(a, b), +hb: Gc.Le(b, 64n)) -> {U32.is_eq(Key(b), Key(a)) == False{} : Bool}:
  key.if(U32.is_eq(Key(b), Key(a)), a, b, lt, hb, {==})

def Got(s: Ro.Sent, +j: U32) -> Maybe<&2, B.Item>:
  match s:
    case Ro.Sent{sent, _}: Ro.Table.get(~B.Item, sent, j)

# so many keys come from k on
def Few(+cs: Ps.Calls(), +k: Nat) -> Data:
  Gc.Le(Nat.add(List.length(&2, Ps.Call, cs), k), 64n)

def few.next(+n: Nat, +k: Nat, +h: Gc.Le(1n+Nat.add(n, k), 64n)) -> Gc.Le(Nat.add(n, 1n+k), 64n):
  %Equal.sym(Nat, Nat.add(n, 1n+k), 1n+Nat.add(n, k), K.add.succ(n, k)) : Gc.Le(_, 64n)
  h

def few.less(+n: Nat, +k: Nat, +h: Gc.Le(1n+Nat.add(n, k), 64n)) -> Gc.Le(Nat.add(n, k), 64n):
  K.le.trans(Nat.add(n, k), 1n+Nat.add(n, k), 64n, L.le.up(1n, Nat.add(n, k)), h)

def few.key(+n: Nat, +k: Nat, +h: Gc.Le(1n+Nat.add(n, k), 64n)) -> Gc.Le(k, 64n):
  K.le.trans(k, 1n+Nat.add(n, k), 64n, L.le.up(1n+n, k), h)

# FACT: the item of a key before k stays
def put.stays(cs: Ps.Calls(), os: Ps.Outs(), +k: Nat, +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +j: Nat, +lt: Gc.Lt(j, k), +few: Few(cs, k)) -> {Got(Put(cs, os, k, sent, lent), Key(j)) == Ro.Table.get(~B.Item, sent, Key(j)) : Maybe<&2, B.Item>}:
  match cs os few:
    case Nil{} _ _: {==}
    case Con{Ps.Call{+t, +x, +w}, +rest} Con{Some{Ps.Block{+p, +bs}}, +more} +f1:
      +n = {List.length(&2, Ps.Call, rest) : Nat}
      +t2 = {Ro.Table.put(~B.Item, sent, Key(k), Item(x)) : Ro.Blocks()}
      Equal.trans(Maybe<&2, B.Item>, Got(Put(rest, more, 1n+k, t2, Con{Spot(p, bs), lent}), Key(j)), Ro.Table.get(~B.Item, t2, Key(j)), Ro.Table.get(~B.Item, sent, Key(j)),
        put.stays(rest, more, 1n+k, t2, Con{Spot(p, bs), lent}, j, K.lt.succ(j, k, lt), few.next(n, k, f1)),
        (%key.ne(j, k, lt, few.key(n, k, f1)) : {Ro.Table.get(~B.Item, t2, Key(j)) == Tb.pick(B.Item, _, Some{Item(x)}, Ro.Table.get(~B.Item, sent, Key(j))) : Maybe<&2, B.Item>}; Tb.table.put(~B.Item, sent, Key(k), Item(x), Key(j))))
    case Con{Ps.Call{+t, +x, +w}, +rest} Con{None{}, +more} +f1: put.stays(rest, more, k, sent, lent, j, lt, few.less(List.length(&2, Ps.Call, rest), k, f1))
    case Con{Ps.Call{+t, +x, +w}, +rest} Nil{} _: {==}

def put.own(+sent: Ro.Blocks(), +k: U32, +x: B.Item) -> {Ro.Table.get(~B.Item, Ro.Table.put(~B.Item, sent, k, x), k) == Some{x} : Maybe<&2, B.Item>}:
  %Np.eq.same(k) : {Ro.Table.get(~B.Item, Ro.Table.put(~B.Item, sent, k, x), k) == Tb.pick(B.Item, _, Some{x}, Ro.Table.get(~B.Item, sent, k)) : Maybe<&2, B.Item>}
  Tb.table.put(~B.Item, sent, k, x, k)

# The notes
# ---------

def ready.of(s: Ro.Sent, +k: U32, +j: U32, +x: Fl.Val, +e: {Got(s, j) == Some{B.Item.val{x}} : Maybe<&2, B.Item>}, +tm: Ss.T(Fl.Val.is_term(x))) -> Sp.Note.tells(Ro.Note.ready{k, j}, k, Some{x}, s):
  match s e:
    case Ro.Sent{+sent, _} +e1: ({==}, (x, (Equal.cong(Maybe<&2, B.Item>, Maybe<&2, Fl.Val>, m => Ro.Item.value(m), Ro.Table.get(~B.Item, sent, j), Some{B.Item.val{x}}, e1), (tm, Inl{{==}}))))

# the note of a call with a block
def note.some(v: Maybe<&2, Fl.Val>, +x: Fl.Val, +s: Ro.Sent, +t: U32, +k: U32, +j: U32, +et: {t == k : U32}, +own: {Fs.Val.is_own(x) == True{} : Bool}, +e: {Got(s, j) == Some{Item(x)} : Maybe<&2, B.Item>}, h: Value.is(v, x)) -> Sp.Note.tells(Ro.Note.ready{t, j}, k, v, s):
  match v h:
    case Some{+u} Tuple{+eu, +tm}:
      %et : Sp.Note.tells(Ro.Note.ready{t, j}, _, Some{u}, s)
      +e2 = {(%eu : {Got(s, j) == Some{Item(_)} : Maybe<&2, B.Item>}; e) : {Got(s, j) == Some{Item(u)} : Maybe<&2, B.Item>}}
      ready.of(s, t, j, u, (%Se.term.same(u, tm) : {Got(s, j) == Some{B.Item.val{_}} : Maybe<&2, B.Item>}; e2), tm)
    case None{} +ex: K.ft(Sp.Note.tells(Ro.Note.ready{t, j}, k, None{}, s), Equal.trans(Bool, True{}, Fs.Val.is_own(x), False{}, Equal.sym(Bool, Fs.Val.is_own(x), True{}, own), Equal.cong(Fl.Val, Bool, z => Fs.Val.is_own(z), x, Sa.Fun.val(Nt.Fn.rt{Sl.Rt.done()}), ex)))

def Tells(+ns: List<&2, Ro.Note>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +s: Ro.Sent) -> Data:
  Sp.Notes.tell(ns, ds, vs, s)

def tells.go(cs: Ps.Calls(), os: Ps.Outs(), ds: List<&2, Th.Call>, vs: List<&2, Maybe<&2, Fl.Val>>, +k: Nat, +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +m: T.Mem(), +bn: B.Names, +end: Nat, +ns: List<&2, Ro.Note>, +d0: List<&2, Th.Call>, +v0: List<&2, Maybe<&2, Fl.Val>>, +few: Few(cs, k),
  b: Ps.Blocks(cs, os, m, bn, end), o: Owned(cs, os), h: Same(cs, ds, vs), g: Tells(ns, d0, v0, Put(cs, os, k, sent, lent))) -> Tells(Ps.Notes(cs, os, k, ns), List.reverse.go(&2, Th.Call, ds, d0), List.reverse.go(&2, Maybe<&2, Fl.Val>, vs, v0), Put(cs, os, k, sent, lent)):
  match cs os ds vs few b o h g:
    case Nil{} Nil{} Nil{} Nil{} _ _ _ _ g1: g1
    case Con{Ps.Call{+t, +x, +w}, +rest} Con{Some{Ps.Block{+p, +bs}}, +more} Con{Th.Call{+j, +o1}, +ds1} Con{+v, +vs1} +f1 Tuple{_, b1} Tuple{+own, o2} Tuple{+et, Tuple{a, h1}} g1:
      +n = {List.length(&2, Ps.Call, rest) : Nat}
      +t2 = {Ro.Table.put(~B.Item, sent, Key(k), Item(x)) : Ro.Blocks()}
      +sf = {Put(rest, more, 1n+k, t2, Con{Spot(p, bs), lent}) : Ro.Sent}
      +e = {Equal.trans(Maybe<&2, B.Item>, Got(sf, Key(k)), Ro.Table.get(~B.Item, t2, Key(k)), Some{Item(x)}, put.stays(rest, more, 1n+k, t2, Con{Spot(p, bs), lent}, k, K.lt.next(k), few.next(n, k, f1)), put.own(sent, Key(k), Item(x))) : {Got(sf, Key(k)) == Some{Item(x)} : Maybe<&2, B.Item>}}
      tells.go(rest, more, ds1, vs1, 1n+k, t2, Con{Spot(p, bs), lent}, m, bn, end, Con{Ro.Note.ready{t, Key(k)}, ns}, Con{Th.Call{j, o1}, d0}, Con{v, v0}, few.next(n, k, f1), b1, o2, h1, (note.some(v, x, sf, t, j, Key(k), et, own, e, a), g1))
    case Con{Ps.Call{+t, +x, +w}, +rest} Con{None{}, +more} Con{Th.Call{+j, +o1}, +ds1} Con{+v, +vs1} +f1 b1 o2 Tuple{+et, Tuple{_, h1}} g1:
      tells.go(rest, more, ds1, vs1, k, sent, lent, m, bn, end, Con{Ro.Note.none{t}, ns}, Con{Th.Call{j, o1}, d0}, Con{v, v0}, few.less(List.length(&2, Ps.Call, rest), k, f1), b1, o2, h1, (et, g1))
    case Nil{} Con{+y, +more} +ds1 +vs1 _ b1 _ _ _: Empty.absurd(Tells(Ps.Notes(Nil{}, Con{y, more}, k, ns), List.reverse.go(&2, Th.Call, ds1, d0), List.reverse.go(&2, Maybe<&2, Fl.Val>, vs1, v0), Put(Nil{}, Con{y, more}, k, sent, lent)), b1)
    case Nil{} Nil{} Con{+d, +ds1} +vs1 _ _ _ h1 _: Empty.absurd(Tells(Ps.Notes(Nil{}, Nil{}, k, ns), List.reverse.go(&2, Th.Call, Con{d, ds1}, d0), List.reverse.go(&2, Maybe<&2, Fl.Val>, vs1, v0), Put(Nil{}, Nil{}, k, sent, lent)), h1)
    case Nil{} Nil{} Nil{} Con{+v, +vs1} _ _ _ h1 _: Empty.absurd(Tells(Ps.Notes(Nil{}, Nil{}, k, ns), List.reverse.go(&2, Th.Call, Nil{}, d0), List.reverse.go(&2, Maybe<&2, Fl.Val>, Con{v, vs1}, v0), Put(Nil{}, Nil{}, k, sent, lent)), h1)
    case Con{Ps.Call{+t, +x, +w}, +rest} Nil{} +ds1 +vs1 _ b1 _ _ _: Empty.absurd(Tells(Ps.Notes(Con{Ps.Call{t, x, w}, rest}, Nil{}, k, ns), List.reverse.go(&2, Th.Call, ds1, d0), List.reverse.go(&2, Maybe<&2, Fl.Val>, vs1, v0), Put(Con{Ps.Call{t, x, w}, rest}, Nil{}, k, sent, lent)), b1)
    case Con{Ps.Call{+t, +x, +w}, +rest} Con{Some{Ps.Block{+p, +bs}}, +more} Nil{} +vs1 _ _ _ h1 _: Empty.absurd(Tells(Ps.Notes(Con{Ps.Call{t, x, w}, rest}, Con{Some{Ps.Block{p, bs}}, more}, k, ns), List.reverse.go(&2, Th.Call, Nil{}, d0), List.reverse.go(&2, Maybe<&2, Fl.Val>, vs1, v0), Put(Con{Ps.Call{t, x, w}, rest}, Con{Some{Ps.Block{p, bs}}, more}, k, sent, lent)), h1)
    case Con{Ps.Call{+t, +x, +w}, +rest} Con{Some{Ps.Block{+p, +bs}}, +more} Con{Th.Call{+j, +o1}, +ds1} Nil{} _ _ _ h1 _: Empty.absurd(Tells(Ps.Notes(Con{Ps.Call{t, x, w}, rest}, Con{Some{Ps.Block{p, bs}}, more}, k, ns), List.reverse.go(&2, Th.Call, Con{Th.Call{j, o1}, ds1}, d0), List.reverse.go(&2, Maybe<&2, Fl.Val>, Nil{}, v0), Put(Con{Ps.Call{t, x, w}, rest}, Con{Some{Ps.Block{p, bs}}, more}, k, sent, lent)), h1)
    case Con{Ps.Call{+t, +x, +w}, +rest} Con{None{}, +more} Nil{} +vs1 _ _ _ h1 _: Empty.absurd(Tells(Ps.Notes(Con{Ps.Call{t, x, w}, rest}, Con{None{}, more}, k, ns), List.reverse.go(&2, Th.Call, Nil{}, d0), List.reverse.go(&2, Maybe<&2, Fl.Val>, vs1, v0), Put(Con{Ps.Call{t, x, w}, rest}, Con{None{}, more}, k, sent, lent)), h1)
    case Con{Ps.Call{+t, +x, +w}, +rest} Con{None{}, +more} Con{Th.Call{+j, +o1}, +ds1} Nil{} _ _ _ h1 _: Empty.absurd(Tells(Ps.Notes(Con{Ps.Call{t, x, w}, rest}, Con{None{}, more}, k, ns), List.reverse.go(&2, Th.Call, Con{Th.Call{j, o1}, ds1}, d0), List.reverse.go(&2, Maybe<&2, Fl.Val>, Nil{}, v0), Put(Con{Ps.Call{t, x, w}, rest}, Con{None{}, more}, k, sent, lent)), h1)

# FACT: each note says what its call gave, in the order of the calls
def tells(+cs: Ps.Calls(), +os: Ps.Outs(), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +m: T.Mem(), +bn: B.Names, +end: Nat, +few: Gc.Le(List.length(&2, Ps.Call, cs), 64n), b: Ps.Blocks(cs, os, m, bn, end), o: Owned(cs, os), h: Same(cs, ds, vs)) ->
  Tells(Ps.Notes(cs, os, 0n, Nil{}), List.reverse(&2, Th.Call, ds), List.reverse(&2, Maybe<&2, Fl.Val>, vs), Put(cs, os, 0n, sent, lent)):
  tells.go(cs, os, ds, vs, 0n, sent, lent, m, bn, end, Nil{}, Nil{}, Nil{}, (%Equal.sym(Nat, Nat.add(List.length(&2, Ps.Call, cs), 0n), List.length(&2, Ps.Call, cs), K.add.zero(List.length(&2, Ps.Call, cs))) : Gc.Le(_, 64n); few), b, o, h, Unit{})
