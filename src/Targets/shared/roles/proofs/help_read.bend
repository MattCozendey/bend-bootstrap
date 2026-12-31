# roles: the block of a slice, as Fun.handle reads it
# ===================================================
#
# The reader of a block (block_read.bend, call_read.bend) in the row of help_state.bend, for a main and for a helper: a main takes no block that is a
# call, and a helper makes the cut of its frame of it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Hk
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../block.bend as Bl
import ../cut.bend as Cu
import ../worker.bend as Wk
import ./names_spec.bend as Ns
import ./field_spec.bend as Fs
import ./block_spec.bend as S
import ./call_spec.bend as C
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as H
import ./read_good.bend as Gd
import ./read_state.bend as St
import ./read_step.bend as Sp
import ./block_read.bend as Br
import ./read_above.bend as Ab
import ./commands_held.bend as Hd
import ./help_state.bend as Cs

# Rows that mean something
# ------------------------

def Real(x: B.Item) -> Data:
  match x:
    case B.Item.val{_}: Unit
    case B.Item.hole{}: Empty
    case B.Item.call{_}: Unit

def one.real(i: B.Item, +x: B.Item, h: {Bool.pick(Maybe<&2, B.Item>, B.Item.is_good(i), Some{i}, None{}) == Some{x} : Maybe<&2, B.Item>}) -> Real(x):
  match i h:
    case B.Item.val{+v} e: (%Gd.kept.is(B.Item.val{v}, x, e) : Real(_); Unit{})
    case B.Item.hole{} e: K.none.some(B.Item, Real(x), x, e)
    case B.Item.call{+t} e: (%Gd.kept.is(B.Item.call{t}, x, e) : Real(_); Unit{})

def end.real(g: Gd.Got(), +x: B.Item, h: {B.Got.end(g) == Some{x} : Maybe<&2, B.Item>}) -> Real(x):
  match g h:
    case None{} e: K.none.some(B.Item, Real(x), x, e)
    case Some{B.Got{Nil{}, _}} e: K.none.some(B.Item, Real(x), x, e)
    case Some{B.Got{Con{+i, Nil{}}, Nil{}}} e: one.real(i, x, e)
    case Some{B.Got{Con{B.Item.val{_}, Con{_, _}}, _}} e: K.none.some(B.Item, Real(x), x, e)
    case Some{B.Got{Con{B.Item.hole{}, Con{_, _}}, _}} e: K.none.some(B.Item, Real(x), x, e)
    case Some{B.Got{Con{B.Item.call{_}, Con{_, _}}, _}} e: K.none.some(B.Item, Real(x), x, e)
    case Some{B.Got{Con{B.Item.val{_}, Nil{}}, Con{_, _}}} e: K.none.some(B.Item, Real(x), x, e)
    case Some{B.Got{Con{B.Item.hole{}, Nil{}}, Con{_, _}}} e: K.none.some(B.Item, Real(x), x, e)
    case Some{B.Got{Con{B.Item.call{_}, Nil{}}, Con{_, _}}} e: K.none.some(B.Item, Real(x), x, e)

def go.real(left: B.Cells(), +bn: B.Names, +kids: B.Vals(), g: Gd.Got(), +x: B.Item, h: Gd.Means(left, bn, kids, g, x)) -> Real(x):
  match left g h:
    case Nil{} g e: end.real(g, x, e)
    case Con{_, _} None{} e: K.none.some(B.Item, Real(x), x, e)
    case Con{_, _} Some{B.Got{+st, Nil{}}} e: end.real(Some{B.Got{st, Nil{}}}, x, e)
    case Con{_, +more} Some{B.Got{+st, Con{B.Cell{+lo, +hi}, +rest}}} e: go.real(more, bn, kids, B.Word.read(bn, kids, B.Word.tag(hi), B.Word.count(hi), lo, st, rest), x, e)

def cells.real(cs: Maybe<&2, B.Cells()>, +bn: B.Names, +kids: B.Vals(), +x: B.Item, h: {B.Body.read(bn, kids, cs) == Some{x} : Maybe<&2, B.Item>}) -> Real(x):
  match cs h:
    case None{} e: K.none.some(B.Item, Real(x), x, e)
    case Some{+xs} e: go.real(xs, bn, kids, Some{B.Got{Nil{}, xs}}, x, e)

# n words
def Sized(+bs: Fs.Bytes()) -> Data:
  Hp.Ex(Nat, n => {By.len(bs) == Nat.mul(8n, n) : Nat})

def size.con(+n: Nat, +l: Nat, +e: {l == Nat.mul(8n, n) : Nat}) -> {8n+l == Nat.mul(8n, 1n+n) : Nat}:
  Equal.trans(Nat, 8n+l, 8n+Nat.mul(8n, n), Nat.mul(8n, 1n+n), Equal.cong(Nat, Nat, k => 8n+k, l, Nat.mul(8n, n), e), Equal.sym(Nat, Nat.mul(8n, 1n+n), 8n+Nat.mul(8n, n), Sp.eight(n)))

def cells.none(x: Maybe<&2, B.Cells()>, +w: B.Cell, e: {x == None{} : Maybe<&2, B.Cells()>}) -> {Maybe.map(&2, B.Cells(), B.Cells(), ws => Con{w, ws}, x) == None{} : Maybe<&2, B.Cells()>}:
  %Equal.sym(Maybe<&2, B.Cells()>, x, None{}, e) : {Maybe.map(&2, B.Cells(), B.Cells(), ws => Con{w, ws}, _) == None{} : Maybe<&2, B.Cells()>}
  {==}

def size.step(+l: Nat, +x: Maybe<&2, B.Cells()>, +w: B.Cell, h: Gc.Alt({x == None{} : Maybe<&2, B.Cells()>}, Hp.Ex(Nat, n => {l == Nat.mul(8n, n) : Nat}))) ->
  Gc.Alt({Maybe.map(&2, B.Cells(), B.Cells(), ws => Con{w, ws}, x) == None{} : Maybe<&2, B.Cells()>}, Hp.Ex(Nat, n => {8n+l == Nat.mul(8n, n) : Nat})):
  match h:
    case Inl{e}: Inl{cells.none(x, w, e)}
    case Inr{Tuple{+n, +e}}: Inr{(1n+n, size.con(n, l, e))}

def size.of(bs: Fs.Bytes()) -> Gc.Alt({B.Cells.of(bs) == None{} : Maybe<&2, B.Cells()>}, Sized(bs)):
  match bs:
    case Nil{}: Inr{(0n, {==})}
    case Con{_, Nil{}}: Inl{{==}}
    case Con{_, Con{_, Nil{}}}: Inl{{==}}
    case Con{_, Con{_, Con{_, Nil{}}}}: Inl{{==}}
    case Con{_, Con{_, Con{_, Con{_, Nil{}}}}}: Inl{{==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}: Inl{{==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}: Inl{{==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}: Inl{{==}}
    case Con{+a, Con{+b, Con{+c, Con{+d, Con{+e, Con{+f, Con{+g, Con{+h, +rest}}}}}}}}: size.step(By.len(rest), B.Cells.of(rest), B.Cell{B.Bytes.word(a, b, c, d), B.Bytes.word(e, f, g, h)}, size.of(rest))

def size.if(+bn: B.Names, +kids: B.Vals(), +bs: Fs.Bytes(), +x: B.Item, h: {B.Body.is(bn, kids, bs) == Some{x} : Maybe<&2, B.Item>}, s: Gc.Alt({B.Cells.of(bs) == None{} : Maybe<&2, B.Cells()>}, Sized(bs))) -> Sized(bs):
  match s:
    case Inr{s}: s
    case Inl{e}: K.none.some(B.Item, Sized(bs), x, (%e : {B.Body.read(bn, kids, _) == Some{x} : Maybe<&2, B.Item>}; h))

# FACT: such a row is so many words
def size(+bn: B.Names, +kids: B.Vals(), +bs: Fs.Bytes(), +x: B.Item, h: {B.Body.is(bn, kids, bs) == Some{x} : Maybe<&2, B.Item>}) -> Sized(bs):
  size.if(bn, kids, bs, x, h, size.of(bs))

def words.eight(n: Nat) -> {Nt.Byte.words(Nat.mul(8n, n)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.mul(8n, 1n+p), 8n+Nat.mul(8n, p), Sp.eight(p)) : {Nt.Byte.words(_) == 1n+p : Nat}
      Equal.cong(Nat, Nat, k => 1n+k, Nt.Byte.words(Nat.mul(8n, p)), p, words.eight(p))

def words.is(+bs: Fs.Bytes(), +n: Nat, +e: {By.len(bs) == Nat.mul(8n, n) : Nat}) -> {Nt.Byte.words(By.len(bs)) == n : Nat}:
  %Equal.sym(Nat, By.len(bs), Nat.mul(8n, n), e) : {Nt.Byte.words(_) == n : Nat}
  words.eight(n)

# The reader
# ----------

# what the reader of the role does with a call: it takes none, or it knows the cuts
def Reads(+x: Cs.Env) -> Data:
  Gc.Alt(Gc.And({Cs.E.cs(x) == Nil{} : List<&2, Cu.Cut>}, {Cs.E.o(x) == Bl.No() : Nt.Ins}),
    Gc.And({Cs.E.o(x) == Wk.Read.call(Cs.E.d(x)) : Nt.Ins}, Gc.And({Nt.Fun.find(Cs.E.fs(x), Nt.Fn.rt{Wk.Code.part(Cs.E.d(x))}) == Some{C.Part.fun(Cs.E.d(x), Cs.E.cs(x), Cs.E.ns(x))} : Maybe<&2, Nt.Fun>}, C.Cuts.named(Cs.E.cs(x), Cs.E.ns(x), Cs.E.us(x)))))

def Read.linked(+x: Cs.Env) -> Data:
  Gc.And(Gc.Funs.in(Bl.Block.funs(Cs.E.bl(x), Cs.E.ns(x), Cs.E.o(x)), Cs.E.fs(x)), Gc.And(Ns.Names.fine(Cs.E.ns(x)), Reads(x)))

def linked.funs(+x: Cs.Env, h: Read.linked(x)) -> Gc.Funs.in(Bl.Block.funs(Cs.E.bl(x), Cs.E.ns(x), Cs.E.o(x)), Cs.E.fs(x)): (a, _) = h; a
def linked.names(+x: Cs.Env, h: Read.linked(x)) -> Ns.Names.fine(Cs.E.ns(x)): (_, (a, _)) = h; a
def linked.reads(+x: Cs.Env, h: Read.linked(x)) -> Reads(x): (_, (_, a)) = h; a

def Regs(+x: Cs.Env, +h: Nat) -> Gc.Regs:
  Hp.Regs.at(Cs.E.r(x), h)

def Names(+x: Cs.Env) -> B.Names:
  Ns.Names.of(Cs.E.ns(x), Cs.E.us(x))

def ext(i: B.Item, +x: Cs.Env, +r: Gc.Regs, +n: Nat, +s: Nat, real: Real(i), room: C.Room(Cs.E.y(x), r, n, s), h: Reads(x)) -> St.Ext(i, Cs.E.o(x), Cs.E.fs(x), Cs.E.ns(x), Cs.E.us(x), Cs.E.d(x), Cs.E.cs(x), r, Cs.E.y(x), n, s):
  match i real h:
    case B.Item.val{_} _ _: Unit{}
    case B.Item.hole{} e _: e
    case B.Item.call{_} _ Inl{h}: Inl{h}
    case B.Item.call{_} _ Inr{h}: Inr{(room, h)}

# the bytes xs and bs of the row are before the place after the block, which has n words, and ends at that place. The stack of the reader is at
# n + h, and the values kids are at t
def Whole(+x: Cs.Env, +xs: Fs.Bytes(), +bs: Fs.Bytes(), +zs: Fs.Bytes()) -> Data:
  {Cs.E.all(x) == Fs.Plus(xs, Fs.Plus(bs, zs)) : Fs.Bytes()}

def Run(+x: Cs.Env, +h: Nat, +m: T.Mem(), +xs: Fs.Bytes(), +bs: Fs.Bytes(), +s: Nat, +q: Nat) -> Nt.Res:
  Gc.Fn.run(q, Nt.Fn.rt{Bl.Code.read(Cs.E.bl(x))}, [Nt.Wd.adr{Cs.E.e(x)}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], R.St(m, Regs(x, h), Cs.E.g(x)), Cs.E.fs(x))

def Places(+x: Cs.Env, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +n: Nat, +l: Nat, +t: Nat, +k: Nat) -> Data:
  S.Places(Cs.E.y(x), m, Regs(x, h), new, old, n, Cs.E.e(x), l, Nat.add(n, h), t, k)

# w: the word that the run gives. Then the next cell goes to i, which is at most top
def Took(+x: Cs.Env, +i0: B.Item, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +low: Nat, +top: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(T.Mem(), o => Hp.Ex(Nat, i => Hp.Ex(Cs.Spots(), new2 => Hp.Ex(Cs.Spots(), old2 =>
    Gc.And({r == Nt.Res.ret{w, R.St(o, Regs(x, i), Cs.E.g(x))} : Nt.Res}, Gc.And(Gc.And(Gc.Le(low, i), Gc.Le(i, top)), Gc.And(Cs.Live(x, i, new2, old2),
      Gc.And(Gc.And(Ah.Keeps(m, new, old, o, new2, old2), Hd.First(h, m, o)), Gc.Alt({w == Nt.Wd.none{} : Nt.Wd}, Sp.Shows(i0, Cs.E.cs(x), o, new2, old2, w)))))))))))

# The run
# -------

# what the reader gives, as read_step.bend says it (Full.at)
def Raw(+x: Cs.Env, +i0: B.Item, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +all: Fs.Bytes(), +s: Nat, +top: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(T.Mem(), o => Hp.Ex(Nat, i => Hp.Ex(Cs.Spots(), new2 => Hp.Ex(Cs.Spots(), old2 =>
    Gc.And({r == Nt.Res.ret{w, Hp.State.of(o, Hp.Regs.at(Regs(x, h), i), Cs.E.g(x))} : Nt.Res}, Gc.And(Gc.And(Gc.Le(Gc.Regs.hp(Regs(x, h)), i), Gc.Le(i, top)), Gc.And(Hp.Live(Cs.E.y(x), Cs.E.l(x), Cs.E.max(x), Hp.Regs.at(Regs(x, h), i), Cs.E.g(x), new2, old2),
      Gc.And(Ah.Keeps(m, new, old, o, new2, old2), Gc.And(Gc.Alt({w == Nt.Wd.none{} : Nt.Wd}, Sp.Shows(i0, Cs.E.cs(x), o, new2, old2, w)),
        Gc.And(By.words(all, o, Cs.E.e(x)), {Hp.Mem.words(Nat.min(Gc.Regs.hp(Regs(x, h)), s), o, 0n) == Hp.Mem.words(Nat.min(Gc.Regs.hp(Regs(x, h)), s), m, 0n) : T.Mem()})))))))))))

def raw(+x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Read.linked(x), +i0: B.Item, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +xs: Fs.Bytes(), +bs: Fs.Bytes(), +zs: Fs.Bytes(), +n: Nat, +t: Nat, +kids: B.Vals(), +live: Cs.Live(x, h, new, old), +size: {By.len(bs) == Nat.mul(8n, n) : Nat}, +there: By.words(Fs.Plus(xs, Fs.Plus(bs, zs)), m, Cs.E.e(x)), +places: Places(x, h, m, new, old, n, By.len(Fs.Plus(xs, Fs.Plus(bs, zs))), t, List.length(&2, Fl.Val, kids)), +held: S.Kids.at(kids, m, new, old, t), +room: C.Room(Cs.E.y(x), Regs(x, h), n, Nat.add(n, h)), +means: {B.Body.is(Names(x), kids, bs) == Some{i0} : Maybe<&2, B.Item>}, +q: Nat, +steps: Gc.Le(Nat.add(Nat.mul(16n, n), 32n), q)) ->
  Raw(x, i0, h, m, new, old, Fs.Plus(xs, Fs.Plus(bs, zs)), Nat.add(n, h), Sp.Top(i0, Cs.E.cs(x), n, Gc.Regs.hp(Regs(x, h)), Nat.add(n, h)), Run(x, h, m, xs, bs, Nat.add(n, h), q)):
  L.fst(Raw(x, i0, h, m, new, old, Fs.Plus(xs, Fs.Plus(bs, zs)), Nat.add(n, h), Sp.Top(i0, Cs.E.cs(x), n, Gc.Regs.hp(Regs(x, h)), Nat.add(n, h)), Run(x, h, m, xs, bs, Nat.add(n, h), q)), Unit,
    Br.all(Cs.E.fs(x), Cs.E.bl(x), Cs.E.ns(x), Cs.E.o(x), linked.funs(x, lk), linked.names(x, lk), Cs.E.us(x), kids, Cs.E.y(x), Cs.fine.layout(x, fine), Cs.E.l(x), Cs.E.max(x), m, Regs(x, h), Cs.E.g(x), new, old, live, xs, bs, zs, Cs.E.e(x), n, size, there, Nat.add(n, h), t, places, held, i0, means, False{},
      Cs.E.d(x), Cs.E.cs(x), ext(i0, x, Regs(x, h), n, Nat.add(n, h), cells.real(B.Cells.of(bs), Names(x), kids, i0, means), room, linked.reads(x, lk)), Unit{}, q, steps))

def min.add(a: Nat, +n: Nat) -> {Nat.min(a, Nat.add(n, a)) == a : Nat}:
  match a:
    case 0n: {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(n, 1n+p), 1n+Nat.add(n, p), K.add.succ(n, p)) : {Nat.min(1n+p, _) == 1n+p : Nat}
      Equal.cong(Nat, Nat, k => 1n+k, Nat.min(p, Nat.add(n, p)), p, min.add(p, n))

def low.is(+x: Cs.Env, +h: Nat, +n: Nat) -> {Nat.min(Gc.Regs.hp(Regs(x, h)), Nat.add(n, h)) == h : Nat}:
  %Equal.sym(Nat, Gc.Regs.hp(Regs(x, h)), h, Cs.hp.at(Cs.E.r(x), h)) : {Nat.min(_, Nat.add(n, h)) == h : Nat}
  min.add(h, n)

def top.up(i0: B.Item, cs: List<&2, Cu.Cut>, +n: Nat, +h: Nat) -> Gc.Le(Sp.Top(i0, cs, n, h, Nat.add(n, h)), Nat.add(n, Nat.add(n, h))):
  match i0 cs:
    case B.Item.val{_} _: L.le.up(n, Nat.add(n, h))
    case B.Item.hole{} _: L.le.up(n, Nat.add(n, h))
    case B.Item.call{_} Nil{}: L.le.up(n, Nat.add(n, h))
    case B.Item.call{_} Con{_, _}: K.le.refl(Nat.add(n, Nat.add(n, h)))

# where the cells end after the run r, and which cells there are
def Moved(+x: Cs.Env, +new: Cs.Spots(), +old: Cs.Spots(), +r: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(T.Mem(), o => Hp.Ex(Nat, i => Hp.Ex(Cs.Spots(), new2 => Hp.Ex(Cs.Spots(), old2 => Gc.And({r == Nt.Res.ret{w, R.St(o, Regs(x, i), Cs.E.g(x))} : Nt.Res}, Gc.And(Cs.Live(x, i, new2, old2), Gc.And(Hp.Spots.more(new, new2), Hp.Spots.more(old, old2)))))))))

def raw.moved(+x: Cs.Env, +i0: B.Item, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +all: Fs.Bytes(), +s: Nat, +top: Nat, +r: Nt.Res, a: Raw(x, i0, h, m, new, old, all, s, top, r)) -> Moved(x, new, old, r):
  match a:
    case Tuple{+w, Tuple{+o, Tuple{+i, Tuple{+new2, Tuple{+old2, Tuple{+e, Tuple{_, Tuple{live, Tuple{Tuple{Tuple{_, Tuple{_, Tuple{mn, Tuple{mo, _}}}}, _}, _}}}}}}}}}:
      (w, (o, (i, (new2, (old2, ((%Cs.at.at(Cs.E.r(x), h, i) : {r == Nt.Res.ret{w, R.St(o, _, Cs.E.g(x))} : Nt.Res}; e), ((%Cs.at.at(Cs.E.r(x), h, i) : Hp.Live(Cs.E.y(x), Cs.E.l(x), Cs.E.max(x), _, Cs.E.g(x), new2, old2); live), (mn, mo))))))))

def Res.hp(r: Nt.Res) -> Nat:
  match r:
    case Nt.Res.ret{_, Nt.State{_, Con{Nt.Wd.adr{a}, _}, _, _, _}}: a
    case _: 0n

def hp.of(+w: Nt.Wd, +o: T.Mem(), r: Gc.Regs, +i: Nat, +g: Hp.Eng) -> {Res.hp(Nt.Res.ret{w, R.St(o, Hp.Regs.at(r, i), g)}) == i : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def moved.hp(+x: Cs.Env, +h: Nat, +new: Cs.Spots(), +old: Cs.Spots(), +r: Nt.Res, +fine: Gc.Layout.fine(Cs.E.y(x)), s: Ab.Stop(Hp.Regs.is_small(Cs.E.y(x), Cs.E.r(x)), Cs.E.r(x), h, new, old), a: Moved(x, new, old, r)) -> Gc.Le(h, Res.hp(r)):
  match a:
    case Tuple{+w, Tuple{+o, Tuple{+i, Tuple{+new2, Tuple{+old2, Tuple{+e, Tuple{live, Tuple{mn, mo}}}}}}}}:
      %Equal.sym(Nt.Res, r, Nt.Res.ret{w, R.St(o, Regs(x, i), Cs.E.g(x))}, e) : Gc.Le(h, Res.hp(_))
      %Equal.sym(Nat, Res.hp(Nt.Res.ret{w, R.St(o, Regs(x, i), Cs.E.g(x))}), i, hp.of(w, o, Cs.E.r(x), i, Cs.E.g(x))) : Gc.Le(h, _)
      Ab.stop.le(Hp.Regs.is_small(Cs.E.y(x), Cs.E.r(x)), Cs.E.y(x), fine, Cs.E.r(x), h, new, old, i, new2, old2, {==}, s, mn, mo, Wr.live.fit(Cs.E.y(x), Cs.E.l(x), Cs.E.max(x), Regs(x, i), Cs.E.g(x), new2, old2, live))

def raw.took(+x: Cs.Env, +i0: B.Item, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +all: Fs.Bytes(), +n: Nat, +r: Nt.Res, +above: Gc.Le(h, Res.hp(r)), a: Raw(x, i0, h, m, new, old, all, Nat.add(n, h), Sp.Top(i0, Cs.E.cs(x), n, Gc.Regs.hp(Regs(x, h)), Nat.add(n, h)), r)) ->
  Took(x, i0, h, m, new, old, h, Nat.add(n, Nat.add(n, h)), r):
  match a:
    case Tuple{+w, Tuple{+o, Tuple{+i, Tuple{+new2, Tuple{+old2, Tuple{+e, Tuple{Tuple{_, +top}, Tuple{live, Tuple{keeps, Tuple{shows, Tuple{_, +low}}}}}}}}}}}:
      +e2 = {(%Cs.at.at(Cs.E.r(x), h, i) : {r == Nt.Res.ret{w, R.St(o, _, Cs.E.g(x))} : Nt.Res}; e) : {r == Nt.Res.ret{w, R.St(o, Regs(x, i), Cs.E.g(x))} : Nt.Res}}
      (w, (o, (i, (new2, (old2, (e2, (((%hp.of(w, o, Cs.E.r(x), i, Cs.E.g(x)) : Gc.Le(h, _); %e2 : Gc.Le(h, Res.hp(_)); above),
          K.le.trans(i, Sp.Top(i0, Cs.E.cs(x), n, h, Nat.add(n, h)), Nat.add(n, Nat.add(n, h)), (%Cs.hp.at(Cs.E.r(x), h) : Gc.Le(i, Sp.Top(i0, Cs.E.cs(x), n, _, Nat.add(n, h))); top), top.up(i0, Cs.E.cs(x), n, h))),
        ((%Cs.at.at(Cs.E.r(x), h, i) : Hp.Live(Cs.E.y(x), Cs.E.l(x), Cs.E.max(x), _, Cs.E.g(x), new2, old2); live), ((keeps, (%low.is(x, h, n) : Hd.First(_, m, o); low)), shows)))))))))

# With the children in front of the cells
# ---------------------------------------

def Len(kids: B.Vals()) -> Nat:
  List.length(&2, Fl.Val, kids)

# what is known before the reader starts: h is the place of the cells to come, and the children are from t to h
def Ready(+x: Cs.Env, +h: Nat, +m: T.Mem(), +n: Nat, +t: Nat, +k: Nat) -> Data:
  Gc.And(Gc.And({Nat.add(k, t) == h : Nat}, Gc.Le(Nat.add(n, Nat.add(n, h)), Hp.Regs.most(Cs.E.y(x), Cs.E.r(x)))), Gc.And(Gc.Le(Nat.add(Cs.E.words(x), Cs.E.e(x)), t), Gc.And(Gc.Le(1n+Rt.Layout.start(Cs.E.y(x)), h), {Nt.Mem.get(m, Bl.Kids.at()) == Nt.Wd.adr{t} : Nt.Wd})))

def ends(+x: Cs.Env, +fine: Cs.Env.fine(x), +h: Nat, +new: Cs.Spots(), +old: Cs.Spots(), +live: Cs.Live(x, h, new, old)) -> Gc.Le(Hp.Regs.most(Cs.E.y(x), Cs.E.r(x)), Gc.Regs.end(Regs(x, h))):
  %Cs.most.at(Cs.E.y(x), Cs.E.r(x), h) : Gc.Le(_, Gc.Regs.end(Regs(x, h)))
  L.snd(Gc.Le(4n, Gc.Regs.end(Regs(x, h))), Gc.Le(Hp.Regs.most(Cs.E.y(x), Regs(x, h)), Gc.Regs.end(Regs(x, h))), Ce.end.of(Cs.E.y(x), Cs.fine.layout(x, fine), Regs(x, h), new, old, Wr.live.fit(Cs.E.y(x), Cs.E.l(x), Cs.E.max(x), Regs(x, h), Cs.E.g(x), new, old, live)))

def stack.room(+x: Cs.Env, +fine: Cs.Env.fine(x), +h: Nat, +new: Cs.Spots(), +old: Cs.Spots(), +n: Nat, +live: Cs.Live(x, h, new, old), +top: Gc.Le(Nat.add(n, Nat.add(n, h)), Hp.Regs.most(Cs.E.y(x), Cs.E.r(x))), +end: Gc.Le(Nat.add(n, Nat.add(n, h)), Gc.Regs.end(Regs(x, h))),
  a: Gc.And(Gc.Le(4n, Nat.add(n, h)), Gc.And(Hp.Spots.apart(new, Nat.add(n, h), n), Hp.Spots.apart(old, Nat.add(n, h), n)))) -> S.Room(n, Nat.add(n, h), new, old, Gc.Regs.end(Regs(x, h))):
  (four, (p, o)) = a
  (four, (end, (p, o)))

def places(+x: Cs.Env, +fine: Cs.Env.fine(x), +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +n: Nat, +t: Nat, +k: Nat, +live: Cs.Live(x, h, new, old), rd: Ready(x, h, m, n, t, k)) -> Places(x, h, m, new, old, n, By.len(Cs.E.all(x)), t, k):
  match rd:
    case Tuple{Tuple{+e, +top}, Tuple{+row, Tuple{+some, +at}}}:
      +y = Cs.E.y(x)
      +s = Nat.add(n, h)
      +w = Cs.E.words(x)
      +a = Cs.E.e(x)
      +end = {K.le.trans(Nat.add(n, s), Hp.Regs.most(y, Cs.E.r(x)), Gc.Regs.end(Regs(x, h)), top, ends(x, fine, h, new, old, live)) : Gc.Le(Nat.add(n, s), Gc.Regs.end(Regs(x, h)))}
      +th = {L.le.eq(Nat.add(k, t), h, e) : Gc.Le(Nat.add(k, t), h)}
      +rh = {K.le.trans(Nat.add(w, a), t, h, row, K.le.trans(t, Nat.add(k, t), h, L.le.up(k, t), th)) : Gc.Le(Nat.add(w, a), h)}
      +hs = {L.le.up(n, h) : Gc.Le(h, s)}
      +se = {K.le.trans(s, Nat.add(n, s), Gc.Regs.end(Regs(x, h)), L.le.up(n, s), end) : Gc.Le(s, Gc.Regs.end(Regs(x, h)))}
      +low = {K.le.trans(30n, 32n, h, {==}, K.le.trans(32n, Cs.E.a(x), h, Cs.fine.low(x, fine), K.le.trans(Cs.E.a(x), a, h, Cs.past.a(x, fine), K.le.trans(a, Nat.add(w, a), h, L.le.up(w, a), rh)))) : Gc.Le(30n, h)}
      %Equal.sym(Nat, Gc.Regs.hp(Regs(x, h)), h, Cs.hp.at(Cs.E.r(x), h)) : Gc.And(Gc.And(Gc.Le(Nat.add(n, _), Hp.Regs.most(y, Regs(x, h))), S.Room(n, s, new, old, Gc.Regs.end(Regs(x, h)))),
        Gc.And(Gc.And(Gc.Le(Nat.add(w, a), Gc.Regs.end(Regs(x, h))), Gc.Le(Nat.add(k, t), Gc.Regs.end(Regs(x, h)))), Gc.And(Gc.And(S.Apart(n, _, n, s), Gc.And(S.Apart(w, a, n, _), S.Apart(w, a, n, s))), Gc.And(Gc.And(S.Apart(k, t, n, _), S.Apart(k, t, n, s)),
          Gc.And(Gc.Le(1n+Bl.Kids.at(), Nat.min(_, s)), {Nt.Mem.get(m, Bl.Kids.at()) == Nt.Wd.adr{t} : Nt.Wd})))))
      (((%Equal.sym(Nat, Hp.Regs.most(y, Regs(x, h)), Hp.Regs.most(y, Cs.E.r(x)), Cs.most.at(y, Cs.E.r(x), h)) : Gc.Le(s, _); K.le.trans(s, Nat.add(n, s), Hp.Regs.most(y, Cs.E.r(x)), L.le.up(n, s), top)),
          stack.room(x, fine, h, new, old, n, live, top, end, Hp.apart.hp(y, Cs.fine.layout(x, fine), Regs(x, h), new, old, Wr.live.fit(y, Cs.E.l(x), Cs.E.max(x), Regs(x, h), Cs.E.g(x), new, old, live), s, n, (%Equal.sym(Nat, Gc.Regs.hp(Regs(x, h)), h, Cs.hp.at(Cs.E.r(x), h)) : Gc.Le(_, s); hs),
            Inl{(%Equal.sym(Nat, Hp.Regs.most(y, Regs(x, h)), Hp.Regs.most(y, Cs.E.r(x)), Cs.most.at(y, Cs.E.r(x), h)) : Gc.Le(Nat.add(n, s), _); top)}))),
        (((K.le.trans(Nat.add(w, a), h, Gc.Regs.end(Regs(x, h)), rh, K.le.trans(h, s, Gc.Regs.end(Regs(x, h)), hs, se))), K.le.trans(Nat.add(k, t), h, Gc.Regs.end(Regs(x, h)), th, K.le.trans(h, s, Gc.Regs.end(Regs(x, h)), hs, se))),
          ((Inl{K.le.refl(s)}, (Inl{rh}, Inl{K.le.trans(Nat.add(w, a), h, s, rh, hs)})), ((Inl{th}, Inl{K.le.trans(Nat.add(k, t), h, s, th, hs)}), ((%Equal.sym(Nat, Nat.min(h, s), h, min.add(h, n)) : Gc.Le(30n, _); low), at)))))

def call.room(+x: Cs.Env, +h: Nat, +n: Nat, +top: Gc.Le(Nat.add(n, Nat.add(n, h)), Hp.Regs.most(Cs.E.y(x), Cs.E.r(x)))) -> C.Room(Cs.E.y(x), Regs(x, h), n, Nat.add(n, h)):
  ((%Equal.sym(Nat, Gc.Regs.hp(Regs(x, h)), h, Cs.hp.at(Cs.E.r(x), h)) : {Nat.add(n, _) == Nat.add(n, h) : Nat}; {==}),
    (%Equal.sym(Nat, Hp.Regs.most(Cs.E.y(x), Regs(x, h)), Hp.Regs.most(Cs.E.y(x), Cs.E.r(x)), Cs.most.at(Cs.E.y(x), Cs.E.r(x), h)) : Gc.Le(Nat.add(n, Nat.add(n, h)), _); top))

def ready.top(+x: Cs.Env, +h: Nat, +m: T.Mem(), +n: Nat, +t: Nat, +k: Nat, rd: Ready(x, h, m, n, t, k)) -> Gc.Le(Nat.add(n, Nat.add(n, h)), Hp.Regs.most(Cs.E.y(x), Cs.E.r(x))):
  ((_, a), _) = rd
  a

# the reader, for some cells
def look(+x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Read.linked(x), +i0: B.Item, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +xs: Fs.Bytes(), +bs: Fs.Bytes(), +zs: Fs.Bytes(), +n: Nat, +t: Nat, +kids: B.Vals(), +whole: Whole(x, xs, bs, zs), +row: By.words(Cs.E.all(x), m, Cs.E.e(x)), +rd: Ready(x, h, m, n, t, Len(kids)),
  +live: Cs.Live(x, h, new, old), +size: {By.len(bs) == Nat.mul(8n, n) : Nat}, +held: S.Kids.at(kids, m, new, old, t), +means: {B.Body.is(Names(x), kids, bs) == Some{i0} : Maybe<&2, B.Item>}, +q: Nat, +steps: Gc.Le(Nat.add(Nat.mul(16n, n), 32n), q)) ->
  Raw(x, i0, h, m, new, old, Fs.Plus(xs, Fs.Plus(bs, zs)), Nat.add(n, h), Sp.Top(i0, Cs.E.cs(x), n, Gc.Regs.hp(Regs(x, h)), Nat.add(n, h)), Run(x, h, m, xs, bs, Nat.add(n, h), q)):
  raw(x, fine, lk, i0, h, m, new, old, xs, bs, zs, n, t, kids, live, size, (%whole : By.words(_, m, Cs.E.e(x)); row), (%whole : Places(x, h, m, new, old, n, By.len(_), t, Len(kids)); places(x, fine, h, m, new, old, n, t, Len(kids), live, rd)), held, call.room(x, h, n, ready.top(x, h, m, n, t, Len(kids), rd)), means, q, steps)

def Taken(+x: Cs.Env, +i0: B.Item, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +xs: Fs.Bytes(), +bs: Fs.Bytes(), +n: Nat, +q: Nat) -> Data:
  Took(x, i0, h, m, new, old, h, Nat.add(n, Nat.add(n, h)), Run(x, h, m, xs, bs, Nat.add(n, h), q))

# new1, old1: other cells, of which one ends at h
def take.with(+x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Read.linked(x), +i0: B.Item, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +xs: Fs.Bytes(), +bs: Fs.Bytes(), +zs: Fs.Bytes(), +n: Nat, +t: Nat, +kids: B.Vals(), +whole: Whole(x, xs, bs, zs), +row: By.words(Cs.E.all(x), m, Cs.E.e(x)), +rd: Ready(x, h, m, n, t, Len(kids)),
  +live: Cs.Live(x, h, new, old), +size: {By.len(bs) == Nat.mul(8n, n) : Nat}, +held: S.Kids.at(kids, m, new, old, t), +means: {B.Body.is(Names(x), kids, bs) == Some{i0} : Maybe<&2, B.Item>}, +q: Nat, +steps: Gc.Le(Nat.add(Nat.mul(16n, n), 32n), q),
  +new1: Cs.Spots(), +old1: Cs.Spots(), +live1: Cs.Live(x, h, new1, old1), stop: Ab.Stop(Hp.Regs.is_small(Cs.E.y(x), Cs.E.r(x)), Cs.E.r(x), h, new1, old1), +held1: S.Kids.at(kids, m, new1, old1, t)) -> Taken(x, i0, h, m, new, old, xs, bs, n, q):
  +r = Run(x, h, m, xs, bs, Nat.add(n, h), q)
  +all = Fs.Plus(xs, Fs.Plus(bs, zs))
  raw.took(x, i0, h, m, new, old, all, n, r, moved.hp(x, h, new1, old1, r, Cs.fine.layout(x, fine), stop, raw.moved(x, i0, h, m, new1, old1, all, Nat.add(n, h), Sp.Top(i0, Cs.E.cs(x), n, Gc.Regs.hp(Regs(x, h)), Nat.add(n, h)), r, look(x, fine, lk, i0, h, m, new1, old1, xs, bs, zs, n, t, kids, whole, row, rd, live1, size, held1, means, q, steps))),
    look(x, fine, lk, i0, h, m, new, old, xs, bs, zs, n, t, kids, whole, row, rd, live, size, held, means, q, steps))

def kids.keep(kids: B.Vals(), +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +new2: Cs.Spots(), +old2: Cs.Spots(), +t: Nat, +k: Ah.Keeps(m, new, old, m, new2, old2), h: S.Kids.at(kids, m, new, old, t)) -> S.Kids.at(kids, m, new2, old2, t):
  match kids h:
    case Nil{} _: Unit{}
    case Con{+v, +rest} Tuple{h, g}: (Ah.keep(Re.Tree.of(v), m, new, old, m, new2, old2, k, Nt.Mem.get(m, t), h), kids.keep(rest, m, new, old, new2, old2, 1n+t, k, g))

def more.new(small: Bool, +p: Gc.Spot, +ps: Cs.Spots()) -> Hp.Spots.more(ps, Hp.New.add(small, p, ps)):
  match small:
    case True{}: Hk.more.con(p, ps)
    case False{}: Hk.more.refl(ps)

def more.old(small: Bool, +p: Gc.Spot, +ps: Cs.Spots()) -> Hp.Spots.more(ps, Hp.Old.add(small, p, ps)):
  match small:
    case True{}: Hk.more.refl(ps)
    case False{}: Hk.more.con(p, ps)

def more.keeps(+m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +new2: Cs.Spots(), +old2: Cs.Spots(), a: Hp.Spots.more(new, new2), b: Hp.Spots.more(old, old2)) -> Ah.Keeps(m, new, old, m, new2, old2):
  ((Hk.same.refl(new, m), (Hk.same.refl(old, m), (a, (b, {==})))), Ah.grows.refl(m))

# the words of the children as one cell
def live.words(+x: Cs.Env, +fine: Cs.Env.fine(x), +t: Nat, +k: Nat, +h: Nat, +new: Cs.Spots(), +old: Cs.Spots(), +some: Gc.Le(1n, k), +e: {Nat.add(k, t) == h : Nat}, +most: Gc.Le(h, Hp.Regs.most(Cs.E.y(x), Cs.E.r(x))), +live: Cs.Live(x, t, new, old)) ->
  Cs.Live(x, h, Hp.New.add(Hp.Regs.is_small(Cs.E.y(x), Cs.E.r(x)), Gc.Spot{t, k}, new), Hp.Old.add(Hp.Regs.is_small(Cs.E.y(x), Cs.E.r(x)), Gc.Spot{t, k}, old)):
  +y = Cs.E.y(x)
  %Ab.small.at(y, Cs.E.r(x), t) : Cs.Live(x, h, Hp.New.add(_, Gc.Spot{t, k}, new), Hp.Old.add(_, Gc.Spot{t, k}, old))
  %Cs.at.at(Cs.E.r(x), t, h) : Hp.Live(y, Cs.E.l(x), Cs.E.max(x), _, Cs.E.g(x), Hp.New.add(Hp.Regs.is_small(y, Regs(x, t)), Gc.Spot{t, k}, new), Hp.Old.add(Hp.Regs.is_small(y, Regs(x, t)), Gc.Spot{t, k}, old))
  %Cs.hp.at(Cs.E.r(x), t) : Hp.Live(y, Cs.E.l(x), Cs.E.max(x), Hp.Regs.at(Regs(x, t), h), Cs.E.g(x), Hp.New.add(Hp.Regs.is_small(y, Regs(x, t)), Gc.Spot{_, k}, new), Hp.Old.add(Hp.Regs.is_small(y, Regs(x, t)), Gc.Spot{_, k}, old))
  Hp.up.cell(y, Cs.fine.layout(x, fine), Cs.E.l(x), Cs.E.max(x), Regs(x, t), Cs.E.g(x), new, old, live, k, some, h, (%Equal.sym(Nat, Gc.Regs.hp(Regs(x, t)), t, Cs.hp.at(Cs.E.r(x), t)) : Gc.Le(Nat.add(k, _), h); L.le.eq(Nat.add(k, t), h, e)),
    (%Equal.sym(Nat, Hp.Regs.most(y, Regs(x, t)), Hp.Regs.most(y, Cs.E.r(x)), Cs.most.at(y, Cs.E.r(x), t)) : Gc.Le(h, _); most))

def ready.sum(+x: Cs.Env, +h: Nat, +m: T.Mem(), +n: Nat, +t: Nat, +k: Nat, rd: Ready(x, h, m, n, t, k)) -> {Nat.add(k, t) == h : Nat}:
  ((a, _), _) = rd
  a

def ready.some(+x: Cs.Env, +h: Nat, +m: T.Mem(), +n: Nat, +t: Nat, +k: Nat, rd: Ready(x, h, m, n, t, k)) -> Gc.Le(1n+Rt.Layout.start(Cs.E.y(x)), h):
  (_, (_, (a, _))) = rd
  a

def ready.most(+x: Cs.Env, +h: Nat, +m: T.Mem(), +n: Nat, +t: Nat, +k: Nat, +rd: Ready(x, h, m, n, t, k)) -> Gc.Le(h, Hp.Regs.most(Cs.E.y(x), Cs.E.r(x))):
  K.le.trans(h, Nat.add(n, Nat.add(n, h)), Hp.Regs.most(Cs.E.y(x), Cs.E.r(x)), K.le.trans(h, Nat.add(n, h), Nat.add(n, Nat.add(n, h)), L.le.up(n, h), L.le.up(n, Nat.add(n, h))), ready.top(x, h, m, n, t, k, rd))

def take.none(+x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Read.linked(x), +i0: B.Item, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +xs: Fs.Bytes(), +bs: Fs.Bytes(), +zs: Fs.Bytes(), +n: Nat, +t: Nat, +whole: Whole(x, xs, bs, zs), +row: By.words(Cs.E.all(x), m, Cs.E.e(x)), +rd: Ready(x, h, m, n, t, 0n),
  +live: Cs.Live(x, h, new, old), +size: {By.len(bs) == Nat.mul(8n, n) : Nat}, +means: {B.Body.is(Names(x), Nil{}, bs) == Some{i0} : Maybe<&2, B.Item>}, +q: Nat, +steps: Gc.Le(Nat.add(Nat.mul(16n, n), 32n), q), s: Ab.Shows(Cs.E.y(x), Cs.E.l(x), Cs.E.max(x), Cs.E.r(x), Cs.E.g(x), h)) -> Taken(x, i0, h, m, new, old, xs, bs, n, q):
  match s:
    case Tuple{+new1, Tuple{+old1, Tuple{+live1, +stop}}}: take.with(x, fine, lk, i0, h, m, new, old, xs, bs, zs, n, t, Nil{}, whole, row, rd, live, size, Unit{}, means, q, steps, new1, old1, live1, stop, Unit{})

# FACT: the reader gives none, or a word for what the block means. The cells after it start at h or later, at most two words later for each word of the block
def take(kids: B.Vals(), +x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Read.linked(x), +i0: B.Item, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +xs: Fs.Bytes(), +bs: Fs.Bytes(), +zs: Fs.Bytes(), +n: Nat, +t: Nat, +whole: Whole(x, xs, bs, zs), +row: By.words(Cs.E.all(x), m, Cs.E.e(x)), +rd: Ready(x, h, m, n, t, Len(kids)),
  +live0: Cs.Live(x, t, new, old), +live: Cs.Live(x, h, new, old), +size: {By.len(bs) == Nat.mul(8n, n) : Nat}, +held: S.Kids.at(kids, m, new, old, t), +means: {B.Body.is(Names(x), kids, bs) == Some{i0} : Maybe<&2, B.Item>}, +q: Nat, +steps: Gc.Le(Nat.add(Nat.mul(16n, n), 32n), q)) -> Taken(x, i0, h, m, new, old, xs, bs, n, q):
  match kids rd held means:
    case Nil{} +rd _ +means: take.none(x, fine, lk, i0, h, m, new, old, xs, bs, zs, n, t, whole, row, rd, live, size, means, q, steps, Ab.shows(Cs.E.y(x), Cs.fine.layout(x, fine), Cs.E.l(x), Cs.E.max(x), Cs.E.r(x), Cs.E.g(x), h, new, old, ready.some(x, h, m, n, t, 0n, rd), live))
    case Con{+v, +rest} +rd +held +means:
      +k = {1n+Len(rest) : Nat}
      +small = Hp.Regs.is_small(Cs.E.y(x), Cs.E.r(x))
      +p = {Gc.Spot{t, k} : Gc.Spot}
      +new1 = {Hp.New.add(small, p, new) : Cs.Spots()}
      +old1 = {Hp.Old.add(small, p, old) : Cs.Spots()}
      +some = {K.le.of_zero(Len(rest)) : Gc.Le(1n, k)}
      +e = ready.sum(x, h, m, n, t, k, rd)
      take.with(x, fine, lk, i0, h, m, new, old, xs, bs, zs, n, t, Con{v, rest}, whole, row, rd, live, size, held, means, q, steps, new1, old1, live.words(x, fine, t, k, h, new, old, some, e, ready.most(x, h, m, n, t, k, rd), live0),
        Ab.stop.words(small, Cs.E.r(x), h, t, k, some, e, new, old), kids.keep(Con{v, rest}, m, new, old, new1, old1, t, more.keeps(m, new, old, new1, old1, more.new(small, p, new), more.old(small, p, old)), held))
