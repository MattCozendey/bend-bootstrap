# The words of the memory in a program with forks
# ===============================================
#
# As ../../Link/proofs/rel.bend, but the header of a frame has the flags that Words.flags of ../group.bend writes: bit 0 when the frame is a fork, bit 1 when it is the
# frame of a call beside for the block that pushes it. The first one depends on the function of the frame alone. The second one depends on the block that pushes it too, so a
# function may have more than one mark.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32.bend as Uw
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../shared/word.bend as Wo
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/writes.bend as W
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/exp.bend as Ex
import ../../../../Shared/bittree.bend as Bt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/forks.bend as Fk
import ../group.bend as Bg

# Marks
# -----

type Mark is Data:
  Mark{f: Nt.Fn, fork: Bool, beside: Bool}

def Marks() -> Data:
  List<&2, Mark>

# whether the module has flags for the function f
def Marks.know(ms: Marks(), +f: Nt.Fn) -> Bool:
  match ms:
    case Nil{}:
      False{}
    case Con{Mark{g, _, _}, rest}:
      Bool.or(Nt.Fn.is_eq(g, f), Marks.know(rest, f))

def Marks.in(ms: Marks(), +f: Nt.Fn, +a: Bool, +b: Bool) -> Bool:
  match ms:
    case Nil{}:
      False{}
    case Con{Mark{g, c, d}, rest}:
      Bool.or(Bool.and(Nt.Fn.is_eq(g, f), Bool.and(Nt.Bool.is_eq(c, a), Nt.Bool.is_eq(d, b))), Marks.in(rest, f, a, b))

# whether a frame of the function f may have the flags a and b: a function without a mark has none
def Marks.has(+ms: Marks(), +f: Nt.Fn, +a: Bool, +b: Bool) -> Bool:
  Bool.or(Marks.in(ms, f, a, b), Bool.and(Bool.not(Marks.know(ms, f)), Bool.not(Bool.or(a, b))))

# The marks of a program
# ----------------------
# t and u: the tables of Bodies.flags. A header stands in the words of a block as its function and its high half.

def Mark.of(+f: Nt.Fn, +t: Bt.BitTree<Fk.Entry>, +u: Bg.Loud(), +gs: List<&2, Nc.Rejoin>) -> Mark:
  Mark{f, Bool.and(Bg.Entry.is_some(Fk.Frames.at(t, f)), Bg.Loud.is(Bt.BitTree.get32(Nt.Fn, u, U32.from_nat(Sl.Fn.num(f))), f)), Bg.Rejoins.has(gs, f)}

def Words.marks(ws: List<&2, Cd.Word32>, +t: Bt.BitTree<Fk.Entry>, +u: Bg.Loud(), +gs: List<&2, Nc.Rejoin>, r: Marks()) -> Marks():
  match ws:
    case Nil{}:
      r
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.k{+x}, rest}}:
      Con{Mark.of(f, t, u, gs), Words.marks(rest, t, u, gs, r)}
    case Con{_, rest}:
      Words.marks(rest, t, u, gs, r)

def Bodies.marks(bs: List<&2, Cd.Body>, +t: Bt.BitTree<Fk.Entry>, +u: Bg.Loud()) -> Marks():
  match bs:
    case Nil{}:
      Nil{}
    case Con{Cd.Body{+f, _, _, ws}, rest}:
      Words.marks(ws, t, u, Fk.Frames.first(t, f), Bodies.marks(rest, t, u))

# The relation
# ------------

def Bits(a: Bool, b: Bool) -> U32:
  U32.or(Bg.Flag.of(a, 1), Bg.Flag.of(b, 2))

# the high half of the header of a frame of m words
def High(+m: Nat, a: Bool, b: Bool) -> U32:
  Bool.pick(U32, Bg.High.is_frame(Wo.High.hdr(m)), U32.or(Wo.High.hdr(m), Bits(a, b)), Wo.High.hdr(m))

def Mark.high(+m: Nat, k: Mark) -> U32:
  match k:
    case Mark{_, a, b}:
      High(m, a, b)

def Header(+n: Lr.Nums, +ms: Marks(), +m: Nat, +f: Nt.Fn, +lo: U32, +hi: U32) -> Data:
  Hp.Ex(Bool, a => Hp.Ex(Bool, b => Gc.And({Marks.has(ms, f, a, b) == True{} : Bool}, Gc.And(Lr.Ok(n, Nt.Wd.hdr{m, f}), Gc.And({lo == Lr.Lo(n, Cd.Wd.ref(Nt.Wd.hdr{m, f})) : U32}, {hi == High(m, a, b) : U32})))))

# THE HALVES lo AND hi ARE THE WORD w, in a program with the numbers n and the marks ms
def Is(+n: Lr.Nums, +ms: Marks(), w: Nt.Wd, +lo: U32, +hi: U32) -> Data:
  match w:
    case Nt.Wd.hdr{+m, +f}:
      Header(n, ms, m, f, lo, hi)
    case +w0:
      Lr.Is(n, w0, lo, hi)

# the word i of the buffer b is w
def Has(+n: Lr.Nums, +ms: Marks(), +w: Nt.Wd, +v: Mm.Buffers, +b: U32, +i: Nat) -> Data:
  Hp.Ex(U32, lo => Hp.Ex(U32, hi => Gc.And(Is(n, ms, w, lo, hi), W.Holds(v, b, Ls.At(i), lo, hi))))

# the words ws are there from the word i on
def Words(ws: List<&2, Nt.Wd>, +n: Lr.Nums, +ms: Marks(), +v: Mm.Buffers, +b: U32, +i: Nat) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{+w, rest}:
      Gc.And(Has(n, ms, w, v, b, i), Words(rest, n, ms, v, b, 1n+i))

# It is what the module writes
# ----------------------------

# LEMMA: the constant of a header in a block, after Words.flags
def module(+f: Nt.Fn, +m: Nat, +t: Bt.BitTree<Fk.Entry>, +u: Bg.Loud(), +gs: List<&2, Nc.Rejoin>) ->
  {Bg.Words.flags([Cd.Word32.fn{f}, Cd.Word32.k{Wo.High.hdr(m)}], t, u, gs) == [Cd.Word32.fn{f}, Cd.Word32.k{Mark.high(m, Mark.of(f, t, u, gs))}] : List<&2, Cd.Word32>}:
  {==}

# Without marks
# -------------

def none.high(+m: Nat, a: Bool, b: Bool, h: {Marks.has(Nil{}, Nt.Fn.rt{0n}, a, b) == True{} : Bool}) -> {High(m, a, b) == High(m, False{}, False{}) : U32}:
  match a b:
    case False{} False{}:
      {==}
    case True{} +b0:
      K.ff({High(m, True{}, b0) == High(m, False{}, False{}) : U32}, h)
    case False{} True{}:
      K.ff({High(m, False{}, True{}) == High(m, False{}, False{}) : U32}, h)

def or.none(x: U32) -> {U32.or(x, 0) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(Nu.n32()), U32, z => U32{z}, Word.or(Nu.n32(), w, Word.zero(Nu.n32())), w, Wd.or.zero(Nu.n32(), w))

def pick.same(b: Bool, +x: U32, +y: U32, h: {x == y : U32}) -> {Bool.pick(U32, b, x, y) == y : U32}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def plain.high(+m: Nat) -> {High(m, False{}, False{}) == Wo.High.hdr(m) : U32}:
  pick.same(Bg.High.is_frame(Wo.High.hdr(m)), U32.or(Wo.High.hdr(m), 0), Wo.High.hdr(m), or.none(Wo.High.hdr(m)))

def number(+n: Lr.Nums, +m: Nat) -> {Lr.Number(n, Cd.Word32.k{Wo.High.hdr(m)}) == Wo.High.hdr(m) : U32}:
  Ex.number.k(n, Wo.High.hdr(m))

def plain.to(+n: Lr.Nums, +m: Nat, +f: Nt.Fn, +lo: U32, +hi: U32, h: Header(n, Nil{}, m, f, lo, hi)) -> Lr.Is(n, Nt.Wd.hdr{m, f}, lo, hi):
  (+a, (+b, (r, (ok, (e, g))))) = h
  (ok, (e, Equal.trans(U32, hi, High(m, a, b), Lr.Number(n, Cd.Word32.k{Wo.High.hdr(m)}), g,
    Equal.trans(U32, High(m, a, b), High(m, False{}, False{}), Lr.Number(n, Cd.Word32.k{Wo.High.hdr(m)}), none.high(m, a, b, r),
      Equal.trans(U32, High(m, False{}, False{}), Wo.High.hdr(m), Lr.Number(n, Cd.Word32.k{Wo.High.hdr(m)}), plain.high(m), Equal.sym(U32, Lr.Number(n, Cd.Word32.k{Wo.High.hdr(m)}), Wo.High.hdr(m), number(n, m)))))))

def plain.from(+n: Lr.Nums, +m: Nat, +f: Nt.Fn, +lo: U32, +hi: U32, h: Lr.Is(n, Nt.Wd.hdr{m, f}, lo, hi)) -> Header(n, Nil{}, m, f, lo, hi):
  (ok, (e, g)) = h
  (False{}, (False{}, ({==}, (ok, (e, Equal.trans(U32, hi, Wo.High.hdr(m), High(m, False{}, False{}), Equal.trans(U32, hi, Lr.Number(n, Cd.Word32.k{Wo.High.hdr(m)}), Wo.High.hdr(m), g, number(n, m)), Equal.sym(U32, High(m, False{}, False{}), Wo.High.hdr(m), plain.high(m))))))))

# LEMMAS: with no marks it is the relation of the program for one lane
def plain(+n: Lr.Nums, w: Nt.Wd, +lo: U32, +hi: U32, h: Is(n, Nil{}, w, lo, hi)) -> Lr.Is(n, w, lo, hi):
  Nv.wd.at.f(13n, Data, w, u => Is(n, Nil{}, u, lo, hi), u => Lr.Is(n, u, lo, hi), u => R => R -> Lr.Is(n, u, lo, hi), +u => e => e, {==}, +m => +f => e => plain.to(n, m, f, lo, hi, e))(h)

def plain.back(+n: Lr.Nums, w: Nt.Wd, +lo: U32, +hi: U32, h: Lr.Is(n, w, lo, hi)) -> Is(n, Nil{}, w, lo, hi):
  Nv.wd.at.f(13n, Data, w, u => Is(n, Nil{}, u, lo, hi), u => Lr.Is(n, u, lo, hi), u => R => Lr.Is(n, u, lo, hi) -> R, +u => e => e, {==}, +m => +f => e => plain.from(n, m, f, lo, hi, e))(h)

def plain.words(ws: List<&2, Nt.Wd>, +n: Lr.Nums, +v: Mm.Buffers, +b: U32, +i: Nat, h: Words(ws, n, Nil{}, v, b, i)) -> Ls.Words(ws, n, v, b, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{Tuple{+lo, Tuple{+hi, Tuple{r, x}}}, more}:
      ((lo, (hi, (plain(n, w, lo, hi, r), x))), plain.words(rest, n, v, b, 1n+i, more))

def plain.words.back(ws: List<&2, Nt.Wd>, +n: Lr.Nums, +v: Mm.Buffers, +b: U32, +i: Nat, h: Ls.Words(ws, n, v, b, i)) -> Words(ws, n, Nil{}, v, b, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{Tuple{+lo, Tuple{+hi, Tuple{r, x}}}, more}:
      ((lo, (hi, (plain.back(n, w, lo, hi, r), x))), plain.words.back(rest, n, v, b, 1n+i, more))

# The readers of a header
# -----------------------
#
# Op.size shifts it by 13 bits and Op.kind by 7. Op.new asks Acc for the bit 4 only. The tests of ../../Code/impl.bend look at the bits 4, 5, 6 and 31: Op.high with 16, 32, 64
# or the last bit; and with 63 or 47, where the word that they want has the bit 4 or 5. So no reader sees the bits 0 and 1, but Flags of ../../Machine/group.bend.

def low(a: Bool, b: Bool, x: U32) -> U32:
  match x:
    case U32{WCon{c, WCon{d, t}}}:
      U32{WCon{Bool.or(c, a), WCon{Bool.or(d, b), t}}}

def low.is(a: Bool, b: Bool, x: U32) -> {U32.or(x, Bits(a, b)) == low(a, b, x) : U32}:
  match a b x:
    case True{} True{} U32{WCon{+c, WCon{+d, +t}}}:
      Equal.cong(Word(Nu.n30()), U32, z => U32{WCon{Bool.or(c, True{}), WCon{Bool.or(d, True{}), z}}}, Word.or(Nu.n30(), t, Word.zero(Nu.n30())), t, Wd.or.zero(Nu.n30(), t))
    case True{} False{} U32{WCon{+c, WCon{+d, +t}}}:
      Equal.cong(Word(Nu.n30()), U32, z => U32{WCon{Bool.or(c, True{}), WCon{Bool.or(d, False{}), z}}}, Word.or(Nu.n30(), t, Word.zero(Nu.n30())), t, Wd.or.zero(Nu.n30(), t))
    case False{} True{} U32{WCon{+c, WCon{+d, +t}}}:
      Equal.cong(Word(Nu.n30()), U32, z => U32{WCon{Bool.or(c, False{}), WCon{Bool.or(d, True{}), z}}}, Word.or(Nu.n30(), t, Word.zero(Nu.n30())), t, Wd.or.zero(Nu.n30(), t))
    case False{} False{} U32{WCon{+c, WCon{+d, +t}}}:
      Equal.cong(Word(Nu.n30()), U32, z => U32{WCon{Bool.or(c, False{}), WCon{Bool.or(d, False{}), z}}}, Word.or(Nu.n30(), t, Word.zero(Nu.n30())), t, Wd.or.zero(Nu.n30(), t))

def low.shift(+a: Bool, +b: Bool, x: U32) -> {U32.shrn(low(a, b, x), 2n) == U32.shrn(x, 2n) : U32}:
  match x:
    case U32{WCon{+c, WCon{+d, +t}}}:
      {==}

def shift.more(k: Nat, +x: U32, +y: U32, +h: {U32.shrn(x, 2n) == U32.shrn(y, 2n) : U32}) -> {U32.shrn(x, 2n+k) == U32.shrn(y, 2n+k) : U32}:
  match k:
    case 0n:
      h
    case 1n+p:
      Equal.cong(U32, U32, z => U32.shr(z), U32.shrn(x, 2n+p), U32.shrn(y, 2n+p), shift.more(p, x, y, h))

def picked(-A: Data, q: Bool, +x: U32, +y: U32, -f: U32 -> A, h: {f(x) == f(y) : A}) -> {f(Bool.pick(U32, q, x, y)) == f(y) : A}:
  match q:
    case True{}:
      h
    case False{}:
      {==}

# LEMMA: how many words a cell has, and its kind, do not see the flags
def shift(+k: Nat, +m: Nat, +a: Bool, +b: Bool) -> {U32.shrn(High(m, a, b), 2n+k) == U32.shrn(Wo.High.hdr(m), 2n+k) : U32}:
  +x = Wo.High.hdr(m)
  picked(U32, Bg.High.is_frame(x), U32.or(x, Bits(a, b)), x, z => U32.shrn(z, 2n+k),
    (%Equal.sym(U32, U32.or(x, Bits(a, b)), low(a, b, x), low.is(a, b, x)) : {U32.shrn(_, 2n+k) == U32.shrn(x, 2n+k) : U32}; shift.more(k, low(a, b, x), x, low.shift(a, b, x))))

def and.no(a: Bool) -> {Bool.and(a, False{}) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def low.mask(+a: Bool, +b: Bool, +t: Word(Nu.n30()), x: U32) -> {U32.and(low(a, b, x), U32{WCon{False{}, WCon{False{}, t}}}) == U32.and(x, U32{WCon{False{}, WCon{False{}, t}}}) : U32}:
  match x:
    case U32{WCon{+c, WCon{+d, +w}}}:
      %Equal.sym(Bool, Bool.and(Bool.or(c, a), False{}), False{}, and.no(Bool.or(c, a))) : {U32{WCon{_, WCon{Bool.and(Bool.or(d, b), False{}), Word.and(Nu.n30(), w, t)}}} == U32{WCon{Bool.and(c, False{}), WCon{Bool.and(d, False{}), Word.and(Nu.n30(), w, t)}}} : U32}
      %Equal.sym(Bool, Bool.and(Bool.or(d, b), False{}), False{}, and.no(Bool.or(d, b))) : {U32{WCon{False{}, WCon{_, Word.and(Nu.n30(), w, t)}}} == U32{WCon{Bool.and(c, False{}), WCon{Bool.and(d, False{}), Word.and(Nu.n30(), w, t)}}} : U32}
      %Equal.sym(Bool, Bool.and(c, False{}), False{}, and.no(c)) : {U32{WCon{False{}, WCon{False{}, Word.and(Nu.n30(), w, t)}}} == U32{WCon{_, WCon{Bool.and(d, False{}), Word.and(Nu.n30(), w, t)}}} : U32}
      %Equal.sym(Bool, Bool.and(d, False{}), False{}, and.no(d)) : {U32{WCon{False{}, WCon{False{}, Word.and(Nu.n30(), w, t)}}} == U32{WCon{False{}, WCon{_, Word.and(Nu.n30(), w, t)}}} : U32}
      {==}

# LEMMA: nor does a test of other bits: t are the bits of the mask from the third one on
def mask(+t: Word(Nu.n30()), +m: Nat, +a: Bool, +b: Bool) -> {U32.and(High(m, a, b), U32{WCon{False{}, WCon{False{}, t}}}) == U32.and(Wo.High.hdr(m), U32{WCon{False{}, WCon{False{}, t}}}) : U32}:
  +x = Wo.High.hdr(m)
  picked(U32, Bg.High.is_frame(x), U32.or(x, Bits(a, b)), x, z => U32.and(z, U32{WCon{False{}, WCon{False{}, t}}}),
    (%Equal.sym(U32, U32.or(x, Bits(a, b)), low(a, b, x), low.is(a, b, x)) : {U32.and(_, U32{WCon{False{}, WCon{False{}, t}}}) == U32.and(x, U32{WCon{False{}, WCon{False{}, t}}}) : U32}; low.mask(a, b, t, x)))

# The flag of a fork
# ------------------

def even(x: U32) -> {Uw.Bit(U32.or(U32.shl(x), 0)) == False{} : Bool}:
  match x:
    case U32{WCon{+a, +w}}:
      {==}

def low.bit(+a: Bool, +b: Bool, x: U32) -> {Uw.Bit(low(a, b, x)) == Bool.or(Uw.Bit(x), a) : Bool}:
  match x:
    case U32{WCon{+c, WCon{+d, +t}}}:
      {==}

def bit.of(q: Bool, +m: Nat, +a: Bool, +b: Bool) -> {Uw.Bit(Bool.pick(U32, q, U32.or(Wo.High.hdr(m), Bits(a, b)), Wo.High.hdr(m))) == Bool.and(q, a) : Bool}:
  match q:
    case True{}:
      %Equal.sym(U32, U32.or(Wo.High.hdr(m), Bits(a, b)), low(a, b, Wo.High.hdr(m)), low.is(a, b, Wo.High.hdr(m))) : {Uw.Bit(_) == a : Bool}
      Equal.trans(Bool, Uw.Bit(low(a, b, Wo.High.hdr(m))), Bool.or(Uw.Bit(Wo.High.hdr(m)), a), a, low.bit(a, b, Wo.High.hdr(m)),
        (%Equal.sym(Bool, Uw.Bit(Wo.High.hdr(m)), False{}, even(U32.shln(Wo.Kind.hdr(m), 6n))) : {Bool.or(_, a) == a : Bool}; {==}))
    case False{}:
      even(U32.shln(Wo.Kind.hdr(m), 6n))

# LEMMA: the bit that Note reads is the mark of the function
def bit(+m: Nat, +a: Bool, +b: Bool) -> {Uw.Bit(High(m, a, b)) == Bool.and(Bg.High.is_frame(Wo.High.hdr(m)), a) : Bool}:
  bit.of(Bg.High.is_frame(Wo.High.hdr(m)), m, a, b)
