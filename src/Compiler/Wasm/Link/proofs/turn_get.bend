# Link: the host reads the output
# ===============================
#
# output: when Native reads the bytes that the word 0 of the memory names (Nt.State.read),
# the host reads the same bytes. room: a piece of memory that Native has is there for the
# host too.

import Base
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Wasm/impl.bend as Wm
import ../../../Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/limits.bend as Lm
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/memw.bend as Mw
import ../../shared/proofs/grow.bend as Gw
import ../../shared/proofs/host.bend as Hs
import ./nums.bend as Nu
import ./rel.bend as Re
import ./state.bend as Sa
import ./steps.bend as Ps
import ./sim_op.bend as Op
import ./sim_load.bend as Sl
import ./turn_put.bend as Tp
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/split.bend as By

# Rooms
# -----

# n bytes are in as many words as Native says
def words.up(n: Nat) -> {Nat.is_le(n, Q.times2(3n, Nt.Byte.words(n))) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n+p:
      words.up(p)

def room(+a: Nat, +k: Nat, +p: Nat, +h: {Nat.is_le(Nat.add(Nt.Byte.words(k), a), A.Pages.words(p)) == True{} : Bool}) -> {Nat.is_le(Nat.add(Q.times2(3n, a), k), Q.times2(16n, p)) == True{} : Bool}:
  +c = Nt.Byte.words(k)
  K.le.trans(Nat.add(Q.times2(3n, a), k), Nat.add(Q.times2(3n, a), Q.times2(3n, c)), Q.times2(16n, p), K.le.mono(Q.times2(3n, a), k, Q.times2(3n, c), words.up(k)),
    (%A.times2.add(3n, a, c) : {Nat.is_le(_, Q.times2(16n, p)) == True{} : Bool};
     %Equal.sym(Nat, Q.times2(16n, p), Q.times2(3n, Q.times2(13n, p)), A.times2.twice(13n, 3n, p)) : {Nat.is_le(Q.times2(3n, Nat.add(a, c)), _) == True{} : Bool};
     Dou.times2.le(3n, Nat.add(a, c), Q.times2(13n, p), (%A.pages.words(p) : {Nat.is_le(Nat.add(a, c), _) == True{} : Bool}; %K.add.comm(c, a) : {Nat.is_le(_, A.Pages.words(p)) == True{} : Bool}; h : {Nat.is_le(Nat.add(a, c), Q.times2(13n, p)) == True{} : Bool}))
     : {Nat.is_le(Nat.add(Q.times2(3n, a), Q.times2(3n, c)), Q.times2(16n, p)) == True{} : Bool}))

# Native's own test of it
def has.room(+a: Nat, +k: Nat, +p: Nat, h: {Nt.Mem.has_bytes(a, k, p) == True{} : Bool}) -> {Nat.is_le(Nat.add(Nt.Byte.words(k), a), A.Pages.words(p)) == True{} : Bool}:
  K.and.r(Nt.Nat.fits8(a), Nat.is_le(Nat.add(Nt.Byte.words(k), a), Nat.mul(p, Nt.Page.words())), h)

def has.fits(+a: Nat, +k: Nat, +p: Nat, h: {Nt.Mem.has_bytes(a, k, p) == True{} : Bool}) -> {N.fits(32n, Q.times2(3n, a)) == True{} : Bool}:
  Lm.fits8(a, K.and.l(Nt.Nat.fits8(a), Nat.is_le(Nat.add(Nt.Byte.words(k), a), Nat.mul(p, Nt.Page.words())), h))

# Bytes
# -----

# the byte i of the word c
def byte.at(i: Nat, +c: Nat, +mem: Mm.Wasm.Bytes, +l: {Nat.is_lt(i, 8n) == True{} : Bool}) -> {Hs.At(Nat.add(i, Q.times2(3n, c)), mem) == Mw.nth(i, 8n, A.Mem.word(c, mem)) : Word(8n)}:
  match i:
    case 0n:
      Hs.at.word(False{}, False{}, False{}, c, mem)
    case 1n:
      Hs.at.word(True{}, False{}, False{}, c, mem)
    case 2n:
      Hs.at.word(False{}, True{}, False{}, c, mem)
    case 3n:
      Hs.at.word(True{}, True{}, False{}, c, mem)
    case 4n:
      Hs.at.word(False{}, False{}, True{}, c, mem)
    case 5n:
      Hs.at.word(True{}, False{}, True{}, c, mem)
    case 6n:
      Hs.at.word(False{}, True{}, True{}, c, mem)
    case 7n:
      Hs.at.word(True{}, True{}, True{}, c, mem)
    case 8n++j:
      K.lt.zero({Hs.At(Nat.add(8n+j, Q.times2(3n, c)), mem) == Mw.nth(8n+j, 8n, A.Mem.word(c, mem)) : Word(8n)}, j, l)

def Byte(w: Maybe<&2, Nt.Wd>) -> Word(8n):
  match w:
    case Some{Nt.Wd.word{8n, b}}:
      b
    case _:
      Word.zero(8n)

# what Nt.Bytes.con joins
def Joined(-x: Maybe<&2, Nt.Wd>, -y: Maybe<&2, Re.Bs()>, -bs: Re.Bs()) -> Data:
  Sigma<&2, &2, Word(8n), b => Sigma<&2, &2, Re.Bs(), rest => K.P2({x == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>}, K.P2({y == Some{rest} : Maybe<&2, Re.Bs()>}, {Con{b, rest} == bs : Re.Bs()}))>>

def joined(x: Maybe<&2, Nt.Wd>, +y: Maybe<&2, Re.Bs()>, -bs: Re.Bs(), e: {Nt.Bytes.con(x, y) == Some{bs} : Maybe<&2, Re.Bs()>}) -> Joined(x, y, bs):
  match x:
    case None{}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)
    case Some{Nt.Wd.ptr{+a, +b, +c, +uw1692}}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)
    case Some{Nt.Wd.ctor{+a}}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)
    case Some{Nt.Wd.odd{+a}}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)
    case Some{Nt.Wd.lab{+a}}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)
    case Some{Nt.Wd.rfl{}}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)
    case Some{Nt.Wd.opq{}}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)
    case Some{Nt.Wd.nil{}}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)
    case Some{Nt.Wd.nat{+a}}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)
    case Some{Nt.Wd.word{+k, +b}}:
      match k y:
        case 0n +y0:
          K.none.some(Re.Bs(), Joined(Some{Nt.Wd.word{0n, b}}, y0, bs), bs, e)
        case 1n +y0:
          K.none.some(Re.Bs(), Joined(Some{Nt.Wd.word{1n, b}}, y0, bs), bs, e)
        case 2n +y0:
          K.none.some(Re.Bs(), Joined(Some{Nt.Wd.word{2n, b}}, y0, bs), bs, e)
        case 3n +y0:
          K.none.some(Re.Bs(), Joined(Some{Nt.Wd.word{3n, b}}, y0, bs), bs, e)
        case 4n +y0:
          K.none.some(Re.Bs(), Joined(Some{Nt.Wd.word{4n, b}}, y0, bs), bs, e)
        case 5n +y0:
          K.none.some(Re.Bs(), Joined(Some{Nt.Wd.word{5n, b}}, y0, bs), bs, e)
        case 6n +y0:
          K.none.some(Re.Bs(), Joined(Some{Nt.Wd.word{6n, b}}, y0, bs), bs, e)
        case 7n +y0:
          K.none.some(Re.Bs(), Joined(Some{Nt.Wd.word{7n, b}}, y0, bs), bs, e)
        case 8n Some{+rest}:
          (b, (rest, ({==}, ({==}, K.some.inj(Re.Bs(), Con{b, rest}, bs, e)))))
        case 8n None{}:
          K.none.some(Re.Bs(), Joined(Some{Nt.Wd.word{8n, b}}, y, bs), bs, e)
        case 9n++j +y0:
          K.none.some(Re.Bs(), Joined(Some{Nt.Wd.word{9n+j, b}}, y0, bs), bs, e)
    case Some{Nt.Wd.u32{+a}}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)
    case Some{Nt.Wd.fun{+a}}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)
    case Some{Nt.Wd.exp{+a}}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)
    case Some{Nt.Wd.none{}}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)
    case Some{Nt.Wd.hdr{+a, +b}}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)
    case Some{Nt.Wd.fwd{+a}}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)
    case Some{Nt.Wd.adr{+a}}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)
    case Some{Nt.Wd.num{+a}}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)
    case Some{Nt.Wd.slot{+a, +b}}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)
    case Some{Nt.Wd.raw{+a}}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)
    case Some{Nt.Wd.flat{+ws, +pg}}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)
    case Some{Nt.Wd.arr{+ax, +sx, +kx, +uw1693}}:
      K.none.some(Re.Bs(), Joined(x, y, bs), bs, e)

def bytes(k: Nat, +x: Nat, +a: Nat, +m: Sa.Wds(), +p: Nat, +mem: Mm.Wasm.Bytes, +n: Nu.Nums, +bs: Re.Bs(), +h: Sa.Mems(m, 0n, mem, n), e: {Nt.Mem.bytes(k, x, a, m, p) == Some{bs} : Maybe<&2, Re.Bs()>}) -> {Hs.Read(k, Nat.add(x, Q.times2(3n, a)), mem) == bs : Re.Bs()}:
  match k:
    case 0n:
      K.some.inj(Re.Bs(), Nil{}, bs, e)
    case 1n++q:
      {\{Tuple: +b => \{Tuple: +rest2 => \{Tuple: eb => \{Tuple: er2 => ec => (+c = Nat.add(x, Q.times2(3n, a)); %ec : {Hs.Read(1n+q, c, mem) == _ : Re.Bs()}; %Equal.sym(Word(8n), Hs.At(c, mem), b, {\{Nt.Place: +c2 => +i => +ep2 => +e2 => (+v = A.Mem.word(c2, mem); +w = {Nt.Wd.word{8n, b} : Nt.Wd}; +q2 = {Sl.byte.if(Nt.Mem.has(c2, p), m, c2, i, w, e2) : K.P2({Nt.Mem.has(c2, p) == True{} : Bool}, {Nt.Raw.get(Some{Nt.Mem.get(m, c2)}, i) == Some{w} : Maybe<&2, Nt.Wd>})}; +iv = {(%K.add.zero(c2) : Re.Is(n, Nt.Mem.get(m, c2), H.hi(A.Mem.word(_, mem)), H.lo(A.Mem.word(_, mem))); Sa.mems.get(m, c2, 0n, mem, n, h) : Re.Is(n, Nt.Mem.get(m, c2), H.hi(v), H.lo(v))) : Re.Is(n, Nt.Mem.get(m, c2), H.hi(v), H.lo(v))}; +ee = {Sl.raw.is(Nt.Mem.get(m, c2), i, w, n, v, iv, K.p2.snd({Nt.Mem.has(c2, p) == True{} : Bool}, {Nt.Raw.get(Some{Nt.Mem.get(m, c2)}, i) == Some{w} : Maybe<&2, Nt.Wd>}, q2)) : {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}}; +es = {(%ep2 : {Nat.add(x, Q.times2(3n, a)) == Nat.add(Op.Place.rest(_), Q.times2(3n, Op.Place.word(_))) : Nat}; Op.place.sum(x, a) : {Nat.add(x, Q.times2(3n, a)) == Nat.add(i, Q.times2(3n, c2)) : Nat}) : {Nat.add(x, Q.times2(3n, a)) == Nat.add(i, Q.times2(3n, c2)) : Nat}}; %Equal.sym(Nat, Nat.add(x, Q.times2(3n, a)), Nat.add(i, Q.times2(3n, c2)), es) : {Hs.At(_, mem) == b : Word(8n)}; Equal.trans(Word(8n), Hs.At(Nat.add(i, Q.times2(3n, c2)), mem), Mw.nth(i, 8n, v), b, byte.at(i, c2, mem, (%ep2 : {Nat.is_lt(Op.Place.rest(_), 8n) == True{} : Bool}; Op.place.few(x, a) : {Nat.is_lt(i, 8n) == True{} : Bool})), Equal.cong(Maybe<&2, Nt.Wd>, Word(8n), y => Byte(y), Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}}, Some{w}, ee))); \{}} : @pl2: Nt.Place -> @+ep2: {Nt.Place.of(x, a) == pl2 : Nt.Place} -> @+e2: {Nt.Mem.byte(m, p, pl2) == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>} -> {Hs.At(Nat.add(x, Q.times2(3n, a)), mem) == b : Word(8n)}}(Nt.Place.of(x, a), {==}, eb)) : {Con{_, Hs.Read(q, 1n+c, mem)} == Con{b, rest2} : Re.Bs()}; Equal.cong(Re.Bs(), Re.Bs(), l => Con{b, l}, Hs.Read(q, 1n+c, mem), rest2, bytes(q, 1n+x, a, m, p, mem, n, rest2, h, er2))); \{}}; \{}}; \{}}; \{}} : @j4: Joined(Nt.Mem.byte(m, p, Nt.Place.of(x, a)), Nt.Mem.bytes(q, 1n+x, a, m, p), bs) -> {Hs.Read(1n+q, Nat.add(x, Q.times2(3n, a)), mem) == bs : Re.Bs()}}(joined(Nt.Mem.byte(m, p, Nt.Place.of(x, a)), Nt.Mem.bytes(q, 1n+x, a, m, p), bs, e))

# The output
# ----------

def is_slot(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.slot{_, _}:
      True{}
    case _:
      False{}

# the k bytes from the address a on
def body(+p: Nat, +mem: Mm.Wasm.Bytes, +a: Nat, +k: Nat, +bs: Re.Bs(), +few: A.Few(p), +ha: {N.fits(32n, Q.times2(3n, a)) == True{} : Bool}, +hk: {N.fits(32n, k) == True{} : Bool}, +r: {Nat.is_le(Nat.add(Q.times2(3n, a), k), Q.times2(16n, p)) == True{} : Bool},
  eb: {Hs.Read(k, Q.times2(3n, a), mem) == bs : Re.Bs()}) -> {Wm.Wasm.run.output.if(Ex.Wasm.fits(U.U(p), U.U(Q.times2(3n, a)), U.U(k)), mem, U.U(Q.times2(3n, a)), U.U(k)) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}:
  %Equal.sym(Bool, Ex.Wasm.fits(U.U(p), U.U(Q.times2(3n, a)), U.U(k)), True{}, Hs.fits(p, Q.times2(3n, a), k, few, ha, hk, r)) : {Wm.Wasm.run.output.if(_, mem, U.U(Q.times2(3n, a)), U.U(k)) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}
  %Equal.sym(Nat, U32.to_nat(U.U(k)), k, U321.to.from(k, hk)) : {Wm.Wasm.Outcome.result{Ex.Wasm.read.bytes(_, mem, U.U(Q.times2(3n, a)))} == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}
  Equal.cong(Re.Bs(), Wm.Wasm.Outcome, l => Wm.Wasm.Outcome.result{l}, Ex.Wasm.read.bytes(k, mem, U.U(Q.times2(3n, a))), bs, Equal.trans(Re.Bs(), Ex.Wasm.read.bytes(k, mem, U.U(Q.times2(3n, a))), Hs.Read(k, Q.times2(3n, a), mem), bs, Hs.read(k, Q.times2(3n, a), mem), eb))

# g: the word 0
def word0(g: Nt.Wd, +m: Sa.Wds(), +p: Nat, +mem: Mm.Wasm.Bytes, +n: Nu.Nums, +bs: Re.Bs(), +few: A.Few(p), +h: Tp.Words(m, mem, p, n), +eg: {Nt.Mem.get(m, 0n) == g : Nt.Wd}, +iv: Re.Is(n, g, H.hi(A.Mem.word(0n, mem)), H.lo(A.Mem.word(0n, mem))), +e: {Nt.Mem.read(m, p, g) == Some{bs} : Maybe<&2, Re.Bs()>}) ->
  {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}:
  match g:
    case Nt.Wd.ptr{_, _, _, _}:
      K.none.some(Re.Bs(), {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}, bs, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Re.Bs(), {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}, bs, e)
    case Nt.Wd.odd{_}:
      K.none.some(Re.Bs(), {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}, bs, e)
    case Nt.Wd.lab{_}:
      K.none.some(Re.Bs(), {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}, bs, e)
    case Nt.Wd.rfl{}:
      K.none.some(Re.Bs(), {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}, bs, e)
    case Nt.Wd.opq{}:
      K.none.some(Re.Bs(), {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}, bs, e)
    case Nt.Wd.nil{}:
      K.none.some(Re.Bs(), {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}, bs, e)
    case Nt.Wd.nat{_}:
      K.none.some(Re.Bs(), {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}, bs, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Re.Bs(), {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}, bs, e)
    case Nt.Wd.u32{_}:
      K.none.some(Re.Bs(), {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}, bs, e)
    case Nt.Wd.fun{_}:
      K.none.some(Re.Bs(), {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}, bs, e)
    case Nt.Wd.exp{_}:
      K.none.some(Re.Bs(), {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}, bs, e)
    case Nt.Wd.none{}:
      K.none.some(Re.Bs(), {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}, bs, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Re.Bs(), {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}, bs, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Re.Bs(), {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}, bs, e)
    case Nt.Wd.adr{_}:
      K.none.some(Re.Bs(), {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}, bs, e)
    case Nt.Wd.num{_}:
      K.none.some(Re.Bs(), {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}, bs, e)
    case Nt.Wd.slot{+a, +k}:
      (+h1, +h2) = h
      (+ok, +iv2) = iv
      (+fi, _) = ok
      (+e1, +e2) = iv2
      +x = U.U(Q.times2(3n, a))
      +y = U.U(k)
      +q = {By.bool(Nt.Mem.has_bytes(a, k, p), b => @e3: {Nt.State.read.if(b, Nt.Mem.bytes(k, 0n, a, m, p)) == Some{bs} : Maybe<&2, Re.Bs()>} -> K.P2({b == True{} : Bool}, {Nt.Mem.bytes(k, 0n, a, m, p) == Some{bs} : Maybe<&2, Re.Bs()>}), e3 => ({==}, e3), e3 => K.none.some(Re.Bs(), K.P2({False{} == True{} : Bool}, {Nt.Mem.bytes(k, 0n, a, m, p) == Some{bs} : Maybe<&2, Re.Bs()>}), bs, e3))(e) : K.P2({Nt.Mem.has_bytes(a, k, p) == True{} : Bool}, {Nt.Mem.bytes(k, 0n, a, m, p) == Some{bs} : Maybe<&2, Re.Bs()>})}
      +has = {K.p2.fst({Nt.Mem.has_bytes(a, k, p) == True{} : Bool}, {Nt.Mem.bytes(k, 0n, a, m, p) == Some{bs} : Maybe<&2, Re.Bs()>}, q) : {Nt.Mem.has_bytes(a, k, p) == True{} : Bool}}
      +ha = {has.fits(a, k, p, has) : {N.fits(32n, Q.times2(3n, a)) == True{} : Bool}}
      +hk = {Lm.fits(k, K.and.r(Nt.Nat.fits8(a), Nt.Nat.fits(k), Re.fit.if(Nt.Nat.fits8(a) && Nt.Nat.fits(k), Nt.Wd.slot{a, k}, Nt.Wd.slot{a, k}, fi))) : {N.fits(32n, k) == True{} : Bool}}
      +ea = {Equal.trans(U32, H.lo(A.Mem.word(0n, mem)), Re.Lw(n, Nt.Wd.slot{a, k}), x, e2, Ps.eight(a, ha)) : {H.lo(A.Mem.word(0n, mem)) == x : U32}}
      +ek = {e1 : {H.hi(A.Mem.word(0n, mem)) == y : U32}}
      +h0 = {{\{Nil: h3 => e4 => K.ff(A.Has(p, 0n), e4); \{Con: +w => +rest => h3 => e4 => Sa.in.first(w, rest, 0n, p, h3); \{}}} : @m2: Sa.Wds() -> @h3: Sa.InMem(m2, 0n, p) -> @e4: {is_slot(Nt.Mem.get(m2, 0n)) == True{} : Bool} -> A.Has(p, 0n)}(m, h2, (%Equal.sym(Nt.Wd, Nt.Mem.get(m, 0n), Nt.Wd.slot{a, k}, eg) : {is_slot(_) == True{} : Bool}; {==} : {is_slot(Nt.Mem.get(m, 0n)) == True{} : Bool})) : A.Has(p, 0n)}
      Equal.trans(Wm.Wasm.Outcome, Wm.Wasm.run.output(Some{A.Pages(p, mem)}), Wm.Wasm.run.output.if(Ex.Wasm.fits(U.U(p), x, y), mem, x, y), Wm.Wasm.Outcome.result{bs}, (+x2 = U.U(Q.times2(3n, a)); +y2 = U.U(k); +r = Wm.Wasm.run.output.if(Ex.Wasm.fits(U.U(p), x2, y2), mem, x2, y2); %Equal.sym(U32, Ex.Wasm.u32(N.from(64n, p)), U.U(p), Gw.low(p)) : {Wm.Wasm.run.output.at(Ex.Wasm.fits(_, 0, 8), _, mem) == r : Wm.Wasm.Outcome}; %Equal.sym(Bool, Ex.Wasm.fits(U.U(p), 0, 8), True{}, Hs.fits(p, 0n, 8n, few, {==}, {==}, A.bound.up(0n, p, h0))) : {Wm.Wasm.run.output.at(_, U.U(p), mem) == r : Wm.Wasm.Outcome}; %Equal.sym(Ex.Wasm.Peek<U32>, Ex.Wasm.read32(mem, 0), Hs.Seen32(H.lo(A.Mem.word(0n, mem)), mem), Hs.read32.lo(0n, mem)) : {Wm.Wasm.run.output.a(U.U(p), _) == r : Wm.Wasm.Outcome}; %Equal.sym(Ex.Wasm.Peek<U32>, Ex.Wasm.read32(mem, 4), Hs.Seen32(H.hi(A.Mem.word(0n, mem)), mem), Hs.read32.hi(0n, mem)) : {Wm.Wasm.run.output.n(U.U(p), H.lo(A.Mem.word(0n, mem)), _) == r : Wm.Wasm.Outcome}; %Equal.sym(U32, H.lo(A.Mem.word(0n, mem)), x2, ea) : {Wm.Wasm.run.output.if(Ex.Wasm.fits(U.U(p), _, H.hi(A.Mem.word(0n, mem))), mem, _, H.hi(A.Mem.word(0n, mem))) == r : Wm.Wasm.Outcome}; %Equal.sym(U32, H.hi(A.Mem.word(0n, mem)), y2, ek) : {Wm.Wasm.run.output.if(Ex.Wasm.fits(U.U(p), x2, _), mem, x2, _) == r : Wm.Wasm.Outcome}; {==}), body(p, mem, a, k, bs, few, ha, hk, room(a, k, p, has.room(a, k, p, has)), bytes(k, 0n, a, m, p, mem, n, bs, h1, K.p2.snd({Nt.Mem.has_bytes(a, k, p) == True{} : Bool}, {Nt.Mem.bytes(k, 0n, a, m, p) == Some{bs} : Maybe<&2, Re.Bs()>}, q))))
    case Nt.Wd.raw{_}:
      K.none.some(Re.Bs(), {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}, bs, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Re.Bs(), {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}, bs, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Re.Bs(), {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}, bs, e)

def output(+m: Sa.Wds(), +p: Nat, +mem: Mm.Wasm.Bytes, +n: Nu.Nums, +bs: Re.Bs(), +few: A.Few(p), +h: Tp.Words(m, mem, p, n), +e: {Nt.Mem.read(m, p, Nt.Mem.get(m, 0n)) == Some{bs} : Maybe<&2, Re.Bs()>}) ->
  {Wm.Wasm.run.output(Some{A.Pages(p, mem)}) == Wm.Wasm.Outcome.result{bs} : Wm.Wasm.Outcome}:
  word0(Nt.Mem.get(m, 0n), m, p, mem, n, bs, few, h, {==}, Sa.mems.get(m, 0n, 0n, mem, n, K.p2.fst(Sa.Mems(m, 0n, mem, n), Sa.InMem(m, 0n, p), h)), e)
