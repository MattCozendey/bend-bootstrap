# Link: the bytes of the parts of a function
# ==========================================
#
# Wr: from the parts a to the parts b, Object has added the bytes that turn r into s.

import Base
import ../../shared/bytes.bend as By
import ../../../../Shared/shared.bend as Sd
import ../../shared/leb.bend as Lb
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../shared/proofs/leb.bend as L
import ../../shared/proofs/sleb.bend as S
import ../../../../Shared/proofs/pack.bend as Pk
import ../../shared/proofs/func.bend as F
import ./nums.bend as Nu
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nms

def Bs() -> Data:
  List<&2, Word(8n)>

# The parts so far
# ----------------

def parts(o: Ob.Out) -> List<&2, Ob.Part>:
  match o:
    case Ob.Out{m, w, ps, _, _}:
      Ob.Wait.parts(m, w, ps)

def tabs(o: Ob.Out) -> Ob.Tables:
  match o:
    case Ob.Out{_, _, _, _, t}:
      t

def size(o: Ob.Out) -> Nat:
  match o:
    case Ob.Out{_, _, _, z, _}:
      z

# the bytes of o, then r. t: the tables of the whole object
def Bytes(o: Ob.Out, n: Nu.Nums, t: Ob.Tables, r: Bs()) -> Bs():
  Ob.Parts.bytes(parts(o), Nu.Rows(n, t), r)

def Wr(-a: Ob.Out, -b: Ob.Out, -n: Nu.Nums, -t: Ob.Tables, -r: Bs(), -s: Bs()) -> Data:
  K.P2({tabs(b) == tabs(a) : Ob.Tables}, K.P2({Bytes(b, n, t, r) == Bytes(a, n, t, s) : Bs()}, {Nat.add(size(b), F.len(r)) == Nat.add(size(a), F.len(s)) : Nat}))

def wr.trans(-a: Ob.Out, -b: Ob.Out, -c: Ob.Out, -n: Nu.Nums, -t: Ob.Tables, -r: Bs(), -s: Bs(), -u: Bs(), p: Wr(b, c, n, t, r, s), q: Wr(a, b, n, t, s, u)) -> Wr(a, c, n, t, r, u):
  (e1, p2) = p
  (e2, e3) = p2
  (d1, q2) = q
  (d2, d3) = q2
  (Equal.trans(Ob.Tables, tabs(c), tabs(b), tabs(a), e1, d1),
    (Equal.trans(Bs(), Bytes(c, n, t, r), Bytes(b, n, t, s), Bytes(a, n, t, u), e2, d2),
      Equal.trans(Nat, Nat.add(size(c), F.len(r)), Nat.add(size(b), F.len(s)), Nat.add(size(a), F.len(u)), e3, d3)))

# Bytes
# -----

def one.more(+z: Nat, +m: Nat) -> {Nat.add(1n+z, m) == Nat.add(z, 1n+m) : Nat}:
  Equal.sym(Nat, Nat.add(z, 1n+m), 1n+Nat.add(z, m), K.add.succ(z, m))

# one byte
def byte(+b: U32, o: Ob.Out, +n: Nu.Nums, +t: Ob.Tables, +r: Bs()) -> Wr(o, Ob.Out.byte(b, o), n, t, r, U321.Put(b, r)):
  match o:
    case Ob.Out{0n, +w, +ps, +z, +tb}:
      ({==}, ({==}, one.more(z, F.len(r))))
    case Ob.Out{1n, +w, +ps, +z, +tb}:
      ({==}, (Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(ps, Nu.Rows(n, t), x), U321.Put(Pk.More1(w, b), U321.Put(U32.shrn(Pk.More1(w, b), 8n), r)), U321.Put(w, U321.Put(b, r)), Pk.more1(w, b, r)), one.more(z, F.len(r))))
    case Ob.Out{2n, +w, +ps, +z, +tb}:
      ({==}, (Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(ps, Nu.Rows(n, t), x), U321.Put(Pk.More2(w, b), U321.Put(U32.shrn(Pk.More2(w, b), 8n), U321.Put(U32.shrn(Pk.More2(w, b), Nms.n16()), r))),
        U321.Put(w, U321.Put(U32.shrn(w, 8n), U321.Put(b, r))), Pk.more2(w, b, r)), one.more(z, F.len(r))))
    case Ob.Out{3n+_, +w, +ps, +z, +tb}:
      ({==}, (Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(ps, Nu.Rows(n, t), x), Pk.Four(Pk.More3(w, b), r), U321.Put(w, U321.Put(U32.shrn(w, 8n), U321.Put(U32.shrn(w, Nms.n16()), U321.Put(b, r)))), Pk.more3(w, b, r)), one.more(z, F.len(r))))

# Numbers in LEB128
# -----------------

def low7.cut(+a: Word(7n), +c: Word(Nms.n25()), h: {c == Word.zero(Nms.n25()) : Word(Nms.n25())}) -> {U32.and(L.cut(a, c), 127) == L.cut(a, c) : U32}:
  %Equal.sym(Word(Nms.n25()), c, Word.zero(Nms.n25()), h) : {U32.and(L.cut(a, _), 127) == L.cut(a, _) : U32}
  L.and127(a, Word.zero(Nms.n25()))

# a number of 7 bits
def low7(x: U32, h: {U32.is_lt(x, 128) == True{} : Bool}) -> {U32.and(x, 127) == x : U32}:
  match x:
    case U32{+w}:
      +a = Sd.Word.low(7n, Nms.n25(), w)
      +c = Sd.Word.high(7n, Nms.n25(), w)
      %W.cat.eta(7n, Nms.n25(), w) : {U32.and(U32{_}, 127) == U32{_} : U32}
      low7.cut(a, c, L.lt128(a, c, (%Equal.sym(Word(Nms.n32()), W.cat(7n, Nms.n25(), a, c), w, W.cat.eta(7n, Nms.n25(), w)) : {U32.is_lt(U32{_}, 128) == True{} : Bool}; h : {U32.is_lt(L.cut(a, c), 128) == True{} : Bool})))

def low6.cut(+a: Word(6n), +q: Bool, +b: Word(Nms.n25()), h: {WCon{q, b} == Word.zero(Nms.n26()) : Word(Nms.n26())}) -> {U32.and(L.cut(S.six(a, q), b), 127) == L.cut(S.six(a, q), b) : U32}:
  low7.cut(S.six(a, q), b, Equal.cong(Word(Nms.n26()), Word(Nms.n25()), w => S.tail(Nms.n25(), w), WCon{q, b}, Word.zero(Nms.n26()), h))

# a number of 6 bits
def low6(x: U32, h: {U32.is_lt(x, 64) == True{} : Bool}) -> {U32.and(x, 127) == x : U32}:
  match x:
    case U32{WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, +b}}}}}}}}:
      +a = {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WNil{}}}}}}} : Word(6n)}
      low6.cut(a, a6, b, S.lt64(a, a6, b, h))

def uleb.if(+p: Nat, last: Bool, +x: U32, +o: Ob.Out) -> {Ob.Out.leb.if(last, x, u => Ob.Out.uleb.go(p, U32.shrn(x, 7n), u), o) == Ob.Out.uleb.at(1n+p, last, x, o) : Ob.Out}:
  match last:
    case True{}:
      {==}
    case False{}:
      {==}

def sleb.if(+p: Nat, last: Bool, +hi: U32, +lo: U32, +o: Ob.Out) -> {Ob.Out.leb.if(last, lo, u => Ob.Out.sleb.go(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), u), o) == Ob.Out.sleb.at(1n+p, last, hi, lo, o) : Ob.Out}:
  match last:
    case True{}:
      {==}
    case False{}:
      {==}

def leb.if(last: Bool, +x: U32, +o: Ob.Out, -after: Ob.Out -> Ob.Out, -more: Bs() -> Bs(), +n: Nu.Nums, +t: Ob.Tables, +r: Bs(), h: {last == True{} : Bool} -> {U32.and(x, 127) == x : U32},
  ih: Wr(Ob.Out.byte(Lb.Leb.more(x), o), after(Ob.Out.byte(Lb.Leb.more(x), o)), n, t, r, more(r)), +m: Bs(), em: {more(r) == m : Bs()}) ->
  Wr(o, Ob.Out.leb.if(last, x, u => after(u), o), n, t, r, Lb.Leb.if(~Word(8n), ~By.Put, last, U32.and(x, 127), r, s => more(s))):
  match last:
    case True{}:
      %Equal.sym(U32, U32.and(x, 127), x, h({==})) : Wr(o, Ob.Out.byte(x, o), n, t, r, U321.Put(_, r))
      byte(x, o, n, t, r)
    case False{}:
      wr.trans(o, Ob.Out.byte(Lb.Leb.more(x), o), after(Ob.Out.byte(Lb.Leb.more(x), o)), n, t, r, more(r), U321.Put(Lb.Leb.more(x), more(r)), ih,
        (%Equal.sym(Bs(), more(r), m, em) : Wr(o, Ob.Out.byte(Lb.Leb.more(x), o), n, t, _, U321.Put(Lb.Leb.more(x), _)); byte(Lb.Leb.more(x), o, n, t, m) : Wr(o, Ob.Out.byte(Lb.Leb.more(x), o), n, t, more(r), U321.Put(Lb.Leb.more(x), more(r)))))

def uleb.go(k: Nat, +x: U32, +o: Ob.Out, +n: Nu.Nums, +t: Ob.Tables, +r: Bs()) -> Wr(o, Ob.Out.uleb.go(k, x, o), n, t, r, Lb.Leb.unsigned.go(~Word(8n), ~By.Put, k, x, r)):
  match k:
    case 0n:
      ({==}, ({==}, {==}))
    case 1n++p:
      %uleb.if(p, U32.is_lt(x, 128), x, o) : Wr(o, _, n, t, r, Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 1n+p, x, r))
      %L.unsigned.if(p, U32.is_lt(x, 128), x, r) : Wr(o, Ob.Out.leb.if(U32.is_lt(x, 128), x, u => Ob.Out.uleb.go(p, U32.shrn(x, 7n), u), o), n, t, r, _)
      leb.if(U32.is_lt(x, 128), x, o, u => Ob.Out.uleb.go(p, U32.shrn(x, 7n), u), s => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), s), n, t, r, h => low7(x, h),
        uleb.go(p, U32.shrn(x, 7n), Ob.Out.byte(Lb.Leb.more(x), o), n, t, r), Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), r), {==})

def sleb.go(k: Nat, +hi: U32, +lo: U32, +o: Ob.Out, +n: Nu.Nums, +t: Ob.Tables, +r: Bs()) -> Wr(o, Ob.Out.sleb.go(k, hi, lo, o), n, t, r, Lb.Leb.signed.go(~Word(8n), ~By.Put, k, hi, lo, r)):
  match k:
    case 0n:
      ({==}, ({==}, {==}))
    case 1n++p:
      %sleb.if(p, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo, o) : Wr(o, _, n, t, r, Lb.Leb.signed.go(~Word(8n), ~By.Put, 1n+p, hi, lo, r))
      %L.signed.if(p, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo, r) : Wr(o, Ob.Out.leb.if(U32.is_zero(hi) && U32.is_lt(lo, 64), lo, u => Ob.Out.sleb.go(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), u), o), n, t, r, _)
      leb.if(U32.is_zero(hi) && U32.is_lt(lo, 64), lo, o, u => Ob.Out.sleb.go(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), u), s => Lb.Leb.signed.go(~Word(8n), ~By.Put, p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), s), n, t, r,
        h => low6(lo, K.and.r(U32.is_zero(hi), U32.is_lt(lo, 64), h)), sleb.go(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), Ob.Out.byte(Lb.Leb.more(lo), o), n, t, r),
        Lb.Leb.signed.go(~Word(8n), ~By.Put, p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), r), {==})

def high(+hi: U32, +o: Ob.Out, +n: Nu.Nums, +t: Ob.Tables, +r: Bs()) -> Wr(o, Ob.Out.high(hi, o), n, t, r, U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), r))):
  +s = Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), r)
  wr.trans(o, Ob.Out.byte(128, o), Ob.Out.high(hi, o), n, t, r, s, U321.Put(128, s), sleb.go(5n, 0, U32.shrn(hi, 3n), Ob.Out.byte(128, o), n, t, r), byte(128, o, n, t, s))
