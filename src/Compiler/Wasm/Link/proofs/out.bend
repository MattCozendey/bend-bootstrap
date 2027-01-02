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
import ./nums.bend as Nu

def Bs() -> Data:
  List<&2, Word(8n)>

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
  Ob.Parts.bytes({\{Ob.Out: m => w => ps => _ => _ => Ob.Wait.parts(m, w, ps); \{}} : @o2: Ob.Out -> List<&2, Ob.Part>}(o), Nu.Rows(n, t), r)

def Wr(-a: Ob.Out, -b: Ob.Out, -n: Nu.Nums, -t: Ob.Tables, -r: Bs(), -s: Bs()) -> Data:
  K.P2({tabs(b) == tabs(a) : Ob.Tables}, K.P2({Bytes(b, n, t, r) == Bytes(a, n, t, s) : Bs()}, {Nat.add(size(b), Sd.Name.len(r)) == Nat.add(size(a), Sd.Name.len(s)) : Nat}))

def wr.trans(-a: Ob.Out, -b: Ob.Out, -c: Ob.Out, -n: Nu.Nums, -t: Ob.Tables, -r: Bs(), -s: Bs(), -u: Bs(), p: Wr(b, c, n, t, r, s), q: Wr(a, b, n, t, s, u)) -> Wr(a, c, n, t, r, u):
  (e1, p2) = p
  (e2, e3) = p2
  (d1, q2) = q
  (d2, d3) = q2
  (Equal.trans(Ob.Tables, tabs(c), tabs(b), tabs(a), e1, d1),
    (Equal.trans(Bs(), Bytes(c, n, t, r), Bytes(b, n, t, s), Bytes(a, n, t, u), e2, d2),
      (%d3 : {Nat.add(size(c), Sd.Name.len(r)) == _ : Nat}; e3)))

# Bytes
# -----

# one byte
def byte(+b: U32, o: Ob.Out, +n: Nu.Nums, +t: Ob.Tables, +r: Bs()) -> Wr(o, Ob.Out.byte(b, o), n, t, r, Sd.Byte.put(b, r)):
  match o:
    case Ob.Out{0n, _, _, +z, _}:
      ({==}, ({==}, Equal.sym(Nat, Nat.add(z, 1n+Sd.Name.len(r)), 1n+Nat.add(z, Sd.Name.len(r)), K.add.succ(z, Sd.Name.len(r)))))
    case Ob.Out{1n, +w, +ps, +z, _}:
      ({==}, (Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(ps, Nu.Rows(n, t), x), Sd.Byte.put(Pk.More1(w, b), Sd.Byte.put(U32.shrn(Pk.More1(w, b), 8n), r)), Sd.Byte.put(w, Sd.Byte.put(b, r)), (%Equal.sym(U32, Pk.More1(w, b), Pk.Join8(w, b), Pk.more1.eq(w, b)) : {Sd.Byte.put(_, Sd.Byte.put(U32.shrn(_, 8n), r)) == Sd.Byte.put(w, Sd.Byte.put(b, r)) : List<&2, Word(8n)>}; Pk.more1.put(w, b, r))), Equal.sym(Nat, Nat.add(z, 1n+Sd.Name.len(r)), 1n+Nat.add(z, Sd.Name.len(r)), K.add.succ(z, Sd.Name.len(r)))))
    case Ob.Out{2n, +w, +ps, +z, _}:
      -t1 = Sd.Byte.put(w, Sd.Byte.put(U32.shrn(w, 8n), Sd.Byte.put(b, r)))
      ({==}, (Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(ps, Nu.Rows(n, t), x), Sd.Byte.put(Pk.More2(w, b), Sd.Byte.put(U32.shrn(Pk.More2(w, b), 8n), Sd.Byte.put(U32.shrn(Pk.More2(w, b), 16n), r))),
        t1, (%Equal.sym(U32, Pk.More2(w, b), Pk.Join16(w, b), Pk.more2.eq(w, b)) : {Sd.Byte.put(_, Sd.Byte.put(U32.shrn(_, 8n), Sd.Byte.put(U32.shrn(_, 16n), r))) == t1 : List<&2, Word(8n)>}; Pk.more2.put(w, b, r))), Equal.sym(Nat, Nat.add(z, 1n+Sd.Name.len(r)), 1n+Nat.add(z, Sd.Name.len(r)), K.add.succ(z, Sd.Name.len(r)))))
    case Ob.Out{3n+_, +w, +ps, +z, _}:
      -t2 = Sd.Byte.put(w, Sd.Byte.put(U32.shrn(w, 8n), Sd.Byte.put(U32.shrn(w, 16n), Sd.Byte.put(b, r))))
      ({==}, (Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(ps, Nu.Rows(n, t), x), Sd.Byte.put4(Pk.More3(w, b), r), t2, (%Equal.sym(U32, Pk.More3(w, b), Pk.Join24(w, b), Pk.more3.eq(w, b)) : {Sd.Byte.put4(_, r) == t2 : List<&2, Word(8n)>}; Pk.more3.put(w, b, r))), Equal.sym(Nat, Nat.add(z, 1n+Sd.Name.len(r)), 1n+Nat.add(z, Sd.Name.len(r)), K.add.succ(z, Sd.Name.len(r)))))

# Numbers in LEB128
# -----------------

def low7.cut(+a: Word(7n), +c: Word(25n), h: {c == Word.zero(25n) : Word(25n)}) -> {U32.and(L.cut(a, c), 127) == L.cut(a, c) : U32}:
  %Equal.sym(Word(25n), c, Word.zero(25n), h) : {U32.and(L.cut(a, _), 127) == L.cut(a, _) : U32}
  L.and127(a, Word.zero(25n))

# a number of 6 bits
def low6(x: U32, h: K.Yes(U32.is_lt(x, 64))) -> {U32.and(x, 127) == x : U32}:
  match x:
    case U32{WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, +b}}}}}}}}:
      +a = {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WNil{}}}}}}} : Word(6n)}
      low7.cut(S.six(a, a6), b, (%S.lt64(a, a6, b, h) : {S.tail(25n, WCon{a6, b}) == S.tail(25n, _) : Word(25n)}; {==}))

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

def leb.if(last: Bool, +x: U32, +o: Ob.Out, -after: Ob.Out -> Ob.Out, -more: Bs() -> Bs(), +n: Nu.Nums, +t: Ob.Tables, +r: Bs(), h: K.Yes(last) -> {U32.and(x, 127) == x : U32},
  ih: Wr(Ob.Out.byte(Lb.Leb.more(x), o), after(Ob.Out.byte(Lb.Leb.more(x), o)), n, t, r, more(r)), +m: Bs(), em: {more(r) == m : Bs()}) ->
  Wr(o, Ob.Out.leb.if(last, x, u => after(u), o), n, t, r, Lb.Leb.if(~Word(8n), ~By.Put, last, U32.and(x, 127), r, s => more(s))):
  match last:
    case True{}:
      %Equal.sym(U32, U32.and(x, 127), x, h({==})) : Wr(o, Ob.Out.byte(x, o), n, t, r, Sd.Byte.put(_, r))
      byte(x, o, n, t, r)
    case False{}:
      +t2 = Lb.Leb.more(x)
      -t1 = Ob.Out.byte(t2, o)
      wr.trans(o, t1, after(t1), n, t, r, more(r), Sd.Byte.put(t2, more(r)), ih,
        (%Equal.sym(Bs(), more(r), m, em) : Wr(o, t1, n, t, _, Sd.Byte.put(t2, _)); byte(t2, o, n, t, m) : Wr(o, t1, n, t, more(r), Sd.Byte.put(t2, more(r)))))

def uleb.go(k: Nat, +x: U32, +o: Ob.Out, +n: Nu.Nums, +t: Ob.Tables, +r: Bs()) -> Wr(o, Ob.Out.uleb.go(k, x, o), n, t, r, Lb.Leb.unsigned.go(~Word(8n), ~By.Put, k, x, r)):
  match k:
    case 0n:
      ({==}, ({==}, {==}))
    case 1n++p:
      %uleb.if(p, U32.is_lt(x, 128), x, o) : Wr(o, _, n, t, r, Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 1n+p, x, r))
      %L.unsigned.if(p, U32.is_lt(x, 128), x, r) : Wr(o, Ob.Out.leb.if(U32.is_lt(x, 128), x, u => Ob.Out.uleb.go(p, U32.shrn(x, 7n), u), o), n, t, r, _)
      leb.if(U32.is_lt(x, 128), x, o, u => Ob.Out.uleb.go(p, U32.shrn(x, 7n), u), s => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), s), n, t, r, h => {\{U32: +w => h2 => (+a = Sd.Word.low(7n, 25n, w); +c = Sd.Word.high(7n, 25n, w); %W.cat.eta(7n, 25n, w) : {U32.and(U32{_}, 127) == U32{_} : U32}; low7.cut(a, c, L.lt128(a, c, (%Equal.sym(Word(32n), W.cat(7n, 25n, a, c), w, W.cat.eta(7n, 25n, w)) : K.Yes(U32.is_lt(U32{_}, 128)); h2 : K.Yes(U32.is_lt(L.cut(a, c), 128)))))); \{}} : @x2: U32 -> @h2: K.Yes(U32.is_lt(x2, 128)) -> {U32.and(x2, 127) == x2 : U32}}(x, h),
        uleb.go(p, U32.shrn(x, 7n), Ob.Out.byte(Lb.Leb.more(x), o), n, t, r), Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), r), {==})

def sleb.go(k: Nat, +hi: U32, +lo: U32, +o: Ob.Out, +n: Nu.Nums, +t: Ob.Tables, +r: Bs()) -> Wr(o, Ob.Out.sleb.go(k, hi, lo, o), n, t, r, Lb.Leb.signed.go(~Word(8n), ~By.Put, k, hi, lo, r)):
  match k:
    case 0n:
      ({==}, ({==}, {==}))
    case 1n++p:
      +t1 = Lb.Leb.next(hi, lo)
      %sleb.if(p, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo, o) : Wr(o, _, n, t, r, Lb.Leb.signed.go(~Word(8n), ~By.Put, 1n+p, hi, lo, r))
      %L.signed.if(p, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo, r) : Wr(o, Ob.Out.leb.if(U32.is_zero(hi) && U32.is_lt(lo, 64), lo, u => Ob.Out.sleb.go(p, U32.shrn(hi, 7n), t1, u), o), n, t, r, _)
      leb.if(U32.is_zero(hi) && U32.is_lt(lo, 64), lo, o, u => Ob.Out.sleb.go(p, U32.shrn(hi, 7n), t1, u), s => Lb.Leb.signed.go(~Word(8n), ~By.Put, p, U32.shrn(hi, 7n), t1, s), n, t, r,
        h => low6(lo, K.and.r(U32.is_zero(hi), U32.is_lt(lo, 64), h)), sleb.go(p, U32.shrn(hi, 7n), t1, Ob.Out.byte(Lb.Leb.more(lo), o), n, t, r),
        Lb.Leb.signed.go(~Word(8n), ~By.Put, p, U32.shrn(hi, 7n), t1, r), {==})

def high(+hi: U32, +o: Ob.Out, +n: Nu.Nums, +t: Ob.Tables, +r: Bs()) -> Wr(o, Ob.Out.high(hi, o), n, t, r, Sd.Byte.put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), r))):
  +s = Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), r)
  wr.trans(o, Ob.Out.byte(128, o), Ob.Out.high(hi, o), n, t, r, s, Sd.Byte.put(128, s), sleb.go(5n, 0, U32.shrn(hi, 3n), Ob.Out.byte(128, o), n, t, r), byte(128, o, n, t, s))
