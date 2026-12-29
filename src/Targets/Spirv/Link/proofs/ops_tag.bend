import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/eight.bend as E
import ../../../../Shared/proofs/limits.bend as Lm
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Nmp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Shader/proofs/meaning.bend as Me
import ../../shared/word.bend as Wo
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Mw
import ../../Machine/proofs/values.bend as V
import ../../Machine/proofs/results.bend as R
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ./rel.bend as Re
import ./ops_base.bend as Ob
import ./ops_count.bend as Oc
import ./ops_arr.bend as Oa

# Pure word-level soundness for tag, word, cell, arithmetic, and ownership Nt.Op operations
# =========================================================================================
# Covers: q1, succ, cons, snoc, to_u32, label, build, odd, data, move, adr, fwd,
#         size, add, sub, half, slot, num, mul, u32_of_num, share, keep, own, fresh

# Shared label, flags, and bit helpers
# ------------------------------------

def whole.fit(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, r: Re.Whole(n, w, lo, hi)) -> {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}:
  ((ef, _), _) = r
  ef

def whole.sound(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, r: Re.Whole(n, w, lo, hi)) -> Re.Sound(n, w):
  ((_, s), _) = r
  s

def label.get(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +k: Re.Bs(), +x0: U32,
  la: Re.Label.at(Re.Nums{ps, ls}, k, x0)) -> {Lk.Found(Nm.Trie.get(U32, k, ls)) == x0 : U32}:
  (eget, _) = la
  %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, k, ls), Some{x0}, eget) : {Lk.Found(_) == x0 : U32}
  {==}

def label.fits25(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +k: Re.Bs(), +x0: U32,
  la: Re.Label.at(Re.Nums{ps, ls}, k, x0)) -> {N.fits(25n, U32.to_nat(x0)) == True{} : Bool}:
  (_, (_, hlt)) = la
  +w24 = Sd.Word.low(24n, 8n, H.bits(x0))
  +ecat = Oa.u32.lt24.cat(x0, hlt)
  %Equal.sym(U32, x0, U32{W.cat(24n, 8n, w24, Word.zero(8n))}, ecat) : {N.fits(25n, U32.to_nat(_)) == True{} : Bool}
  %W.pad.cat(24n, 8n, w24) : {N.fits(25n, N.to(32n, _)) == True{} : Bool}
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(24n, 8n, w24)), N.to(24n, w24), N.to.pad(24n, 8n, w24)) : {N.fits(25n, _) == True{} : Bool}
  N.fits.more(24n, 1n, N.to(24n, w24), Dou.fits.to(24n, w24))

def lab.x0(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +k: Re.Bs(), lab: Re.Label(Re.Nums{ps, ls}, k)) -> U32:
  (x0, _) = lab
  x0

def lab.found(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +k: Re.Bs(), lab: Re.Label(Re.Nums{ps, ls}, k)) ->
  {Lk.Found(Nm.Trie.get(U32, k, ls)) == lab.x0(ps, ls, k, lab) : U32}:
  (x0, la) = lab
  label.get(ps, ls, k, x0, la)

def lab.fits25(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +k: Re.Bs(), lab: Re.Label(Re.Nums{ps, ls}, k)) ->
  {N.fits(25n, U32.to_nat(lab.x0(ps, ls, k, lab))) == True{} : Bool}:
  (x0, la) = lab
  label.fits25(ps, ls, k, x0, la)

def held.ctor.lab(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +k: Re.Bs(), +m: Nat,
  hd: Re.Held(Re.Nums{ps, ls}, Nt.Cell.ctor{k, m})) -> Re.Label(Re.Nums{ps, ls}, k):
  (lab, _) = hd
  lab

def held.ctor.gt(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +k: Re.Bs(), +m: Nat,
  hd: Re.Held(Re.Nums{ps, ls}, Nt.Cell.ctor{k, m})) -> {Nat.is_lt(0n, m) == True{} : Bool}:
  (_, (hgt, _)) = hd
  hgt

def held.ctor.lt(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +k: Re.Bs(), +m: Nat,
  hd: Re.Held(Re.Nums{ps, ls}, Nt.Cell.ctor{k, m})) -> {Nat.is_lt(m, 16n) == True{} : Bool}:
  (_, (_, hlt)) = hd
  hlt

def hdr.fits18(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +m: Nat, +f: Nt.Fn,
  s: Re.Sound(Re.Nums{ps, ls}, Nt.Wd.hdr{m, f})) -> {N.fits(18n, m) == True{} : Bool}:
  (hm, _) = s
  hm

def kind.pair.fits25(q: Bk.Quan) -> {N.fits(25n, U32.to_nat(Wo.Kind.pair(q))) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: {==}

def ptr.flags.fits7(d: Bool, u: Bool, m: Nat, hlt: {Nat.is_lt(m, 16n) == True{} : Bool}) ->
  {N.fits(7n, U32.to_nat(Cd.Ptr.flags(d, u, m))) == True{} : Bool}:
  match d u m:
    case False{} False{} 0n: {==}
    case False{} False{} 1n: {==}
    case False{} False{} 2n: {==}
    case False{} False{} 3n: {==}
    case False{} False{} 4n: {==}
    case False{} False{} 5n: {==}
    case False{} False{} 6n: {==}
    case False{} False{} 7n: {==}
    case False{} False{} 8n: {==}
    case False{} False{} 9n: {==}
    case False{} False{} 10n: {==}
    case False{} False{} 11n: {==}
    case False{} False{} 12n: {==}
    case False{} False{} 13n: {==}
    case False{} False{} 14n: {==}
    case False{} False{} 15n: {==}
    case False{} True{} 0n: {==}
    case False{} True{} 1n: {==}
    case False{} True{} 2n: {==}
    case False{} True{} 3n: {==}
    case False{} True{} 4n: {==}
    case False{} True{} 5n: {==}
    case False{} True{} 6n: {==}
    case False{} True{} 7n: {==}
    case False{} True{} 8n: {==}
    case False{} True{} 9n: {==}
    case False{} True{} 10n: {==}
    case False{} True{} 11n: {==}
    case False{} True{} 12n: {==}
    case False{} True{} 13n: {==}
    case False{} True{} 14n: {==}
    case False{} True{} 15n: {==}
    case True{} False{} 0n: {==}
    case True{} False{} 1n: {==}
    case True{} False{} 2n: {==}
    case True{} False{} 3n: {==}
    case True{} False{} 4n: {==}
    case True{} False{} 5n: {==}
    case True{} False{} 6n: {==}
    case True{} False{} 7n: {==}
    case True{} False{} 8n: {==}
    case True{} False{} 9n: {==}
    case True{} False{} 10n: {==}
    case True{} False{} 11n: {==}
    case True{} False{} 12n: {==}
    case True{} False{} 13n: {==}
    case True{} False{} 14n: {==}
    case True{} False{} 15n: {==}
    case True{} True{} 0n: {==}
    case True{} True{} 1n: {==}
    case True{} True{} 2n: {==}
    case True{} True{} 3n: {==}
    case True{} True{} 4n: {==}
    case True{} True{} 5n: {==}
    case True{} True{} 6n: {==}
    case True{} True{} 7n: {==}
    case True{} True{} 8n: {==}
    case True{} True{} 9n: {==}
    case True{} True{} 10n: {==}
    case True{} True{} 11n: {==}
    case True{} True{} 12n: {==}
    case True{} True{} 13n: {==}
    case True{} True{} 14n: {==}
    case True{} True{} 15n: {==}
    case _ _ 16n++p:
      Ob.lt.zero(p, {N.fits(7n, U32.to_nat(Cd.Ptr.flags(d, u, 16n+p))) == True{} : Bool}, hlt)

def out.cat(n: Nat, +m: Nat, a: Word(n), b: Word(n), +c: Word(m), +d: Word(m), +k: Bool) ->
  {W.out(Nat.add(n, m), W.cat(n, m, a, c), W.cat(n, m, b, d), False{}, k) ==
   W.out(m, c, d, False{}, W.out(n, a, b, False{}, k)) : Bool}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+p WCon{x, at} WCon{y, bt}:
      out.cat(p, m, at, bt, c, d, W.out.next(x, y, k))

def out7.bit4.core(+lo4: Word(4n), +hi2: Word(2n)) ->
  {W.out(7n, W.cat(4n, 3n, Word.and(4n, lo4, W.ones(4n)), WCon{False{}, Word.and(2n, hi2, W.ones(2n))}),
    W.cat(4n, 3n, Word.zero(4n), WCon{True{}, Word.zero(2n)}), False{}, False{}) == False{} : Bool}:
  %Equal.sym(Bool,
    W.out(7n, W.cat(4n, 3n, Word.and(4n, lo4, W.ones(4n)), WCon{False{}, Word.and(2n, hi2, W.ones(2n))}),
      W.cat(4n, 3n, Word.zero(4n), WCon{True{}, Word.zero(2n)}), False{}, False{}),
    W.out(3n, WCon{False{}, Word.and(2n, hi2, W.ones(2n))}, WCon{True{}, Word.zero(2n)}, False{},
      W.out(4n, Word.and(4n, lo4, W.ones(4n)), Word.zero(4n), False{}, False{})),
    out.cat(4n, 3n, Word.and(4n, lo4, W.ones(4n)), Word.zero(4n), WCon{False{}, Word.and(2n, hi2, W.ones(2n))}, WCon{True{}, Word.zero(2n)}, False{})) :
    {_ == False{} : Bool}
  %Equal.sym(Bool, W.out(4n, Word.and(4n, lo4, W.ones(4n)), Word.zero(4n), False{}, False{}), False{}, W.out.zero(4n, Word.and(4n, lo4, W.ones(4n)))) :
    {W.out(3n, WCon{False{}, Word.and(2n, hi2, W.ones(2n))}, WCon{True{}, Word.zero(2n)}, False{}, _) == False{} : Bool}
  W.out.zero(2n, Word.and(2n, hi2, W.ones(2n)))

def out7.bit4(wf: Word(7n)) -> {W.out(7n, Word.and(7n, wf, N.from(7n, 111n)), N.from(7n, 16n), False{}, False{}) == False{} : Bool}:
  match wf:
    case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{False{}, WCon{b5, WCon{b6, WNil{}}}}}}}}:
      out7.bit4.core(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WNil{}}}}}, WCon{b5, WCon{b6, WNil{}}})
    case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{True{}, WCon{b5, WCon{b6, WNil{}}}}}}}}:
      out7.bit4.core(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WNil{}}}}}, WCon{b5, WCon{b6, WNil{}}})

def cat7.bit4(+wf: Word(7n), +wk: Word(25n)) ->
  {Word.add(32n, Word.and(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 111n), W.ones(25n))), Ob.Pad7(N.from(7n, 16n))) ==
   Ob.Cat7(Word.add(7n, Word.and(7n, wf, N.from(7n, 111n)), N.from(7n, 16n)), wk) : Word(32n)}:
  +wf2 = Word.and(7n, wf, N.from(7n, 111n))
  %Equal.sym(Word(32n), Word.and(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 111n), W.ones(25n))),
    Ob.Cat7(wf2, Word.and(25n, wk, W.ones(25n))), W.and.cat(7n, 25n, wf, N.from(7n, 111n), wk, W.ones(25n))) :
    {Word.add(32n, _, Ob.Pad7(N.from(7n, 16n))) == Ob.Cat7(Word.add(7n, wf2, N.from(7n, 16n)), wk) : Word(32n)}
  %Equal.sym(Word(25n), Word.and(25n, wk, W.ones(25n)), wk, W.and.ones(25n, wk)) :
    {Word.add(32n, Ob.Cat7(wf2, _), Ob.Pad7(N.from(7n, 16n))) == Ob.Cat7(Word.add(7n, wf2, N.from(7n, 16n)), wk) : Word(32n)}
  %Equal.sym(Word(32n), Word.adc(32n, Ob.Cat7(wf2, wk), Ob.Cat7(N.from(7n, 16n), Word.zero(25n)), False{}, False{}),
    Ob.Cat7(Word.adc(7n, wf2, N.from(7n, 16n), False{}, False{}), Word.adc(25n, wk, Word.zero(25n), False{}, W.out(7n, wf2, N.from(7n, 16n), False{}, False{}))),
    W.adc.cat(7n, 25n, wf2, N.from(7n, 16n), wk, Word.zero(25n), False{}, False{})) :
    {_ == Ob.Cat7(Word.add(7n, wf2, N.from(7n, 16n)), wk) : Word(32n)}
  %Equal.sym(Bool, W.out(7n, wf2, N.from(7n, 16n), False{}, False{}), False{}, out7.bit4(wf)) :
    {Ob.Cat7(Word.add(7n, wf2, N.from(7n, 16n)), Word.adc(25n, wk, Word.zero(25n), False{}, _)) == Ob.Cat7(Word.add(7n, wf2, N.from(7n, 16n)), wk) : Word(32n)}
  Equal.cong(Word(25n), Word(32n), v => Ob.Cat7(Word.add(7n, wf2, N.from(7n, 16n)), v), Word.adc(25n, wk, Word.zero(25n), False{}, False{}), wk, W.adc.zero(25n, wk))

def flags.set.data(d: Bool, u: Bool, m: Nat, hlt: {Nat.is_lt(m, 16n) == True{} : Bool}) ->
  {Word.add(7n, Word.and(7n, N.from(7n, U32.to_nat(Cd.Ptr.flags(d, u, m))), N.from(7n, 111n)), N.from(7n, 16n)) ==
   N.from(7n, U32.to_nat(Cd.Ptr.flags(True{}, u, m))) : Word(7n)}:
  match d u m:
    case False{} False{} 0n: {==}
    case False{} False{} 1n: {==}
    case False{} False{} 2n: {==}
    case False{} False{} 3n: {==}
    case False{} False{} 4n: {==}
    case False{} False{} 5n: {==}
    case False{} False{} 6n: {==}
    case False{} False{} 7n: {==}
    case False{} False{} 8n: {==}
    case False{} False{} 9n: {==}
    case False{} False{} 10n: {==}
    case False{} False{} 11n: {==}
    case False{} False{} 12n: {==}
    case False{} False{} 13n: {==}
    case False{} False{} 14n: {==}
    case False{} False{} 15n: {==}
    case False{} True{} 0n: {==}
    case False{} True{} 1n: {==}
    case False{} True{} 2n: {==}
    case False{} True{} 3n: {==}
    case False{} True{} 4n: {==}
    case False{} True{} 5n: {==}
    case False{} True{} 6n: {==}
    case False{} True{} 7n: {==}
    case False{} True{} 8n: {==}
    case False{} True{} 9n: {==}
    case False{} True{} 10n: {==}
    case False{} True{} 11n: {==}
    case False{} True{} 12n: {==}
    case False{} True{} 13n: {==}
    case False{} True{} 14n: {==}
    case False{} True{} 15n: {==}
    case True{} False{} 0n: {==}
    case True{} False{} 1n: {==}
    case True{} False{} 2n: {==}
    case True{} False{} 3n: {==}
    case True{} False{} 4n: {==}
    case True{} False{} 5n: {==}
    case True{} False{} 6n: {==}
    case True{} False{} 7n: {==}
    case True{} False{} 8n: {==}
    case True{} False{} 9n: {==}
    case True{} False{} 10n: {==}
    case True{} False{} 11n: {==}
    case True{} False{} 12n: {==}
    case True{} False{} 13n: {==}
    case True{} False{} 14n: {==}
    case True{} False{} 15n: {==}
    case True{} True{} 0n: {==}
    case True{} True{} 1n: {==}
    case True{} True{} 2n: {==}
    case True{} True{} 3n: {==}
    case True{} True{} 4n: {==}
    case True{} True{} 5n: {==}
    case True{} True{} 6n: {==}
    case True{} True{} 7n: {==}
    case True{} True{} 8n: {==}
    case True{} True{} 9n: {==}
    case True{} True{} 10n: {==}
    case True{} True{} 11n: {==}
    case True{} True{} 12n: {==}
    case True{} True{} 13n: {==}
    case True{} True{} 14n: {==}
    case True{} True{} 15n: {==}
    case _ _ 16n++p:
      Ob.lt.zero(p, {Word.add(7n, Word.and(7n, N.from(7n, U32.to_nat(Cd.Ptr.flags(d, u, 16n+p))), N.from(7n, 111n)), N.from(7n, 16n)) == N.from(7n, U32.to_nat(Cd.Ptr.flags(True{}, u, 16n+p))) : Word(7n)}, hlt)

def high.set.data(+k: U32, +d: Bool, +u: Bool, +m: Nat, +hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool}, +hm: {Nat.is_lt(m, 16n) == True{} : Bool}) ->
  {U32.add(U32.and(Wo.High(k, Cd.Ptr.flags(d, u, m)), 4294967279), 16) == Wo.High(k, Cd.Ptr.flags(True{}, u, m)) : U32}:
  +wk = N.from(25n, U32.to_nat(k))
  +wf = N.from(7n, U32.to_nat(Cd.Ptr.flags(d, u, m)))
  +wf1 = N.from(7n, U32.to_nat(Cd.Ptr.flags(True{}, u, m)))
  %Equal.sym(U32, Wo.High(k, Cd.Ptr.flags(d, u, m)), U32{Ob.Cat7(wf, wk)}, Ob.high.eq(k, Cd.Ptr.flags(d, u, m), hk, ptr.flags.fits7(d, u, m, hm))) :
    {U32.add(U32.and(_, 4294967279), 16) == Wo.High(k, Cd.Ptr.flags(True{}, u, m)) : U32}
  %Equal.sym(U32, Wo.High(k, Cd.Ptr.flags(True{}, u, m)), U32{Ob.Cat7(wf1, wk)}, Ob.high.eq(k, Cd.Ptr.flags(True{}, u, m), hk, ptr.flags.fits7(True{}, u, m, hm))) :
    {U32.add(U32.and(U32{Ob.Cat7(wf, wk)}, 4294967279), 16) == _ : U32}
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.add(32n, Word.and(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 111n), W.ones(25n))), Ob.Pad7(N.from(7n, 16n))),
    Ob.Cat7(wf1, wk),
    Equal.trans(Word(32n), Word.add(32n, Word.and(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 111n), W.ones(25n))), Ob.Pad7(N.from(7n, 16n))),
      Ob.Cat7(Word.add(7n, Word.and(7n, wf, N.from(7n, 111n)), N.from(7n, 16n)), wk), Ob.Cat7(wf1, wk),
      cat7.bit4(wf, wk),
      Equal.cong(Word(7n), Word(32n), v => Ob.Cat7(v, wk), Word.add(7n, Word.and(7n, wf, N.from(7n, 111n)), N.from(7n, 16n)), wf1, flags.set.data(d, u, m, hm))))

# 1. Op.q1
# --------

def q1.hi(q: Bk.Quan, d: Bool, u: Bool) ->
  {U32.add(U32.and(Wo.High(Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n)), 63), Wo.High(Wo.Kind.pair(Bk.Quan.Q1{}), 0)) ==
   Wo.High(Wo.Kind.pair(Bk.Quan.Q1{}), Cd.Ptr.flags(d, False{}, 2n)) : U32}:
  match q d u:
    case Bk.Quan.Q0{} False{} False{}: {==}
    case Bk.Quan.Q0{} False{} True{}: {==}
    case Bk.Quan.Q0{} True{} False{}: {==}
    case Bk.Quan.Q0{} True{} True{}: {==}
    case Bk.Quan.Q1{} False{} False{}: {==}
    case Bk.Quan.Q1{} False{} True{}: {==}
    case Bk.Quan.Q1{} True{} False{}: {==}
    case Bk.Quan.Q1{} True{} True{}: {==}
    case Bk.Quan.Q2{} False{} False{}: {==}
    case Bk.Quan.Q2{} False{} True{}: {==}
    case Bk.Quan.Q2{} True{} False{}: {==}
    case Bk.Quan.Q2{} True{} True{}: {==}

def o.q1(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +q: Bk.Quan, +d: Bool, +a: Nat, +u: Bool,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, False{}}) == Some{Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, False{}}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, False{}}):
  +exl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, xl, xh, irx)
  +exh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, xl, xh, irx)
  +xhi = Wo.High(Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n))
  +rhi = Wo.High(Wo.Kind.pair(Bk.Quan.Q1{}), Cd.Ptr.flags(d, False{}, 2n))
  +k = Wo.High(Wo.Kind.pair(Bk.Quan.Q1{}), 0)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, False{}}, xl, rhi) =
    ((ef, Unit{}), (exl, {==}))
  turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 63, k, xl, rhi) =
    (%Equal.sym(U32, xh, xhi, exh) : Ob.OpTurn(Ma.Op.tag{}, xl, _, 63, k, xl, rhi);
     %q1.hi(q, d, u) : Ob.OpTurn(Ma.Op.tag{}, xl, xhi, 63, k, xl, _);
     Ob.plain.turn(Ma.Op.tag{}, xl, xhi, 63, k, xl, U32.add(U32.and(xhi, 63), k), ({==}, {==}), +mb => V.tag(xl, xhi, 63, k, mb)))
  (Ob.Src.x{}, (Ob.Src.k{63, k}, (xl, (rhi, (({==}, ({==}, ris)), turn)))))

# 2. Op.succ
# ----------

def o.succ(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.nat{1n+a}) == Some{Nt.Wd.nat{1n+a}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.nat{1n+a}):
  +exl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh, irx)
  +exh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh, irx)
  +rl = U.U(1n+a)
  +rh = Wo.High(Wo.Kind.nat(), 16)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat{1n+a}, rl, rh) = ((ef, Unit{}), ({==}, {==}))
  +eadd : {U32.add(U.U(a), 1) == rl : U32} =
    Equal.trans(U32, U32.add(U.U(a), U.U(1n)), U.U(Nat.add(a, 1n)), U.U(1n+a), U.add(a, 1n),
      Equal.cong(Nat, U32, m => U.U(m), Nat.add(a, 1n), 1n+a, K.add.comm(a, 1n)))
  turn : Ob.OpTurn(Ma.Op.add{}, xl, xh, 1, 0, rl, rh) =
    (%Equal.sym(U32, xl, U.U(a), exl) : Ob.OpTurn(Ma.Op.add{}, _, xh, 1, 0, rl, rh);
     %Equal.sym(U32, xh, rh, exh) : Ob.OpTurn(Ma.Op.add{}, U.U(a), _, 1, 0, rl, rh);
     %eadd : Ob.OpTurn(Ma.Op.add{}, U.U(a), rh, 1, 0, _, rh);
     Ob.plain.turn(Ma.Op.add{}, U.U(a), rh, 1, 0, U32.add(U.U(a), 1), rh, ({==}, {==}), +mb => V.add(U.U(a), rh, 1, 0, mb)))
  (Ob.Src.x{}, (Ob.Src.k{1, 0}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

# 3. Op.cons & 4. Op.snoc
# -----------------------

def unbit.if.eq(it: Bool, ifa: Bool, +k: Re.Bs(), +b: Bool,
  et: {Sd.Name.is_eq(k, Pg.Program.name.true()) == it : Bool},
  ef: {Sd.Name.is_eq(k, Pg.Program.name.false()) == ifa : Bool},
  e: {Pg.Program.unbit.if(it, ifa) == Some{b} : Maybe<&2, Bool>}) -> {k == Nt.Name.bool(b) : Re.Bs()}:
  match it ifa:
    case True{} _:
      %K.some.inj(Bool, True{}, b, e) : {k == Nt.Name.bool(_) : Re.Bs()}
      Nmp.name.eq(k, Pg.Program.name.true(), et)
    case False{} True{}:
      %K.some.inj(Bool, False{}, b, e) : {k == Nt.Name.bool(_) : Re.Bs()}
      Nmp.name.eq(k, Pg.Program.name.false(), ef)
    case False{} False{}:
      K.none.some(Bool, {k == Nt.Name.bool(b) : Re.Bs()}, b, e)

def wd.bit.eq(w: Nt.Wd, +b: Bool, e: {Nt.Wd.bit(w) == Some{b} : Maybe<&2, Bool>}) -> {w == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}:
  match w:
    case Nt.Wd.ctor{+k}:
      Equal.cong(Re.Bs(), Nt.Wd, j => Nt.Wd.ctor{j}, k, Nt.Name.bool(b),
        unbit.if.eq(Sd.Name.is_eq(k, Pg.Program.name.true()), Sd.Name.is_eq(k, Pg.Program.name.false()), k, b, {==}, {==}, e))
    case Nt.Wd.ptr{t, d, a, u}: K.none.some(Bool, {Nt.Wd.ptr{t, d, a, u} == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e)
    case Nt.Wd.odd{k}: K.none.some(Bool, {Nt.Wd.odd{k} == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e)
    case Nt.Wd.lab{k}: K.none.some(Bool, {Nt.Wd.lab{k} == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e)
    case Nt.Wd.rfl{}: K.none.some(Bool, {Nt.Wd.rfl{} == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e)
    case Nt.Wd.opq{}: K.none.some(Bool, {Nt.Wd.opq{} == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e)
    case Nt.Wd.nil{}: K.none.some(Bool, {Nt.Wd.nil{} == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e)
    case Nt.Wd.nat{a}: K.none.some(Bool, {Nt.Wd.nat{a} == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e)
    case Nt.Wd.word{c, w0}: K.none.some(Bool, {Nt.Wd.word{c, w0} == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e)
    case Nt.Wd.u32{w0}: K.none.some(Bool, {Nt.Wd.u32{w0} == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e)
    case Nt.Wd.fun{f}: K.none.some(Bool, {Nt.Wd.fun{f} == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e)
    case Nt.Wd.exp{f}: K.none.some(Bool, {Nt.Wd.exp{f} == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e)
    case Nt.Wd.none{}: K.none.some(Bool, {Nt.Wd.none{} == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e)
    case Nt.Wd.hdr{m, f}: K.none.some(Bool, {Nt.Wd.hdr{m, f} == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e)
    case Nt.Wd.fwd{a}: K.none.some(Bool, {Nt.Wd.fwd{a} == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e)
    case Nt.Wd.adr{a}: K.none.some(Bool, {Nt.Wd.adr{a} == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e)
    case Nt.Wd.num{m}: K.none.some(Bool, {Nt.Wd.num{m} == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e)
    case Nt.Wd.slot{a, m}: K.none.some(Bool, {Nt.Wd.slot{a, m} == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e)
    case Nt.Wd.arr{a, s, k, u}: K.none.some(Bool, {Nt.Wd.arr{a, s, k, u} == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e)
    case Nt.Wd.raw{bs}: K.none.some(Bool, {Nt.Wd.raw{bs} == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e)
    case Nt.Wd.flat{ws, p}: K.none.some(Bool, {Nt.Wd.flat{ws, p} == Nt.Wd.ctor{Nt.Name.bool(b)} : Nt.Wd}, b, e)

def bool.hi.is(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, b: Bool, +xl: U32, +xh: U32,
  hb: Ob.BoolLabels(Re.Nums{ps, ls}), irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.ctor{Nt.Name.bool(b)}, xl, xh)) ->
  {U32.is_eq(xh, Wo.Word.true()) == b : Bool}:
  match b hb:
    case True{} Tuple{_, ht}:
      +exh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.ctor{Nt.Name.bool(True{})}, xl, xh, irx)
      %Equal.sym(U32, xh, Wo.High(Lk.Found(Nm.Trie.get(U32, Pg.Program.name.true(), ls)), 16), exh) : {U32.is_eq(_, Wo.Word.true()) == True{} : Bool}
      %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, Pg.Program.name.true(), ls), Some{65}, ht) : {U32.is_eq(Wo.High(Lk.Found(_), 16), Wo.Word.true()) == True{} : Bool}
      {==}
    case False{} Tuple{hf, _}:
      +exh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.ctor{Nt.Name.bool(False{})}, xl, xh, irx)
      %Equal.sym(U32, xh, Wo.High(Lk.Found(Nm.Trie.get(U32, Pg.Program.name.false(), ls)), 16), exh) : {U32.is_eq(_, Wo.Word.true()) == False{} : Bool}
      %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, Pg.Program.name.false(), ls), Some{64}, hf) : {U32.is_eq(Wo.High(Lk.Found(_), 16), Wo.Word.true()) == False{} : Bool}
      {==}

def shl_put.zero(m: Nat) -> {Word.shl.put(m, False{}, Word.zero(m)) == Word.zero(m) : Word(m)}:
  match m:
    case 0n:
      {==}
    case 1n++p:
      W.con.eq(p, False{}, Word.shl.put(p, False{}, Word.zero(p)), Word.zero(p), shl_put.zero(p))

def resize.zero(q: Nat) -> {Sd.Word.resize(0n, q, WNil{}) == Word.zero(q) : Word(q)}:
  match q:
    case 0n: {==}
    case 1n+_: {==}

def shl_put.resize(k: Nat, m: Nat, +a: Bool, w: Word(k)) ->
  {Word.shl.put(m, a, Sd.Word.resize(k, m, w)) == Sd.Word.resize(1n+k, m, WCon{a, w}) : Word(m)}:
  match k m w:
    case 0n 0n WNil{}:
      {==}
    case 0n 1n++q WNil{}:
      %Equal.sym(Word(q), Sd.Word.resize(0n, q, WNil{}), Word.zero(q), resize.zero(q)) :
        {WCon{a, Word.shl.put(q, False{}, Word.zero(q))} == WCon{a, _} : Word(1n+q)}
      W.con.eq(q, a, Word.shl.put(q, False{}, Word.zero(q)), Word.zero(q), shl_put.zero(q))
    case 1n++r 0n WCon{_, _}:
      {==}
    case 1n++r 1n++q WCon{+b, +t}:
      W.con.eq(q, a, Word.shl.put(q, b, Sd.Word.resize(r, q, t)), Sd.Word.resize(1n+r, q, WCon{b, t}), shl_put.resize(r, q, b, t))

def or.bit0(b: Bool, +t: Word(31n)) ->
  {Word.or(32n, WCon{False{}, t}, H.bits(Me.Bit(b))) == WCon{b, t} : Word(32n)}:
  match b:
    case False{}:
      W.con.eq(31n, False{}, Word.or(31n, t, Word.zero(31n)), t, W.or.zero(31n, t))
    case True{}:
      W.con.eq(31n, True{}, Word.or(31n, t, Word.zero(31n)), t, W.or.zero(31n, t))

def cons.lo(+c: Nat, +b: Bool, +w: Word(c)) ->
  {U32.or(O.Left(U32{Sd.Word.resize(c, 32n, w)}, 1n), Me.Bit(b)) == U32{Sd.Word.resize(1n+c, 32n, WCon{b, w})} : U32}:
  +e1 : {Word.shl(32n, Sd.Word.resize(c, 32n, w)) == WCon{False{}, Sd.Word.resize(c, 31n, w)} : Word(32n)} =
    Equal.trans(Word(32n), Word.shl(32n, Sd.Word.resize(c, 32n, w)), Word.shl.put(32n, False{}, Sd.Word.resize(c, 32n, w)), WCon{False{}, Sd.Word.resize(c, 31n, w)},
      Q.shl.put(32n, Sd.Word.resize(c, 32n, w)), shl_put.resize(c, 32n, False{}, w))
  %Equal.sym(Word(32n), Word.shl(32n, Sd.Word.resize(c, 32n, w)), WCon{False{}, Sd.Word.resize(c, 31n, w)}, e1) :
    {U32.or(U32{_}, Me.Bit(b)) == U32{Sd.Word.resize(1n+c, 32n, WCon{b, w})} : U32}
  %Equal.sym(U32, Me.Bit(b), U32{H.bits(Me.Bit(b))}, Equal.sym(U32, U32{H.bits(Me.Bit(b))}, Me.Bit(b), Oa.u32.bits.eq(Me.Bit(b)))) :
    {U32.or(U32{WCon{False{}, Sd.Word.resize(c, 31n, w)}}, _) == U32{WCon{b, Sd.Word.resize(c, 31n, w)}} : U32}
  Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, WCon{False{}, Sd.Word.resize(c, 31n, w)}, H.bits(Me.Bit(b))), WCon{b, Sd.Word.resize(c, 31n, w)},
    or.bit0(b, Sd.Word.resize(c, 31n, w)))

def o.cons.of(mb: Maybe<&2, Bool>, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +wx: Nt.Wd, +c: Nat, +w0: Word(c), +r: Nt.Wd,
  +hb: Ob.BoolLabels(Re.Nums{ps, ls}),
  irx: Re.Is(Re.Nums{ps, ls}, wx, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.word{c, w0}, yl, yh),
  +emb: {Nt.Wd.bit(wx) == mb : Maybe<&2, Bool>},
  +ec: {Nt.Op.cons.of(mb, c, w0) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match mb:
    case None{}:
      K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Some{+b}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.word{1n+c, WCon{b, w0}}, r, ec)
      +ef1 : {Nt.Wd.fit(Nt.Wd.word{1n+c, WCon{b, w0}}) == Some{Nt.Wd.word{1n+c, WCon{b, w0}}} : Maybe<&2, Nt.Wd>} =
        (%Equal.sym(Nt.Wd, Nt.Wd.word{1n+c, WCon{b, w0}}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef)
      +hlt = K.le.lt(c, 32n, K.p2.fst({Nat.is_le(1n+c, 32n) == True{} : Bool}, {Nt.Wd.word{1n+c, WCon{b, w0}} == Nt.Wd.word{1n+c, WCon{b, w0}} : Nt.Wd},
        Ob.fit.ok(Nat.is_le(1n+c, 32n), Nt.Wd.word{1n+c, WCon{b, w0}}, Nt.Wd.word{1n+c, WCon{b, w0}}, ef1)))
      +irx1 : Re.Is(Re.Nums{ps, ls}, Nt.Wd.ctor{Nt.Name.bool(b)}, xl, xh) =
        (%wd.bit.eq(wx, b, emb) : Re.Is(Re.Nums{ps, ls}, _, xl, xh); irx)
      +eb = bool.hi.is(ps, ls, b, xl, xh, hb, irx1)
      +eyl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.word{c, w0}, yl, yh, iry)
      +eyh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.word{c, w0}, yl, yh, iry)
      +rl : U32 = U32{Sd.Word.resize(1n+c, 32n, WCon{b, w0})}
      +rh = Wo.High(Wo.Kind.word(1n+c), 16)
      +ris : Re.Is(Re.Nums{ps, ls}, r, rl, rh) =
        (%er : Re.Is(Re.Nums{ps, ls}, _, rl, rh); ((ef1, Unit{}), ({==}, {==})))
      turn : Ob.OpTurn(Ma.Op.cons{}, xl, xh, yl, yh, rl, rh) =
        (%Equal.sym(U32, yl, U32{Sd.Word.resize(c, 32n, w0)}, eyl) : Ob.OpTurn(Ma.Op.cons{}, xl, xh, _, yh, rl, rh);
         %Equal.sym(U32, yh, Wo.High(Wo.Kind.word(c), 16), eyh) : Ob.OpTurn(Ma.Op.cons{}, xl, xh, U32{Sd.Word.resize(c, 32n, w0)}, _, rl, rh);
         %cons.lo(c, b, w0) : Ob.OpTurn(Ma.Op.cons{}, xl, xh, U32{Sd.Word.resize(c, 32n, w0)}, Wo.High(Wo.Kind.word(c), 16), _, rh);
         %eb : Ob.OpTurn(Ma.Op.cons{}, xl, xh, U32{Sd.Word.resize(c, 32n, w0)}, Wo.High(Wo.Kind.word(c), 16), U32.or(O.Left(U32{Sd.Word.resize(c, 32n, w0)}, 1n), Me.Bit(_)), rh);
         %Ob.high.word.succ(c, hlt) : Ob.OpTurn(Ma.Op.cons{}, xl, xh, U32{Sd.Word.resize(c, 32n, w0)}, Wo.High(Wo.Kind.word(c), 16), U32.or(O.Left(U32{Sd.Word.resize(c, 32n, w0)}, 1n), Me.Bit(U32.is_eq(xh, Wo.Word.true()))), _);
         Ob.plain.turn(Ma.Op.cons{}, xl, xh, U32{Sd.Word.resize(c, 32n, w0)}, Wo.High(Wo.Kind.word(c), 16),
           U32.or(O.Left(U32{Sd.Word.resize(c, 32n, w0)}, 1n), Me.Bit(U32.is_eq(xh, Wo.Word.true()))), U32.add(Wo.High(Wo.Kind.word(c), 16), 128),
           ({==}, {==}), +mb0 => R.cons(xl, xh, U32{Sd.Word.resize(c, 32n, w0)}, Wo.High(Wo.Kind.word(c), 16), mb0)))
      (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

def o.cons(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +wx: Nt.Wd, +c: Nat, +w0: Word(c), +r: Nt.Wd,
  +hb: Ob.BoolLabels(Re.Nums{ps, ls}),
  irx: Re.Is(Re.Nums{ps, ls}, wx, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.word{c, w0}, yl, yh),
  +ec: {Nt.Op.cons.of(Nt.Wd.bit(wx), c, w0) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  o.cons.of(Nt.Wd.bit(wx), ps, ls, rx, ry, xl, xh, yl, yh, wx, c, w0, r, hb, irx, iry, {==}, ec, ef)

def snoc.bits(c: Nat, hlt: {Nat.is_lt(c, 32n) == True{} : Bool}) ->
  {Mw.Bits(U32.sub(O.Right(Wo.High(Wo.Kind.word(c), 16), 7n), Wo.Kind.word(0n))) == c : Nat}:
  match c:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n: {==}
    case 11n: {==}
    case 12n: {==}
    case 13n: {==}
    case 14n: {==}
    case 15n: {==}
    case 16n: {==}
    case 17n: {==}
    case 18n: {==}
    case 19n: {==}
    case 20n: {==}
    case 21n: {==}
    case 22n: {==}
    case 23n: {==}
    case 24n: {==}
    case 25n: {==}
    case 26n: {==}
    case 27n: {==}
    case 28n: {==}
    case 29n: {==}
    case 30n: {==}
    case 31n: {==}
    case 32n++p:
      Ob.lt.zero(p, {Mw.Bits(U32.sub(O.Right(Wo.High(Wo.Kind.word(32n+p), 16), 7n), Wo.Kind.word(0n))) == 32n+p : Nat}, hlt)

def BitAt(m: Nat, k: Nat, b: Bool) -> Word(m):
  match m k:
    case 0n _:
      WNil{}
    case 1n+q 0n:
      WCon{b, Word.zero(q)}
    case 1n+q 1n+p:
      WCon{False{}, BitAt(q, p, b)}

def shl_put.bitat0(m: Nat, b: Bool) -> {Word.shl.put(m, b, Word.zero(m)) == BitAt(m, 0n, b) : Word(m)}:
  match m:
    case 0n:
      {==}
    case 1n++q:
      W.con.eq(q, b, Word.shl.put(q, False{}, Word.zero(q)), Word.zero(q), shl_put.zero(q))

def shl_put.bitat(m: Nat, k: Nat, +b: Bool) -> {Word.shl.put(m, False{}, BitAt(m, k, b)) == BitAt(m, 1n+k, b) : Word(m)}:
  match m k:
    case 0n _:
      {==}
    case 1n++q 0n:
      W.con.eq(q, False{}, Word.shl.put(q, b, Word.zero(q)), BitAt(q, 0n, b), shl_put.bitat0(q, b))
    case 1n++q 1n++p:
      W.con.eq(q, False{}, Word.shl.put(q, False{}, BitAt(q, p, b)), BitAt(q, 1n+p, b), shl_put.bitat(q, p, b))

def shln.bitat(k: Nat, +j: Nat, +b: Bool) -> {O.Left(U32{BitAt(32n, j, b)}, k) == U32{BitAt(32n, Nat.add(k, j), b)} : U32}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      +e1 : {Word.shl(32n, BitAt(32n, j, b)) == BitAt(32n, 1n+j, b) : Word(32n)} =
        Equal.trans(Word(32n), Word.shl(32n, BitAt(32n, j, b)), Word.shl.put(32n, False{}, BitAt(32n, j, b)), BitAt(32n, 1n+j, b),
          Q.shl.put(32n, BitAt(32n, j, b)), shl_put.bitat(32n, j, b))
      %Equal.sym(Word(32n), Word.shl(32n, BitAt(32n, j, b)), BitAt(32n, 1n+j, b), e1) : {O.Left(U32{_}, p) == U32{BitAt(32n, 1n+Nat.add(p, j), b)} : U32}
      %K.add.succ(p, j) : {O.Left(U32{BitAt(32n, 1n+j, b)}, p) == U32{BitAt(32n, _, b)} : U32}
      shln.bitat(p, 1n+j, b)

def mebit.bitat(b: Bool) -> {Me.Bit(b) == U32{BitAt(32n, 0n, b)} : U32}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def left.bitat(+k: Nat, +b: Bool) -> {O.Left(Me.Bit(b), k) == U32{BitAt(32n, k, b)} : U32}:
  %Equal.sym(U32, Me.Bit(b), U32{BitAt(32n, 0n, b)}, mebit.bitat(b)) : {O.Left(_, k) == U32{BitAt(32n, k, b)} : U32}
  %K.add.zero(k) : {O.Left(U32{BitAt(32n, 0n, b)}, k) == U32{BitAt(32n, _, b)} : U32}
  shln.bitat(k, 0n, b)

def or.false.r(a: Bool) -> {Bool.or(a, False{}) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def or.bitat(k: Nat, m: Nat, w: Word(k), +b: Bool) ->
  {Word.or(m, Sd.Word.resize(k, m, w), BitAt(m, k, b)) == Sd.Word.resize(1n+k, m, Nt.Word.snoc(k, w, b)) : Word(m)}:
  match k m w:
    case 0n 0n WNil{}:
      {==}
    case 0n 1n++q WNil{}:
      %Equal.sym(Word(q), Sd.Word.resize(0n, q, WNil{}), Word.zero(q), resize.zero(q)) :
        {WCon{b, Word.or(q, Word.zero(q), Word.zero(q))} == WCon{b, _} : Word(1n+q)}
      W.con.eq(q, b, Word.or(q, Word.zero(q), Word.zero(q)), Word.zero(q), W.zero.or(q, Word.zero(q)))
    case 1n++p 0n WCon{_, _}:
      {==}
    case 1n++p 1n++q WCon{+a, +t}:
      %Equal.sym(Bool, Bool.or(a, False{}), a, or.false.r(a)) :
        {WCon{_, Word.or(q, Sd.Word.resize(p, q, t), BitAt(q, p, b))} == WCon{a, Sd.Word.resize(1n+p, q, Nt.Word.snoc(p, t, b))} : Word(1n+q)}
      W.con.eq(q, a, Word.or(q, Sd.Word.resize(p, q, t), BitAt(q, p, b)), Sd.Word.resize(1n+p, q, Nt.Word.snoc(p, t, b)), or.bitat(p, q, t, b))

def o.snoc.of(mb: Maybe<&2, Bool>, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +wx: Nt.Wd, +c: Nat, +w0: Word(c), +r: Nt.Wd,
  +hb: Ob.BoolLabels(Re.Nums{ps, ls}),
  irx: Re.Is(Re.Nums{ps, ls}, wx, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.word{c, w0}, yl, yh),
  +emb: {Nt.Wd.bit(wx) == mb : Maybe<&2, Bool>},
  +ec: {Nt.Op.snoc.of(mb, c, w0) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match mb:
    case None{}:
      K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Some{+b}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.word{1n+c, Nt.Word.snoc(c, w0, b)}, r, ec)
      +ef1 : {Nt.Wd.fit(Nt.Wd.word{1n+c, Nt.Word.snoc(c, w0, b)}) == Some{Nt.Wd.word{1n+c, Nt.Word.snoc(c, w0, b)}} : Maybe<&2, Nt.Wd>} =
        (%Equal.sym(Nt.Wd, Nt.Wd.word{1n+c, Nt.Word.snoc(c, w0, b)}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef)
      +hlt = K.le.lt(c, 32n, K.p2.fst({Nat.is_le(1n+c, 32n) == True{} : Bool}, {Nt.Wd.word{1n+c, Nt.Word.snoc(c, w0, b)} == Nt.Wd.word{1n+c, Nt.Word.snoc(c, w0, b)} : Nt.Wd},
        Ob.fit.ok(Nat.is_le(1n+c, 32n), Nt.Wd.word{1n+c, Nt.Word.snoc(c, w0, b)}, Nt.Wd.word{1n+c, Nt.Word.snoc(c, w0, b)}, ef1)))
      +irx1 : Re.Is(Re.Nums{ps, ls}, Nt.Wd.ctor{Nt.Name.bool(b)}, xl, xh) =
        (%wd.bit.eq(wx, b, emb) : Re.Is(Re.Nums{ps, ls}, _, xl, xh); irx)
      +eb = bool.hi.is(ps, ls, b, xl, xh, hb, irx1)
      +eyl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.word{c, w0}, yl, yh, iry)
      +eyh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.word{c, w0}, yl, yh, iry)
      +yhi = Wo.High(Wo.Kind.word(c), 16)
      +ylo : U32 = U32{Sd.Word.resize(c, 32n, w0)}
      +rl : U32 = U32{Sd.Word.resize(1n+c, 32n, Nt.Word.snoc(c, w0, b))}
      +rh = Wo.High(Wo.Kind.word(1n+c), 16)
      +erl : {U32.or(ylo, O.Left(Me.Bit(U32.is_eq(xh, Wo.Word.true())), Mw.Bits(U32.sub(O.Right(yhi, 7n), Wo.Kind.word(0n))))) == rl : U32} =
        (%Equal.sym(Bool, U32.is_eq(xh, Wo.Word.true()), b, eb) : {U32.or(ylo, O.Left(Me.Bit(_), Mw.Bits(U32.sub(O.Right(yhi, 7n), Wo.Kind.word(0n))))) == rl : U32};
         %Equal.sym(Nat, Mw.Bits(U32.sub(O.Right(yhi, 7n), Wo.Kind.word(0n))), c, snoc.bits(c, hlt)) : {U32.or(ylo, O.Left(Me.Bit(b), _)) == rl : U32};
         %Equal.sym(U32, O.Left(Me.Bit(b), c), U32{BitAt(32n, c, b)}, left.bitat(c, b)) : {U32.or(ylo, _) == rl : U32};
         Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, Sd.Word.resize(c, 32n, w0), BitAt(32n, c, b)), Sd.Word.resize(1n+c, 32n, Nt.Word.snoc(c, w0, b)), or.bitat(c, 32n, w0, b)))
      +ris : Re.Is(Re.Nums{ps, ls}, r, rl, rh) =
        (%er : Re.Is(Re.Nums{ps, ls}, _, rl, rh); ((ef1, Unit{}), ({==}, {==})))
      turn : Ob.OpTurn(Ma.Op.snoc{}, xl, xh, yl, yh, rl, rh) =
        (%Equal.sym(U32, yl, ylo, eyl) : Ob.OpTurn(Ma.Op.snoc{}, xl, xh, _, yh, rl, rh);
         %Equal.sym(U32, yh, yhi, eyh) : Ob.OpTurn(Ma.Op.snoc{}, xl, xh, ylo, _, rl, rh);
         %erl : Ob.OpTurn(Ma.Op.snoc{}, xl, xh, ylo, yhi, _, rh);
         %Ob.high.word.succ(c, hlt) : Ob.OpTurn(Ma.Op.snoc{}, xl, xh, ylo, yhi, U32.or(ylo, O.Left(Me.Bit(U32.is_eq(xh, Wo.Word.true())), Mw.Bits(U32.sub(O.Right(yhi, 7n), Wo.Kind.word(0n))))), _);
         Ob.plain.turn(Ma.Op.snoc{}, xl, xh, ylo, yhi,
           U32.or(ylo, O.Left(Me.Bit(U32.is_eq(xh, Wo.Word.true())), Mw.Bits(U32.sub(O.Right(yhi, 7n), Wo.Kind.word(0n))))), U32.add(yhi, 128),
           ({==}, {==}), +mb0 => R.snoc(xl, xh, ylo, yhi, mb0)))
      (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

def o.snoc(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +wx: Nt.Wd, +c: Nat, +w0: Word(c), +r: Nt.Wd,
  +hb: Ob.BoolLabels(Re.Nums{ps, ls}),
  irx: Re.Is(Re.Nums{ps, ls}, wx, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.word{c, w0}, yl, yh),
  +ec: {Nt.Op.snoc.of(Nt.Wd.bit(wx), c, w0) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  o.snoc.of(Nt.Wd.bit(wx), ps, ls, rx, ry, xl, xh, yl, yh, wx, c, w0, r, hb, irx, iry, {==}, ec, ef)

# 5. Op.to_u32
# ------------

def to_u32.ok(b: Bool, +w: Word(32n), +r: Nt.Wd, e: {Nt.Op.to_u32.if(b, w) == Some{r} : Maybe<&2, Nt.Wd>}) -> {Nt.Wd.u32{w} == r : Nt.Wd}:
  match b:
    case True{}:
      K.some.inj(Nt.Wd, Nt.Wd.u32{w}, r, e)
    case False{}:
      K.none.some(Nt.Wd, {Nt.Wd.u32{w} == r : Nt.Wd}, r, e)

def o.to_u32(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Nat, +w: Word(c), +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.word{c, w}, xl, xh),
  +ec: {Nt.Op.to_u32.if(Nat.is_eq(c, 32n), Sd.Word.resize(c, 32n, w)) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  +er = to_u32.ok(Nat.is_eq(c, 32n), Sd.Word.resize(c, 32n, w), r, ec)
  +exl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.word{c, w}, xl, xh, irx)
  +rh = Wo.High(Wo.Kind.u32(), 16)
  +ris : Re.Is(Re.Nums{ps, ls}, r, xl, rh) =
    (%er : Re.Is(Re.Nums{ps, ls}, _, xl, rh); (({==}, Unit{}), (exl, {==})))
  turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, rh) =
    (%Ob.tag.const(xh, rh) : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, _);
     Ob.plain.turn(Ma.Op.tag{}, xl, xh, 0, rh, xl, U32.add(U32.and(xh, 0), rh), ({==}, {==}), +mb => V.tag(xl, xh, 0, rh, mb)))
  (Ob.Src.x{}, (Ob.Src.k{0, rh}, (xl, (rh, (({==}, ({==}, ris)), turn)))))

# 6. Op.label, 7. Op.build, 8. Op.odd
# -----------------------------------

def o.label.ptr(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +k: Re.Bs(), +m: Nat, +d: Bool, +a: Nat, +u: Bool,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, a, u}, xl, xh)) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.lab{k}):
  +hd = whole.sound(Re.Nums{ps, ls}, Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, a, u}, xl, xh, irx)
  +exh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, a, u}, xl, xh, irx)
  +lab = held.ctor.lab(ps, ls, k, m, hd)
  +hlt16 = held.ctor.lt(ps, ls, k, m, hd)
  +x0 = lab.x0(ps, ls, k, lab)
  +efound = lab.found(ps, ls, k, lab)
  +hk25 = lab.fits25(ps, ls, k, lab)
  +hf7 = ptr.flags.fits7(d, u, m, hlt16)
  +xhi = Wo.High(x0, Cd.Ptr.flags(d, u, m))
  +exh2 : {xh == xhi : U32} =
    Equal.trans(U32, xh, Wo.High(Lk.Found(Nm.Trie.get(U32, k, ls)), Cd.Ptr.flags(d, u, m)), xhi, exh,
      Equal.cong(U32, U32, v => Wo.High(v, Cd.Ptr.flags(d, u, m)), Lk.Found(Nm.Trie.get(U32, k, ls)), x0, efound))
  +rh = Wo.High(Wo.Kind.lab(), 16)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.lab{k}, x0, rh) =
    (({==}, lab), (Equal.sym(U32, Lk.Found(Nm.Trie.get(U32, k, ls)), x0, efound), {==}))
  turn : @+al: U32 -> @+ah: U32 -> Ob.OpTurn(Ma.Op.label{}, xl, xh, al, ah, x0, rh) =
    +al => +ah =>
      (%Equal.sym(U32, xh, xhi, exh2) : Ob.OpTurn(Ma.Op.label{}, xl, _, al, ah, x0, rh);
       %Ob.high.shr7(x0, Cd.Ptr.flags(d, u, m), hk25, hf7) : Ob.OpTurn(Ma.Op.label{}, xl, xhi, al, ah, _, rh);
       Ob.plain.turn(Ma.Op.label{}, xl, xhi, al, ah, O.Right(xhi, 7n), rh, ({==}, {==}), +mb => R.label(xl, xhi, al, ah, mb)))
  (Ob.Src.x{}, (Ob.Src.any{}, (x0, (rh, (({==}, ({==}, ris)), turn)))))

def o.label.ctor(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +k: Re.Bs(),
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.ctor{k}, xl, xh)) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.lab{k}):
  +lab = whole.sound(Re.Nums{ps, ls}, Nt.Wd.ctor{k}, xl, xh, irx)
  +exh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.ctor{k}, xl, xh, irx)
  +x0 = lab.x0(ps, ls, k, lab)
  +efound = lab.found(ps, ls, k, lab)
  +hk25 = lab.fits25(ps, ls, k, lab)
  +xhi = Wo.High(x0, 16)
  +exh2 : {xh == xhi : U32} =
    Equal.trans(U32, xh, Wo.High(Lk.Found(Nm.Trie.get(U32, k, ls)), 16), xhi, exh,
      Equal.cong(U32, U32, v => Wo.High(v, 16), Lk.Found(Nm.Trie.get(U32, k, ls)), x0, efound))
  +rh = Wo.High(Wo.Kind.lab(), 16)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.lab{k}, x0, rh) =
    (({==}, lab), (Equal.sym(U32, Lk.Found(Nm.Trie.get(U32, k, ls)), x0, efound), {==}))
  turn : @+al: U32 -> @+ah: U32 -> Ob.OpTurn(Ma.Op.label{}, xl, xh, al, ah, x0, rh) =
    +al => +ah =>
      (%Equal.sym(U32, xh, xhi, exh2) : Ob.OpTurn(Ma.Op.label{}, xl, _, al, ah, x0, rh);
       %Ob.high.shr7(x0, 16, hk25, {==}) : Ob.OpTurn(Ma.Op.label{}, xl, xhi, al, ah, _, rh);
       Ob.plain.turn(Ma.Op.label{}, xl, xhi, al, ah, O.Right(xhi, 7n), rh, ({==}, {==}), +mb => R.label(xl, xhi, al, ah, mb)))
  (Ob.Src.x{}, (Ob.Src.any{}, (x0, (rh, (({==}, ({==}, ris)), turn)))))

def build.flags.pos(p: Nat, hlt: {Nat.is_lt(p, 15n) == True{} : Bool}) ->
  {Me.Pick(U.U(1n+p), U32.or(U.U(1n+p), 32), 16) == Cd.Ptr.flags(False{}, False{}, 1n+p) : U32}:
  match p:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n: {==}
    case 11n: {==}
    case 12n: {==}
    case 13n: {==}
    case 14n: {==}
    case 15n++q:
      Ob.lt.zero(q, {Me.Pick(U.U(16n+q), U32.or(U.U(16n+q), 32), 16) == Cd.Ptr.flags(False{}, False{}, 16n+q) : U32}, hlt)

def o.build(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +k: Re.Bs(), m: Nat, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.lab{k}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{m}, yl, yh),
  +ec: {Nt.Op.build.of(k, m) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match m:
    case 0n:
      +lab = whole.sound(Re.Nums{ps, ls}, Nt.Wd.lab{k}, xl, xh, irx)
      +exl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.lab{k}, xl, xh, irx)
      +er = K.some.inj(Nt.Wd, Nt.Wd.ctor{k}, r, ec)
      +x0 = lab.x0(ps, ls, k, lab)
      +efound = lab.found(ps, ls, k, lab)
      +hk25 = lab.fits25(ps, ls, k, lab)
      +exl2 = Equal.trans(U32, xl, Lk.Found(Nm.Trie.get(U32, k, ls)), x0, exl, efound)
      +eyl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.num{0n}, yl, yh, iry)
      +rh = Wo.High(x0, 16)
      +ris : Re.Is(Re.Nums{ps, ls}, r, 0, rh) =
        (%er : Re.Is(Re.Nums{ps, ls}, _, 0, rh);
         (({==}, lab), ({==}, Equal.cong(U32, U32, v => Wo.High(v, 16), x0, Lk.Found(Nm.Trie.get(U32, k, ls)), Equal.sym(U32, Lk.Found(Nm.Trie.get(U32, k, ls)), x0, efound)))))
      turn : Ob.OpTurn(Ma.Op.build{}, xl, xh, yl, yh, 0, rh) =
        (%Equal.sym(U32, xl, x0, exl2) : Ob.OpTurn(Ma.Op.build{}, _, xh, yl, yh, 0, rh);
         %Equal.sym(U32, yl, 0, eyl) : Ob.OpTurn(Ma.Op.build{}, x0, xh, _, yh, 0, rh);
         %Ob.high.add_flags(x0, 16, hk25, {==}) : Ob.OpTurn(Ma.Op.build{}, x0, xh, 0, yh, 0, _);
         Ob.plain.turn(Ma.Op.build{}, x0, xh, 0, yh, 0, U32.add(O.Left(x0, 7n), Me.Pick(0, U32.or(0, 32), 16)), ({==}, {==}), +mb => R.build(x0, xh, 0, yh, mb)))
      (Ob.Src.x{}, (Ob.Src.y{}, (0, (rh, (({==}, ({==}, ris)), turn)))))
    case 1n++p:
      +lab = whole.sound(Re.Nums{ps, ls}, Nt.Wd.lab{k}, xl, xh, irx)
      +exl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.lab{k}, xl, xh, irx)
      +hlt = K.p2.fst({Nat.is_lt(p, 15n) == True{} : Bool}, {Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, False{}, 0n, False{}} == r : Nt.Wd},
        Ob.fit.ok(Nat.is_lt(p, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, False{}, 0n, False{}}, r, ec))
      +er = K.p2.snd({Nat.is_lt(p, 15n) == True{} : Bool}, {Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, False{}, 0n, False{}} == r : Nt.Wd},
        Ob.fit.ok(Nat.is_lt(p, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, False{}, 0n, False{}}, r, ec))
      +x0 = lab.x0(ps, ls, k, lab)
      +efound = lab.found(ps, ls, k, lab)
      +hk25 = lab.fits25(ps, ls, k, lab)
      +exl2 = Equal.trans(U32, xl, Lk.Found(Nm.Trie.get(U32, k, ls)), x0, exl, efound)
      +eyl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.num{1n+p}, yl, yh, iry)
      +fl = Cd.Ptr.flags(False{}, False{}, 1n+p)
      +rh = Wo.High(x0, fl)
      +erh : {U32.add(O.Left(x0, 7n), Me.Pick(U.U(1n+p), U32.or(U.U(1n+p), 32), 16)) == rh : U32} =
        (%Equal.sym(U32, Me.Pick(U.U(1n+p), U32.or(U.U(1n+p), 32), 16), fl, build.flags.pos(p, hlt)) : {U32.add(O.Left(x0, 7n), _) == rh : U32};
         Ob.high.add_flags(x0, fl, hk25, ptr.flags.fits7(False{}, False{}, 1n+p, hlt)))
      +ris : Re.Is(Re.Nums{ps, ls}, r, 0, rh) =
        (%er : Re.Is(Re.Nums{ps, ls}, _, 0, rh);
         (({==}, (lab, ({==}, hlt))), ({==}, Equal.cong(U32, U32, v => Wo.High(v, fl), x0, Lk.Found(Nm.Trie.get(U32, k, ls)), Equal.sym(U32, Lk.Found(Nm.Trie.get(U32, k, ls)), x0, efound)))))
      turn : Ob.OpTurn(Ma.Op.build{}, xl, xh, yl, yh, 0, rh) =
        (%Equal.sym(U32, xl, x0, exl2) : Ob.OpTurn(Ma.Op.build{}, _, xh, yl, yh, 0, rh);
         %Equal.sym(U32, yl, U.U(1n+p), eyl) : Ob.OpTurn(Ma.Op.build{}, x0, xh, _, yh, 0, rh);
         %erh : Ob.OpTurn(Ma.Op.build{}, x0, xh, U.U(1n+p), yh, 0, _);
         Ob.plain.turn(Ma.Op.build{}, x0, xh, U.U(1n+p), yh, 0, U32.add(O.Left(x0, 7n), Me.Pick(U.U(1n+p), U32.or(U.U(1n+p), 32), 16)), ({==}, {==}), +mb => R.build(x0, xh, U.U(1n+p), yh, mb)))
      (Ob.Src.x{}, (Ob.Src.y{}, (0, (rh, (({==}, ({==}, ris)), turn)))))

def o.odd(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +k: Re.Bs(),
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.lab{k}, xl, xh)) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.odd{k}):
  +lab = whole.sound(Re.Nums{ps, ls}, Nt.Wd.lab{k}, xl, xh, irx)
  +exl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.lab{k}, xl, xh, irx)
  +x0 = lab.x0(ps, ls, k, lab)
  +efound = lab.found(ps, ls, k, lab)
  +exl2 = Equal.trans(U32, xl, Lk.Found(Nm.Trie.get(U32, k, ls)), x0, exl, efound)
  +rh = Wo.High(x0, 0)
  +erh : {O.Left(x0, 7n) == rh : U32} =
    Equal.trans(U32, O.Left(x0, 7n), U32.shln(x0, 7n), Wo.High(x0, 0), Ob.left.shln(7n, x0),
      Equal.sym(U32, U32.or(U32.shln(x0, 7n), 0), U32.shln(x0, 7n), H.u32.or.zero(U32.shln(x0, 7n))))
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.odd{k}, 0, rh) =
    (({==}, lab), ({==}, Equal.cong(U32, U32, v => Wo.High(v, 0), x0, Lk.Found(Nm.Trie.get(U32, k, ls)), Equal.sym(U32, Lk.Found(Nm.Trie.get(U32, k, ls)), x0, efound))))
  turn : @+al: U32 -> @+ah: U32 -> Ob.OpTurn(Ma.Op.odd{}, xl, xh, al, ah, 0, rh) =
    +al => +ah =>
      (%Equal.sym(U32, xl, x0, exl2) : Ob.OpTurn(Ma.Op.odd{}, _, xh, al, ah, 0, rh);
       %erh : Ob.OpTurn(Ma.Op.odd{}, x0, xh, al, ah, 0, _);
       Ob.plain.turn(Ma.Op.odd{}, x0, xh, al, ah, 0, O.Left(x0, 7n), ({==}, {==}), +mb => R.odd(x0, xh, al, ah, mb)))
  (Ob.Src.x{}, (Ob.Src.any{}, (0, (rh, (({==}, ({==}, ris)), turn)))))

# 9. Op.data
# ----------

def ptr.set.data(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, t: Nt.Cell, +d: Bool, +u: Bool, +hd: Re.Held(Re.Nums{ps, ls}, t)) ->
  {U32.add(U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967279), 16) ==
   Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, True{}, u)) : U32}:
  match t:
    case Nt.Cell.ctor{+k, +m}:
      +lab = held.ctor.lab(ps, ls, k, m, hd)
      +hlt16 = held.ctor.lt(ps, ls, k, m, hd)
      +x0 = lab.x0(ps, ls, k, lab)
      +efound = lab.found(ps, ls, k, lab)
      +hk25 = lab.fits25(ps, ls, k, lab)
      %Equal.sym(U32, Lk.Found(Nm.Trie.get(U32, k, ls)), x0, efound) :
        {U32.add(U32.and(Wo.High(_, Cd.Ptr.flags(d, u, m)), 4294967279), 16) == Wo.High(_, Cd.Ptr.flags(True{}, u, m)) : U32}
      high.set.data(x0, d, u, m, hk25, hlt16)
    case Nt.Cell.pair{+q}:
      high.set.data(Wo.Kind.pair(q), d, u, 2n, kind.pair.fits25(q), {==})
    case Nt.Cell.con{}:
      high.set.data(Wo.Kind.con(), d, u, 2n, {==}, {==})
    case Nt.Cell.fun{}:
      high.set.data(Wo.Kind.fun(), d, u, 0n, {==}, {==})
    case Nt.Cell.exp{}:
      high.set.data(Wo.Kind.exp(), d, u, 0n, {==}, {==})
    case Nt.Cell.frame{}:
      high.set.data(Wo.Kind.frame(), d, u, 0n, {==}, {==})

def o.data(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.ptr{t, d, a, u}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.ptr{t, True{}, a, u}) == Some{Nt.Wd.ptr{t, True{}, a, u}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.ptr{t, True{}, a, u}):
  ((_, hd), (exl, exh)) = irx
  +xhi = Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u))
  +rhi = Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, True{}, u))
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.ptr{t, True{}, a, u}, xl, rhi) = ((ef, hd), (exl, {==}))
  turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 4294967279, 16, xl, rhi) =
    (%Equal.sym(U32, xh, xhi, exh) : Ob.OpTurn(Ma.Op.tag{}, xl, _, 4294967279, 16, xl, rhi);
     %ptr.set.data(ps, ls, t, d, u, hd) : Ob.OpTurn(Ma.Op.tag{}, xl, xhi, 4294967279, 16, xl, _);
     Ob.plain.turn(Ma.Op.tag{}, xl, xhi, 4294967279, 16, xl, U32.add(U32.and(xhi, 4294967279), 16), ({==}, {==}), +mb => V.tag(xl, xhi, 4294967279, 16, mb)))
  (Ob.Src.x{}, (Ob.Src.k{4294967279, 16}, (xl, (rhi, (({==}, ({==}, ris)), turn)))))

# 10. Op.move, 11. Op.adr, 12. Op.fwd
# -----------------------------------

def o.move.ptr(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +t: Nt.Cell, +d: Bool, +a0: Nat, +u: Bool, +a: Nat,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.ptr{t, d, a0, u}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{a}, yl, yh),
  +ef: {Nt.Wd.fit(Nt.Wd.ptr{t, d, a, u}) == Some{Nt.Wd.ptr{t, d, a, u}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.ptr{t, d, a, u}):
  ((_, hd), (_, exh)) = irx
  +eyl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.adr{a}, yl, yh, iry)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.ptr{t, d, a, u}, yl, xh) = ((ef, hd), (eyl, exh))
  turn : Ob.OpTurn(Ma.Op.with_low{}, xl, xh, yl, yh, yl, xh) =
    Ob.plain.turn(Ma.Op.with_low{}, xl, xh, yl, yh, yl, xh, ({==}, {==}), +mb => V.with_low(xl, xh, yl, yh, mb))
  (Ob.Src.x{}, (Ob.Src.y{}, (yl, (xh, (({==}, ({==}, ris)), turn)))))

def o.move.arr(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a0: Nat, +s: Nat, +k: Nat, +u: Bool, +a: Nat,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.arr{a0, s, k, u}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{a}, yl, yh),
  +ef: {Nt.Wd.fit(Nt.Wd.arr{a, s, k, u}) == Some{Nt.Wd.arr{a, s, k, u}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.arr{a, s, k, u}):
  +exh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.arr{a0, s, k, u}, xl, xh, irx)
  +eyl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.adr{a}, yl, yh, iry)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.arr{a, s, k, u}, yl, xh) = ((ef, Unit{}), (eyl, exh))
  turn : Ob.OpTurn(Ma.Op.with_low{}, xl, xh, yl, yh, yl, xh) =
    Ob.plain.turn(Ma.Op.with_low{}, xl, xh, yl, yh, yl, xh, ({==}, {==}), +mb => V.with_low(xl, xh, yl, yh, mb))
  (Ob.Src.x{}, (Ob.Src.y{}, (yl, (xh, (({==}, ({==}, ris)), turn)))))

def o.adr.core(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +hf8: {Nt.Nat.fits8(a) == True{} : Bool}, +exl: {xl == Cd.Low8(a) : U32},
  +ef: {Nt.Wd.fit(Nt.Wd.adr{a}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.adr{a}):
  +h0 = K.p2.fst({U32.shrn(U.U(a), 29n) == 0 : U32}, {U32.shln(U.U(a), 3n) == U.U(Q.times2(3n, a)) : U32}, E.small(a, Lm.fits8(a, hf8)))
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, 0) =
    ((ef, Unit{}), (exl, Equal.sym(U32, U32.shrn(U.U(a), 29n), 0, h0)))
  turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, 0, xl, 0) =
    (%Ob.tag.const(xh, 0) : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, 0, xl, _);
     Ob.plain.turn(Ma.Op.tag{}, xl, xh, 0, 0, xl, U32.add(U32.and(xh, 0), 0), ({==}, {==}), +mb => V.tag(xl, xh, 0, 0, mb)))
  (Ob.Src.x{}, (Ob.Src.k{0, 0}, (xl, (0, (({==}, ({==}, ris)), turn)))))

def o.adr.ptr(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.ptr{t, d, a, u}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.adr{a}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.adr{a}):
  ((efx, _), (exl, _)) = irx
  +hf8 = K.p2.fst({Nt.Nat.fits8(a) == True{} : Bool}, {Nt.Wd.ptr{t, d, a, u} == Nt.Wd.ptr{t, d, a, u} : Nt.Wd},
    Ob.fit.ok(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, u}, Nt.Wd.ptr{t, d, a, u}, efx))
  o.adr.core(ps, ls, rx, ry, xl, xh, yl, yh, a, hf8, exl, ef)

def o.adr.fwd(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.fwd{a}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.adr{a}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.adr{a}):
  ((efx, _), (exl, _)) = irx
  +hf8 = K.p2.fst({Nt.Nat.fits8(a) == True{} : Bool}, {Nt.Wd.fwd{a} == Nt.Wd.fwd{a} : Nt.Wd},
    Ob.fit.ok(Nt.Nat.fits8(a), Nt.Wd.fwd{a}, Nt.Wd.fwd{a}, efx))
  o.adr.core(ps, ls, rx, ry, xl, xh, yl, yh, a, hf8, exl, ef)

def o.adr.arr(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +s: Nat, +k: Nat, +u: Bool,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.arr{a, s, k, u}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.adr{a}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.adr{a}):
  ((efx, _), (exl, _)) = irx
  +h0 = K.p2.fst({Nt.Nat.fits8(a) && Nt.Flat.fits(s, k) == True{} : Bool}, {Nt.Wd.arr{a, s, k, u} == Nt.Wd.arr{a, s, k, u} : Nt.Wd},
    Ob.fit.ok(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{a, s, k, u}, efx))
  +hf8 = Oc.bool.and.fst(Nt.Nat.fits8(a), Nt.Flat.fits(s, k), h0)
  o.adr.core(ps, ls, rx, ry, xl, xh, yl, yh, a, hf8, exl, ef)

def o.fwd(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.fwd{a}) == Some{Nt.Wd.fwd{a}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.fwd{a}):
  +exl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh, irx)
  +rh = Wo.High(Wo.Kind.fwd(), 0)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.fwd{a}, xl, rh) = ((ef, Unit{}), (exl, {==}))
  turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, rh) =
    (%Ob.tag.const(xh, rh) : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, _);
     Ob.plain.turn(Ma.Op.tag{}, xl, xh, 0, rh, xl, U32.add(U32.and(xh, 0), rh), ({==}, {==}), +mb => V.tag(xl, xh, 0, rh, mb)))
  (Ob.Src.x{}, (Ob.Src.k{0, rh}, (xl, (rh, (({==}, ({==}, ris)), turn)))))

# 13. Op.size
# -----------

def cat7.and15(+wf: Word(7n), +wk: Word(25n)) ->
  {Word.and(32n, Ob.Cat7(wf, wk), Ob.Pad7(N.from(7n, 15n))) == Ob.Pad7(Word.and(7n, wf, N.from(7n, 15n))) : Word(32n)}:
  %Equal.sym(Word(32n), Word.and(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 15n), Word.zero(25n))),
    Ob.Cat7(Word.and(7n, wf, N.from(7n, 15n)), Word.and(25n, wk, Word.zero(25n))),
    W.and.cat(7n, 25n, wf, N.from(7n, 15n), wk, Word.zero(25n))) : {_ == Ob.Pad7(Word.and(7n, wf, N.from(7n, 15n))) : Word(32n)}
  Equal.cong(Word(25n), Word(32n), v => Ob.Cat7(Word.and(7n, wf, N.from(7n, 15n)), v), Word.and(25n, wk, Word.zero(25n)), Word.zero(25n), W.and.zero(25n, wk))

def flags.and15(d: Bool, u: Bool, m: Nat, hlt: {Nat.is_lt(m, 16n) == True{} : Bool}) ->
  {U32{Ob.Pad7(Word.and(7n, N.from(7n, U32.to_nat(Cd.Ptr.flags(d, u, m))), N.from(7n, 15n)))} == U.U(m) : U32}:
  match d u m:
    case False{} False{} 0n: {==}
    case False{} False{} 1n: {==}
    case False{} False{} 2n: {==}
    case False{} False{} 3n: {==}
    case False{} False{} 4n: {==}
    case False{} False{} 5n: {==}
    case False{} False{} 6n: {==}
    case False{} False{} 7n: {==}
    case False{} False{} 8n: {==}
    case False{} False{} 9n: {==}
    case False{} False{} 10n: {==}
    case False{} False{} 11n: {==}
    case False{} False{} 12n: {==}
    case False{} False{} 13n: {==}
    case False{} False{} 14n: {==}
    case False{} False{} 15n: {==}
    case False{} True{} 0n: {==}
    case False{} True{} 1n: {==}
    case False{} True{} 2n: {==}
    case False{} True{} 3n: {==}
    case False{} True{} 4n: {==}
    case False{} True{} 5n: {==}
    case False{} True{} 6n: {==}
    case False{} True{} 7n: {==}
    case False{} True{} 8n: {==}
    case False{} True{} 9n: {==}
    case False{} True{} 10n: {==}
    case False{} True{} 11n: {==}
    case False{} True{} 12n: {==}
    case False{} True{} 13n: {==}
    case False{} True{} 14n: {==}
    case False{} True{} 15n: {==}
    case True{} False{} 0n: {==}
    case True{} False{} 1n: {==}
    case True{} False{} 2n: {==}
    case True{} False{} 3n: {==}
    case True{} False{} 4n: {==}
    case True{} False{} 5n: {==}
    case True{} False{} 6n: {==}
    case True{} False{} 7n: {==}
    case True{} False{} 8n: {==}
    case True{} False{} 9n: {==}
    case True{} False{} 10n: {==}
    case True{} False{} 11n: {==}
    case True{} False{} 12n: {==}
    case True{} False{} 13n: {==}
    case True{} False{} 14n: {==}
    case True{} False{} 15n: {==}
    case True{} True{} 0n: {==}
    case True{} True{} 1n: {==}
    case True{} True{} 2n: {==}
    case True{} True{} 3n: {==}
    case True{} True{} 4n: {==}
    case True{} True{} 5n: {==}
    case True{} True{} 6n: {==}
    case True{} True{} 7n: {==}
    case True{} True{} 8n: {==}
    case True{} True{} 9n: {==}
    case True{} True{} 10n: {==}
    case True{} True{} 11n: {==}
    case True{} True{} 12n: {==}
    case True{} True{} 13n: {==}
    case True{} True{} 14n: {==}
    case True{} True{} 15n: {==}
    case _ _ 16n++p:
      Ob.lt.zero(p, {U32{Ob.Pad7(Word.and(7n, N.from(7n, U32.to_nat(Cd.Ptr.flags(d, u, 16n+p))), N.from(7n, 15n)))} == U.U(16n+p) : U32}, hlt)

def high.and15(+k: U32, +d: Bool, +u: Bool, +m: Nat, +hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool}, +hm: {Nat.is_lt(m, 16n) == True{} : Bool}) ->
  {U32.and(Wo.High(k, Cd.Ptr.flags(d, u, m)), 15) == U.U(m) : U32}:
  +wk = N.from(25n, U32.to_nat(k))
  +wf = N.from(7n, U32.to_nat(Cd.Ptr.flags(d, u, m)))
  %Equal.sym(U32, Wo.High(k, Cd.Ptr.flags(d, u, m)), U32{Ob.Cat7(wf, wk)}, Ob.high.eq(k, Cd.Ptr.flags(d, u, m), hk, ptr.flags.fits7(d, u, m, hm))) :
    {U32.and(_, 15) == U.U(m) : U32}
  Equal.trans(U32, U32{Word.and(32n, Ob.Cat7(wf, wk), Ob.Pad7(N.from(7n, 15n)))}, U32{Ob.Pad7(Word.and(7n, wf, N.from(7n, 15n)))}, U.U(m),
    Equal.cong(Word(32n), U32, v => U32{v}, Word.and(32n, Ob.Cat7(wf, wk), Ob.Pad7(N.from(7n, 15n))), Ob.Pad7(Word.and(7n, wf, N.from(7n, 15n))), cat7.and15(wf, wk)),
    flags.and15(d, u, m, hm))

def pick.nz(m: Nat, +z: U32, hgt: {Nat.is_lt(0n, m) == True{} : Bool}, hlt: {Nat.is_lt(m, 16n) == True{} : Bool}) ->
  {Me.Pick(U.U(m), U.U(m), z) == U.U(m) : U32}:
  match m:
    case 0n: K.ff({Me.Pick(0, 0, z) == 0 : U32}, hgt)
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n: {==}
    case 11n: {==}
    case 12n: {==}
    case 13n: {==}
    case 14n: {==}
    case 15n: {==}
    case 16n++p:
      Ob.lt.zero(p, {Me.Pick(U.U(16n+p), U.U(16n+p), z) == U.U(16n+p) : U32}, hlt)

def hdr.shr13.w(w18: Word(18n)) ->
  {O.Right(Wo.High(U32.or(15, U32.shln(U32{W.cat(18n, 14n, w18, Word.zero(14n))}, 6n)), 0), 13n) == U32{W.cat(18n, 14n, w18, Word.zero(14n))} : U32}:
  match w18:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WNil{}}}}}}}}}}}}}}}}}}}:
      +w : Word(18n) = WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WNil{}}}}}}}}}}}}}}}}}}}
      +v = U32.shln(U32.or(15, U32.shln(U32{W.cat(18n, 14n, w, Word.zero(14n))}, 6n)), 7n)
      %Equal.sym(U32, U32.or(v, 0), v, H.u32.or.zero(v)) : {O.Right(_, 13n) == U32{W.cat(18n, 14n, w, Word.zero(14n))} : U32}
      {==}

def hdr.shr13(+m: Nat, +hm: {N.fits(18n, m) == True{} : Bool}) -> {O.Right(Wo.High.hdr(m), 13n) == U.U(m) : U32}:
  +e1 : {U.U(m) == U32{W.cat(18n, 14n, N.from(18n, m), Word.zero(14n))} : U32} =
    Equal.trans(U32, U.U(m), U32{N.from(32n, m)}, U32{W.cat(18n, 14n, N.from(18n, m), Word.zero(14n))}, N.u32.from(m),
      Equal.cong(Word(32n), U32, v => U32{v}, N.from(32n, m), W.cat(18n, 14n, N.from(18n, m), Word.zero(14n)),
        Equal.trans(Word(32n), N.from(32n, m), Sd.Word.pad(18n, 14n, N.from(18n, m)), W.cat(18n, 14n, N.from(18n, m), Word.zero(14n)),
          Equal.sym(Word(32n), Sd.Word.pad(18n, 14n, N.from(18n, m)), N.from(32n, m), N.pad(m, 18n, 14n, hm)),
          W.pad.cat(18n, 14n, N.from(18n, m)))))
  %Equal.sym(U32, U.U(m), U32{W.cat(18n, 14n, N.from(18n, m), Word.zero(14n))}, e1) :
    {O.Right(Wo.High(U32.or(15, U32.shln(_, 6n)), 0), 13n) == _ : U32}
  hdr.shr13.w(N.from(18n, m))

def o.size.hdr(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +m: Nat, +f: Nt.Fn, +k: U32, +d: Bool, +u: Bool, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.hdr{m, f}, xl, xh),
  +hk25: {N.fits(25n, U32.to_nat(k)) == True{} : Bool},
  +eyh: {yh == Wo.High(k, Cd.Ptr.flags(d, u, 0n)) : U32},
  +er: {Nt.Wd.num{m} == r : Nt.Wd},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  +hm18 = hdr.fits18(ps, ls, m, f, whole.sound(Re.Nums{ps, ls}, Nt.Wd.hdr{m, f}, xl, xh, irx))
  +exh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.hdr{m, f}, xl, xh, irx)
  +yhi = Wo.High(k, Cd.Ptr.flags(d, u, 0n))
  +e15 : {U32.and(yhi, 15) == 0 : U32} = high.and15(k, d, u, 0n, hk25, {==})
  +erl : {Me.Pick(U32.and(yhi, 15), U32.and(yhi, 15), O.Right(Wo.High.hdr(m), 13n)) == U.U(m) : U32} =
    (%Equal.sym(U32, U32.and(yhi, 15), 0, e15) : {Me.Pick(_, _, O.Right(Wo.High.hdr(m), 13n)) == U.U(m) : U32};
     hdr.shr13(m, hm18))
  +ris : Re.Is(Re.Nums{ps, ls}, r, U.U(m), 0) =
    (%er : Re.Is(Re.Nums{ps, ls}, _, U.U(m), 0); (((%Equal.sym(Nt.Wd, Nt.Wd.num{m}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef), Unit{}), ({==}, {==})))
  turn : Ob.OpTurn(Ma.Op.size{}, xl, xh, yl, yh, U.U(m), 0) =
    (%Equal.sym(U32, xh, Wo.High.hdr(m), exh) : Ob.OpTurn(Ma.Op.size{}, xl, _, yl, yh, U.U(m), 0);
     %Equal.sym(U32, yh, yhi, eyh) : Ob.OpTurn(Ma.Op.size{}, xl, Wo.High.hdr(m), yl, _, U.U(m), 0);
     %erl : Ob.OpTurn(Ma.Op.size{}, xl, Wo.High.hdr(m), yl, yhi, _, 0);
     Ob.plain.turn(Ma.Op.size{}, xl, Wo.High.hdr(m), yl, yhi, Me.Pick(U32.and(yhi, 15), U32.and(yhi, 15), O.Right(Wo.High.hdr(m), 13n)), 0,
       ({==}, {==}), +mb => R.size(xl, Wo.High.hdr(m), yl, yhi, mb)))
  (Ob.Src.x{}, (Ob.Src.y{}, (U.U(m), (0, (({==}, ({==}, ris)), turn)))))

def o.size.known(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +m: Nat, +k: U32, +d: Bool, +u: Bool, +r: Nt.Wd,
  +hk25: {N.fits(25n, U32.to_nat(k)) == True{} : Bool},
  +hgt: {Nat.is_lt(0n, m) == True{} : Bool}, +hlt: {Nat.is_lt(m, 16n) == True{} : Bool},
  +eyh: {yh == Wo.High(k, Cd.Ptr.flags(d, u, m)) : U32},
  +er: {Nt.Wd.num{m} == r : Nt.Wd},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  +yhi = Wo.High(k, Cd.Ptr.flags(d, u, m))
  +e15 : {U32.and(yhi, 15) == U.U(m) : U32} = high.and15(k, d, u, m, hk25, hlt)
  +erl : {Me.Pick(U32.and(yhi, 15), U32.and(yhi, 15), O.Right(xh, 13n)) == U.U(m) : U32} =
    (%Equal.sym(U32, U32.and(yhi, 15), U.U(m), e15) : {Me.Pick(_, _, O.Right(xh, 13n)) == U.U(m) : U32};
     pick.nz(m, O.Right(xh, 13n), hgt, hlt))
  +ris : Re.Is(Re.Nums{ps, ls}, r, U.U(m), 0) =
    (%er : Re.Is(Re.Nums{ps, ls}, _, U.U(m), 0); (((%Equal.sym(Nt.Wd, Nt.Wd.num{m}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef), Unit{}), ({==}, {==})))
  turn : Ob.OpTurn(Ma.Op.size{}, xl, xh, yl, yh, U.U(m), 0) =
    (%Equal.sym(U32, yh, yhi, eyh) : Ob.OpTurn(Ma.Op.size{}, xl, xh, yl, _, U.U(m), 0);
     %erl : Ob.OpTurn(Ma.Op.size{}, xl, xh, yl, yhi, _, 0);
     Ob.plain.turn(Ma.Op.size{}, xl, xh, yl, yhi, Me.Pick(U32.and(yhi, 15), U32.and(yhi, 15), O.Right(xh, 13n)), 0,
       ({==}, {==}), +mb => R.size(xl, xh, yl, yhi, mb)))
  (Ob.Src.x{}, (Ob.Src.y{}, (U.U(m), (0, (({==}, ({==}, ris)), turn)))))

def size.of.ctor(+k: Re.Bs(), +m: Nat, w: Nt.Wd) -> {Nt.Op.size.of(Nt.Cell.ctor{k, m}, w) == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}: {==}
    case Nt.Wd.ctor{_}: {==}
    case Nt.Wd.odd{_}: {==}
    case Nt.Wd.lab{_}: {==}
    case Nt.Wd.rfl{}: {==}
    case Nt.Wd.opq{}: {==}
    case Nt.Wd.nil{}: {==}
    case Nt.Wd.nat{_}: {==}
    case Nt.Wd.word{_, _}: {==}
    case Nt.Wd.u32{_}: {==}
    case Nt.Wd.fun{_}: {==}
    case Nt.Wd.exp{_}: {==}
    case Nt.Wd.none{}: {==}
    case Nt.Wd.hdr{_, _}: {==}
    case Nt.Wd.fwd{_}: {==}
    case Nt.Wd.adr{_}: {==}
    case Nt.Wd.num{_}: {==}
    case Nt.Wd.slot{_, _}: {==}
    case Nt.Wd.arr{_, _, _, _}: {==}
    case Nt.Wd.raw{_}: {==}
    case Nt.Wd.flat{_, _}: {==}

def size.of.pair(+q: Bk.Quan, w: Nt.Wd) -> {Nt.Op.size.of(Nt.Cell.pair{q}, w) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}: {==}
    case Nt.Wd.ctor{_}: {==}
    case Nt.Wd.odd{_}: {==}
    case Nt.Wd.lab{_}: {==}
    case Nt.Wd.rfl{}: {==}
    case Nt.Wd.opq{}: {==}
    case Nt.Wd.nil{}: {==}
    case Nt.Wd.nat{_}: {==}
    case Nt.Wd.word{_, _}: {==}
    case Nt.Wd.u32{_}: {==}
    case Nt.Wd.fun{_}: {==}
    case Nt.Wd.exp{_}: {==}
    case Nt.Wd.none{}: {==}
    case Nt.Wd.hdr{_, _}: {==}
    case Nt.Wd.fwd{_}: {==}
    case Nt.Wd.adr{_}: {==}
    case Nt.Wd.num{_}: {==}
    case Nt.Wd.slot{_, _}: {==}
    case Nt.Wd.arr{_, _, _, _}: {==}
    case Nt.Wd.raw{_}: {==}
    case Nt.Wd.flat{_, _}: {==}

def size.of.con(w: Nt.Wd) -> {Nt.Op.size.of(Nt.Cell.con{}, w) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}: {==}
    case Nt.Wd.ctor{_}: {==}
    case Nt.Wd.odd{_}: {==}
    case Nt.Wd.lab{_}: {==}
    case Nt.Wd.rfl{}: {==}
    case Nt.Wd.opq{}: {==}
    case Nt.Wd.nil{}: {==}
    case Nt.Wd.nat{_}: {==}
    case Nt.Wd.word{_, _}: {==}
    case Nt.Wd.u32{_}: {==}
    case Nt.Wd.fun{_}: {==}
    case Nt.Wd.exp{_}: {==}
    case Nt.Wd.none{}: {==}
    case Nt.Wd.hdr{_, _}: {==}
    case Nt.Wd.fwd{_}: {==}
    case Nt.Wd.adr{_}: {==}
    case Nt.Wd.num{_}: {==}
    case Nt.Wd.slot{_, _}: {==}
    case Nt.Wd.arr{_, _, _, _}: {==}
    case Nt.Wd.raw{_}: {==}
    case Nt.Wd.flat{_, _}: {==}

def o.size(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  t: Nt.Cell, wx: Nt.Wd, +d: Bool, +a: Nat, +u: Bool, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, wx, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.ptr{t, d, a, u}, yl, yh),
  +ec: {Nt.Op.size.of(t, wx) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match t wx:
    case Nt.Cell.ctor{+k, +m} +w0:
      +hd = whole.sound(Re.Nums{ps, ls}, Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, a, u}, yl, yh, iry)
      +eyh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, a, u}, yl, yh, iry)
      +lab = held.ctor.lab(ps, ls, k, m, hd)
      +hgt = held.ctor.gt(ps, ls, k, m, hd)
      +hlt = held.ctor.lt(ps, ls, k, m, hd)
      +x0 = lab.x0(ps, ls, k, lab)
      +efound = lab.found(ps, ls, k, lab)
      +eyh2 : {yh == Wo.High(x0, Cd.Ptr.flags(d, u, m)) : U32} =
        Equal.trans(U32, yh, Wo.High(Lk.Found(Nm.Trie.get(U32, k, ls)), Cd.Ptr.flags(d, u, m)), Wo.High(x0, Cd.Ptr.flags(d, u, m)), eyh,
          Equal.cong(U32, U32, v => Wo.High(v, Cd.Ptr.flags(d, u, m)), Lk.Found(Nm.Trie.get(U32, k, ls)), x0, efound))
      +ec1 = Equal.trans(Maybe<&2, Nt.Wd>, Some{Nt.Wd.num{m}}, Nt.Op.size.of(Nt.Cell.ctor{k, m}, w0), Some{r},
        Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.size.of(Nt.Cell.ctor{k, m}, w0), Some{Nt.Wd.num{m}}, size.of.ctor(k, m, w0)), ec)
      o.size.known(ps, ls, rx, ry, xl, xh, yl, yh, m, x0, d, u, r, lab.fits25(ps, ls, k, lab), hgt, hlt, eyh2, K.some.inj(Nt.Wd, Nt.Wd.num{m}, r, ec1), ef)
    case Nt.Cell.pair{+q} +w0:
      +eyh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, yl, yh, iry)
      +ec1 = Equal.trans(Maybe<&2, Nt.Wd>, Some{Nt.Wd.num{2n}}, Nt.Op.size.of(Nt.Cell.pair{q}, w0), Some{r},
        Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.size.of(Nt.Cell.pair{q}, w0), Some{Nt.Wd.num{2n}}, size.of.pair(q, w0)), ec)
      o.size.known(ps, ls, rx, ry, xl, xh, yl, yh, 2n, Wo.Kind.pair(q), d, u, r, kind.pair.fits25(q), {==}, {==}, eyh, K.some.inj(Nt.Wd, Nt.Wd.num{2n}, r, ec1), ef)
    case Nt.Cell.con{} +w0:
      +eyh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}, yl, yh, iry)
      +ec1 = Equal.trans(Maybe<&2, Nt.Wd>, Some{Nt.Wd.num{2n}}, Nt.Op.size.of(Nt.Cell.con{}, w0), Some{r},
        Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.size.of(Nt.Cell.con{}, w0), Some{Nt.Wd.num{2n}}, size.of.con(w0)), ec)
      o.size.known(ps, ls, rx, ry, xl, xh, yl, yh, 2n, Wo.Kind.con(), d, u, r, {==}, {==}, {==}, eyh, K.some.inj(Nt.Wd, Nt.Wd.num{2n}, r, ec1), ef)
    case Nt.Cell.fun{} Nt.Wd.hdr{+m, +f}:
      +eyh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}, yl, yh, iry)
      o.size.hdr(ps, ls, rx, ry, xl, xh, yl, yh, m, f, Wo.Kind.fun(), d, u, r, irx, {==}, eyh, K.some.inj(Nt.Wd, Nt.Wd.num{m}, r, ec), ef)
    case Nt.Cell.exp{} Nt.Wd.hdr{+m, +f}:
      +eyh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}, yl, yh, iry)
      o.size.hdr(ps, ls, rx, ry, xl, xh, yl, yh, m, f, Wo.Kind.exp(), d, u, r, irx, {==}, eyh, K.some.inj(Nt.Wd, Nt.Wd.num{m}, r, ec), ef)
    case Nt.Cell.frame{} Nt.Wd.hdr{+m, +f}:
      +eyh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, yl, yh, iry)
      o.size.hdr(ps, ls, rx, ry, xl, xh, yl, yh, m, f, Wo.Kind.frame(), d, u, r, irx, {==}, eyh, K.some.inj(Nt.Wd, Nt.Wd.num{m}, r, ec), ef)
    case _ Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case _ Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case _ Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case _ Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case _ Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case _ Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case _ Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case _ Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case _ Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case _ Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case _ Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case _ Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case _ Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case _ Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case _ Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case _ Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case _ Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case _ Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case _ Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case _ Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

# 14. Op.add, 15. Op.sub, 16. Op.half, 17. Op.slot, 18. Op.num, 19. Op.mul, 20. Op.u32_of_num
# -------------------------------------------------------------------------------------------

def o.add(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +m: Nat,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{m}, yl, yh),
  +ef: {Nt.Wd.fit(Nt.Wd.num{Nat.add(m, a)}) == Some{Nt.Wd.num{Nat.add(m, a)}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.num{Nat.add(m, a)}):
  +exl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.num{a}, xl, xh, irx)
  +exh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.num{a}, xl, xh, irx)
  +eyl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.num{m}, yl, yh, iry)
  +rl = U.U(Nat.add(m, a))
  +eadd : {U32.add(U.U(a), U.U(m)) == rl : U32} =
    Equal.trans(U32, U32.add(U.U(a), U.U(m)), U.U(Nat.add(a, m)), rl, U.add(a, m), Equal.cong(Nat, U32, k => U.U(k), Nat.add(a, m), Nat.add(m, a), K.add.comm(a, m)))
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{Nat.add(m, a)}, rl, 0) = ((ef, Unit{}), ({==}, {==}))
  turn : Ob.OpTurn(Ma.Op.add{}, xl, xh, yl, yh, rl, 0) =
    (%Equal.sym(U32, xl, U.U(a), exl) : Ob.OpTurn(Ma.Op.add{}, _, xh, yl, yh, rl, 0);
     %Equal.sym(U32, xh, 0, exh) : Ob.OpTurn(Ma.Op.add{}, U.U(a), _, yl, yh, rl, 0);
     %Equal.sym(U32, yl, U.U(m), eyl) : Ob.OpTurn(Ma.Op.add{}, U.U(a), 0, _, yh, rl, 0);
     %eadd : Ob.OpTurn(Ma.Op.add{}, U.U(a), 0, U.U(m), yh, _, 0);
     Ob.plain.turn(Ma.Op.add{}, U.U(a), 0, U.U(m), yh, U32.add(U.U(a), U.U(m)), 0, ({==}, {==}), +mb => V.add(U.U(a), 0, U.U(m), yh, mb)))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (0, (({==}, ({==}, ris)), turn)))))

def o.sub(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +m: Nat, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{m}, yl, yh),
  +ec: {Nt.Op.fit(Nat.is_le(m, a), Nt.Wd.num{Nat.sub(a, m)}) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  +hle = K.p2.fst({Nat.is_le(m, a) == True{} : Bool}, {Nt.Wd.num{Nat.sub(a, m)} == r : Nt.Wd}, Ob.fit.ok(Nat.is_le(m, a), Nt.Wd.num{Nat.sub(a, m)}, r, ec))
  +er = K.p2.snd({Nat.is_le(m, a) == True{} : Bool}, {Nt.Wd.num{Nat.sub(a, m)} == r : Nt.Wd}, Ob.fit.ok(Nat.is_le(m, a), Nt.Wd.num{Nat.sub(a, m)}, r, ec))
  +exl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.num{a}, xl, xh, irx)
  +exh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.num{a}, xl, xh, irx)
  +eyl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.num{m}, yl, yh, iry)
  +rl = U.U(Nat.sub(a, m))
  +ris : Re.Is(Re.Nums{ps, ls}, r, rl, 0) =
    (%er : Re.Is(Re.Nums{ps, ls}, _, rl, 0); (((%Equal.sym(Nt.Wd, Nt.Wd.num{Nat.sub(a, m)}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef), Unit{}), ({==}, {==})))
  turn : Ob.OpTurn(Ma.Op.sub{}, xl, xh, yl, yh, rl, 0) =
    (%Equal.sym(U32, xl, U.U(a), exl) : Ob.OpTurn(Ma.Op.sub{}, _, xh, yl, yh, rl, 0);
     %Equal.sym(U32, xh, 0, exh) : Ob.OpTurn(Ma.Op.sub{}, U.U(a), _, yl, yh, rl, 0);
     %Equal.sym(U32, yl, U.U(m), eyl) : Ob.OpTurn(Ma.Op.sub{}, U.U(a), 0, _, yh, rl, 0);
     %U.sub(a, m, hle) : Ob.OpTurn(Ma.Op.sub{}, U.U(a), 0, U.U(m), yh, _, 0);
     Ob.plain.turn(Ma.Op.sub{}, U.U(a), 0, U.U(m), yh, U32.sub(U.U(a), U.U(m)), 0, ({==}, {==}), +mb => V.sub(U.U(a), 0, U.U(m), yh, mb)))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (0, (({==}, ({==}, ris)), turn)))))

def o.half(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{a}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.num{Nt.Nat.half(a)}) == Some{Nt.Wd.num{Nt.Nat.half(a)}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.num{Nt.Nat.half(a)}):
  +ha = Ob.num.fits.of(Re.Nums{ps, ls}, a, xl, xh, irx)
  +exl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.num{a}, xl, xh, irx)
  +exh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.num{a}, xl, xh, irx)
  +rl = U.U(Nt.Nat.half(a))
  +eshr : {O.Right(U.U(a), 1n) == rl : U32} =
    Equal.trans(U32, O.Right(U.U(a), 1n), U32.shr(U.U(a)), rl, Ob.right.shrn(1n, U.U(a)),
      Equal.trans(U32, U32.shr(U.U(a)), U.U(Q.half(a)), rl, U321.shr.half(a, ha),
        Equal.cong(Nat, U32, k => U.U(k), Q.half(a), Nt.Nat.half(a), Equal.sym(Nat, Nt.Nat.half(a), Q.half(a), Oa.half.eq(a)))))
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{Nt.Nat.half(a)}, rl, 0) = ((ef, Unit{}), ({==}, {==}))
  turn : Ob.OpTurn(Ma.Op.shr{}, xl, xh, 1, 0, rl, 0) =
    (%Equal.sym(U32, xl, U.U(a), exl) : Ob.OpTurn(Ma.Op.shr{}, _, xh, 1, 0, rl, 0);
     %Equal.sym(U32, xh, 0, exh) : Ob.OpTurn(Ma.Op.shr{}, U.U(a), _, 1, 0, rl, 0);
     %eshr : Ob.OpTurn(Ma.Op.shr{}, U.U(a), 0, 1, 0, _, 0);
     Ob.plain.turn(Ma.Op.shr{}, U.U(a), 0, 1, 0, Me.Pick(Me.Bit(U32.is_lt(1, 32)), O.Right(U.U(a), Mw.Bits(1)), 0), 0, ({==}, {==}), +mb => R.shr(U.U(a), 0, 1, 0, mb)))
  (Ob.Src.x{}, (Ob.Src.k{1, 0}, (rl, (0, (({==}, ({==}, ris)), turn)))))

def o.slot(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +m: Nat,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{m}, yl, yh),
  +ef: {Nt.Wd.fit(Nt.Wd.slot{a, m}) == Some{Nt.Wd.slot{a, m}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.slot{a, m}):
  +exl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh, irx)
  +eyl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.num{m}, yl, yh, iry)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.slot{a, m}, xl, yl) = ((ef, Unit{}), (exl, eyl))
  turn : Ob.OpTurn(Ma.Op.slot{}, xl, xh, yl, yh, xl, yl) =
    Ob.plain.turn(Ma.Op.slot{}, xl, xh, yl, yh, xl, yl, ({==}, {==}), +mb => V.slot(xl, xh, yl, yh, mb))
  (Ob.Src.x{}, (Ob.Src.y{}, (xl, (yl, (({==}, ({==}, ris)), turn)))))

def o.num(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +w: Word(32n),
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.u32{w}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.num{U32.to_nat(U32{w})}) == Some{Nt.Wd.num{U32.to_nat(U32{w})}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.num{U32.to_nat(U32{w})}):
  +exl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.u32{w}, xl, xh, irx)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{U32.to_nat(U32{w})}, xl, 0) =
    ((ef, Unit{}), (Equal.trans(U32, xl, U32{w}, U.U(U32.to_nat(U32{w})), exl, Equal.sym(U32, U.U(U32.to_nat(U32{w})), U32{w}, U321.back(U32{w}))), {==}))
  turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, 0, xl, 0) =
    (%Ob.tag.const(xh, 0) : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, 0, xl, _);
     Ob.plain.turn(Ma.Op.tag{}, xl, xh, 0, 0, xl, U32.add(U32.and(xh, 0), 0), ({==}, {==}), +mb => V.tag(xl, xh, 0, 0, mb)))
  (Ob.Src.x{}, (Ob.Src.k{0, 0}, (xl, (0, (({==}, ({==}, ris)), turn)))))

def mul.zero(b: Nat) -> {Nat.mul(b, 0n) == 0n : Nat}:
  match b:
    case 0n: {==}
    case 1n++p: mul.zero(p)

def mul.succ(b: Nat, +a: Nat) -> {Nat.mul(b, 1n+a) == Nat.add(b, Nat.mul(b, a)) : Nat}:
  match b:
    case 0n: {==}
    case 1n++p:
      Equal.cong(Nat, Nat, m => 1n+m, Nat.add(a, Nat.mul(p, 1n+a)), Nat.add(p, Nat.add(a, Nat.mul(p, a))),
        (%Equal.sym(Nat, Nat.mul(p, 1n+a), Nat.add(p, Nat.mul(p, a)), mul.succ(p, a)) : {Nat.add(a, _) == Nat.add(p, Nat.add(a, Nat.mul(p, a))) : Nat};
         Equal.trans(Nat, Nat.add(a, Nat.add(p, Nat.mul(p, a))), Nat.add(Nat.add(a, p), Nat.mul(p, a)), Nat.add(p, Nat.add(a, Nat.mul(p, a))),
           Equal.sym(Nat, Nat.add(Nat.add(a, p), Nat.mul(p, a)), Nat.add(a, Nat.add(p, Nat.mul(p, a))), K.add.assoc(a, p, Nat.mul(p, a))),
           (%Equal.sym(Nat, Nat.add(a, p), Nat.add(p, a), K.add.comm(a, p)) : {Nat.add(_, Nat.mul(p, a)) == Nat.add(p, Nat.add(a, Nat.mul(p, a))) : Nat};
            K.add.assoc(p, a, Nat.mul(p, a))))))

def mul.comm(a: Nat, +b: Nat) -> {Nat.mul(a, b) == Nat.mul(b, a) : Nat}:
  match a:
    case 0n: Equal.sym(Nat, Nat.mul(b, 0n), 0n, mul.zero(b))
    case 1n++p:
      Equal.trans(Nat, Nat.add(b, Nat.mul(p, b)), Nat.add(b, Nat.mul(b, p)), Nat.mul(b, 1n+p),
        Equal.cong(Nat, Nat, m => Nat.add(b, m), Nat.mul(p, b), Nat.mul(b, p), mul.comm(p, b)),
        Equal.sym(Nat, Nat.mul(b, 1n+p), Nat.add(b, Nat.mul(b, p)), mul.succ(b, p)))

def o.mul(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +m: Nat,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{m}, yl, yh),
  +ef: {Nt.Wd.fit(Nt.Wd.num{Nat.mul(m, a)}) == Some{Nt.Wd.num{Nat.mul(m, a)}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.num{Nat.mul(m, a)}):
  +ha = Ob.num.fits.of(Re.Nums{ps, ls}, a, xl, xh, irx)
  +exl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.num{a}, xl, xh, irx)
  +exh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.num{a}, xl, xh, irx)
  +eyl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.num{m}, yl, yh, iry)
  +rl = U.U(Nat.mul(m, a))
  +emul : {U32.mul(U.U(a), U.U(m)) == rl : U32} =
    (%Equal.sym(U32, U.U(a), U32{N.from(32n, a)}, N.u32.from(a)) : {U32.mul(_, U.U(m)) == rl : U32};
     %Equal.sym(U32, U.U(m), U32{N.from(32n, m)}, N.u32.from(m)) : {U32.mul(U32{N.from(32n, a)}, _) == rl : U32};
     %Equal.sym(U32, rl, U32{N.from(32n, Nat.mul(m, a))}, N.u32.from(Nat.mul(m, a))) : {U32{Word.mul(32n, N.from(32n, a), N.from(32n, m))} == _ : U32};
     Equal.cong(Word(32n), U32, v => U32{v}, Word.mul(32n, N.from(32n, a), N.from(32n, m)), N.from(32n, Nat.mul(m, a)),
       Equal.trans(Word(32n), Word.mul(32n, N.from(32n, a), N.from(32n, m)), N.from(32n, Nat.mul(a, m)), N.from(32n, Nat.mul(m, a)),
         U.mul(32n, a, m, ha), Equal.cong(Nat, Word(32n), k => N.from(32n, k), Nat.mul(a, m), Nat.mul(m, a), mul.comm(a, m)))))
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{Nat.mul(m, a)}, rl, 0) = ((ef, Unit{}), ({==}, {==}))
  turn : Ob.OpTurn(Ma.Op.mul{}, xl, xh, yl, yh, rl, 0) =
    (%Equal.sym(U32, xl, U.U(a), exl) : Ob.OpTurn(Ma.Op.mul{}, _, xh, yl, yh, rl, 0);
     %Equal.sym(U32, xh, 0, exh) : Ob.OpTurn(Ma.Op.mul{}, U.U(a), _, yl, yh, rl, 0);
     %Equal.sym(U32, yl, U.U(m), eyl) : Ob.OpTurn(Ma.Op.mul{}, U.U(a), 0, _, yh, rl, 0);
     %emul : Ob.OpTurn(Ma.Op.mul{}, U.U(a), 0, U.U(m), yh, _, 0);
     Ob.plain.turn(Ma.Op.mul{}, U.U(a), 0, U.U(m), yh, U32.mul(U.U(a), U.U(m)), 0, ({==}, {==}), +mb => V.mul(U.U(a), 0, U.U(m), yh, mb)))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (0, (({==}, ({==}, ris)), turn)))))

def u32_of.ok(b: Bool, u: U32, +r: Nt.Wd, e: {Nt.Op.u32.of(b, u) == Some{r} : Maybe<&2, Nt.Wd>}) -> {Nt.Wd.u32{H.bits(u)} == r : Nt.Wd}:
  match b u:
    case True{} U32{+w}:
      K.some.inj(Nt.Wd, Nt.Wd.u32{w}, r, e)
    case False{} U32{+w}:
      K.none.some(Nt.Wd, {Nt.Wd.u32{w} == r : Nt.Wd}, r, e)

def o.u32_of_num(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +m: Nat, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{m}, xl, xh),
  +ec: {Nt.Op.u32.of(Nat.is_eq(U32.to_nat(U.U(m)), m), U.U(m)) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  +er = u32_of.ok(Nat.is_eq(U32.to_nat(U.U(m)), m), U.U(m), r, ec)
  +exl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.num{m}, xl, xh, irx)
  +rh = Wo.High(Wo.Kind.u32(), 16)
  +ris : Re.Is(Re.Nums{ps, ls}, r, xl, rh) =
    (%er : Re.Is(Re.Nums{ps, ls}, _, xl, rh);
     (({==}, Unit{}), (Equal.trans(U32, xl, U.U(m), U32{H.bits(U.U(m))}, exl, Equal.sym(U32, U32{H.bits(U.U(m))}, U.U(m), Oa.u32.bits.eq(U.U(m)))), {==})))
  turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, rh) =
    (%Ob.tag.const(xh, rh) : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, _);
     Ob.plain.turn(Ma.Op.tag{}, xl, xh, 0, rh, xl, U32.add(U32.and(xh, 0), rh), ({==}, {==}), +mb => V.tag(xl, xh, 0, rh, mb)))
  (Ob.Src.x{}, (Ob.Src.k{0, rh}, (xl, (rh, (({==}, ({==}, ris)), turn)))))

# 21-24. Ownership ops: share, keep, own, fresh
# ---------------------------------------------

def cat7.bit6.and(+wf: Word(7n), +wk: Word(25n)) ->
  {Word.and(32n, Ob.Cat7(wf, wk), Ob.Pad7(N.from(7n, 64n))) == Ob.Pad7(Word.and(7n, wf, N.from(7n, 64n))) : Word(32n)}:
  %Equal.sym(Word(32n), Word.and(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 64n), Word.zero(25n))),
    Ob.Cat7(Word.and(7n, wf, N.from(7n, 64n)), Word.and(25n, wk, Word.zero(25n))),
    W.and.cat(7n, 25n, wf, N.from(7n, 64n), wk, Word.zero(25n))) : {_ == Ob.Pad7(Word.and(7n, wf, N.from(7n, 64n))) : Word(32n)}
  Equal.cong(Word(25n), Word(32n), v => Ob.Cat7(Word.and(7n, wf, N.from(7n, 64n)), v), Word.and(25n, wk, Word.zero(25n)), Word.zero(25n), W.and.zero(25n, wk))

def or.ones(n: Nat, w: Word(n)) -> {Word.or(n, w, W.ones(n)) == W.ones(n) : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}: W.con.eq(p, True{}, Word.or(p, t, W.ones(p)), W.ones(p), or.ones(p, t))
    case 1n++p WCon{True{}, +t}: W.con.eq(p, True{}, Word.or(p, t, W.ones(p)), W.ones(p), or.ones(p, t))

def cat7.bit6.or_mask(+wf: Word(7n), +wk: Word(25n)) ->
  {Word.or(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 63n), W.ones(25n))) == Ob.Cat7(Word.or(7n, wf, N.from(7n, 63n)), W.ones(25n)) : Word(32n)}:
  %Equal.sym(Word(32n), Word.or(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 63n), W.ones(25n))),
    Ob.Cat7(Word.or(7n, wf, N.from(7n, 63n)), Word.or(25n, wk, W.ones(25n))),
    W.or.cat(7n, 25n, wf, N.from(7n, 63n), wk, W.ones(25n))) : {_ == Ob.Cat7(Word.or(7n, wf, N.from(7n, 63n)), W.ones(25n)) : Word(32n)}
  Equal.cong(Word(25n), Word(32n), v => Ob.Cat7(Word.or(7n, wf, N.from(7n, 63n)), v), Word.or(25n, wk, W.ones(25n)), W.ones(25n), or.ones(25n, wk))

def cat7.bit6.clear(+wf: Word(7n), +wk: Word(25n)) ->
  {Word.and(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 63n), W.ones(25n))) == Ob.Cat7(Word.and(7n, wf, N.from(7n, 63n)), wk) : Word(32n)}:
  %Equal.sym(Word(32n), Word.and(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 63n), W.ones(25n))),
    Ob.Cat7(Word.and(7n, wf, N.from(7n, 63n)), Word.and(25n, wk, W.ones(25n))),
    W.and.cat(7n, 25n, wf, N.from(7n, 63n), wk, W.ones(25n))) : {_ == Ob.Cat7(Word.and(7n, wf, N.from(7n, 63n)), wk) : Word(32n)}
  Equal.cong(Word(25n), Word(32n), v => Ob.Cat7(Word.and(7n, wf, N.from(7n, 63n)), v), Word.and(25n, wk, W.ones(25n)), wk, W.and.ones(25n, wk))

def cat7.bit6.or64(+wf: Word(7n), +wk: Word(25n)) ->
  {Word.or(32n, Ob.Cat7(wf, wk), Ob.Pad7(N.from(7n, 64n))) == Ob.Cat7(Word.or(7n, wf, N.from(7n, 64n)), wk) : Word(32n)}:
  %Equal.sym(Word(32n), Word.or(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 64n), Word.zero(25n))),
    Ob.Cat7(Word.or(7n, wf, N.from(7n, 64n)), Word.or(25n, wk, Word.zero(25n))),
    W.or.cat(7n, 25n, wf, N.from(7n, 64n), wk, Word.zero(25n))) : {_ == Ob.Cat7(Word.or(7n, wf, N.from(7n, 64n)), wk) : Word(32n)}
  Equal.cong(Word(25n), Word(32n), v => Ob.Cat7(Word.or(7n, wf, N.from(7n, 64n)), v), Word.or(25n, wk, Word.zero(25n)), wk, W.or.zero(25n, wk))

def out7.bit6.core(+lo6: Word(6n)) ->
  {W.out(7n, W.cat(6n, 1n, Word.and(6n, lo6, W.ones(6n)), WCon{False{}, WNil{}}),
    W.cat(6n, 1n, Word.zero(6n), WCon{True{}, WNil{}}), False{}, False{}) == False{} : Bool}:
  %Equal.sym(Bool,
    W.out(7n, W.cat(6n, 1n, Word.and(6n, lo6, W.ones(6n)), WCon{False{}, WNil{}}),
      W.cat(6n, 1n, Word.zero(6n), WCon{True{}, WNil{}}), False{}, False{}),
    W.out(1n, WCon{False{}, WNil{}}, WCon{True{}, WNil{}}, False{},
      W.out(6n, Word.and(6n, lo6, W.ones(6n)), Word.zero(6n), False{}, False{})),
    out.cat(6n, 1n, Word.and(6n, lo6, W.ones(6n)), Word.zero(6n), WCon{False{}, WNil{}}, WCon{True{}, WNil{}}, False{})) :
    {_ == False{} : Bool}
  %Equal.sym(Bool, W.out(6n, Word.and(6n, lo6, W.ones(6n)), Word.zero(6n), False{}, False{}), False{}, W.out.zero(6n, Word.and(6n, lo6, W.ones(6n)))) :
    {W.out(1n, WCon{False{}, WNil{}}, WCon{True{}, WNil{}}, False{}, _) == False{} : Bool}
  {==}

def out7.bit6(wf: Word(7n)) -> {W.out(7n, Word.and(7n, wf, N.from(7n, 63n)), N.from(7n, 64n), False{}, False{}) == False{} : Bool}:
  match wf:
    case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{False{}, WNil{}}}}}}}}:
      out7.bit6.core(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}})
    case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{True{}, WNil{}}}}}}}}:
      out7.bit6.core(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WNil{}}}}}}})

def cat7.bit6.fresh(+wf: Word(7n), +wk: Word(25n)) ->
  {Word.add(32n, Word.and(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 63n), W.ones(25n))), Ob.Pad7(N.from(7n, 64n))) ==
   Ob.Cat7(Word.add(7n, Word.and(7n, wf, N.from(7n, 63n)), N.from(7n, 64n)), wk) : Word(32n)}:
  +wf2 = Word.and(7n, wf, N.from(7n, 63n))
  %Equal.sym(Word(32n), Word.and(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 63n), W.ones(25n))), Ob.Cat7(wf2, wk), cat7.bit6.clear(wf, wk)) :
    {Word.add(32n, _, Ob.Pad7(N.from(7n, 64n))) == Ob.Cat7(Word.add(7n, wf2, N.from(7n, 64n)), wk) : Word(32n)}
  %Equal.sym(Word(32n), Word.adc(32n, Ob.Cat7(wf2, wk), Ob.Cat7(N.from(7n, 64n), Word.zero(25n)), False{}, False{}),
    Ob.Cat7(Word.adc(7n, wf2, N.from(7n, 64n), False{}, False{}), Word.adc(25n, wk, Word.zero(25n), False{}, W.out(7n, wf2, N.from(7n, 64n), False{}, False{}))),
    W.adc.cat(7n, 25n, wf2, N.from(7n, 64n), wk, Word.zero(25n), False{}, False{})) :
    {_ == Ob.Cat7(Word.add(7n, wf2, N.from(7n, 64n)), wk) : Word(32n)}
  %Equal.sym(Bool, W.out(7n, wf2, N.from(7n, 64n), False{}, False{}), False{}, out7.bit6(wf)) :
    {Ob.Cat7(Word.add(7n, wf2, N.from(7n, 64n)), Word.adc(25n, wk, Word.zero(25n), False{}, _)) == Ob.Cat7(Word.add(7n, wf2, N.from(7n, 64n)), wk) : Word(32n)}
  Equal.cong(Word(25n), Word(32n), v => Ob.Cat7(Word.add(7n, wf2, N.from(7n, 64n)), v), Word.adc(25n, wk, Word.zero(25n), False{}, False{}), wk, W.adc.zero(25n, wk))

def flags.bit6.eq(d: Bool, u: Bool, m: Nat, hlt: {Nat.is_lt(m, 16n) == True{} : Bool}) ->
  K.P2({U32{Ob.Pad7(Word.and(7n, N.from(7n, U32.to_nat(Cd.Ptr.flags(d, u, m))), N.from(7n, 64n)))} == Bool.pick(U32, u, 64, 0) : U32},
       K.P2({U32{Ob.Cat7(Word.or(7n, N.from(7n, U32.to_nat(Cd.Ptr.flags(d, u, m))), N.from(7n, 63n)), W.ones(25n))} == Bool.pick(U32, u, 4294967295, 4294967231) : U32},
            K.P2({Word.and(7n, N.from(7n, U32.to_nat(Cd.Ptr.flags(d, u, m))), N.from(7n, 63n)) == N.from(7n, U32.to_nat(Cd.Ptr.flags(d, False{}, m))) : Word(7n)},
                 K.P2({Word.or(7n, N.from(7n, U32.to_nat(Cd.Ptr.flags(d, u, m))), N.from(7n, 64n)) == N.from(7n, U32.to_nat(Cd.Ptr.flags(d, True{}, m))) : Word(7n)},
                      {Word.add(7n, Word.and(7n, N.from(7n, U32.to_nat(Cd.Ptr.flags(d, u, m))), N.from(7n, 63n)), N.from(7n, 64n)) == N.from(7n, U32.to_nat(Cd.Ptr.flags(d, True{}, m))) : Word(7n)})))):
  match d u m:
    case False{} False{} 0n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} False{} 1n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} False{} 2n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} False{} 3n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} False{} 4n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} False{} 5n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} False{} 6n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} False{} 7n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} False{} 8n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} False{} 9n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} False{} 10n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} False{} 11n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} False{} 12n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} False{} 13n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} False{} 14n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} False{} 15n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} True{} 0n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} True{} 1n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} True{} 2n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} True{} 3n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} True{} 4n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} True{} 5n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} True{} 6n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} True{} 7n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} True{} 8n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} True{} 9n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} True{} 10n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} True{} 11n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} True{} 12n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} True{} 13n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} True{} 14n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{} True{} 15n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} False{} 0n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} False{} 1n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} False{} 2n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} False{} 3n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} False{} 4n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} False{} 5n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} False{} 6n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} False{} 7n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} False{} 8n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} False{} 9n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} False{} 10n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} False{} 11n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} False{} 12n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} False{} 13n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} False{} 14n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} False{} 15n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} True{} 0n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} True{} 1n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} True{} 2n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} True{} 3n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} True{} 4n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} True{} 5n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} True{} 6n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} True{} 7n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} True{} 8n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} True{} 9n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} True{} 10n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} True{} 11n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} True{} 12n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} True{} 13n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} True{} 14n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case True{} True{} 15n: ({==}, ({==}, ({==}, ({==}, {==}))))
    case _ _ 16n++p:
      Ob.lt.zero(p, K.P2({U32{Ob.Pad7(Word.and(7n, N.from(7n, U32.to_nat(Cd.Ptr.flags(d, u, 16n+p))), N.from(7n, 64n)))} == Bool.pick(U32, u, 64, 0) : U32},
       K.P2({U32{Ob.Cat7(Word.or(7n, N.from(7n, U32.to_nat(Cd.Ptr.flags(d, u, 16n+p))), N.from(7n, 63n)), W.ones(25n))} == Bool.pick(U32, u, 4294967295, 4294967231) : U32},
            K.P2({Word.and(7n, N.from(7n, U32.to_nat(Cd.Ptr.flags(d, u, 16n+p))), N.from(7n, 63n)) == N.from(7n, U32.to_nat(Cd.Ptr.flags(d, False{}, 16n+p))) : Word(7n)},
                 K.P2({Word.or(7n, N.from(7n, U32.to_nat(Cd.Ptr.flags(d, u, 16n+p))), N.from(7n, 64n)) == N.from(7n, U32.to_nat(Cd.Ptr.flags(d, True{}, 16n+p))) : Word(7n)},
                      {Word.add(7n, Word.and(7n, N.from(7n, U32.to_nat(Cd.Ptr.flags(d, u, 16n+p))), N.from(7n, 63n)), N.from(7n, 64n)) == N.from(7n, U32.to_nat(Cd.Ptr.flags(d, True{}, 16n+p))) : Word(7n)})))), hlt)

def arr.bit6.eq(u: Bool) ->
  K.P2({U32{Ob.Pad7(Word.and(7n, N.from(7n, U32.to_nat(Bool.pick(U32, u, 80, 16))), N.from(7n, 64n)))} == Bool.pick(U32, u, 64, 0) : U32},
       K.P2({U32{Ob.Cat7(Word.or(7n, N.from(7n, U32.to_nat(Bool.pick(U32, u, 80, 16))), N.from(7n, 63n)), W.ones(25n))} == Bool.pick(U32, u, 4294967295, 4294967231) : U32},
            K.P2({Word.and(7n, N.from(7n, U32.to_nat(Bool.pick(U32, u, 80, 16))), N.from(7n, 63n)) == N.from(7n, 16n) : Word(7n)},
                 K.P2({Word.or(7n, N.from(7n, U32.to_nat(Bool.pick(U32, u, 80, 16))), N.from(7n, 64n)) == N.from(7n, 80n) : Word(7n)},
                      {Word.add(7n, Word.and(7n, N.from(7n, U32.to_nat(Bool.pick(U32, u, 80, 16))), N.from(7n, 63n)), N.from(7n, 64n)) == N.from(7n, 80n) : Word(7n)})))):
  match u:
    case True{}: ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{}: ({==}, ({==}, ({==}, ({==}, {==}))))

def high.bit6.props(+k: U32, +f: U32, +f0: U32, +f1: U32, +u: Bool,
  +hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool},
  +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool},
  +hf0: {N.fits(7n, U32.to_nat(f0)) == True{} : Bool},
  +hf1: {N.fits(7n, U32.to_nat(f1)) == True{} : Bool},
  p: K.P2({U32{Ob.Pad7(Word.and(7n, N.from(7n, U32.to_nat(f)), N.from(7n, 64n)))} == Bool.pick(U32, u, 64, 0) : U32},
       K.P2({U32{Ob.Cat7(Word.or(7n, N.from(7n, U32.to_nat(f)), N.from(7n, 63n)), W.ones(25n))} == Bool.pick(U32, u, 4294967295, 4294967231) : U32},
            K.P2({Word.and(7n, N.from(7n, U32.to_nat(f)), N.from(7n, 63n)) == N.from(7n, U32.to_nat(f0)) : Word(7n)},
                 K.P2({Word.or(7n, N.from(7n, U32.to_nat(f)), N.from(7n, 64n)) == N.from(7n, U32.to_nat(f1)) : Word(7n)},
                      {Word.add(7n, Word.and(7n, N.from(7n, U32.to_nat(f)), N.from(7n, 63n)), N.from(7n, 64n)) == N.from(7n, U32.to_nat(f1)) : Word(7n)}))))) ->
  K.P2({U32.and(Wo.High(k, f), 64) == Bool.pick(U32, u, 64, 0) : U32},
       K.P2({U32.or(Wo.High(k, f), 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32},
            K.P2({U32.and(Wo.High(k, f), 4294967231) == Wo.High(k, f0) : U32},
                 K.P2({U32.or(Wo.High(k, f), 64) == Wo.High(k, f1) : U32},
                      {U32.add(U32.and(Wo.High(k, f), 4294967231), 64) == Wo.High(k, f1) : U32})))):
  (e1, (e2, (e3, (e4, e5)))) = p
  +wk = N.from(25n, U32.to_nat(k))
  +wf = N.from(7n, U32.to_nat(f))
  +wf0 = N.from(7n, U32.to_nat(f0))
  +wf1 = N.from(7n, U32.to_nat(f1))
  +eh = Ob.high.eq(k, f, hk, hf)
  +eh0 = Ob.high.eq(k, f0, hk, hf0)
  +eh1 = Ob.high.eq(k, f1, hk, hf1)
  ((%Equal.sym(U32, Wo.High(k, f), U32{Ob.Cat7(wf, wk)}, eh) : {U32.and(_, 64) == Bool.pick(U32, u, 64, 0) : U32};
    Equal.trans(U32, U32{Word.and(32n, Ob.Cat7(wf, wk), Ob.Pad7(N.from(7n, 64n)))}, U32{Ob.Pad7(Word.and(7n, wf, N.from(7n, 64n)))}, Bool.pick(U32, u, 64, 0),
      Equal.cong(Word(32n), U32, v => U32{v}, Word.and(32n, Ob.Cat7(wf, wk), Ob.Pad7(N.from(7n, 64n))), Ob.Pad7(Word.and(7n, wf, N.from(7n, 64n))), cat7.bit6.and(wf, wk)), e1)),
   ((%Equal.sym(U32, Wo.High(k, f), U32{Ob.Cat7(wf, wk)}, eh) : {U32.or(_, 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32};
     Equal.trans(U32, U32{Word.or(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 63n), W.ones(25n)))}, U32{Ob.Cat7(Word.or(7n, wf, N.from(7n, 63n)), W.ones(25n))}, Bool.pick(U32, u, 4294967295, 4294967231),
       Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 63n), W.ones(25n))), Ob.Cat7(Word.or(7n, wf, N.from(7n, 63n)), W.ones(25n)), cat7.bit6.or_mask(wf, wk)), e2)),
    ((%Equal.sym(U32, Wo.High(k, f), U32{Ob.Cat7(wf, wk)}, eh) : {U32.and(_, 4294967231) == Wo.High(k, f0) : U32};
      %Equal.sym(U32, Wo.High(k, f0), U32{Ob.Cat7(wf0, wk)}, eh0) : {U32.and(U32{Ob.Cat7(wf, wk)}, 4294967231) == _ : U32};
      Equal.cong(Word(32n), U32, v => U32{v}, Word.and(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 63n), W.ones(25n))), Ob.Cat7(wf0, wk),
        Equal.trans(Word(32n), Word.and(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 63n), W.ones(25n))), Ob.Cat7(Word.and(7n, wf, N.from(7n, 63n)), wk), Ob.Cat7(wf0, wk),
          cat7.bit6.clear(wf, wk), Equal.cong(Word(7n), Word(32n), v => Ob.Cat7(v, wk), Word.and(7n, wf, N.from(7n, 63n)), wf0, e3)))),
     ((%Equal.sym(U32, Wo.High(k, f), U32{Ob.Cat7(wf, wk)}, eh) : {U32.or(_, 64) == Wo.High(k, f1) : U32};
       %Equal.sym(U32, Wo.High(k, f1), U32{Ob.Cat7(wf1, wk)}, eh1) : {U32.or(U32{Ob.Cat7(wf, wk)}, 64) == _ : U32};
       Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, Ob.Cat7(wf, wk), Ob.Pad7(N.from(7n, 64n))), Ob.Cat7(wf1, wk),
         Equal.trans(Word(32n), Word.or(32n, Ob.Cat7(wf, wk), Ob.Pad7(N.from(7n, 64n))), Ob.Cat7(Word.or(7n, wf, N.from(7n, 64n)), wk), Ob.Cat7(wf1, wk),
           cat7.bit6.or64(wf, wk), Equal.cong(Word(7n), Word(32n), v => Ob.Cat7(v, wk), Word.or(7n, wf, N.from(7n, 64n)), wf1, e4)))),
      (%Equal.sym(U32, Wo.High(k, f), U32{Ob.Cat7(wf, wk)}, eh) : {U32.add(U32.and(_, 4294967231), 64) == Wo.High(k, f1) : U32};
       %Equal.sym(U32, Wo.High(k, f1), U32{Ob.Cat7(wf1, wk)}, eh1) : {U32.add(U32.and(U32{Ob.Cat7(wf, wk)}, 4294967231), 64) == _ : U32};
       Equal.cong(Word(32n), U32, v => U32{v}, Word.add(32n, Word.and(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 63n), W.ones(25n))), Ob.Pad7(N.from(7n, 64n))), Ob.Cat7(wf1, wk),
         Equal.trans(Word(32n), Word.add(32n, Word.and(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 63n), W.ones(25n))), Ob.Pad7(N.from(7n, 64n))),
           Ob.Cat7(Word.add(7n, Word.and(7n, wf, N.from(7n, 63n)), N.from(7n, 64n)), wk), Ob.Cat7(wf1, wk),
           cat7.bit6.fresh(wf, wk), Equal.cong(Word(7n), Word(32n), v => Ob.Cat7(v, wk), Word.add(7n, Word.and(7n, wf, N.from(7n, 63n)), N.from(7n, 64n)), wf1, e5))))))))

def plain.bit6.props(+k: U32, +f: U32, +hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool},
  +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool},
  +e1: {U32{Ob.Pad7(Word.and(7n, N.from(7n, U32.to_nat(f)), N.from(7n, 64n)))} == 0 : U32},
  +e2: {U32{Ob.Cat7(Word.or(7n, N.from(7n, U32.to_nat(f)), N.from(7n, 63n)), W.ones(25n))} == 4294967231 : U32},
  +e3: {Word.and(7n, N.from(7n, U32.to_nat(f)), N.from(7n, 63n)) == N.from(7n, U32.to_nat(f)) : Word(7n)}) ->
  K.P2({U32.and(Wo.High(k, f), 64) == 0 : U32},
       K.P2({U32.or(Wo.High(k, f), 4294967231) == 4294967231 : U32},
            {U32.and(Wo.High(k, f), 4294967231) == Wo.High(k, f) : U32})):
  +wk = N.from(25n, U32.to_nat(k))
  +wf = N.from(7n, U32.to_nat(f))
  +eh = Ob.high.eq(k, f, hk, hf)
  ((%Equal.sym(U32, Wo.High(k, f), U32{Ob.Cat7(wf, wk)}, eh) : {U32.and(_, 64) == 0 : U32};
    Equal.trans(U32, U32{Word.and(32n, Ob.Cat7(wf, wk), Ob.Pad7(N.from(7n, 64n)))}, U32{Ob.Pad7(Word.and(7n, wf, N.from(7n, 64n)))}, 0,
      Equal.cong(Word(32n), U32, v => U32{v}, Word.and(32n, Ob.Cat7(wf, wk), Ob.Pad7(N.from(7n, 64n))), Ob.Pad7(Word.and(7n, wf, N.from(7n, 64n))), cat7.bit6.and(wf, wk)), e1)),
   ((%Equal.sym(U32, Wo.High(k, f), U32{Ob.Cat7(wf, wk)}, eh) : {U32.or(_, 4294967231) == 4294967231 : U32};
     Equal.trans(U32, U32{Word.or(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 63n), W.ones(25n)))}, U32{Ob.Cat7(Word.or(7n, wf, N.from(7n, 63n)), W.ones(25n))}, 4294967231,
       Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 63n), W.ones(25n))), Ob.Cat7(Word.or(7n, wf, N.from(7n, 63n)), W.ones(25n)), cat7.bit6.or_mask(wf, wk)), e2)),
    (%Equal.sym(U32, Wo.High(k, f), U32{Ob.Cat7(wf, wk)}, eh) : {U32.and(_, 4294967231) == _ : U32};
     Equal.cong(Word(32n), U32, v => U32{v}, Word.and(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 63n), W.ones(25n))), Ob.Cat7(wf, wk),
       Equal.trans(Word(32n), Word.and(32n, Ob.Cat7(wf, wk), Ob.Cat7(N.from(7n, 63n), W.ones(25n))), Ob.Cat7(Word.and(7n, wf, N.from(7n, 63n)), wk), Ob.Cat7(wf, wk),
         cat7.bit6.clear(wf, wk), Equal.cong(Word(7n), Word(32n), v => Ob.Cat7(v, wk), Word.and(7n, wf, N.from(7n, 63n)), wf, e3))))))

def kind.word.fits25(c: Nat, hle: {Nat.is_le(c, 32n) == True{} : Bool}) -> {N.fits(25n, U32.to_nat(Wo.Kind.word(c))) == True{} : Bool}:
  match c:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n: {==}
    case 11n: {==}
    case 12n: {==}
    case 13n: {==}
    case 14n: {==}
    case 15n: {==}
    case 16n: {==}
    case 17n: {==}
    case 18n: {==}
    case 19n: {==}
    case 20n: {==}
    case 21n: {==}
    case 22n: {==}
    case 23n: {==}
    case 24n: {==}
    case 25n: {==}
    case 26n: {==}
    case 27n: {==}
    case 28n: {==}
    case 29n: {==}
    case 30n: {==}
    case 31n: {==}
    case 32n: {==}
    case 33n++p:
      K.ff({N.fits(25n, U32.to_nat(Wo.Kind.word(33n+p))) == True{} : Bool}, hle)

def ptr.bit6.props(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, t: Nt.Cell, +d: Bool, +u: Bool, +hd: Re.Held(Re.Nums{ps, ls}, t)) ->
  K.P2({U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 64) == Bool.pick(U32, u, 64, 0) : U32},
       K.P2({U32.or(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32},
            K.P2({U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, False{})) : U32},
                 K.P2({U32.or(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32},
                      {U32.add(U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32})))):
  match t:
    case Nt.Cell.ctor{+k, +m}:
      +lab = held.ctor.lab(ps, ls, k, m, hd)
      +hlt16 = held.ctor.lt(ps, ls, k, m, hd)
      +x0 = lab.x0(ps, ls, k, lab)
      +efound = lab.found(ps, ls, k, lab)
      +hk25 = lab.fits25(ps, ls, k, lab)
      %Equal.sym(U32, Lk.Found(Nm.Trie.get(U32, k, ls)), x0, efound) :
        K.P2({U32.and(Wo.High(_, Cd.Ptr.flags(d, u, m)), 64) == Bool.pick(U32, u, 64, 0) : U32},
             K.P2({U32.or(Wo.High(_, Cd.Ptr.flags(d, u, m)), 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32},
                  K.P2({U32.and(Wo.High(_, Cd.Ptr.flags(d, u, m)), 4294967231) == Wo.High(_, Cd.Ptr.flags(d, False{}, m)) : U32},
                       K.P2({U32.or(Wo.High(_, Cd.Ptr.flags(d, u, m)), 64) == Wo.High(_, Cd.Ptr.flags(d, True{}, m)) : U32},
                            {U32.add(U32.and(Wo.High(_, Cd.Ptr.flags(d, u, m)), 4294967231), 64) == Wo.High(_, Cd.Ptr.flags(d, True{}, m)) : U32}))))
      high.bit6.props(x0, Cd.Ptr.flags(d, u, m), Cd.Ptr.flags(d, False{}, m), Cd.Ptr.flags(d, True{}, m), u, hk25,
        ptr.flags.fits7(d, u, m, hlt16), ptr.flags.fits7(d, False{}, m, hlt16), ptr.flags.fits7(d, True{}, m, hlt16), flags.bit6.eq(d, u, m, hlt16))
    case Nt.Cell.pair{+q}:
      high.bit6.props(Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n), Cd.Ptr.flags(d, False{}, 2n), Cd.Ptr.flags(d, True{}, 2n), u, kind.pair.fits25(q),
        ptr.flags.fits7(d, u, 2n, {==}), ptr.flags.fits7(d, False{}, 2n, {==}), ptr.flags.fits7(d, True{}, 2n, {==}), flags.bit6.eq(d, u, 2n, {==}))
    case Nt.Cell.con{}:
      high.bit6.props(Wo.Kind.con(), Cd.Ptr.flags(d, u, 2n), Cd.Ptr.flags(d, False{}, 2n), Cd.Ptr.flags(d, True{}, 2n), u, {==},
        ptr.flags.fits7(d, u, 2n, {==}), ptr.flags.fits7(d, False{}, 2n, {==}), ptr.flags.fits7(d, True{}, 2n, {==}), flags.bit6.eq(d, u, 2n, {==}))
    case Nt.Cell.fun{}:
      high.bit6.props(Wo.Kind.fun(), Cd.Ptr.flags(d, u, 0n), Cd.Ptr.flags(d, False{}, 0n), Cd.Ptr.flags(d, True{}, 0n), u, {==},
        ptr.flags.fits7(d, u, 0n, {==}), ptr.flags.fits7(d, False{}, 0n, {==}), ptr.flags.fits7(d, True{}, 0n, {==}), flags.bit6.eq(d, u, 0n, {==}))
    case Nt.Cell.exp{}:
      high.bit6.props(Wo.Kind.exp(), Cd.Ptr.flags(d, u, 0n), Cd.Ptr.flags(d, False{}, 0n), Cd.Ptr.flags(d, True{}, 0n), u, {==},
        ptr.flags.fits7(d, u, 0n, {==}), ptr.flags.fits7(d, False{}, 0n, {==}), ptr.flags.fits7(d, True{}, 0n, {==}), flags.bit6.eq(d, u, 0n, {==}))
    case Nt.Cell.frame{}:
      high.bit6.props(Wo.Kind.frame(), Cd.Ptr.flags(d, u, 0n), Cd.Ptr.flags(d, False{}, 0n), Cd.Ptr.flags(d, True{}, 0n), u, {==},
        ptr.flags.fits7(d, u, 0n, {==}), ptr.flags.fits7(d, False{}, 0n, {==}), ptr.flags.fits7(d, True{}, 0n, {==}), flags.bit6.eq(d, u, 0n, {==}))

def value.bit6.of(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, w: Nt.Wd, +lo: U32, +hi: U32,
  +hv: {Nt.Wd.is_value(w) == True{} : Bool},
  +ir: Re.Is(Re.Nums{ps, ls}, w, lo, hi)) ->
  K.P2({U32.and(hi, 64) == Bool.pick(U32, Nt.Wd.u(w), 64, 0) : U32},
       K.P2({U32.or(hi, 4294967231) == Bool.pick(U32, Nt.Wd.u(w), 4294967295, 4294967231) : U32},
            Re.Is(Re.Nums{ps, ls}, Nt.Wd.with_u(w, False{}), lo, U32.and(hi, 4294967231)))):
  match w:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
      +ef = whole.fit(Re.Nums{ps, ls}, Nt.Wd.ptr{t, d, a, u}, lo, hi, ir)
      +hd = whole.sound(Re.Nums{ps, ls}, Nt.Wd.ptr{t, d, a, u}, lo, hi, ir)
      +el = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.ptr{t, d, a, u}, lo, hi, ir)
      +eh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.ptr{t, d, a, u}, lo, hi, ir)
      +p = ptr.bit6.props(ps, ls, t, d, u, hd)
      +h1 = K.p2.fst({U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 64) == Bool.pick(U32, u, 64, 0) : U32},
        K.P2({U32.or(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32},
             K.P2({U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, False{})) : U32},
                  K.P2({U32.or(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32},
                       {U32.add(U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32}))), p)
      +p2 = K.p2.snd({U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 64) == Bool.pick(U32, u, 64, 0) : U32},
        K.P2({U32.or(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32},
             K.P2({U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, False{})) : U32},
                  K.P2({U32.or(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32},
                       {U32.add(U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32}))), p)
      +h2 = K.p2.fst({U32.or(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32},
        K.P2({U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, False{})) : U32},
             K.P2({U32.or(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32},
                  {U32.add(U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32})), p2)
      +p3 = K.p2.snd({U32.or(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32},
        K.P2({U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, False{})) : U32},
             K.P2({U32.or(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32},
                  {U32.add(U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32})), p2)
      +h3 = K.p2.fst({U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, False{})) : U32},
        K.P2({U32.or(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32},
             {U32.add(U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32}), p3)
      +hf8 = K.p2.fst({Nt.Nat.fits8(a) == True{} : Bool}, {Nt.Wd.ptr{t, d, a, u} == Nt.Wd.ptr{t, d, a, u} : Nt.Wd},
        Ob.fit.ok(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, u}, Nt.Wd.ptr{t, d, a, u}, ef))
      +ef0 : {Nt.Wd.fit(Nt.Wd.ptr{t, d, a, False{}}) == Some{Nt.Wd.ptr{t, d, a, False{}}} : Maybe<&2, Nt.Wd>} =
        (%Equal.sym(Bool, Nt.Nat.fits8(a), True{}, hf8) : {Nt.Op.fit(_, Nt.Wd.ptr{t, d, a, False{}}) == Some{Nt.Wd.ptr{t, d, a, False{}}} : Maybe<&2, Nt.Wd>}; {==})
      ((%Equal.sym(U32, hi, Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), eh) : {U32.and(_, 64) == Bool.pick(U32, u, 64, 0) : U32}; h1),
       ((%Equal.sym(U32, hi, Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), eh) : {U32.or(_, 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32}; h2),
        ((ef0, hd), (el, (%Equal.sym(U32, hi, Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), eh) : {U32.and(_, 4294967231) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, False{})) : U32}; h3)))))
    case Nt.Wd.arr{+a, +s, +k, +u}:
      +hlt = Oa.arr.fits.lt(Re.Nums{ps, ls}, a, s, k, u, lo, hi, ir)
      +c = U.U(Nt.Flat.code(s, k))
      +k25 = U32.or(16777216, c)
      +p = high.bit6.props(k25, Bool.pick(U32, u, 80, 16), 16, 80, u, Oa.or.bit24.fits25(c, hlt), Oa.flags.u.fits7(u), {==}, {==}, arr.bit6.eq(u))
      +h1 = K.p2.fst({U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 64) == Bool.pick(U32, u, 64, 0) : U32},
        K.P2({U32.or(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32},
             K.P2({U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231) == Wo.High(k25, 16) : U32},
                  K.P2({U32.or(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 64) == Wo.High(k25, 80) : U32},
                       {U32.add(U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231), 64) == Wo.High(k25, 80) : U32}))), p)
      +p2 = K.p2.snd({U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 64) == Bool.pick(U32, u, 64, 0) : U32},
        K.P2({U32.or(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32},
             K.P2({U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231) == Wo.High(k25, 16) : U32},
                  K.P2({U32.or(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 64) == Wo.High(k25, 80) : U32},
                       {U32.add(U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231), 64) == Wo.High(k25, 80) : U32}))), p)
      +h2 = K.p2.fst({U32.or(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32},
        K.P2({U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231) == Wo.High(k25, 16) : U32},
             K.P2({U32.or(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 64) == Wo.High(k25, 80) : U32},
                  {U32.add(U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231), 64) == Wo.High(k25, 80) : U32})), p2)
      +p3 = K.p2.snd({U32.or(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32},
        K.P2({U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231) == Wo.High(k25, 16) : U32},
             K.P2({U32.or(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 64) == Wo.High(k25, 80) : U32},
                  {U32.add(U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231), 64) == Wo.High(k25, 80) : U32})), p2)
      +h3 = K.p2.fst({U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231) == Wo.High(k25, 16) : U32},
        K.P2({U32.or(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 64) == Wo.High(k25, 80) : U32},
             {U32.add(U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231), 64) == Wo.High(k25, 80) : U32}), p3)
      +ef = whole.fit(Re.Nums{ps, ls}, Nt.Wd.arr{a, s, k, u}, lo, hi, ir)
      +el = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.arr{a, s, k, u}, lo, hi, ir)
      +eh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.arr{a, s, k, u}, lo, hi, ir)
      +hf = K.p2.fst({Nt.Nat.fits8(a) && Nt.Flat.fits(s, k) == True{} : Bool}, {Nt.Wd.arr{a, s, k, u} == Nt.Wd.arr{a, s, k, u} : Nt.Wd},
        Ob.fit.ok(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{a, s, k, u}, ef))
      +ef0 : {Nt.Wd.fit(Nt.Wd.arr{a, s, k, False{}}) == Some{Nt.Wd.arr{a, s, k, False{}}} : Maybe<&2, Nt.Wd>} =
        (%Equal.sym(Bool, Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), True{}, hf) : {Nt.Op.fit(_, Nt.Wd.arr{a, s, k, False{}}) == Some{Nt.Wd.arr{a, s, k, False{}}} : Maybe<&2, Nt.Wd>}; {==})
      ((%Equal.sym(U32, hi, Wo.High(k25, Bool.pick(U32, u, 80, 16)), eh) : {U32.and(_, 64) == Bool.pick(U32, u, 64, 0) : U32}; h1),
       ((%Equal.sym(U32, hi, Wo.High(k25, Bool.pick(U32, u, 80, 16)), eh) : {U32.or(_, 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32}; h2),
        ((ef0, Unit{}), (el, (%Equal.sym(U32, hi, Wo.High(k25, Bool.pick(U32, u, 80, 16)), eh) : {U32.and(_, 4294967231) == Wo.High(k25, 16) : U32}; h3)))))
    case Nt.Wd.ctor{+k}:
      +ef = whole.fit(Re.Nums{ps, ls}, Nt.Wd.ctor{k}, lo, hi, ir)
      +lab = whole.sound(Re.Nums{ps, ls}, Nt.Wd.ctor{k}, lo, hi, ir)
      +el = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.ctor{k}, lo, hi, ir)
      +eh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.ctor{k}, lo, hi, ir)
      +x0 = lab.x0(ps, ls, k, lab)
      +efound = lab.found(ps, ls, k, lab)
      +eh2 = Equal.trans(U32, hi, Wo.High(Lk.Found(Nm.Trie.get(U32, k, ls)), 16), Wo.High(x0, 16), eh,
        Equal.cong(U32, U32, v => Wo.High(v, 16), Lk.Found(Nm.Trie.get(U32, k, ls)), x0, efound))
      +p = plain.bit6.props(x0, 16, lab.fits25(ps, ls, k, lab), {==}, {==}, {==}, {==})
      +h1 = K.p2.fst({U32.and(Wo.High(x0, 16), 64) == 0 : U32}, K.P2({U32.or(Wo.High(x0, 16), 4294967231) == 4294967231 : U32}, {U32.and(Wo.High(x0, 16), 4294967231) == Wo.High(x0, 16) : U32}), p)
      +p2 = K.p2.snd({U32.and(Wo.High(x0, 16), 64) == 0 : U32}, K.P2({U32.or(Wo.High(x0, 16), 4294967231) == 4294967231 : U32}, {U32.and(Wo.High(x0, 16), 4294967231) == Wo.High(x0, 16) : U32}), p)
      +h2 = K.p2.fst({U32.or(Wo.High(x0, 16), 4294967231) == 4294967231 : U32}, {U32.and(Wo.High(x0, 16), 4294967231) == Wo.High(x0, 16) : U32}, p2)
      +h3 = K.p2.snd({U32.or(Wo.High(x0, 16), 4294967231) == 4294967231 : U32}, {U32.and(Wo.High(x0, 16), 4294967231) == Wo.High(x0, 16) : U32}, p2)
      ((%Equal.sym(U32, hi, Wo.High(x0, 16), eh2) : {U32.and(_, 64) == 0 : U32}; h1),
       ((%Equal.sym(U32, hi, Wo.High(x0, 16), eh2) : {U32.or(_, 4294967231) == 4294967231 : U32}; h2),
        ((ef, lab), (el, Equal.trans(U32, U32.and(hi, 4294967231), Wo.High(x0, 16), Wo.High(Lk.Found(Nm.Trie.get(U32, k, ls)), 16),
          (%Equal.sym(U32, hi, Wo.High(x0, 16), eh2) : {U32.and(_, 4294967231) == Wo.High(x0, 16) : U32}; h3),
          Equal.cong(U32, U32, v => Wo.High(v, 16), x0, Lk.Found(Nm.Trie.get(U32, k, ls)), Equal.sym(U32, Lk.Found(Nm.Trie.get(U32, k, ls)), x0, efound)))))))
    case Nt.Wd.odd{+k}:
      +ef = whole.fit(Re.Nums{ps, ls}, Nt.Wd.odd{k}, lo, hi, ir)
      +lab = whole.sound(Re.Nums{ps, ls}, Nt.Wd.odd{k}, lo, hi, ir)
      +el = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.odd{k}, lo, hi, ir)
      +eh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.odd{k}, lo, hi, ir)
      +x0 = lab.x0(ps, ls, k, lab)
      +efound = lab.found(ps, ls, k, lab)
      +eh2 = Equal.trans(U32, hi, Wo.High(Lk.Found(Nm.Trie.get(U32, k, ls)), 0), Wo.High(x0, 0), eh,
        Equal.cong(U32, U32, v => Wo.High(v, 0), Lk.Found(Nm.Trie.get(U32, k, ls)), x0, efound))
      +p = plain.bit6.props(x0, 0, lab.fits25(ps, ls, k, lab), {==}, {==}, {==}, {==})
      +h1 = K.p2.fst({U32.and(Wo.High(x0, 0), 64) == 0 : U32}, K.P2({U32.or(Wo.High(x0, 0), 4294967231) == 4294967231 : U32}, {U32.and(Wo.High(x0, 0), 4294967231) == Wo.High(x0, 0) : U32}), p)
      +p2 = K.p2.snd({U32.and(Wo.High(x0, 0), 64) == 0 : U32}, K.P2({U32.or(Wo.High(x0, 0), 4294967231) == 4294967231 : U32}, {U32.and(Wo.High(x0, 0), 4294967231) == Wo.High(x0, 0) : U32}), p)
      +h2 = K.p2.fst({U32.or(Wo.High(x0, 0), 4294967231) == 4294967231 : U32}, {U32.and(Wo.High(x0, 0), 4294967231) == Wo.High(x0, 0) : U32}, p2)
      +h3 = K.p2.snd({U32.or(Wo.High(x0, 0), 4294967231) == 4294967231 : U32}, {U32.and(Wo.High(x0, 0), 4294967231) == Wo.High(x0, 0) : U32}, p2)
      ((%Equal.sym(U32, hi, Wo.High(x0, 0), eh2) : {U32.and(_, 64) == 0 : U32}; h1),
       ((%Equal.sym(U32, hi, Wo.High(x0, 0), eh2) : {U32.or(_, 4294967231) == 4294967231 : U32}; h2),
        ((ef, lab), (el, Equal.trans(U32, U32.and(hi, 4294967231), Wo.High(x0, 0), Wo.High(Lk.Found(Nm.Trie.get(U32, k, ls)), 0),
          (%Equal.sym(U32, hi, Wo.High(x0, 0), eh2) : {U32.and(_, 4294967231) == Wo.High(x0, 0) : U32}; h3),
          Equal.cong(U32, U32, v => Wo.High(v, 0), x0, Lk.Found(Nm.Trie.get(U32, k, ls)), Equal.sym(U32, Lk.Found(Nm.Trie.get(U32, k, ls)), x0, efound)))))))
    case Nt.Wd.lab{+k}:
      +ef = whole.fit(Re.Nums{ps, ls}, Nt.Wd.lab{k}, lo, hi, ir)
      +lab = whole.sound(Re.Nums{ps, ls}, Nt.Wd.lab{k}, lo, hi, ir)
      +el = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.lab{k}, lo, hi, ir)
      +eh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.lab{k}, lo, hi, ir)
      ((%Equal.sym(U32, hi, Wo.High(Wo.Kind.lab(), 16), eh) : {U32.and(_, 64) == 0 : U32}; {==}),
       ((%Equal.sym(U32, hi, Wo.High(Wo.Kind.lab(), 16), eh) : {U32.or(_, 4294967231) == 4294967231 : U32}; {==}),
        ((ef, lab), (el, (%Equal.sym(U32, hi, Wo.High(Wo.Kind.lab(), 16), eh) : {U32.and(_, 4294967231) == Wo.High(Wo.Kind.lab(), 16) : U32}; {==})))))
    case Nt.Wd.rfl{}:
      +ef = whole.fit(Re.Nums{ps, ls}, Nt.Wd.rfl{}, lo, hi, ir)
      +el = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.rfl{}, lo, hi, ir)
      +eh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.rfl{}, lo, hi, ir)
      ((%Equal.sym(U32, hi, Wo.High(Wo.Kind.rfl(), 16), eh) : {U32.and(_, 64) == 0 : U32}; {==}),
       ((%Equal.sym(U32, hi, Wo.High(Wo.Kind.rfl(), 16), eh) : {U32.or(_, 4294967231) == 4294967231 : U32}; {==}),
        ((ef, Unit{}), (el, (%Equal.sym(U32, hi, Wo.High(Wo.Kind.rfl(), 16), eh) : {U32.and(_, 4294967231) == Wo.High(Wo.Kind.rfl(), 16) : U32}; {==})))))
    case Nt.Wd.opq{}:
      +ef = whole.fit(Re.Nums{ps, ls}, Nt.Wd.opq{}, lo, hi, ir)
      +el = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.opq{}, lo, hi, ir)
      +eh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.opq{}, lo, hi, ir)
      ((%Equal.sym(U32, hi, Wo.High(Wo.Kind.opq(), 0), eh) : {U32.and(_, 64) == 0 : U32}; {==}),
       ((%Equal.sym(U32, hi, Wo.High(Wo.Kind.opq(), 0), eh) : {U32.or(_, 4294967231) == 4294967231 : U32}; {==}),
        ((ef, Unit{}), (el, (%Equal.sym(U32, hi, Wo.High(Wo.Kind.opq(), 0), eh) : {U32.and(_, 4294967231) == Wo.High(Wo.Kind.opq(), 0) : U32}; {==})))))
    case Nt.Wd.nil{}:
      +ef = whole.fit(Re.Nums{ps, ls}, Nt.Wd.nil{}, lo, hi, ir)
      +el = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.nil{}, lo, hi, ir)
      +eh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.nil{}, lo, hi, ir)
      ((%Equal.sym(U32, hi, Wo.High(Wo.Kind.nil(), 0), eh) : {U32.and(_, 64) == 0 : U32}; {==}),
       ((%Equal.sym(U32, hi, Wo.High(Wo.Kind.nil(), 0), eh) : {U32.or(_, 4294967231) == 4294967231 : U32}; {==}),
        ((ef, Unit{}), (el, (%Equal.sym(U32, hi, Wo.High(Wo.Kind.nil(), 0), eh) : {U32.and(_, 4294967231) == Wo.High(Wo.Kind.nil(), 0) : U32}; {==})))))
    case Nt.Wd.nat{+a}:
      +ef = whole.fit(Re.Nums{ps, ls}, Nt.Wd.nat{a}, lo, hi, ir)
      +el = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{a}, lo, hi, ir)
      +eh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.nat{a}, lo, hi, ir)
      ((%Equal.sym(U32, hi, Wo.High(Wo.Kind.nat(), 16), eh) : {U32.and(_, 64) == 0 : U32}; {==}),
       ((%Equal.sym(U32, hi, Wo.High(Wo.Kind.nat(), 16), eh) : {U32.or(_, 4294967231) == 4294967231 : U32}; {==}),
        ((ef, Unit{}), (el, (%Equal.sym(U32, hi, Wo.High(Wo.Kind.nat(), 16), eh) : {U32.and(_, 4294967231) == Wo.High(Wo.Kind.nat(), 16) : U32}; {==})))))
    case Nt.Wd.word{+c, +w0}:
      +hle = Ob.word.le.of(Re.Nums{ps, ls}, c, w0, lo, hi, ir)
      +ef = whole.fit(Re.Nums{ps, ls}, Nt.Wd.word{c, w0}, lo, hi, ir)
      +el = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.word{c, w0}, lo, hi, ir)
      +eh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.word{c, w0}, lo, hi, ir)
      +p = plain.bit6.props(Wo.Kind.word(c), 16, kind.word.fits25(c, hle), {==}, {==}, {==}, {==})
      +h1 = K.p2.fst({U32.and(Wo.High(Wo.Kind.word(c), 16), 64) == 0 : U32}, K.P2({U32.or(Wo.High(Wo.Kind.word(c), 16), 4294967231) == 4294967231 : U32}, {U32.and(Wo.High(Wo.Kind.word(c), 16), 4294967231) == Wo.High(Wo.Kind.word(c), 16) : U32}), p)
      +p2 = K.p2.snd({U32.and(Wo.High(Wo.Kind.word(c), 16), 64) == 0 : U32}, K.P2({U32.or(Wo.High(Wo.Kind.word(c), 16), 4294967231) == 4294967231 : U32}, {U32.and(Wo.High(Wo.Kind.word(c), 16), 4294967231) == Wo.High(Wo.Kind.word(c), 16) : U32}), p)
      +h2 = K.p2.fst({U32.or(Wo.High(Wo.Kind.word(c), 16), 4294967231) == 4294967231 : U32}, {U32.and(Wo.High(Wo.Kind.word(c), 16), 4294967231) == Wo.High(Wo.Kind.word(c), 16) : U32}, p2)
      +h3 = K.p2.snd({U32.or(Wo.High(Wo.Kind.word(c), 16), 4294967231) == 4294967231 : U32}, {U32.and(Wo.High(Wo.Kind.word(c), 16), 4294967231) == Wo.High(Wo.Kind.word(c), 16) : U32}, p2)
      ((%Equal.sym(U32, hi, Wo.High(Wo.Kind.word(c), 16), eh) : {U32.and(_, 64) == 0 : U32}; h1),
       ((%Equal.sym(U32, hi, Wo.High(Wo.Kind.word(c), 16), eh) : {U32.or(_, 4294967231) == 4294967231 : U32}; h2),
        ((ef, Unit{}), (el, (%Equal.sym(U32, hi, Wo.High(Wo.Kind.word(c), 16), eh) : {U32.and(_, 4294967231) == Wo.High(Wo.Kind.word(c), 16) : U32}; h3)))))
    case Nt.Wd.u32{+w0}:
      +ef = whole.fit(Re.Nums{ps, ls}, Nt.Wd.u32{w0}, lo, hi, ir)
      +el = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.u32{w0}, lo, hi, ir)
      +eh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.u32{w0}, lo, hi, ir)
      ((%Equal.sym(U32, hi, Wo.High(Wo.Kind.u32(), 16), eh) : {U32.and(_, 64) == 0 : U32}; {==}),
       ((%Equal.sym(U32, hi, Wo.High(Wo.Kind.u32(), 16), eh) : {U32.or(_, 4294967231) == 4294967231 : U32}; {==}),
        ((ef, Unit{}), (el, (%Equal.sym(U32, hi, Wo.High(Wo.Kind.u32(), 16), eh) : {U32.and(_, 4294967231) == Wo.High(Wo.Kind.u32(), 16) : U32}; {==})))))
    case Nt.Wd.fun{+f}:
      +ef = whole.fit(Re.Nums{ps, ls}, Nt.Wd.fun{f}, lo, hi, ir)
      +pl = whole.sound(Re.Nums{ps, ls}, Nt.Wd.fun{f}, lo, hi, ir)
      +el = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.fun{f}, lo, hi, ir)
      +eh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.fun{f}, lo, hi, ir)
      ((%Equal.sym(U32, hi, Wo.High(Wo.Kind.fun(), 0), eh) : {U32.and(_, 64) == 0 : U32}; {==}),
       ((%Equal.sym(U32, hi, Wo.High(Wo.Kind.fun(), 0), eh) : {U32.or(_, 4294967231) == 4294967231 : U32}; {==}),
        ((ef, pl), (el, (%Equal.sym(U32, hi, Wo.High(Wo.Kind.fun(), 0), eh) : {U32.and(_, 4294967231) == Wo.High(Wo.Kind.fun(), 0) : U32}; {==})))))
    case Nt.Wd.exp{+f}:
      +ef = whole.fit(Re.Nums{ps, ls}, Nt.Wd.exp{f}, lo, hi, ir)
      +pl = whole.sound(Re.Nums{ps, ls}, Nt.Wd.exp{f}, lo, hi, ir)
      +el = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.exp{f}, lo, hi, ir)
      +eh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.exp{f}, lo, hi, ir)
      ((%Equal.sym(U32, hi, Wo.High(Wo.Kind.exp(), 0), eh) : {U32.and(_, 64) == 0 : U32}; {==}),
       ((%Equal.sym(U32, hi, Wo.High(Wo.Kind.exp(), 0), eh) : {U32.or(_, 4294967231) == 4294967231 : U32}; {==}),
        ((ef, pl), (el, (%Equal.sym(U32, hi, Wo.High(Wo.Kind.exp(), 0), eh) : {U32.and(_, 4294967231) == Wo.High(Wo.Kind.exp(), 0) : U32}; {==})))))
    case Nt.Wd.none{}:
      K.ff(K.P2({U32.and(hi, 64) == 0 : U32}, K.P2({U32.or(hi, 4294967231) == 4294967231 : U32}, Re.Is(Re.Nums{ps, ls}, Nt.Wd.none{}, lo, U32.and(hi, 4294967231)))), hv)
    case Nt.Wd.hdr{m, f}:
      K.ff(K.P2({U32.and(hi, 64) == 0 : U32}, K.P2({U32.or(hi, 4294967231) == 4294967231 : U32}, Re.Is(Re.Nums{ps, ls}, Nt.Wd.hdr{m, f}, lo, U32.and(hi, 4294967231)))), hv)
    case Nt.Wd.fwd{a}:
      K.ff(K.P2({U32.and(hi, 64) == 0 : U32}, K.P2({U32.or(hi, 4294967231) == 4294967231 : U32}, Re.Is(Re.Nums{ps, ls}, Nt.Wd.fwd{a}, lo, U32.and(hi, 4294967231)))), hv)
    case Nt.Wd.adr{a}:
      K.ff(K.P2({U32.and(hi, 64) == 0 : U32}, K.P2({U32.or(hi, 4294967231) == 4294967231 : U32}, Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{a}, lo, U32.and(hi, 4294967231)))), hv)
    case Nt.Wd.num{m}:
      K.ff(K.P2({U32.and(hi, 64) == 0 : U32}, K.P2({U32.or(hi, 4294967231) == 4294967231 : U32}, Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{m}, lo, U32.and(hi, 4294967231)))), hv)
    case Nt.Wd.slot{a, m}:
      K.ff(K.P2({U32.and(hi, 64) == 0 : U32}, K.P2({U32.or(hi, 4294967231) == 4294967231 : U32}, Re.Is(Re.Nums{ps, ls}, Nt.Wd.slot{a, m}, lo, U32.and(hi, 4294967231)))), hv)
    case Nt.Wd.raw{bs}:
      K.ff(K.P2({U32.and(hi, 64) == 0 : U32}, K.P2({U32.or(hi, 4294967231) == 4294967231 : U32}, Re.Is(Re.Nums{ps, ls}, Nt.Wd.raw{bs}, lo, U32.and(hi, 4294967231)))), hv)
    case Nt.Wd.flat{ws, p}:
      K.ff(K.P2({U32.and(hi, 64) == 0 : U32}, K.P2({U32.or(hi, 4294967231) == 4294967231 : U32}, Re.Is(Re.Nums{ps, ls}, Nt.Wd.flat{ws, p}, lo, U32.and(hi, 4294967231)))), hv)

def room.bit6.set(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, w: Nt.Wd, +lo: U32, +hi: U32,
  +hr: {Nt.Wd.has_room(w) == True{} : Bool},
  +ir: Re.Is(Re.Nums{ps, ls}, w, lo, hi)) ->
  K.P2(Re.Is(Re.Nums{ps, ls}, Nt.Wd.with_u(w, True{}), lo, U32.or(hi, 64)),
       Re.Is(Re.Nums{ps, ls}, Nt.Wd.with_u(w, True{}), lo, U32.add(U32.and(hi, 4294967231), 64))):
  match w:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
      +ef = whole.fit(Re.Nums{ps, ls}, Nt.Wd.ptr{t, d, a, u}, lo, hi, ir)
      +hd = whole.sound(Re.Nums{ps, ls}, Nt.Wd.ptr{t, d, a, u}, lo, hi, ir)
      +el = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.ptr{t, d, a, u}, lo, hi, ir)
      +eh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.ptr{t, d, a, u}, lo, hi, ir)
      +p = ptr.bit6.props(ps, ls, t, d, u, hd)
      +p2 = K.p2.snd({U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 64) == Bool.pick(U32, u, 64, 0) : U32},
        K.P2({U32.or(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32},
             K.P2({U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, False{})) : U32},
                  K.P2({U32.or(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32},
                       {U32.add(U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32}))), p)
      +p3 = K.p2.snd({U32.or(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32},
        K.P2({U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, False{})) : U32},
             K.P2({U32.or(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32},
                  {U32.add(U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32})), p2)
      +p4 = K.p2.snd({U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, False{})) : U32},
        K.P2({U32.or(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32},
             {U32.add(U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32}), p3)
      +h4 = K.p2.fst({U32.or(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32},
        {U32.add(U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32}, p4)
      +h5 = K.p2.snd({U32.or(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32},
        {U32.add(U32.and(Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), 4294967231), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32}, p4)
      +hf8 = K.p2.fst({Nt.Nat.fits8(a) == True{} : Bool}, {Nt.Wd.ptr{t, d, a, u} == Nt.Wd.ptr{t, d, a, u} : Nt.Wd},
        Ob.fit.ok(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, u}, Nt.Wd.ptr{t, d, a, u}, ef))
      +ef1 : {Nt.Wd.fit(Nt.Wd.ptr{t, d, a, True{}}) == Some{Nt.Wd.ptr{t, d, a, True{}}} : Maybe<&2, Nt.Wd>} =
        (%Equal.sym(Bool, Nt.Nat.fits8(a), True{}, hf8) : {Nt.Op.fit(_, Nt.Wd.ptr{t, d, a, True{}}) == Some{Nt.Wd.ptr{t, d, a, True{}}} : Maybe<&2, Nt.Wd>}; {==})
      (((ef1, hd), (el, (%Equal.sym(U32, hi, Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), eh) : {U32.or(_, 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32}; h4))),
       ((ef1, hd), (el, (%Equal.sym(U32, hi, Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), eh) : {U32.add(U32.and(_, 4294967231), 64) == Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, True{})) : U32}; h5))))
    case Nt.Wd.arr{+a, +s, +k, +u}:
      +hlt = Oa.arr.fits.lt(Re.Nums{ps, ls}, a, s, k, u, lo, hi, ir)
      +c = U.U(Nt.Flat.code(s, k))
      +k25 = U32.or(16777216, c)
      +p = high.bit6.props(k25, Bool.pick(U32, u, 80, 16), 16, 80, u, Oa.or.bit24.fits25(c, hlt), Oa.flags.u.fits7(u), {==}, {==}, arr.bit6.eq(u))
      +p2 = K.p2.snd({U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 64) == Bool.pick(U32, u, 64, 0) : U32},
        K.P2({U32.or(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32},
             K.P2({U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231) == Wo.High(k25, 16) : U32},
                  K.P2({U32.or(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 64) == Wo.High(k25, 80) : U32},
                       {U32.add(U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231), 64) == Wo.High(k25, 80) : U32}))), p)
      +p3 = K.p2.snd({U32.or(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231) == Bool.pick(U32, u, 4294967295, 4294967231) : U32},
        K.P2({U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231) == Wo.High(k25, 16) : U32},
             K.P2({U32.or(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 64) == Wo.High(k25, 80) : U32},
                  {U32.add(U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231), 64) == Wo.High(k25, 80) : U32})), p2)
      +p4 = K.p2.snd({U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231) == Wo.High(k25, 16) : U32},
        K.P2({U32.or(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 64) == Wo.High(k25, 80) : U32},
             {U32.add(U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231), 64) == Wo.High(k25, 80) : U32}), p3)
      +h4 = K.p2.fst({U32.or(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 64) == Wo.High(k25, 80) : U32},
        {U32.add(U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231), 64) == Wo.High(k25, 80) : U32}, p4)
      +h5 = K.p2.snd({U32.or(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 64) == Wo.High(k25, 80) : U32},
        {U32.add(U32.and(Wo.High(k25, Bool.pick(U32, u, 80, 16)), 4294967231), 64) == Wo.High(k25, 80) : U32}, p4)
      +ef = whole.fit(Re.Nums{ps, ls}, Nt.Wd.arr{a, s, k, u}, lo, hi, ir)
      +el = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.arr{a, s, k, u}, lo, hi, ir)
      +eh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.arr{a, s, k, u}, lo, hi, ir)
      +hf = K.p2.fst({Nt.Nat.fits8(a) && Nt.Flat.fits(s, k) == True{} : Bool}, {Nt.Wd.arr{a, s, k, u} == Nt.Wd.arr{a, s, k, u} : Nt.Wd},
        Ob.fit.ok(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{a, s, k, u}, ef))
      +ef1 : {Nt.Wd.fit(Nt.Wd.arr{a, s, k, True{}}) == Some{Nt.Wd.arr{a, s, k, True{}}} : Maybe<&2, Nt.Wd>} =
        (%Equal.sym(Bool, Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), True{}, hf) : {Nt.Op.fit(_, Nt.Wd.arr{a, s, k, True{}}) == Some{Nt.Wd.arr{a, s, k, True{}}} : Maybe<&2, Nt.Wd>}; {==})
      (((ef1, Unit{}), (el, (%Equal.sym(U32, hi, Wo.High(k25, Bool.pick(U32, u, 80, 16)), eh) : {U32.or(_, 64) == Wo.High(k25, 80) : U32}; h4))),
       ((ef1, Unit{}), (el, (%Equal.sym(U32, hi, Wo.High(k25, Bool.pick(U32, u, 80, 16)), eh) : {U32.add(U32.and(_, 4294967231), 64) == Wo.High(k25, 80) : U32}; h5))))
    case Nt.Wd.ctor{k}: K.ff(K.P2(Re.Is(Re.Nums{ps, ls}, Nt.Wd.ctor{k}, lo, U32.or(hi, 64)), Re.Is(Re.Nums{ps, ls}, Nt.Wd.ctor{k}, lo, U32.add(U32.and(hi, 4294967231), 64))), hr)
    case Nt.Wd.odd{k}: K.ff(K.P2(Re.Is(Re.Nums{ps, ls}, Nt.Wd.odd{k}, lo, U32.or(hi, 64)), Re.Is(Re.Nums{ps, ls}, Nt.Wd.odd{k}, lo, U32.add(U32.and(hi, 4294967231), 64))), hr)
    case Nt.Wd.lab{k}: K.ff(K.P2(Re.Is(Re.Nums{ps, ls}, Nt.Wd.lab{k}, lo, U32.or(hi, 64)), Re.Is(Re.Nums{ps, ls}, Nt.Wd.lab{k}, lo, U32.add(U32.and(hi, 4294967231), 64))), hr)
    case Nt.Wd.rfl{}: K.ff(K.P2(Re.Is(Re.Nums{ps, ls}, Nt.Wd.rfl{}, lo, U32.or(hi, 64)), Re.Is(Re.Nums{ps, ls}, Nt.Wd.rfl{}, lo, U32.add(U32.and(hi, 4294967231), 64))), hr)
    case Nt.Wd.opq{}: K.ff(K.P2(Re.Is(Re.Nums{ps, ls}, Nt.Wd.opq{}, lo, U32.or(hi, 64)), Re.Is(Re.Nums{ps, ls}, Nt.Wd.opq{}, lo, U32.add(U32.and(hi, 4294967231), 64))), hr)
    case Nt.Wd.nil{}: K.ff(K.P2(Re.Is(Re.Nums{ps, ls}, Nt.Wd.nil{}, lo, U32.or(hi, 64)), Re.Is(Re.Nums{ps, ls}, Nt.Wd.nil{}, lo, U32.add(U32.and(hi, 4294967231), 64))), hr)
    case Nt.Wd.nat{a}: K.ff(K.P2(Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat{a}, lo, U32.or(hi, 64)), Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat{a}, lo, U32.add(U32.and(hi, 4294967231), 64))), hr)
    case Nt.Wd.word{c, w0}: K.ff(K.P2(Re.Is(Re.Nums{ps, ls}, Nt.Wd.word{c, w0}, lo, U32.or(hi, 64)), Re.Is(Re.Nums{ps, ls}, Nt.Wd.word{c, w0}, lo, U32.add(U32.and(hi, 4294967231), 64))), hr)
    case Nt.Wd.u32{w0}: K.ff(K.P2(Re.Is(Re.Nums{ps, ls}, Nt.Wd.u32{w0}, lo, U32.or(hi, 64)), Re.Is(Re.Nums{ps, ls}, Nt.Wd.u32{w0}, lo, U32.add(U32.and(hi, 4294967231), 64))), hr)
    case Nt.Wd.fun{f}: K.ff(K.P2(Re.Is(Re.Nums{ps, ls}, Nt.Wd.fun{f}, lo, U32.or(hi, 64)), Re.Is(Re.Nums{ps, ls}, Nt.Wd.fun{f}, lo, U32.add(U32.and(hi, 4294967231), 64))), hr)
    case Nt.Wd.exp{f}: K.ff(K.P2(Re.Is(Re.Nums{ps, ls}, Nt.Wd.exp{f}, lo, U32.or(hi, 64)), Re.Is(Re.Nums{ps, ls}, Nt.Wd.exp{f}, lo, U32.add(U32.and(hi, 4294967231), 64))), hr)
    case Nt.Wd.none{}: K.ff(K.P2(Re.Is(Re.Nums{ps, ls}, Nt.Wd.none{}, lo, U32.or(hi, 64)), Re.Is(Re.Nums{ps, ls}, Nt.Wd.none{}, lo, U32.add(U32.and(hi, 4294967231), 64))), hr)
    case Nt.Wd.hdr{m, f}: K.ff(K.P2(Re.Is(Re.Nums{ps, ls}, Nt.Wd.hdr{m, f}, lo, U32.or(hi, 64)), Re.Is(Re.Nums{ps, ls}, Nt.Wd.hdr{m, f}, lo, U32.add(U32.and(hi, 4294967231), 64))), hr)
    case Nt.Wd.fwd{a}: K.ff(K.P2(Re.Is(Re.Nums{ps, ls}, Nt.Wd.fwd{a}, lo, U32.or(hi, 64)), Re.Is(Re.Nums{ps, ls}, Nt.Wd.fwd{a}, lo, U32.add(U32.and(hi, 4294967231), 64))), hr)
    case Nt.Wd.adr{a}: K.ff(K.P2(Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{a}, lo, U32.or(hi, 64)), Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{a}, lo, U32.add(U32.and(hi, 4294967231), 64))), hr)
    case Nt.Wd.num{m}: K.ff(K.P2(Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{m}, lo, U32.or(hi, 64)), Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{m}, lo, U32.add(U32.and(hi, 4294967231), 64))), hr)
    case Nt.Wd.slot{a, m}: K.ff(K.P2(Re.Is(Re.Nums{ps, ls}, Nt.Wd.slot{a, m}, lo, U32.or(hi, 64)), Re.Is(Re.Nums{ps, ls}, Nt.Wd.slot{a, m}, lo, U32.add(U32.and(hi, 4294967231), 64))), hr)
    case Nt.Wd.raw{bs}: K.ff(K.P2(Re.Is(Re.Nums{ps, ls}, Nt.Wd.raw{bs}, lo, U32.or(hi, 64)), Re.Is(Re.Nums{ps, ls}, Nt.Wd.raw{bs}, lo, U32.add(U32.and(hi, 4294967231), 64))), hr)
    case Nt.Wd.flat{ws, p}: K.ff(K.P2(Re.Is(Re.Nums{ps, ls}, Nt.Wd.flat{ws, p}, lo, U32.or(hi, 64)), Re.Is(Re.Nums{ps, ls}, Nt.Wd.flat{ws, p}, lo, U32.add(U32.and(hi, 4294967231), 64))), hr)

def with_u.self(w: Nt.Wd) -> {Nt.Wd.with_u(w, Nt.Wd.u(w)) == w : Nt.Wd}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}: {==}
    case Nt.Wd.arr{_, _, _, _}: {==}
    case Nt.Wd.ctor{_}: {==}
    case Nt.Wd.odd{_}: {==}
    case Nt.Wd.lab{_}: {==}
    case Nt.Wd.rfl{}: {==}
    case Nt.Wd.opq{}: {==}
    case Nt.Wd.nil{}: {==}
    case Nt.Wd.nat{_}: {==}
    case Nt.Wd.word{_, _}: {==}
    case Nt.Wd.u32{_}: {==}
    case Nt.Wd.fun{_}: {==}
    case Nt.Wd.exp{_}: {==}
    case Nt.Wd.none{}: {==}
    case Nt.Wd.hdr{_, _}: {==}
    case Nt.Wd.fwd{_}: {==}
    case Nt.Wd.adr{_}: {==}
    case Nt.Wd.num{_}: {==}
    case Nt.Wd.slot{_, _}: {==}
    case Nt.Wd.raw{_}: {==}
    case Nt.Wd.flat{_, _}: {==}

def bool.and.t(b: Bool) -> {b && True{} == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def bool.and.f(b: Bool) -> {b && False{} == False{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def bool.or.t(b: Bool) -> {b || True{} == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def bool.or.f(b: Bool) -> {b || False{} == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def o.share(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +wx: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, wx, xl, xh),
  +ec: {Nt.Op.fit(Nt.Wd.is_value(wx), Nt.Wd.with_u(wx, False{})) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.share{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  +hv = K.p2.fst({Nt.Wd.is_value(wx) == True{} : Bool}, {Nt.Wd.with_u(wx, False{}) == r : Nt.Wd},
    Ob.fit.ok(Nt.Wd.is_value(wx), Nt.Wd.with_u(wx, False{}), r, ec))
  +er = K.p2.snd({Nt.Wd.is_value(wx) == True{} : Bool}, {Nt.Wd.with_u(wx, False{}) == r : Nt.Wd},
    Ob.fit.ok(Nt.Wd.is_value(wx), Nt.Wd.with_u(wx, False{}), r, ec))
  +p = value.bit6.of(ps, ls, wx, xl, xh, hv, irx)
  +p2 = K.p2.snd({U32.and(xh, 64) == Bool.pick(U32, Nt.Wd.u(wx), 64, 0) : U32},
    K.P2({U32.or(xh, 4294967231) == Bool.pick(U32, Nt.Wd.u(wx), 4294967295, 4294967231) : U32},
         Re.Is(Re.Nums{ps, ls}, Nt.Wd.with_u(wx, False{}), xl, U32.and(xh, 4294967231))), p)
  +ris0 = K.p2.snd({U32.or(xh, 4294967231) == Bool.pick(U32, Nt.Wd.u(wx), 4294967295, 4294967231) : U32},
    Re.Is(Re.Nums{ps, ls}, Nt.Wd.with_u(wx, False{}), xl, U32.and(xh, 4294967231)), p2)
  +rh = U32.and(xh, 4294967231)
  +ris : Re.Is(Re.Nums{ps, ls}, r, xl, rh) =
    (%er : Re.Is(Re.Nums{ps, ls}, _, xl, rh); ris0)
  turn : Ob.OpTurn(Ma.Op.keep{}, xl, xh, 0, 0, xl, rh) =
    Ob.plain.turn(Ma.Op.keep{}, xl, xh, 0, 0, xl, U32.and(xh, U32.or(0, 4294967231)), ({==}, {==}), +mb => R.keep(xl, xh, 0, 0, mb))
  (Ob.Src.x{}, (Ob.Src.k{0, 0}, (xl, (rh, (({==}, ({==}, ris)), turn)))))

def o.keep.case(uv: Bool, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +wx: Nt.Wd, +wy: Nt.Wd, +r: Nt.Wd,
  +euv: {Nt.Wd.u(wy) == uv : Bool},
  +er: {Nt.Wd.with_u(wx, Nt.Wd.u(wx) && Nt.Wd.u(wy)) == r : Nt.Wd},
  +ey: {U32.or(yh, 4294967231) == Bool.pick(U32, Nt.Wd.u(wy), 4294967295, 4294967231) : U32},
  irx: Re.Is(Re.Nums{ps, ls}, wx, xl, xh),
  iclear: Re.Is(Re.Nums{ps, ls}, Nt.Wd.with_u(wx, False{}), xl, U32.and(xh, 4294967231))) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.keep{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match uv:
    case True{}:
      +ey1 : {U32.or(yh, 4294967231) == 4294967295 : U32} =
        (%euv : {U32.or(yh, 4294967231) == Bool.pick(U32, _, 4294967295, 4294967231) : U32}; ey)
      +er1 : {wx == r : Nt.Wd} =
        (%with_u.self(wx) : {_ == r : Nt.Wd};
         %bool.and.t(Nt.Wd.u(wx)) : {Nt.Wd.with_u(wx, _) == r : Nt.Wd};
         %euv : {Nt.Wd.with_u(wx, Nt.Wd.u(wx) && _) == r : Nt.Wd}; er)
      +ris : Re.Is(Re.Nums{ps, ls}, r, xl, xh) = (%er1 : Re.Is(Re.Nums{ps, ls}, _, xl, xh); irx)
      +erh : {U32.and(xh, U32.or(yh, 4294967231)) == xh : U32} =
        (%Equal.sym(U32, U32.or(yh, 4294967231), 4294967295, ey1) : {U32.and(xh, _) == xh : U32}; H.u32.and.ones(xh))
      turn : Ob.OpTurn(Ma.Op.keep{}, xl, xh, yl, yh, xl, xh) =
        (%erh : Ob.OpTurn(Ma.Op.keep{}, xl, xh, yl, yh, xl, _);
         Ob.plain.turn(Ma.Op.keep{}, xl, xh, yl, yh, xl, U32.and(xh, U32.or(yh, 4294967231)), ({==}, {==}), +mb => R.keep(xl, xh, yl, yh, mb)))
      (Ob.Src.x{}, (Ob.Src.y{}, (xl, (xh, (({==}, ({==}, ris)), turn)))))
    case False{}:
      +ey0 : {U32.or(yh, 4294967231) == 4294967231 : U32} =
        (%euv : {U32.or(yh, 4294967231) == Bool.pick(U32, _, 4294967295, 4294967231) : U32}; ey)
      +er0 : {Nt.Wd.with_u(wx, False{}) == r : Nt.Wd} =
        (%bool.and.f(Nt.Wd.u(wx)) : {Nt.Wd.with_u(wx, _) == r : Nt.Wd};
         %euv : {Nt.Wd.with_u(wx, Nt.Wd.u(wx) && _) == r : Nt.Wd}; er)
      +rh = U32.and(xh, 4294967231)
      +ris : Re.Is(Re.Nums{ps, ls}, r, xl, rh) = (%er0 : Re.Is(Re.Nums{ps, ls}, _, xl, rh); iclear)
      +erh : {U32.and(xh, U32.or(yh, 4294967231)) == rh : U32} =
        (%Equal.sym(U32, U32.or(yh, 4294967231), 4294967231, ey0) : {U32.and(xh, _) == rh : U32}; {==})
      turn : Ob.OpTurn(Ma.Op.keep{}, xl, xh, yl, yh, xl, rh) =
        (%erh : Ob.OpTurn(Ma.Op.keep{}, xl, xh, yl, yh, xl, _);
         Ob.plain.turn(Ma.Op.keep{}, xl, xh, yl, yh, xl, U32.and(xh, U32.or(yh, 4294967231)), ({==}, {==}), +mb => R.keep(xl, xh, yl, yh, mb)))
      (Ob.Src.x{}, (Ob.Src.y{}, (xl, (rh, (({==}, ({==}, ris)), turn)))))

def o.keep(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +wx: Nt.Wd, +wy: Nt.Wd, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls}, wx, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, wy, yl, yh),
  +ec: {Nt.Op.fit(Nt.Wd.is_value(wx) && Nt.Wd.is_value(wy), Nt.Wd.with_u(wx, Nt.Wd.u(wx) && Nt.Wd.u(wy))) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.keep{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  +hv = K.p2.fst({Nt.Wd.is_value(wx) && Nt.Wd.is_value(wy) == True{} : Bool}, {Nt.Wd.with_u(wx, Nt.Wd.u(wx) && Nt.Wd.u(wy)) == r : Nt.Wd},
    Ob.fit.ok(Nt.Wd.is_value(wx) && Nt.Wd.is_value(wy), Nt.Wd.with_u(wx, Nt.Wd.u(wx) && Nt.Wd.u(wy)), r, ec))
  +er = K.p2.snd({Nt.Wd.is_value(wx) && Nt.Wd.is_value(wy) == True{} : Bool}, {Nt.Wd.with_u(wx, Nt.Wd.u(wx) && Nt.Wd.u(wy)) == r : Nt.Wd},
    Ob.fit.ok(Nt.Wd.is_value(wx) && Nt.Wd.is_value(wy), Nt.Wd.with_u(wx, Nt.Wd.u(wx) && Nt.Wd.u(wy)), r, ec))
  +hvx = Oc.bool.and.fst(Nt.Wd.is_value(wx), Nt.Wd.is_value(wy), hv)
  +hvy = Oc.bool.and.snd(Nt.Wd.is_value(wx), Nt.Wd.is_value(wy), hv)
  +px = value.bit6.of(ps, ls, wx, xl, xh, hvx, irx)
  +px2 = K.p2.snd({U32.and(xh, 64) == Bool.pick(U32, Nt.Wd.u(wx), 64, 0) : U32},
    K.P2({U32.or(xh, 4294967231) == Bool.pick(U32, Nt.Wd.u(wx), 4294967295, 4294967231) : U32},
         Re.Is(Re.Nums{ps, ls}, Nt.Wd.with_u(wx, False{}), xl, U32.and(xh, 4294967231))), px)
  +iclear = K.p2.snd({U32.or(xh, 4294967231) == Bool.pick(U32, Nt.Wd.u(wx), 4294967295, 4294967231) : U32},
    Re.Is(Re.Nums{ps, ls}, Nt.Wd.with_u(wx, False{}), xl, U32.and(xh, 4294967231)), px2)
  +py = value.bit6.of(ps, ls, wy, yl, yh, hvy, iry)
  +py2 = K.p2.snd({U32.and(yh, 64) == Bool.pick(U32, Nt.Wd.u(wy), 64, 0) : U32},
    K.P2({U32.or(yh, 4294967231) == Bool.pick(U32, Nt.Wd.u(wy), 4294967295, 4294967231) : U32},
         Re.Is(Re.Nums{ps, ls}, Nt.Wd.with_u(wy, False{}), yl, U32.and(yh, 4294967231))), py)
  +ey = K.p2.fst({U32.or(yh, 4294967231) == Bool.pick(U32, Nt.Wd.u(wy), 4294967295, 4294967231) : U32},
    Re.Is(Re.Nums{ps, ls}, Nt.Wd.with_u(wy, False{}), yl, U32.and(yh, 4294967231)), py2)
  o.keep.case(Nt.Wd.u(wy), ps, ls, rx, ry, xl, xh, yl, yh, wx, wy, r, {==}, er, ey, irx, iclear)

def o.own.case(uv: Bool, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +wx: Nt.Wd, +wy: Nt.Wd, +r: Nt.Wd,
  +euv: {Nt.Wd.u(wy) == uv : Bool},
  +er: {Nt.Wd.with_u(wx, Nt.Wd.u(wx) || Nt.Wd.u(wy)) == r : Nt.Wd},
  +ey: {U32.and(yh, 64) == Bool.pick(U32, Nt.Wd.u(wy), 64, 0) : U32},
  irx: Re.Is(Re.Nums{ps, ls}, wx, xl, xh),
  iset: Re.Is(Re.Nums{ps, ls}, Nt.Wd.with_u(wx, True{}), xl, U32.or(xh, 64))) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.own{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match uv:
    case True{}:
      +ey1 : {U32.and(yh, 64) == 64 : U32} =
        (%euv : {U32.and(yh, 64) == Bool.pick(U32, _, 64, 0) : U32}; ey)
      +er1 : {Nt.Wd.with_u(wx, True{}) == r : Nt.Wd} =
        (%bool.or.t(Nt.Wd.u(wx)) : {Nt.Wd.with_u(wx, _) == r : Nt.Wd};
         %euv : {Nt.Wd.with_u(wx, Nt.Wd.u(wx) || _) == r : Nt.Wd}; er)
      +rh = U32.or(xh, 64)
      +ris : Re.Is(Re.Nums{ps, ls}, r, xl, rh) = (%er1 : Re.Is(Re.Nums{ps, ls}, _, xl, rh); iset)
      +erh : {U32.or(xh, U32.and(yh, 64)) == rh : U32} =
        (%Equal.sym(U32, U32.and(yh, 64), 64, ey1) : {U32.or(xh, _) == rh : U32}; {==})
      turn : Ob.OpTurn(Ma.Op.own{}, xl, xh, yl, yh, xl, rh) =
        (%erh : Ob.OpTurn(Ma.Op.own{}, xl, xh, yl, yh, xl, _);
         Ob.plain.turn(Ma.Op.own{}, xl, xh, yl, yh, xl, U32.or(xh, U32.and(yh, 64)), ({==}, {==}), +mb => R.own(xl, xh, yl, yh, mb)))
      (Ob.Src.x{}, (Ob.Src.y{}, (xl, (rh, (({==}, ({==}, ris)), turn)))))
    case False{}:
      +ey0 : {U32.and(yh, 64) == 0 : U32} =
        (%euv : {U32.and(yh, 64) == Bool.pick(U32, _, 64, 0) : U32}; ey)
      +er0 : {wx == r : Nt.Wd} =
        (%with_u.self(wx) : {_ == r : Nt.Wd};
         %bool.or.f(Nt.Wd.u(wx)) : {Nt.Wd.with_u(wx, _) == r : Nt.Wd};
         %euv : {Nt.Wd.with_u(wx, Nt.Wd.u(wx) || _) == r : Nt.Wd}; er)
      +ris : Re.Is(Re.Nums{ps, ls}, r, xl, xh) = (%er0 : Re.Is(Re.Nums{ps, ls}, _, xl, xh); irx)
      +erh : {U32.or(xh, U32.and(yh, 64)) == xh : U32} =
        (%Equal.sym(U32, U32.and(yh, 64), 0, ey0) : {U32.or(xh, _) == xh : U32}; H.u32.or.zero(xh))
      turn : Ob.OpTurn(Ma.Op.own{}, xl, xh, yl, yh, xl, xh) =
        (%erh : Ob.OpTurn(Ma.Op.own{}, xl, xh, yl, yh, xl, _);
         Ob.plain.turn(Ma.Op.own{}, xl, xh, yl, yh, xl, U32.or(xh, U32.and(yh, 64)), ({==}, {==}), +mb => R.own(xl, xh, yl, yh, mb)))
      (Ob.Src.x{}, (Ob.Src.y{}, (xl, (xh, (({==}, ({==}, ris)), turn)))))

def o.own(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +wx: Nt.Wd, +wy: Nt.Wd, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls}, wx, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, wy, yl, yh),
  +ec: {Nt.Op.fit(Nt.Wd.has_room(wx) && Nt.Wd.is_value(wy), Nt.Wd.with_u(wx, Nt.Wd.u(wx) || Nt.Wd.u(wy))) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.own{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  +hv = K.p2.fst({Nt.Wd.has_room(wx) && Nt.Wd.is_value(wy) == True{} : Bool}, {Nt.Wd.with_u(wx, Nt.Wd.u(wx) || Nt.Wd.u(wy)) == r : Nt.Wd},
    Ob.fit.ok(Nt.Wd.has_room(wx) && Nt.Wd.is_value(wy), Nt.Wd.with_u(wx, Nt.Wd.u(wx) || Nt.Wd.u(wy)), r, ec))
  +er = K.p2.snd({Nt.Wd.has_room(wx) && Nt.Wd.is_value(wy) == True{} : Bool}, {Nt.Wd.with_u(wx, Nt.Wd.u(wx) || Nt.Wd.u(wy)) == r : Nt.Wd},
    Ob.fit.ok(Nt.Wd.has_room(wx) && Nt.Wd.is_value(wy), Nt.Wd.with_u(wx, Nt.Wd.u(wx) || Nt.Wd.u(wy)), r, ec))
  +hrx = Oc.bool.and.fst(Nt.Wd.has_room(wx), Nt.Wd.is_value(wy), hv)
  +hvy = Oc.bool.and.snd(Nt.Wd.has_room(wx), Nt.Wd.is_value(wy), hv)
  +iset = K.p2.fst(Re.Is(Re.Nums{ps, ls}, Nt.Wd.with_u(wx, True{}), xl, U32.or(xh, 64)),
    Re.Is(Re.Nums{ps, ls}, Nt.Wd.with_u(wx, True{}), xl, U32.add(U32.and(xh, 4294967231), 64)),
    room.bit6.set(ps, ls, wx, xl, xh, hrx, irx))
  +py = value.bit6.of(ps, ls, wy, yl, yh, hvy, iry)
  +ey = K.p2.fst({U32.and(yh, 64) == Bool.pick(U32, Nt.Wd.u(wy), 64, 0) : U32},
    K.P2({U32.or(yh, 4294967231) == Bool.pick(U32, Nt.Wd.u(wy), 4294967295, 4294967231) : U32},
         Re.Is(Re.Nums{ps, ls}, Nt.Wd.with_u(wy, False{}), yl, U32.and(yh, 4294967231))), py)
  o.own.case(Nt.Wd.u(wy), ps, ls, rx, ry, xl, xh, yl, yh, wx, wy, r, {==}, er, ey, irx, iset)

def o.fresh(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +wx: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, wx, xl, xh),
  +ec: {Nt.Op.fit(Nt.Wd.has_room(wx), Nt.Wd.with_u(wx, True{})) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.fresh{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  +hr = K.p2.fst({Nt.Wd.has_room(wx) == True{} : Bool}, {Nt.Wd.with_u(wx, True{}) == r : Nt.Wd},
    Ob.fit.ok(Nt.Wd.has_room(wx), Nt.Wd.with_u(wx, True{}), r, ec))
  +er = K.p2.snd({Nt.Wd.has_room(wx) == True{} : Bool}, {Nt.Wd.with_u(wx, True{}) == r : Nt.Wd},
    Ob.fit.ok(Nt.Wd.has_room(wx), Nt.Wd.with_u(wx, True{}), r, ec))
  +ifresh = K.p2.snd(Re.Is(Re.Nums{ps, ls}, Nt.Wd.with_u(wx, True{}), xl, U32.or(xh, 64)),
    Re.Is(Re.Nums{ps, ls}, Nt.Wd.with_u(wx, True{}), xl, U32.add(U32.and(xh, 4294967231), 64)),
    room.bit6.set(ps, ls, wx, xl, xh, hr, irx))
  +rh = U32.add(U32.and(xh, 4294967231), 64)
  +ris : Re.Is(Re.Nums{ps, ls}, r, xl, rh) = (%er : Re.Is(Re.Nums{ps, ls}, _, xl, rh); ifresh)
  turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 4294967231, 64, xl, rh) =
    Ob.plain.turn(Ma.Op.tag{}, xl, xh, 4294967231, 64, xl, U32.add(U32.and(xh, 4294967231), 64), ({==}, {==}), +mb => V.tag(xl, xh, 4294967231, 64, mb))
  (Ob.Src.x{}, (Ob.Src.k{4294967231, 64}, (xl, (rh, (({==}, ({==}, ris)), turn)))))
