# Link: operations on Words and sizes
# ===================================
#
# For each such operation: when Native gives a result, the code leaves its word (Go.Good).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./tag.bend as Tg
import ./rel.bend as Re
import ./place.bend as Pc
import ./rels.bend as Rl
import ./sim_op.bend as Op
import ./sim_op2.bend as Tw
import ./sim_op3.bend as Wo
import ./good.bend as Go

# A Bool and a Word
# -----------------

# The U32 of a Word
# -----------------

def to_u32.of(+y: Nt.Wd, +c: Nat, +x0: Word(c), +ec: {Nat.is_eq(c, 32n) == True{} : Bool}, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hx, lx), +e: {Some{Nt.Wd.u32{Sd.Word.resize(c, 32n, x0)}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.u32{Sd.Word.resize(c, 32n, x0)} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Rl.Hw(c), Wo.Low(c, x0), qx,
        ((fv, Unit{}), (%Equal.sym(U32, Rl.Hw(c), 6416, (%Equal.sym(Nat, c, 32n, K.eq.nat(c, 32n, ec)) : {Rl.Hw(_) == 6416 : U32}; {==} : {Rl.Hw(c) == 6416 : U32})) : Op.Gives(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{_, Wo.Low(c, x0)}, st}, h, l, ps, 2192, Wo.Low(c, x0), st); Tw.to_u32(p, ps, Wo.Low(c, x0), st, h, l, r) : Op.Gives(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x0)}, st}, h, l, ps, 2192, Wo.Low(c, x0), st)))))

def to_u32.if(b: Bool, +y: Nt.Wd, +c: Nat, +x0: Word(c), +ec: {Nat.is_eq(c, 32n) == b : Bool}, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hx, lx), +e: {Nt.Op.to_u32.if(b, Sd.Word.resize(c, 32n, x0)) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match b:
    case True{}:
      to_u32.of(y, c, x0, ec, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case False{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def to_u32(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.to_u32{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1559}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1560}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1561}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1562}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1563}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1564}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1565}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1566}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{+c, +x0}:
      to_u32.if(Nat.is_eq(c, 32n), y, c, x0, {==}, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

# The size of a cell
# ------------------

def some(c: Nat, h: K.P2({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool})) -> {U32.is_zero(U32.from_nat(c)) == False{} : Bool}:
  match c:
    case 0n:
      (h1, _) = h
      K.ff({U32.is_zero(U32.from_nat(0n)) == False{} : Bool}, h1)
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
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n++j:
      (_, h2) = h
      K.lt.zero({U32.is_zero(U32.from_nat(16n+j)) == False{} : Bool}, j, h2)

def hdr.bits(a: Word(18n)) -> {U32.shrn(U32.shln(U32.or(15, U32.shln(U32{W.cat(18n, 14n, a, Word.zero(14n))}, 6n)), 7n), 13n) == U32{W.cat(18n, 14n, a, Word.zero(14n))} : U32}:
  match a:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WNil{}}}}}}}}}}}}}}}}}}}:
      {==}

# the first word of a cell counts its words
def hdr.size(+c: Nat, +h: {N.fits(18n, c) == True{} : Bool}) -> {U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n) == U32.from_nat(c) : U32}:
  %Equal.sym(U32, Em.Hi(Em.Kind.hdr(c), 0), U32.shln(Em.Kind.hdr(c), 7n), H.u32.or.zero(U32.shln(Em.Kind.hdr(c), 7n))) : {U32.shrn(_, 13n) == U32.from_nat(c) : U32}
  %Equal.sym(U32, U32.from_nat(c), U32{N.from(32n, c)}, N.u32.from(c)) : {U32.shrn(U32.shln(U32.or(15, U32.shln(_, 6n)), 7n), 13n) == _ : U32}
  %N.pad(c, 18n, 14n, h) : {U32.shrn(U32.shln(U32.or(15, U32.shln(U32{_}, 6n)), 7n), 13n) == U32{_} : U32}
  %Equal.sym(Word(32n), Sd.Word.pad(18n, 14n, N.from(18n, c)), W.cat(18n, 14n, N.from(18n, c), Word.zero(14n)), W.pad.cat(18n, 14n, N.from(18n, c))) : {U32.shrn(U32.shln(U32.or(15, U32.shln(U32{_}, 6n)), 7n), 13n) == U32{_} : U32}
  hdr.bits(N.from(18n, c))

# the flags of cells with two words, and of cells whose first word counts them
def two(q: Bk.Quan, d: Bool, u: Bool) -> {U32.and(Em.Hi(Em.Kind.pair(q), Tg.Owned(u, Em.Wd.ptr.flags(d, 2n))), 15) == U32.from_nat(2n) : U32}:
  match q d u:
    case Bk.Quan.Q0{} True{} True{}:
      {==}
    case Bk.Quan.Q0{} True{} False{}:
      {==}
    case Bk.Quan.Q0{} False{} True{}:
      {==}
    case Bk.Quan.Q0{} False{} False{}:
      {==}
    case Bk.Quan.Q1{} True{} True{}:
      {==}
    case Bk.Quan.Q1{} True{} False{}:
      {==}
    case Bk.Quan.Q1{} False{} True{}:
      {==}
    case Bk.Quan.Q1{} False{} False{}:
      {==}
    case Bk.Quan.Q2{} True{} True{}:
      {==}
    case Bk.Quan.Q2{} True{} False{}:
      {==}
    case Bk.Quan.Q2{} False{} True{}:
      {==}
    case Bk.Quan.Q2{} False{} False{}:
      {==}

def list(d: Bool, u: Bool) -> {U32.and(Em.Hi(9, Tg.Owned(u, Em.Wd.ptr.flags(d, 2n))), 15) == U32.from_nat(2n) : U32}:
  match d u:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def none.fun(d: Bool, u: Bool) -> {U32.and(Em.Hi(10, Tg.Owned(u, Em.Wd.ptr.flags(d, 0n))), 15) == 0 : U32}:
  match d u:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def none.exp(d: Bool, u: Bool) -> {U32.and(Em.Hi(11, Tg.Owned(u, Em.Wd.ptr.flags(d, 0n))), 15) == 0 : U32}:
  match d u:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def none.frame(d: Bool, u: Bool) -> {U32.and(Em.Hi(12, Tg.Owned(u, Em.Wd.ptr.flags(d, 0n))), 15) == 0 : U32}:
  match d u:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}
