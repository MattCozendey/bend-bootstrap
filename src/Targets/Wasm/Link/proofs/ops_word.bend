# Link: operations on Words and sizes
# ===================================
#
# For each such operation: when Native gives a result, the code leaves its word (Go.Good).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/frag.bend as Fg
import ./table.bend as Tb
import ./nums.bend as Nu
import ./tag.bend as Tg
import ./rel.bend as Re
import ./look.bend as Lk
import ./place.bend as Pc
import ./rels.bend as Rl
import ./sim_op.bend as Op
import ./sim_op2.bend as Tw
import ./sim_op3.bend as Wo
import ./good.bend as Go
import ./ops_none.bend as No
import ./ops_tag.bend as Ot
import ./ops_view.bend as Vw

# A Bool and a Word
# -----------------

# the bit that the word x is
def Bit(x: Nt.Wd) -> Bool:
  Maybe.default(&2, Bool, Nt.Wd.bit(x), False{})

def cons.bit(+b: Bool, +c: Nat, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hy, ly), +e: {Some{Nt.Wd.word{1n+c, WCon{b, x0}}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, ps, w, st):
  (_, +qy) = ry
  +v = {Nt.Wd.word{1n+c, WCon{b, x0}} : Nt.Wd}
  +fv = Go.fit(v, w, e, f)
  Go.of(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, ps, st, v, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, ps, v, st), hy, ly, Rl.Hw(c), Wo.Low(c, x0), qy,
      ((fv, Unit{}), Wo.cons(p, ps, b, c, x0, K.le.lt(c, 32n, Re.fit.if(Nat.is_le(1n+c, 32n), v, v, fv)), st, h, l, r))))

def cons.of(u: Maybe<&2, Bool>, +c: Nat, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hy, ly), +e: {Nt.Op.cons.of(u, c, x0) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Maybe.default(&2, Bool, u, False{}))}, st}}, h, l, ps, w, st):
  match u:
    case Some{+b}: cons.bit(b, c, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, ry, e, f)
    case None{}: K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Maybe.default(&2, Bool, None{}, False{}))}, st}}, h, l, ps, w, st), w, e)

def cons(y: Nt.Wd, +x: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.cons{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st):
  Vw.at(8n, Nt.Wd, y, v => Nt.Op.calc(Nt.Op.cons{}, x, v), w, v => @+ry: Re.Is(Pc.Pl.n(p), v, hy, ly) -> Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), e, {==},
    +c => +x0 => +e0 => +ry0 => cons.of(Nt.Wd.bit(x), c, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, ry0, (%No.cons(x, c, x0) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e0 : {Nt.Op.cons.of(Nt.Wd.bit(x), c, x0) == Some{w} : Maybe<&2, Nt.Wd>}), f))(ry)

def snoc.bit(+b: Bool, +c: Nat, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hy, ly), +e: {Some{Nt.Wd.word{1n+c, Nt.Word.snoc(c, x0, b)}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, ps, w, st):
  (_, +qy) = ry
  +v = {Nt.Wd.word{1n+c, Nt.Word.snoc(c, x0, b)} : Nt.Wd}
  +fv = Go.fit(v, w, e, f)
  Go.of(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, ps, st, v, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, ps, v, st), hy, ly, Rl.Hw(c), Wo.Low(c, x0), qy,
      ((fv, Unit{}), Wo.snoc(p, ps, b, c, x0, K.le.lt(c, 32n, Re.fit.if(Nat.is_le(1n+c, 32n), v, v, fv)), st, h, l, r))))

def snoc.of(u: Maybe<&2, Bool>, +c: Nat, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hy, ly), +e: {Nt.Op.snoc.of(u, c, x0) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Maybe.default(&2, Bool, u, False{}))}, st}}, h, l, ps, w, st):
  match u:
    case Some{+b}: snoc.bit(b, c, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, ry, e, f)
    case None{}: K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Maybe.default(&2, Bool, None{}, False{}))}, st}}, h, l, ps, w, st), w, e)

def snoc(y: Nt.Wd, +x: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.snoc{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st):
  Vw.at(8n, Nt.Wd, y, v => Nt.Op.calc(Nt.Op.snoc{}, x, v), w, v => @+ry: Re.Is(Pc.Pl.n(p), v, hy, ly) -> Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), e, {==},
    +c => +x0 => +e0 => +ry0 => snoc.of(Nt.Wd.bit(x), c, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, ry0, (%No.snoc(x, c, x0) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e0 : {Nt.Op.snoc.of(Nt.Wd.bit(x), c, x0) == Some{w} : Maybe<&2, Nt.Wd>}), f))(ry)

# The U32 of a Word
# -----------------

def to_u32.of(+y: Nt.Wd, +c: Nat, +x0: Word(c), +ec: {Nat.is_eq(c, 32n) == True{} : Bool}, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hx, lx), +e: {Some{Nt.Wd.u32{Sd.Word.resize(c, 32n, x0)}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (_, +qx) = rx
  +v = {Nt.Wd.u32{Sd.Word.resize(c, 32n, x0)} : Nt.Wd}
  +fv = Go.fit(v, w, e, f)
  Go.of(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Rl.Hw(c), Wo.Low(c, x0), qx,
      ((fv, Unit{}), (%Equal.sym(U32, Rl.Hw(c), 6416, (%Equal.sym(Nat, c, 32n, K.eq.nat(c, 32n, ec)) : {Rl.Hw(_) == 6416 : U32}; {==} : {Rl.Hw(c) == 6416 : U32})) : Op.Gives(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{_, Wo.Low(c, x0)}, st}, h, l, ps, 2192, Wo.Low(c, x0), st); Tw.to_u32(p, ps, Wo.Low(c, x0), st, h, l, r) : Op.Gives(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x0)}, st}, h, l, ps, 2192, Wo.Low(c, x0), st)))))

def to_u32.if(b: Bool, +y: Nt.Wd, +c: Nat, +x0: Word(c), +ec: {Nat.is_eq(c, 32n) == b : Bool}, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hx, lx), +e: {Nt.Op.to_u32.if(b, Sd.Word.resize(c, 32n, x0)) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match b:
    case True{}: to_u32.of(y, c, x0, ec, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case False{}: K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def to_u32(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.to_u32{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  Vw.at(8n, Nt.Wd, x, v => Nt.Op.calc(Nt.Op.to_u32{}, v, y), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.to_u32{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), e, {==},
    +c => +x0 => +e0 => +rx0 => to_u32.if(Nat.is_eq(c, 32n), y, c, x0, {==}, p, ps, hx, lx, st, h, l, w, r, m, rx0, e0, f))(rx)

# The size of a cell
# ------------------

def some(c: Nat, h: K.P2({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool})) -> {U32.is_zero(U32.from_nat(c)) == False{} : Bool}:
  match c:
    case 0n:
      (h1, _) = h
      K.ff({U32.is_zero(U32.from_nat(0n)) == False{} : Bool}, h1)
    case 1n++q:
      (_, h2) = h
      Tg.beq.eq(U32.is_zero(U32.from_nat(1n+q)), False{}, Tg.all.lt(~(+k => Tg.beq(U32.is_zero(U32.from_nat(1n+k)), False{})), 15n, q, h2, {==}))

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

def ptr.q(+n: Nu.Nums, +t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +hy: U32, +ly: U32,
  q: K.P2({hy == Re.Hi(n, Nt.Wd.ptr{t, d, a, u}) : U32}, {ly == Re.Lw(n, Nt.Wd.ptr{t, d, a, u}) : U32})) ->
  K.P2({hy == Em.Hi(Lk.Cell.kind(n, t), Tg.Owned(u, Em.Wd.ptr.flags(d, Lk.Cell.count(t)))) : U32}, {ly == Op.Al(a) : U32}):
  (q1, q2) = q
  (Equal.trans(U32, hy, Re.Hi(n, Nt.Wd.ptr{t, d, a, u}), Em.Hi(Lk.Cell.kind(n, t), Tg.Owned(u, Em.Wd.ptr.flags(d, Lk.Cell.count(t)))), q1, Lk.cell.hi(t, d, a, u, n)),
   Equal.trans(U32, ly, Re.Lw(n, Nt.Wd.ptr{t, d, a, u}), Op.Al(a), q2, Ot.cell.lo(t, d, a, u, n)))

def size.some(+t: Nt.Cell, +c: Nat, +d: Bool, +a: Nat, +u: Bool, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p),
  +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, u}, hy, ly), +e: {Some{Nt.Wd.num{c}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>},
  em: @+oy: Re.Ok(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, u}) -> {U32.and(Em.Hi(Lk.Cell.kind(Pc.Pl.n(p), t), Tg.Owned(u, Em.Wd.ptr.flags(d, Lk.Cell.count(t)))), 15) == U32.from_nat(c) : U32},
  nz: @+oy: Re.Ok(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, u}) -> {U32.is_zero(U32.from_nat(c)) == False{} : Bool}) ->
  Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st):
  (+oy, +qy) = ry
  +v = {Nt.Wd.num{c} : Nt.Wd}
  +hi = Em.Hi(Lk.Cell.kind(Pc.Pl.n(p), t), Tg.Owned(u, Em.Wd.ptr.flags(d, Lk.Cell.count(t))))
  Go.of(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, st, v, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, v, st), hy, ly, hi, Op.Al(a), ptr.q(Pc.Pl.n(p), t, d, a, u, hy, ly, qy),
      ((Go.fit(v, w, e, f), Unit{}), Tw.size.some(p, ps, U32.shrn(hx, 13n), hi, Op.Al(a), c, em(oy), nz(oy), st, h, l, r))))

def size.ctor(+k: Tb.Key(), +c: Nat, +d: Bool, +a: Nat, +u: Bool, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u}, hy, ly), +e: {Some{Nt.Wd.num{c}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st):
  size.some(Nt.Cell.ctor{k, c}, c, d, a, u, p, ps, hx, lx, hy, ly, st, h, l, w, r, ry, e, f,
    +oy =>
      +lt = K.p2.snd({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}, K.p2.snd(Nu.Used(Pc.Pl.n(p), k), K.P2({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}), K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u}), oy)))
      Equal.trans(U32, U32.and(Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Owned(u, Em.Wd.ptr.flags(d, c))), 15), U32.and(Tg.Owned(u, Em.Wd.ptr.flags(d, c)), 15), U32.from_nat(c), Tg.mask(Nu.Lab(Pc.Pl.n(p), k), Tg.Owned(u, Em.Wd.ptr.flags(d, c)), 15, Re.few(Pc.Pl.n(p), k, m), Tg.owned.seven(u, d, c, lt), {==}), Tg.owned.words(u, d, c, lt)),
    +oy => some(c, K.p2.snd(Nu.Used(Pc.Pl.n(p), k), K.P2({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}), K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u}), oy))))

# the flags of cells with two words, and of cells whose first word counts them
def two(q: Bk.Quan, d: Bool, u: Bool) -> {U32.and(Em.Hi(Em.Kind.pair(q), Tg.Owned(u, Em.Wd.ptr.flags(d, 2n))), 15) == U32.from_nat(2n) : U32}:
  match q d u:
    case Bk.Quan.Q0{} True{} True{}: {==}
    case Bk.Quan.Q0{} True{} False{}: {==}
    case Bk.Quan.Q0{} False{} True{}: {==}
    case Bk.Quan.Q0{} False{} False{}: {==}
    case Bk.Quan.Q1{} True{} True{}: {==}
    case Bk.Quan.Q1{} True{} False{}: {==}
    case Bk.Quan.Q1{} False{} True{}: {==}
    case Bk.Quan.Q1{} False{} False{}: {==}
    case Bk.Quan.Q2{} True{} True{}: {==}
    case Bk.Quan.Q2{} True{} False{}: {==}
    case Bk.Quan.Q2{} False{} True{}: {==}
    case Bk.Quan.Q2{} False{} False{}: {==}

def list(d: Bool, u: Bool) -> {U32.and(Em.Hi(9, Tg.Owned(u, Em.Wd.ptr.flags(d, 2n))), 15) == U32.from_nat(2n) : U32}:
  match d u:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def none.k(k: U32, +fk: Tg.Few(k), +d: Bool, +u: Bool) -> {U32.and(Em.Hi(k, Tg.Owned(u, Em.Wd.ptr.flags(d, 0n))), 15) == 0 : U32}:
  Equal.trans(U32, U32.and(Em.Hi(k, Tg.Owned(u, Em.Wd.ptr.flags(d, 0n))), 15), U32.and(Tg.Owned(u, Em.Wd.ptr.flags(d, 0n)), 15), 0,
    Tg.mask(k, Tg.Owned(u, Em.Wd.ptr.flags(d, 0n)), 15, fk, Tg.owned.seven(u, d, 0n, {==}), {==}), Tg.owned.words(u, d, 0n, {==}))

def hdr.q(+n: Nu.Nums, +c: Nat, +f0: Nt.Fn, +hx: U32, +lx: U32, q: K.P2({hx == Re.Hi(n, Nt.Wd.hdr{c, f0}) : U32}, {lx == Re.Lw(n, Nt.Wd.hdr{c, f0}) : U32})) -> K.P2({hx == Em.Hi(Em.Kind.hdr(c), 0) : U32}, {lx == Re.Lw(n, Nt.Wd.hdr{c, f0}) : U32}):
  (a, b) = q
  (Equal.trans(U32, hx, Re.Hi(n, Nt.Wd.hdr{c, f0}), Em.Hi(Em.Kind.hdr(c), 0), a, Lk.ref.hi(f0, Em.Hi(Em.Kind.hdr(c), 0), n)), b)

def size.hdr.of(+t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +c: Nat, +f0: Nt.Fn, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p),
  +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, u}, hy, ly), +e: {Some{Nt.Wd.num{c}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>},
  en: {U32.and(Em.Hi(Lk.Cell.kind(Pc.Pl.n(p), t), Tg.Owned(u, Em.Wd.ptr.flags(d, Lk.Cell.count(t)))), 15) == 0 : U32}) ->
  Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (_, +qy) = ry
  +v = {Nt.Wd.num{c} : Nt.Wd}
  +hi = Em.Hi(Lk.Cell.kind(Pc.Pl.n(p), t), Tg.Owned(u, Em.Wd.ptr.flags(d, Lk.Cell.count(t))))
  Go.of(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, st, v, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(x, 13n)}, st}}, h, l, ps, v, st), hx, lx, Em.Hi(Em.Kind.hdr(c), 0), Re.Lw(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}), hdr.q(Pc.Pl.n(p), c, f0, hx, lx, qx),
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n)}, st}}, h, l, ps, v, st), hy, ly, hi, Op.Al(a), ptr.q(Pc.Pl.n(p), t, d, a, u, hy, ly, qy),
        Go.with(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hi, Op.Al(a)}, Con{Fg.El.w{0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n)}, st}}, h, l, ps, st, v, 0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), (Go.fit(v, w, e, f), Unit{}), {==}, hdr.size(c, K.p2.snd({Nt.Wd.fit(Nt.Wd.hdr{c, f0}) == Some{Nt.Wd.hdr{c, f0}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}), ox)), Tw.size.none(p, ps, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), hi, Op.Al(a), en, st, h, l, r)))))

def size.ptr(t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +x: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, u}, hy, ly), +e: {Nt.Op.calc(Nt.Op.size{}, x, Nt.Wd.ptr{t, d, a, u}) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st):
  match t:
    case Nt.Cell.ctor{+k, +c}:
      size.ctor(k, c, d, a, u, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, ry, (%No.size.ctor(x, k, c) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e), f)
    case Nt.Cell.pair{+q}:
      size.some(Nt.Cell.pair{q}, 2n, d, a, u, p, ps, hx, lx, hy, ly, st, h, l, w, r, ry, (%No.size.pair(x, q) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e), f, +_ => two(q, d, u), +_ => {==})
    case Nt.Cell.con{}:
      size.some(Nt.Cell.con{}, 2n, d, a, u, p, ps, hx, lx, hy, ly, st, h, l, w, r, ry, (%No.size.con(x) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e), f, +_ => list(d, u), +_ => {==})
    case Nt.Cell.fun{}:
      Vw.at(13n, Nt.Wd, x, v => Nt.Op.calc(Nt.Op.size{}, v, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}), w, v => @+rx0: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), e, {==}, +c => +f0 => +e0 => +rx0 => size.hdr.of(Nt.Cell.fun{}, d, a, u, c, f0, p, ps, hx, lx, hy, ly, st, h, l, w, r, rx0, ry, e0, f, none.k(10, {==}, d, u)))(rx)
    case Nt.Cell.exp{}:
      Vw.at(13n, Nt.Wd, x, v => Nt.Op.calc(Nt.Op.size{}, v, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}), w, v => @+rx0: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), e, {==}, +c => +f0 => +e0 => +rx0 => size.hdr.of(Nt.Cell.exp{}, d, a, u, c, f0, p, ps, hx, lx, hy, ly, st, h, l, w, r, rx0, ry, e0, f, none.k(11, {==}, d, u)))(rx)
    case Nt.Cell.frame{}:
      Vw.at(13n, Nt.Wd, x, v => Nt.Op.calc(Nt.Op.size{}, v, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}), w, v => @+rx0: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), e, {==}, +c => +f0 => +e0 => +rx0 => size.hdr.of(Nt.Cell.frame{}, d, a, u, c, f0, p, ps, hx, lx, hy, ly, st, h, l, w, r, rx0, ry, e0, f, none.k(12, {==}, d, u)))(rx)

def size(y: Nt.Wd, +x: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.size{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st):
  No.wd.view(y, x, Nil{}, 0n, Bk.Quan.Q0{}, v => @+ry0: Re.Is(Pc.Pl.n(p), v, hy, ly) -> @+e0: {Nt.Op.calc(Nt.Op.size{}, x, v) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st),
    +t => +d => +a => +u => +ry0 => +e0 => size.ptr(t, d, a, u, x, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry0, e0, f),
    +c => +x0 => _ => +e0 => K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.word{c, x0}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e0)),
    _ => _ => _ => _ => _ => _ => en => _ => +e0 => K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%en : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e0)))(ry, e)
