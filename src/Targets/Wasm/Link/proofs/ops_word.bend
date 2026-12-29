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

# A Bool and a Word
# -----------------

# the bit that the word x is
def Bit(x: Nt.Wd) -> Bool:
  Maybe.default(&2, Bool, Nt.Wd.bit(x), False{})

def cons.bit(+b: Bool, +c: Nat, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hy, ly), +e: {Some{Nt.Wd.word{1n+c, WCon{b, x0}}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, ps, w, st):
  (+oy, +qy) = ry
  +v = {Nt.Wd.word{1n+c, WCon{b, x0}} : Nt.Wd}
  +fv = {Go.fit(v, w, e, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, ps, st, v, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, ps, v, st), hy, ly, Rl.Hw(c), Wo.Low(c, x0), qy,
      ((fv, Unit{}), Wo.cons(p, ps, b, c, x0, K.le.lt(c, 32n, Re.fit.if(Nat.is_le(1n+c, 32n), v, v, fv)), st, h, l, r))))

def cons.of(u: Maybe<&2, Bool>, +c: Nat, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hy, ly), +e: {Nt.Op.cons.of(u, c, x0) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Maybe.default(&2, Bool, u, False{}))}, st}}, h, l, ps, w, st):
  match u:
    case Some{+b}:
      cons.bit(b, c, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, ry, e, f)
    case None{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Maybe.default(&2, Bool, None{}, False{}))}, st}}, h, l, ps, w, st), w, e)

def cons(y: Nt.Wd, +x: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.cons{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st):
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw1541}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw1541}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw1542}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw1542}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw1543}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw1543}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw1544}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw1544}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw1545}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw1545}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw1546}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw1546}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw1547}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw1547}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw1548}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw1548}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.ctor{+k}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.ctor{k}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.odd{+k}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.odd{k}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.lab{+k}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.lab{k}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.rfl{}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.opq{}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.nil{}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.nat{+c}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.nat{c}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.word{+c, +x0}:
      cons.of(Nt.Wd.bit(x), c, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, ry, (%No.cons(x, c, x0) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {Nt.Op.cons.of(Nt.Wd.bit(x), c, x0) == Some{w} : Maybe<&2, Nt.Wd>}), f)
    case Nt.Wd.u32{+x0}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.u32{x0}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.fun{+f}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.fun{f}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.exp{+f}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.exp{f}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.none{}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.hdr{c, f}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.fwd{+a}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.fwd{a}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.adr{+a}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.adr{a}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.num{+c}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.num{c}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.slot{a, c}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.raw{+bs}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.raw{bs}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.flat{ws, pg}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.arr{+ax, +sx, +kx, +uw1549}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.cons{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.cons.no(x, Nt.Wd.arr{ax, sx, kx, uw1549}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))

def snoc.bit(+b: Bool, +c: Nat, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hy, ly), +e: {Some{Nt.Wd.word{1n+c, Nt.Word.snoc(c, x0, b)}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, ps, w, st):
  (+oy, +qy) = ry
  +v = {Nt.Wd.word{1n+c, Nt.Word.snoc(c, x0, b)} : Nt.Wd}
  +fv = {Go.fit(v, w, e, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, ps, st, v, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, Bool.to_u32(b)}, st}}, h, l, ps, v, st), hy, ly, Rl.Hw(c), Wo.Low(c, x0), qy,
      ((fv, Unit{}), Wo.snoc(p, ps, b, c, x0, K.le.lt(c, 32n, Re.fit.if(Nat.is_le(1n+c, 32n), v, v, fv)), st, h, l, r))))

def snoc.of(u: Maybe<&2, Bool>, +c: Nat, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hy, ly), +e: {Nt.Op.snoc.of(u, c, x0) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Maybe.default(&2, Bool, u, False{}))}, st}}, h, l, ps, w, st):
  match u:
    case Some{+b}:
      snoc.bit(b, c, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, ry, e, f)
    case None{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Maybe.default(&2, Bool, None{}, False{}))}, st}}, h, l, ps, w, st), w, e)

def snoc(y: Nt.Wd, +x: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.snoc{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st):
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw1550}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw1550}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw1551}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw1551}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw1552}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw1552}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw1553}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw1553}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw1554}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw1554}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw1555}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw1555}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw1556}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw1556}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw1557}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw1557}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.ctor{+k}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.ctor{k}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.odd{+k}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.odd{k}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.lab{+k}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.lab{k}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.rfl{}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.opq{}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.nil{}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.nat{+c}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.nat{c}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.word{+c, +x0}:
      snoc.of(Nt.Wd.bit(x), c, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, ry, (%No.snoc(x, c, x0) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {Nt.Op.snoc.of(Nt.Wd.bit(x), c, x0) == Some{w} : Maybe<&2, Nt.Wd>}), f)
    case Nt.Wd.u32{+x0}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.u32{x0}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.fun{+f}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.fun{f}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.exp{+f}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.exp{f}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.none{}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.hdr{c, f}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.fwd{+a}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.fwd{a}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.adr{+a}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.adr{a}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.num{+c}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.num{c}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.slot{a, c}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.raw{+bs}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.raw{bs}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.flat{ws, pg}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.arr{+ax, +sx, +kx, +uw1558}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.snoc{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, Bool.to_u32(Bit(x))}, st}}, h, l, ps, w, st), w, (%No.snoc.no(x, Nt.Wd.arr{ax, sx, kx, uw1558}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))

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

def size.ctor(+k: Tb.Key(), +c: Nat, +d: Bool, +a: Nat, +u: Bool, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u}, hy, ly), +e: {Some{Nt.Wd.num{c}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st):
  match u:
    case False{}:
      (+oy, +qy) = ry
      +v = {Nt.Wd.num{c} : Nt.Wd}
      +fv = {Go.fit(v, w, e, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, st, v, w, e,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, v, st), hy, ly, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Owned(False{}, Em.Wd.ptr.flags(d, c))), Op.Al(a), qy,
          ((fv, Unit{}), Tw.size.some(p, ps, U32.shrn(hx, 13n), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Owned(False{}, Em.Wd.ptr.flags(d, c))), Op.Al(a), c, Equal.trans(U32, U32.and(Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Owned(False{}, Em.Wd.ptr.flags(d, c))), 15), U32.and(Tg.Owned(False{}, Em.Wd.ptr.flags(d, c)), 15), U32.from_nat(c), Tg.mask(Nu.Lab(Pc.Pl.n(p), k), Tg.Owned(False{}, Em.Wd.ptr.flags(d, c)), 15, Re.few(Pc.Pl.n(p), k, m), Tg.owned.seven(False{}, d, c, K.p2.snd({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}, K.p2.snd(Nu.Used(Pc.Pl.n(p), k), K.P2({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}), K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), oy)))), {==}), Tg.owned.words(False{}, d, c, K.p2.snd({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}, K.p2.snd(Nu.Used(Pc.Pl.n(p), k), K.P2({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}), K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), oy))))), some(c, K.p2.snd(Nu.Used(Pc.Pl.n(p), k), K.P2({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}), K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), oy))), st, h, l, r))))
    case True{}:
      (+oy, +qy) = ry
      +v = {Nt.Wd.num{c} : Nt.Wd}
      +fv = {Go.fit(v, w, e, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, st, v, w, e,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, v, st), hy, ly, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Owned(True{}, Em.Wd.ptr.flags(d, c))), Op.Al(a), qy,
          ((fv, Unit{}), Tw.size.some(p, ps, U32.shrn(hx, 13n), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Owned(True{}, Em.Wd.ptr.flags(d, c))), Op.Al(a), c, Equal.trans(U32, U32.and(Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Owned(True{}, Em.Wd.ptr.flags(d, c))), 15), U32.and(Tg.Owned(True{}, Em.Wd.ptr.flags(d, c)), 15), U32.from_nat(c), Tg.mask(Nu.Lab(Pc.Pl.n(p), k), Tg.Owned(True{}, Em.Wd.ptr.flags(d, c)), 15, Re.few(Pc.Pl.n(p), k, m), Tg.owned.seven(True{}, d, c, K.p2.snd({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}, K.p2.snd(Nu.Used(Pc.Pl.n(p), k), K.P2({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}), K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, True{}}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, True{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, True{}}), oy)))), {==}), Tg.owned.words(True{}, d, c, K.p2.snd({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}, K.p2.snd(Nu.Used(Pc.Pl.n(p), k), K.P2({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}), K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, True{}}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, True{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, True{}}), oy))))), some(c, K.p2.snd(Nu.Used(Pc.Pl.n(p), k), K.P2({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}), K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, True{}}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, True{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, True{}}), oy))), st, h, l, r))))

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

def size.pair(+q: Bk.Quan, +d: Bool, +a: Nat, +u: Bool, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, hy, ly), +e: {Some{Nt.Wd.num{2n}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st):
  match u:
    case False{}:
      (+oy, +qy) = ry
      +v = {Nt.Wd.num{2n} : Nt.Wd}
      +fv = {Go.fit(v, w, e, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, st, v, w, e,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, v, st), hy, ly, Em.Hi(Em.Kind.pair(q), Tg.Owned(False{}, Em.Wd.ptr.flags(d, 2n))), Op.Al(a), qy,
          ((fv, Unit{}), Tw.size.some(p, ps, U32.shrn(hx, 13n), Em.Hi(Em.Kind.pair(q), Tg.Owned(False{}, Em.Wd.ptr.flags(d, 2n))), Op.Al(a), 2n, two(q, d, False{}), {==}, st, h, l, r))))
    case True{}:
      (+oy, +qy) = ry
      +v = {Nt.Wd.num{2n} : Nt.Wd}
      +fv = {Go.fit(v, w, e, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, st, v, w, e,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, v, st), hy, ly, Em.Hi(Em.Kind.pair(q), Tg.Owned(True{}, Em.Wd.ptr.flags(d, 2n))), Op.Al(a), qy,
          ((fv, Unit{}), Tw.size.some(p, ps, U32.shrn(hx, 13n), Em.Hi(Em.Kind.pair(q), Tg.Owned(True{}, Em.Wd.ptr.flags(d, 2n))), Op.Al(a), 2n, two(q, d, True{}), {==}, st, h, l, r))))

def size.con(+d: Bool, +a: Nat, +u: Bool, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}, hy, ly), +e: {Some{Nt.Wd.num{2n}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st):
  match u:
    case False{}:
      (+oy, +qy) = ry
      +v = {Nt.Wd.num{2n} : Nt.Wd}
      +fv = {Go.fit(v, w, e, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, st, v, w, e,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, v, st), hy, ly, Em.Hi(9, Tg.Owned(False{}, Em.Wd.ptr.flags(d, 2n))), Op.Al(a), qy,
          ((fv, Unit{}), Tw.size.some(p, ps, U32.shrn(hx, 13n), Em.Hi(9, Tg.Owned(False{}, Em.Wd.ptr.flags(d, 2n))), Op.Al(a), 2n, list(d, False{}), {==}, st, h, l, r))))
    case True{}:
      (+oy, +qy) = ry
      +v = {Nt.Wd.num{2n} : Nt.Wd}
      +fv = {Go.fit(v, w, e, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, st, v, w, e,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, v, st), hy, ly, Em.Hi(9, Tg.Owned(True{}, Em.Wd.ptr.flags(d, 2n))), Op.Al(a), qy,
          ((fv, Unit{}), Tw.size.some(p, ps, U32.shrn(hx, 13n), Em.Hi(9, Tg.Owned(True{}, Em.Wd.ptr.flags(d, 2n))), Op.Al(a), 2n, list(d, True{}), {==}, st, h, l, r))))

def hdr.q(+n: Nu.Nums, +c: Nat, +f0: Nt.Fn, +hx: U32, +lx: U32, q: K.P2({hx == Re.Hi(n, Nt.Wd.hdr{c, f0}) : U32}, {lx == Re.Lw(n, Nt.Wd.hdr{c, f0}) : U32})) -> K.P2({hx == Em.Hi(Em.Kind.hdr(c), 0) : U32}, {lx == Re.Lw(n, Nt.Wd.hdr{c, f0}) : U32}):
  (a, b) = q
  (Equal.trans(U32, hx, Re.Hi(n, Nt.Wd.hdr{c, f0}), Em.Hi(Em.Kind.hdr(c), 0), a, Lk.ref.hi(f0, Em.Hi(Em.Kind.hdr(c), 0), n)), b)

def size.fun.of(+d: Bool, +a: Nat, +u: Bool, +c: Nat, +f0: Nt.Fn, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}, hy, ly), +e: {Some{Nt.Wd.num{c}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st):
  match u:
    case False{}:
      (+ox, +qx) = rx
      (+oy, +qy) = ry
      +v = {Nt.Wd.num{c} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(x, 13n)}, st}}, h, l, ps, v, st), hx, lx, Em.Hi(Em.Kind.hdr(c), 0), Re.Lw(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}), hdr.q(Pc.Pl.n(p), c, f0, hx, lx, qx),
          Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n)}, st}}, h, l, ps, v, st), hy, ly, Em.Hi(10, Tg.Owned(False{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a), qy,
            Go.with(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(10, Tg.Owned(False{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a)}, Con{Fg.El.w{0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n)}, st}}, h, l, ps, st, v, 0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), (fv, Unit{}), {==}, hdr.size(c, K.p2.snd({Nt.Wd.fit(Nt.Wd.hdr{c, f0}) == Some{Nt.Wd.hdr{c, f0}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}), ox)), Tw.size.none(p, ps, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), Em.Hi(10, Tg.Owned(False{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a), none.fun(d, False{}), st, h, l, r)))))
    case True{}:
      (+ox, +qx) = rx
      (+oy, +qy) = ry
      +v = {Nt.Wd.num{c} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(x, 13n)}, st}}, h, l, ps, v, st), hx, lx, Em.Hi(Em.Kind.hdr(c), 0), Re.Lw(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}), hdr.q(Pc.Pl.n(p), c, f0, hx, lx, qx),
          Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n)}, st}}, h, l, ps, v, st), hy, ly, Em.Hi(10, Tg.Owned(True{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a), qy,
            Go.with(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(10, Tg.Owned(True{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a)}, Con{Fg.El.w{0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n)}, st}}, h, l, ps, st, v, 0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), (fv, Unit{}), {==}, hdr.size(c, K.p2.snd({Nt.Wd.fit(Nt.Wd.hdr{c, f0}) == Some{Nt.Wd.hdr{c, f0}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}), ox)), Tw.size.none(p, ps, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), Em.Hi(10, Tg.Owned(True{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a), none.fun(d, True{}), st, h, l, r)))))

def size.fun(+u: Bool, x: Nt.Wd, +d: Bool, +a: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}, hy, ly), +e: {Nt.Op.calc(Nt.Op.size{}, x, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st):
  match u:
    case False{}:
      match x:
        case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1576}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1577}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1578}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1579}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1580}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1581}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1582}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1583}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ctor{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.odd{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.lab{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.rfl{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.opq{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.nil{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.nat{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.word{_, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.u32{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.fun{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.exp{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.none{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.hdr{+c, +f0}:
          size.fun.of(d, a, False{}, c, f0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
        case Nt.Wd.fwd{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.adr{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.num{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.slot{_, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.raw{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.flat{_, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.arr{_, _, _, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
    case True{}:
      match x:
        case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1576}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1577}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1578}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1579}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1580}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1581}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1582}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1583}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ctor{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.odd{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.lab{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.rfl{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.opq{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.nil{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.nat{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.word{_, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.u32{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.fun{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.exp{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.none{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.hdr{+c, +f0}:
          size.fun.of(d, a, True{}, c, f0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
        case Nt.Wd.fwd{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.adr{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.num{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.slot{_, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.raw{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.flat{_, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.arr{_, _, _, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)

def size.exp.of(+d: Bool, +a: Nat, +u: Bool, +c: Nat, +f0: Nt.Fn, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}, hy, ly), +e: {Some{Nt.Wd.num{c}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st):
  match u:
    case False{}:
      (+ox, +qx) = rx
      (+oy, +qy) = ry
      +v = {Nt.Wd.num{c} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(x, 13n)}, st}}, h, l, ps, v, st), hx, lx, Em.Hi(Em.Kind.hdr(c), 0), Re.Lw(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}), hdr.q(Pc.Pl.n(p), c, f0, hx, lx, qx),
          Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n)}, st}}, h, l, ps, v, st), hy, ly, Em.Hi(11, Tg.Owned(False{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a), qy,
            Go.with(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(11, Tg.Owned(False{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a)}, Con{Fg.El.w{0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n)}, st}}, h, l, ps, st, v, 0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), (fv, Unit{}), {==}, hdr.size(c, K.p2.snd({Nt.Wd.fit(Nt.Wd.hdr{c, f0}) == Some{Nt.Wd.hdr{c, f0}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}), ox)), Tw.size.none(p, ps, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), Em.Hi(11, Tg.Owned(False{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a), none.exp(d, False{}), st, h, l, r)))))
    case True{}:
      (+ox, +qx) = rx
      (+oy, +qy) = ry
      +v = {Nt.Wd.num{c} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(x, 13n)}, st}}, h, l, ps, v, st), hx, lx, Em.Hi(Em.Kind.hdr(c), 0), Re.Lw(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}), hdr.q(Pc.Pl.n(p), c, f0, hx, lx, qx),
          Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n)}, st}}, h, l, ps, v, st), hy, ly, Em.Hi(11, Tg.Owned(True{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a), qy,
            Go.with(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(11, Tg.Owned(True{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a)}, Con{Fg.El.w{0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n)}, st}}, h, l, ps, st, v, 0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), (fv, Unit{}), {==}, hdr.size(c, K.p2.snd({Nt.Wd.fit(Nt.Wd.hdr{c, f0}) == Some{Nt.Wd.hdr{c, f0}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}), ox)), Tw.size.none(p, ps, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), Em.Hi(11, Tg.Owned(True{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a), none.exp(d, True{}), st, h, l, r)))))

def size.exp(+u: Bool, x: Nt.Wd, +d: Bool, +a: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}, hy, ly), +e: {Nt.Op.calc(Nt.Op.size{}, x, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st):
  match u:
    case False{}:
      match x:
        case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1584}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1585}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1586}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1587}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1588}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1589}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1590}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1591}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ctor{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.odd{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.lab{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.rfl{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.opq{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.nil{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.nat{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.word{_, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.u32{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.fun{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.exp{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.none{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.hdr{+c, +f0}:
          size.exp.of(d, a, False{}, c, f0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
        case Nt.Wd.fwd{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.adr{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.num{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.slot{_, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.raw{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.flat{_, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.arr{_, _, _, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
    case True{}:
      match x:
        case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1584}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1585}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1586}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1587}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1588}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1589}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1590}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1591}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ctor{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.odd{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.lab{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.rfl{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.opq{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.nil{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.nat{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.word{_, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.u32{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.fun{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.exp{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.none{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.hdr{+c, +f0}:
          size.exp.of(d, a, True{}, c, f0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
        case Nt.Wd.fwd{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.adr{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.num{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.slot{_, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.raw{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.flat{_, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.arr{_, _, _, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)

def size.frame.of(+d: Bool, +a: Nat, +u: Bool, +c: Nat, +f0: Nt.Fn, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, hy, ly), +e: {Some{Nt.Wd.num{c}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st):
  match u:
    case False{}:
      (+ox, +qx) = rx
      (+oy, +qy) = ry
      +v = {Nt.Wd.num{c} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(x, 13n)}, st}}, h, l, ps, v, st), hx, lx, Em.Hi(Em.Kind.hdr(c), 0), Re.Lw(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}), hdr.q(Pc.Pl.n(p), c, f0, hx, lx, qx),
          Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n)}, st}}, h, l, ps, v, st), hy, ly, Em.Hi(12, Tg.Owned(False{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a), qy,
            Go.with(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(12, Tg.Owned(False{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a)}, Con{Fg.El.w{0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n)}, st}}, h, l, ps, st, v, 0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), (fv, Unit{}), {==}, hdr.size(c, K.p2.snd({Nt.Wd.fit(Nt.Wd.hdr{c, f0}) == Some{Nt.Wd.hdr{c, f0}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}), ox)), Tw.size.none(p, ps, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), Em.Hi(12, Tg.Owned(False{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a), none.frame(d, False{}), st, h, l, r)))))
    case True{}:
      (+ox, +qx) = rx
      (+oy, +qy) = ry
      +v = {Nt.Wd.num{c} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(x, 13n)}, st}}, h, l, ps, v, st), hx, lx, Em.Hi(Em.Kind.hdr(c), 0), Re.Lw(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}), hdr.q(Pc.Pl.n(p), c, f0, hx, lx, qx),
          Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n)}, st}}, h, l, ps, v, st), hy, ly, Em.Hi(12, Tg.Owned(True{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a), qy,
            Go.with(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(12, Tg.Owned(True{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a)}, Con{Fg.El.w{0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n)}, st}}, h, l, ps, st, v, 0, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), (fv, Unit{}), {==}, hdr.size(c, K.p2.snd({Nt.Wd.fit(Nt.Wd.hdr{c, f0}) == Some{Nt.Wd.hdr{c, f0}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.hdr{c, f0}), ox)), Tw.size.none(p, ps, U32.shrn(Em.Hi(Em.Kind.hdr(c), 0), 13n), Em.Hi(12, Tg.Owned(True{}, Em.Wd.ptr.flags(d, 0n))), Op.Al(a), none.frame(d, True{}), st, h, l, r)))))

def size.frame(+u: Bool, x: Nt.Wd, +d: Bool, +a: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, hy, ly), +e: {Nt.Op.calc(Nt.Op.size{}, x, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st):
  match u:
    case False{}:
      match x:
        case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1592}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1593}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1594}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1595}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1596}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1597}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1598}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1599}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ctor{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.odd{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.lab{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.rfl{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.opq{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.nil{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.nat{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.word{_, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.u32{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.fun{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.exp{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.none{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.hdr{+c, +f0}:
          size.frame.of(d, a, False{}, c, f0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
        case Nt.Wd.fwd{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.adr{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.num{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.slot{_, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.raw{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.flat{_, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.arr{_, _, _, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
    case True{}:
      match x:
        case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1592}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1593}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1594}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1595}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1596}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1597}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1598}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1599}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.ctor{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.odd{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.lab{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.rfl{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.opq{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.nil{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.nat{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.word{_, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.u32{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.fun{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.exp{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.none{}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.hdr{+c, +f0}:
          size.frame.of(d, a, True{}, c, f0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
        case Nt.Wd.fwd{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.adr{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.num{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.slot{_, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.raw{_}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.flat{_, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)
        case Nt.Wd.arr{_, _, _, _}:
          K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, e)

def size(y: Nt.Wd, +x: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.size{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st):
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw1600}:
      size.ctor(k, c, d, a, uw1600, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, ry, (%No.size.ctor(x, k, c) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; (%No.size(x, Nt.Cell.ctor{k, c}, d, a) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {Nt.Op.size.of(Nt.Cell.ctor{k, c}, x) == Some{w} : Maybe<&2, Nt.Wd>}) : {Some{Nt.Wd.num{c}} == Some{w} : Maybe<&2, Nt.Wd>}), f)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw1601}:
      size.pair(Bk.Quan.Q0{}, d, a, uw1601, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, ry, (%No.size.pair(x, Bk.Quan.Q0{}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; (%No.size(x, Nt.Cell.pair{Bk.Quan.Q0{}}, d, a) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {Nt.Op.size.of(Nt.Cell.pair{Bk.Quan.Q0{}}, x) == Some{w} : Maybe<&2, Nt.Wd>}) : {Some{Nt.Wd.num{2n}} == Some{w} : Maybe<&2, Nt.Wd>}), f)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw1602}:
      size.pair(Bk.Quan.Q1{}, d, a, uw1602, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, ry, (%No.size.pair(x, Bk.Quan.Q1{}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; (%No.size(x, Nt.Cell.pair{Bk.Quan.Q1{}}, d, a) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {Nt.Op.size.of(Nt.Cell.pair{Bk.Quan.Q1{}}, x) == Some{w} : Maybe<&2, Nt.Wd>}) : {Some{Nt.Wd.num{2n}} == Some{w} : Maybe<&2, Nt.Wd>}), f)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw1603}:
      size.pair(Bk.Quan.Q2{}, d, a, uw1603, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, ry, (%No.size.pair(x, Bk.Quan.Q2{}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; (%No.size(x, Nt.Cell.pair{Bk.Quan.Q2{}}, d, a) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {Nt.Op.size.of(Nt.Cell.pair{Bk.Quan.Q2{}}, x) == Some{w} : Maybe<&2, Nt.Wd>}) : {Some{Nt.Wd.num{2n}} == Some{w} : Maybe<&2, Nt.Wd>}), f)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw1604}:
      size.con(d, a, uw1604, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, ry, (%No.size.con(x) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; (%No.size(x, Nt.Cell.con{}, d, a) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {Nt.Op.size.of(Nt.Cell.con{}, x) == Some{w} : Maybe<&2, Nt.Wd>}) : {Some{Nt.Wd.num{2n}} == Some{w} : Maybe<&2, Nt.Wd>}), f)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw1605}:
      size.fun(uw1605, x, d, a, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw1606}:
      size.exp(uw1606, x, d, a, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw1607}:
      size.frame(uw1607, x, d, a, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.ctor{+k}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.ctor{k}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.odd{+k}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.odd{k}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.lab{+k}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.lab{k}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.rfl{}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.opq{}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.nil{}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.nat{+c}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.nat{c}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.word{+c, +x0}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.word{c, x0}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.u32{+x0}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.u32{x0}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.fun{+f}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.fun{f}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.exp{+f}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.exp{f}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.none{}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.hdr{c, f}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.fwd{+a}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.fwd{a}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.adr{+a}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.adr{a}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.num{+c}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.num{c}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.slot{a, c}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.raw{+bs}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.raw{bs}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.flat{ws, pg}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.arr{+ax, +sx, +kx, +uw1608}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.size{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, U32.shrn(hx, 13n)}, st}}, h, l, ps, w, st), w, (%No.size.no(x, Nt.Wd.arr{ax, sx, kx, uw1608}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
