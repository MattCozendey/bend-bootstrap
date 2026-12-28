# Link: operations on kinds and flags
# ===================================
#
# For each such operation: when Native gives a result, the code leaves its word (Go.Good).

import Base
import ../../../Book/impl.bend as Bk
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/code.bend as C
import ../../shared/wasm/limits.bend as Lm
import ../../shared/wasm/fixed.bend as Fx
import ../../shared/wasm/frag.bend as Fg
import ./table.bend as Tb
import ./nums.bend as Nu
import ./tag.bend as Tg
import ./rel.bend as Re
import ./look.bend as Lk
import ./place.bend as Pc
import ./sim_op.bend as Op
import ./sim_op2.bend as Tw
import ./good.bend as Go

# Cells
# -----

def cell.lo(t: Nt.Cell, +d: Bool, +a: Nat, +n: Nu.Nums) -> {Re.Lw(n, Nt.Wd.ptr{t, d, a}) == Op.Al(a) : U32}:
  match t:
    case Nt.Cell.ctor{_, _}:
      {==}
    case Nt.Cell.pair{_}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.frame{}:
      {==}

def cell.small(t: Nt.Cell, +n: Nu.Nums, h: Re.Held(n, t)) -> {Nat.is_lt(Lk.Cell.count(t), 16n) == True{} : Bool}:
  match t:
    case Nt.Cell.ctor{_, _}:
      (_, h2) = h
      (_, x) = h2
      x
    case Nt.Cell.pair{_}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.frame{}:
      {==}

# the address of a pointer is not in its high half
def cell.move(+t: Nt.Cell, +d: Bool, +a: Nat, +b: Nat, +n: Nu.Nums) -> {Re.Hi(n, Nt.Wd.ptr{t, d, a}) == Re.Hi(n, Nt.Wd.ptr{t, d, b}) : U32}:
  Equal.trans(U32, Re.Hi(n, Nt.Wd.ptr{t, d, a}), Em.Hi(Lk.Cell.kind(n, t), Em.Wd.ptr.flags(d, Lk.Cell.count(t))), Re.Hi(n, Nt.Wd.ptr{t, d, b}), Lk.cell.hi(t, d, a, n),
    Equal.sym(U32, Re.Hi(n, Nt.Wd.ptr{t, d, b}), Em.Hi(Lk.Cell.kind(n, t), Em.Wd.ptr.flags(d, Lk.Cell.count(t))), Lk.cell.hi(t, d, b, n)))

# the flag of Data
def cell.data(+t: Nt.Cell, +d: Bool, +a: Nat, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Held(n, t)) -> {U32.or(Re.Hi(n, Nt.Wd.ptr{t, d, a}), 16) == Re.Hi(n, Nt.Wd.ptr{t, True{}, a}) : U32}:
  +k = Lk.Cell.kind(n, t)
  +c = Lk.Cell.count(t)
  %Equal.sym(U32, Re.Hi(n, Nt.Wd.ptr{t, d, a}), Em.Hi(k, Em.Wd.ptr.flags(d, c)), Lk.cell.hi(t, d, a, n)) : {U32.or(_, 16) == Re.Hi(n, Nt.Wd.ptr{t, True{}, a}) : U32}
  %Equal.sym(U32, U32.or(Em.Hi(k, Em.Wd.ptr.flags(d, c)), 16), Em.Hi(k, U32.or(Em.Wd.ptr.flags(d, c), 16)), Tg.or(k, Em.Wd.ptr.flags(d, c), 16, Lk.cell.few(t, n, m), Lk.cell.six(t, d, n, o), {==})) : {_ == Re.Hi(n, Nt.Wd.ptr{t, True{}, a}) : U32}
  %Equal.sym(U32, U32.or(Em.Wd.ptr.flags(d, c), 16), Em.Wd.ptr.flags(True{}, c), Tg.flags.more(d, c, cell.small(t, n, o))) : {Em.Hi(k, _) == Re.Hi(n, Nt.Wd.ptr{t, True{}, a}) : U32}
  Equal.sym(U32, Re.Hi(n, Nt.Wd.ptr{t, True{}, a}), Em.Hi(k, Em.Wd.ptr.flags(True{}, c)), Lk.cell.hi(t, True{}, a, n))

# a pair of the quantity Q1
def pair.q1(q: Bk.Quan, d: Bool) -> {U32.or(U32.and(Em.Hi(Em.Kind.pair(q), Em.Wd.ptr.flags(d, 2n)), 63), 448) == Em.Hi(7, Em.Wd.ptr.flags(d, 2n)) : U32}:
  match q d:
    case Bk.Quan.Q0{} True{}:
      {==}
    case Bk.Quan.Q0{} False{}:
      {==}
    case Bk.Quan.Q1{} True{}:
      {==}
    case Bk.Quan.Q1{} False{}:
      {==}
    case Bk.Quan.Q2{} True{}:
      {==}
    case Bk.Quan.Q2{} False{}:
      {==}

def q1.of(+y: Nt.Wd, +q: Bk.Quan, +d: Bool, +a: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a}, hx, lx), +e: {Some{Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a}), qx,
        Go.with(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a})}, st}, h, l, ps, st, v, U32.or(U32.and(Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a}), 63), 448), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a}), (fv, Unit{}), pair.q1(q, d), {==}, Tw.q1(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a}), st, h, l, r))))

def q1(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.q1{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      q1.of(y, Bk.Quan.Q0{}, d, a, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      q1.of(y, Bk.Quan.Q1{}, d, a, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      q1.of(y, Bk.Quan.Q2{}, d, a, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def succ.of(+y: Nt.Wd, +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{c}, hx, lx), +e: {Some{Nt.Wd.nat{1n+c}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.nat{1n+c} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, 1040, U32.from_nat(c), qx,
        ((fv, Unit{}), Tw.succ(p, ps, 1040, c, Lm.fits(1n+c, Re.fit.if(Nt.Nat.fits(1n+c), v, v, fv)), st, h, l, r))))

def succ(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.succ{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{+c}:
      succ.of(y, c, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def data.of(+y: Nt.Wd, +t: Nt.Cell, +d: Bool, +a: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a}, hx, lx), +e: {Some{Nt.Wd.ptr{t, True{}, a}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.ptr{t, True{}, a} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a}), qx,
        Go.with(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a})}, st}, h, l, ps, st, v, U32.or(Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a}), 16), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a}), (fv, K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{t, d, a}) == Some{Nt.Wd.ptr{t, d, a}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a}), ox)), cell.data(t, d, a, Pc.Pl.n(p), m, K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{t, d, a}) == Some{Nt.Wd.ptr{t, d, a}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a}), ox)), Equal.trans(U32, Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a}), Op.Al(a), Re.Lw(Pc.Pl.n(p), v), cell.lo(t, d, a, Pc.Pl.n(p)), Equal.sym(U32, Re.Lw(Pc.Pl.n(p), v), Op.Al(a), cell.lo(t, True{}, a, Pc.Pl.n(p)))), Tw.data(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a}), st, h, l, r))))

def data(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.data{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{+t, +d, +a}:
      data.of(y, t, d, a, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def adr.ptr(+y: Nt.Wd, +t: Nt.Cell, +d: Bool, +a: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a}, hx, lx), +e: {Some{Nt.Wd.adr{a}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.adr{a} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a}), qx,
        ((fv, Unit{}), (%Equal.sym(U32, Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a}), Op.Al(a), cell.lo(t, d, a, Pc.Pl.n(p))) : Op.Gives(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a}), _}, st}, h, l, ps, Op.Ah(a), Op.Al(a), st); Tw.adr(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a}), a, Lm.fits8(a, Re.fit.if(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a}, Nt.Wd.ptr{t, d, a}, K.p2.fst({Nt.Wd.fit(Nt.Wd.ptr{t, d, a}) == Some{Nt.Wd.ptr{t, d, a}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a}), ox))), st, h, l, r) : Op.Gives(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a})}, st}, h, l, ps, Op.Ah(a), Op.Al(a), st)))))

def adr.fwd(+y: Nt.Wd, +a: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.fwd{a}, hx, lx), +e: {Some{Nt.Wd.adr{a}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.adr{a} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, 832, Op.Al(a), qx,
        ((fv, Unit{}), Tw.adr(p, ps, 832, a, Lm.fits8(a, Re.fit.if(Nt.Nat.fits8(a), Nt.Wd.fwd{a}, Nt.Wd.fwd{a}, K.p2.fst({Nt.Wd.fit(Nt.Wd.fwd{a}) == Some{Nt.Wd.fwd{a}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.fwd{a}), ox))), st, h, l, r))))

def adr.arr(+y: Nt.Wd, +a: Nat, +i: Nat, +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.arr{a, i, j}, hx, lx), +e: {Some{Nt.Wd.adr{a}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.adr{a} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Em.Hi(Em.Flat.kind(i, j), Em.Flag.data()), Op.Al(a), qx,
        ((fv, Unit{}), Tw.adr(p, ps, Em.Hi(Em.Flat.kind(i, j), Em.Flag.data()), a, Lm.fits8(a, K.and.l(Nt.Nat.fits8(a), Nt.Flat.fits(i, j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(i, j), Nt.Wd.arr{a, i, j}, Nt.Wd.arr{a, i, j}, K.p2.fst({Nt.Wd.fit(Nt.Wd.arr{a, i, j}) == Some{Nt.Wd.arr{a, i, j}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.arr{a, i, j}), ox)))), st, h, l, r))))

def adr(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.adr{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{+t, +d, +a}:
      adr.ptr(y, t, d, a, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{+a}:
      adr.fwd(y, a, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      adr.arr(y, ax, sx, kx, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)

def fwd.of(+y: Nt.Wd, +a: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{a}, hx, lx), +e: {Some{Nt.Wd.fwd{a}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.fwd{a} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Op.Ah(a), Op.Al(a), qx,
        ((fv, Unit{}), Tw.fwd(p, ps, a, Lm.fits8(a, Re.fit.if(Nt.Nat.fits8(a), v, v, fv)), st, h, l, r))))

def fwd(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.fwd{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{+a}:
      fwd.of(y, a, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def move.of(+t: Nt.Cell, +d: Bool, +b: Nat, +a: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{a}, hy, ly), +e: {Some{Nt.Wd.ptr{t, d, a}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  +v = {Nt.Wd.ptr{t, d, a} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, 0}, st}}, h, l, ps, v, st), hx, lx, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b}), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b}), 0}, st}}, h, l, ps, v, st), hy, ly, Op.Ah(a), Op.Al(a), qy,
        Go.with(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b}), 0}, st}}, h, l, ps, st, v, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b}), Op.Al(a), (fv, K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{t, d, b}) == Some{Nt.Wd.ptr{t, d, b}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b}), ox)), cell.move(t, d, b, a, Pc.Pl.n(p)), Equal.sym(U32, Re.Lw(Pc.Pl.n(p), v), Op.Al(a), cell.lo(t, d, a, Pc.Pl.n(p))), Tw.move(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b}), a, Lm.fits8(a, Re.fit.if(Nt.Nat.fits8(a), v, v, fv)), st, h, l, r)))))

def move.y(y: Nt.Wd, +t: Nt.Cell, +d: Bool, +b: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.move{}, Nt.Wd.ptr{t, d, b}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st):
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{+a}:
      move.of(t, d, b, a, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)

def move.arr(+i: Nat, +j: Nat, +b: Nat, +a: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.arr{b, i, j}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{a}, hy, ly), +e: {Some{Nt.Wd.arr{a, i, j}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  +v = {Nt.Wd.arr{a, i, j} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, 0}, st}}, h, l, ps, v, st), hx, lx, Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j}), Re.Lw(Pc.Pl.n(p), Nt.Wd.arr{b, i, j}), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j}), 0}, st}}, h, l, ps, v, st), hy, ly, Op.Ah(a), Op.Al(a), qy,
        Go.with(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j}), 0}, st}}, h, l, ps, st, v, Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j}), Op.Al(a), (fv, Unit{}), {==}, {==}, Tw.move(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j}), Re.Lw(Pc.Pl.n(p), Nt.Wd.arr{b, i, j}), a, Lm.fits8(a, K.and.l(Nt.Nat.fits8(a), Nt.Flat.fits(i, j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(i, j), v, v, fv))), st, h, l, r)))))

def move.arr.y(y: Nt.Wd, +i: Nat, +j: Nat, +b: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.arr{b, i, j}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.move{}, Nt.Wd.arr{b, i, j}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st):
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{+a}:
      move.arr(i, j, b, a, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)

def move(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.move{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{+t, +d, +a}:
      move.y(y, t, d, a, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{+b, +i, +j}:
      move.arr.y(y, i, j, b, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)

# Labels
# ------

def cut(+n: Nu.Nums, +k: Tb.Key(), +m: Nu.Made(n)) -> {Fx.Cut(Nu.Lab(n, k)) == Nu.Lab(n, k) : U32}:
  Tg.few.cut(Nu.Lab(n, k), Re.few(n, k, m))

def label.ptr(+y: Nt.Wd, +k: Tb.Key(), +c: Nat, +d: Bool, +a: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, hx, lx), +e: {Some{Nt.Wd.lab{k}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.lab{k} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Em.Wd.ptr.flags(d, c)), Op.Al(a), qx,
        Go.with(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Em.Wd.ptr.flags(d, c)), Op.Al(a)}, st}, h, l, ps, st, v, 336, Nu.Lab(Pc.Pl.n(p), k), (fv, K.p2.fst(Nu.Used(Pc.Pl.n(p), k), K.P2({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}), K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), ox))), {==}, Equal.sym(U32, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Nu.Lab(Pc.Pl.n(p), k), cut(Pc.Pl.n(p), k, m)), Tw.label(p, ps, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Em.Wd.ptr.flags(d, c)), Op.Al(a), Nu.Lab(Pc.Pl.n(p), k), Re.lab.kind(Pc.Pl.n(p), k, Em.Wd.ptr.flags(d, c), m, Tg.flags.six(d, c, K.p2.snd({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}, K.p2.snd(Nu.Used(Pc.Pl.n(p), k), K.P2({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}), K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), ox))))), st, h, l, r))))

def label.ctor(+y: Nt.Wd, +k: Tb.Key(), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.ctor{k}, hx, lx), +e: {Some{Nt.Wd.lab{k}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.lab{k} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16), 0, qx,
        Go.with(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16), 0}, st}, h, l, ps, st, v, 336, Nu.Lab(Pc.Pl.n(p), k), (fv, K.p2.snd({Nt.Wd.fit(Nt.Wd.ctor{k}) == Some{Nt.Wd.ctor{k}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ctor{k}), ox)), {==}, Equal.sym(U32, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Nu.Lab(Pc.Pl.n(p), k), cut(Pc.Pl.n(p), k, m)), Tw.label(p, ps, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16), 0, Nu.Lab(Pc.Pl.n(p), k), Re.lab.kind(Pc.Pl.n(p), k, 16, m, {==}), st, h, l, r))))

def label(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.label{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      label.ptr(y, k, c, d, a, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{+k}:
      label.ctor(y, k, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def odd.of(+y: Nt.Wd, +k: Tb.Key(), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.lab{k}, hx, lx), +e: {Some{Nt.Wd.odd{k}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.odd{k} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, 336, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), qx,
        Go.with(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{336, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k))}, st}, h, l, ps, st, v, Em.Hi(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 0), 0, (fv, K.p2.snd({Nt.Wd.fit(Nt.Wd.lab{k}) == Some{Nt.Wd.lab{k}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.lab{k}), ox)), Equal.cong(U32, U32, x => Em.Hi(x, 0), Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Nu.Lab(Pc.Pl.n(p), k), cut(Pc.Pl.n(p), k, m)), {==}, Tw.odd(p, ps, 336, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), st, h, l, r))))

def odd(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.odd{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{+k}:
      odd.of(y, k, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def build.bare(+k: Tb.Key(), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.lab{k}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.num{0n}, hy, ly), +e: {Some{Nt.Wd.ctor{k}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  +v = {Nt.Wd.ctor{k} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(y, 6n), 0}, st}}, h, l, ps, v, st), hx, lx, 336, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{U32.shln(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 6n), 0}, st}}, h, l, ps, v, st), hy, ly, 0, 0, qy,
        Go.with(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, 0}, Con{Fg.El.w{U32.shln(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 6n), 0}, st}}, h, l, ps, st, v, Em.Hi(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 16), 0, (fv, K.p2.snd({Nt.Wd.fit(Nt.Wd.lab{k}) == Some{Nt.Wd.lab{k}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.lab{k}), ox)), Equal.cong(U32, U32, x => Em.Hi(x, 16), Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Nu.Lab(Pc.Pl.n(p), k), cut(Pc.Pl.n(p), k, m)), {==}, Tw.build.bare(p, ps, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), st, h, l, r)))))

def build.cell(+k: Tb.Key(), +q: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.lab{k}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.num{1n+q}, hy, ly), +e: {Nt.Op.fit(Nat.is_lt(q, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+q}, False{}, 0n}) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  +v = {Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+q}, False{}, 0n} : Nt.Wd}
  +e1 = {Go.it(Nat.is_lt(q, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+q}, False{}, 0n}, w, Go.take(Nat.is_lt(q, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+q}, False{}, 0n}, w, e)) : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(y, 6n), 0}, st}}, h, l, ps, v, st), hx, lx, 336, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{U32.shln(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 6n), 0}, st}}, h, l, ps, v, st), hy, ly, 0, U32.from_nat(1n+q), qy,
        Go.with(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(1n+q)}, Con{Fg.El.w{U32.shln(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 6n), 0}, st}}, h, l, ps, st, v, Em.Hi(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Em.Wd.ptr.flags(False{}, 1n+q)), 0, (fv, (K.p2.snd({Nt.Wd.fit(Nt.Wd.lab{k}) == Some{Nt.Wd.lab{k}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.lab{k}), ox), ({==}, Go.ok(Nat.is_lt(q, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+q}, False{}, 0n}, w, Go.take(Nat.is_lt(q, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+q}, False{}, 0n}, w, e))))), Equal.cong(U32, U32, x => Em.Hi(x, Em.Wd.ptr.flags(False{}, 1n+q)), Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Nu.Lab(Pc.Pl.n(p), k), cut(Pc.Pl.n(p), k, m)), {==}, Tw.build.cell(p, ps, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), q, Go.ok(Nat.is_lt(q, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+q}, False{}, 0n}, w, Go.take(Nat.is_lt(q, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+q}, False{}, 0n}, w, e)), st, h, l, r)))))

def build.num(c: Nat, +k: Tb.Key(), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.lab{k}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.num{c}, hy, ly), +e: {Nt.Op.build.of(k, c) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st):
  match c:
    case 0n:
      build.bare(k, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case 1n++q:
      build.cell(k, q, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)

def build.y(y: Nt.Wd, +k: Tb.Key(), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.lab{k}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.build{}, Nt.Wd.lab{k}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st):
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{+c}:
      build.num(c, k, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)

def build(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.build{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{+k}:
      build.y(y, k, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 6n), 0}, st}}, h, l, ps, w, st), w, e)

# The U32 of a number
# -------------------

# the code of Op.u32_of_num: the tag of a U32 on a number of 32 bits
def u32_of_num.code(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, lx}, st}, h, l, ps, 1104, lx, st):
  Op.as(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, lx}, st}, h, l, ps, st, U32.or(0, 1104), U32.or(lx, 0), 1104, lx, {==}, H.u32.or.zero(lx),
    Pc.frag(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{1104, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{0, lx}, st}, h, l, Con{Fg.El.w{U32.or(0, 1104), U32.or(lx, 0)}, st}, h, l, r, {==}, {==}))

def u32_of_num.ok(u: U32, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +qx: K.P2({hx == 0 : U32}, {lx == u : U32}), +e: {Nt.Op.u32.of(True{}, u) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match u:
    case U32{+x0}:
      +v = {Nt.Wd.u32{x0} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, 0, U32{x0}, qx,
          ((fv, Unit{}), u32_of_num.code(p, ps, U32{x0}, st, h, l, r))))

def u32_of_num.if(b: Bool, +n: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.num{n}, hx, lx), +e: {Nt.Op.u32.of(b, U32.from_nat(n)) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match b:
    case True{}:
      (_, +qx) = rx
      u32_of_num.ok(U32.from_nat(n), p, ps, hx, lx, st, h, l, w, r, qx, e, f)
    case False{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

# the code of Op.u32_of_num, the tag of a U32 on the number, gives the word of the U32 that
# Native gives, when the number has 32 bits
def u32_of_num(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.u32_of_num{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{+n}:
      u32_of_num.if(Nat.is_eq(U32.to_nat(U32.from_nat(n)), n), n, p, ps, hx, lx, st, h, l, w, r, rx, e, f)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
