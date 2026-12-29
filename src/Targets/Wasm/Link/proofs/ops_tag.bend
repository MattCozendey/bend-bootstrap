# Link: operations on kinds and flags
# ===================================
#
# For each such operation: when Native gives a result, the code leaves its word (Go.Good).

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../shared/proofs/code.bend as C
import ../../../../Shared/proofs/limits.bend as Lm
import ../../shared/proofs/fixed.bend as Fx
import ../../shared/proofs/frag.bend as Fg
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

def cell.lo(t: Nt.Cell, +d: Bool, +a: Nat, u: Bool, +n: Nu.Nums) -> {Re.Lw(n, Nt.Wd.ptr{t, d, a, u}) == Op.Al(a) : U32}:
  match t u:
    case Nt.Cell.ctor{_, _} False{}:
      {==}
    case Nt.Cell.ctor{_, _} True{}:
      {==}
    case Nt.Cell.pair{_} False{}:
      {==}
    case Nt.Cell.pair{_} True{}:
      {==}
    case Nt.Cell.con{} False{}:
      {==}
    case Nt.Cell.con{} True{}:
      {==}
    case Nt.Cell.fun{} False{}:
      {==}
    case Nt.Cell.fun{} True{}:
      {==}
    case Nt.Cell.exp{} False{}:
      {==}
    case Nt.Cell.exp{} True{}:
      {==}
    case Nt.Cell.frame{} False{}:
      {==}
    case Nt.Cell.frame{} True{}:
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
def cell.move(+t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +b: Nat, +n: Nu.Nums) -> {Re.Hi(n, Nt.Wd.ptr{t, d, a, u}) == Re.Hi(n, Nt.Wd.ptr{t, d, b, u}) : U32}:
  match u:
    case False{}:
      Equal.trans(U32, Re.Hi(n, Nt.Wd.ptr{t, d, a, False{}}), Em.Hi(Lk.Cell.kind(n, t), Em.Wd.ptr.flags(d, Lk.Cell.count(t))), Re.Hi(n, Nt.Wd.ptr{t, d, b, False{}}), Lk.cell.hi(t, d, a, False{}, n),
        Equal.sym(U32, Re.Hi(n, Nt.Wd.ptr{t, d, b, False{}}), Em.Hi(Lk.Cell.kind(n, t), Em.Wd.ptr.flags(d, Lk.Cell.count(t))), Lk.cell.hi(t, d, b, False{}, n)))
    case True{}:
      Equal.trans(U32, Re.Hi(n, Nt.Wd.ptr{t, d, a, True{}}), Em.Hi(Lk.Cell.kind(n, t), Tg.Owned(True{}, Em.Wd.ptr.flags(d, Lk.Cell.count(t)))), Re.Hi(n, Nt.Wd.ptr{t, d, b, True{}}), Lk.cell.hi(t, d, a, True{}, n),
        Equal.sym(U32, Re.Hi(n, Nt.Wd.ptr{t, d, b, True{}}), Em.Hi(Lk.Cell.kind(n, t), Tg.Owned(True{}, Em.Wd.ptr.flags(d, Lk.Cell.count(t)))), Lk.cell.hi(t, d, b, True{}, n)))

# the flag of Data
def cell.data(+t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Held(n, t)) -> {U32.or(Re.Hi(n, Nt.Wd.ptr{t, d, a, u}), 16) == Re.Hi(n, Nt.Wd.ptr{t, True{}, a, u}) : U32}:
  match u:
    case False{}:
      +k = Lk.Cell.kind(n, t)
      +c = Lk.Cell.count(t)
      %Equal.sym(U32, Re.Hi(n, Nt.Wd.ptr{t, d, a, False{}}), Em.Hi(k, Em.Wd.ptr.flags(d, c)), Lk.cell.hi(t, d, a, False{}, n)) : {U32.or(_, 16) == Re.Hi(n, Nt.Wd.ptr{t, True{}, a, False{}}) : U32}
      %Equal.sym(U32, U32.or(Em.Hi(k, Em.Wd.ptr.flags(d, c)), 16), Em.Hi(k, U32.or(Em.Wd.ptr.flags(d, c), 16)), Tg.or(k, Em.Wd.ptr.flags(d, c), 16, Lk.cell.few(t, n, m), Lk.cell.seven(t, d, False{}, n, o), {==})) : {_ == Re.Hi(n, Nt.Wd.ptr{t, True{}, a, False{}}) : U32}
      %Equal.sym(U32, U32.or(Em.Wd.ptr.flags(d, c), 16), Em.Wd.ptr.flags(True{}, c), Tg.owned.more(False{}, d, c, cell.small(t, n, o))) : {Em.Hi(k, _) == Re.Hi(n, Nt.Wd.ptr{t, True{}, a, False{}}) : U32}
      Equal.sym(U32, Re.Hi(n, Nt.Wd.ptr{t, True{}, a, False{}}), Em.Hi(k, Em.Wd.ptr.flags(True{}, c)), Lk.cell.hi(t, True{}, a, False{}, n))
    case True{}:
      +k = Lk.Cell.kind(n, t)
      +c = Lk.Cell.count(t)
      %Equal.sym(U32, Re.Hi(n, Nt.Wd.ptr{t, d, a, True{}}), Em.Hi(k, Tg.Owned(True{}, Em.Wd.ptr.flags(d, c))), Lk.cell.hi(t, d, a, True{}, n)) : {U32.or(_, 16) == Re.Hi(n, Nt.Wd.ptr{t, True{}, a, True{}}) : U32}
      %Equal.sym(U32, U32.or(Em.Hi(k, Tg.Owned(True{}, Em.Wd.ptr.flags(d, c))), 16), Em.Hi(k, U32.or(Tg.Owned(True{}, Em.Wd.ptr.flags(d, c)), 16)), Tg.or(k, Tg.Owned(True{}, Em.Wd.ptr.flags(d, c)), 16, Lk.cell.few(t, n, m), Lk.cell.seven(t, d, True{}, n, o), {==})) : {_ == Re.Hi(n, Nt.Wd.ptr{t, True{}, a, True{}}) : U32}
      %Equal.sym(U32, U32.or(Tg.Owned(True{}, Em.Wd.ptr.flags(d, c)), 16), Tg.Owned(True{}, Em.Wd.ptr.flags(True{}, c)), Tg.owned.more(True{}, d, c, cell.small(t, n, o))) : {Em.Hi(k, _) == Re.Hi(n, Nt.Wd.ptr{t, True{}, a, True{}}) : U32}
      Equal.sym(U32, Re.Hi(n, Nt.Wd.ptr{t, True{}, a, True{}}), Em.Hi(k, Tg.Owned(True{}, Em.Wd.ptr.flags(True{}, c))), Lk.cell.hi(t, True{}, a, True{}, n))

# a pair of the quantity Q1
def pair.q1(q: Bk.Quan, d: Bool, u: Bool) -> {U32.or(U32.and(Em.Hi(Em.Kind.pair(q), Tg.Owned(u, Em.Wd.ptr.flags(d, 2n))), 63), 896) == Em.Hi(7, Em.Wd.ptr.flags(d, 2n)) : U32}:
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

def q1.of(+y: Nt.Wd, +q: Bk.Quan, +d: Bool, +a: Nat, +u: Bool, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, hx, lx), +e: {Some{Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, False{}}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match u:
    case False{}:
      (+ox, +qx) = rx
      +v = {Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, False{}} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, False{}}), qx,
            Go.with(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, False{}})}, st}, h, l, ps, st, v, U32.or(U32.and(Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, False{}}), 63), 896), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, False{}}), (fv, Unit{}), pair.q1(q, d, False{}), {==}, Tw.q1(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, False{}}), st, h, l, r))))
    case True{}:
      (+ox, +qx) = rx
      +v = {Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, False{}} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, True{}}), qx,
            Go.with(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, True{}})}, st}, h, l, ps, st, v, U32.or(U32.and(Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, True{}}), 63), 896), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, True{}}), (fv, Unit{}), pair.q1(q, d, True{}), {==}, Tw.q1(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, True{}}), st, h, l, r))))

def q1(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.q1{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1225}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw1226}:
      q1.of(y, Bk.Quan.Q0{}, d, a, uw1226, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw1227}:
      q1.of(y, Bk.Quan.Q1{}, d, a, uw1227, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw1228}:
      q1.of(y, Bk.Quan.Q2{}, d, a, uw1228, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1229}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1230}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1231}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1232}:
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
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def succ.of(+y: Nt.Wd, +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{c}, hx, lx), +e: {Some{Nt.Wd.nat{1n+c}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.nat{1n+c} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, 2064, U32.from_nat(c), qx,
        ((fv, Unit{}), Tw.succ(p, ps, 2064, c, Lm.fits(1n+c, Re.fit.if(Nt.Nat.fits(1n+c), v, v, fv)), st, h, l, r))))

def succ(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.succ{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1233}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1234}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1235}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1236}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1237}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1238}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1239}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1240}:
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
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def data.of(+y: Nt.Wd, +t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, u}, hx, lx), +e: {Some{Nt.Wd.ptr{t, True{}, a, u}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match u:
    case False{}:
      (+ox, +qx) = rx
      +v = {Nt.Wd.ptr{t, True{}, a, False{}} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), qx,
            Go.with(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}})}, st}, h, l, ps, st, v, U32.or(Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), 16), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), (fv, K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{t, d, a, False{}}) == Some{Nt.Wd.ptr{t, d, a, False{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), ox)), cell.data(t, d, a, False{}, Pc.Pl.n(p), m, K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{t, d, a, False{}}) == Some{Nt.Wd.ptr{t, d, a, False{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), ox)), Equal.trans(U32, Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), Op.Al(a), Re.Lw(Pc.Pl.n(p), v), cell.lo(t, d, a, False{}, Pc.Pl.n(p)), Equal.sym(U32, Re.Lw(Pc.Pl.n(p), v), Op.Al(a), cell.lo(t, True{}, a, False{}, Pc.Pl.n(p)))), Tw.data(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), st, h, l, r))))
    case True{}:
      (+ox, +qx) = rx
      +v = {Nt.Wd.ptr{t, True{}, a, True{}} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), qx,
            Go.with(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}})}, st}, h, l, ps, st, v, U32.or(Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), 16), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), (fv, K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{t, d, a, True{}}) == Some{Nt.Wd.ptr{t, d, a, True{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), ox)), cell.data(t, d, a, True{}, Pc.Pl.n(p), m, K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{t, d, a, True{}}) == Some{Nt.Wd.ptr{t, d, a, True{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), ox)), Equal.trans(U32, Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), Op.Al(a), Re.Lw(Pc.Pl.n(p), v), cell.lo(t, d, a, True{}, Pc.Pl.n(p)), Equal.sym(U32, Re.Lw(Pc.Pl.n(p), v), Op.Al(a), cell.lo(t, True{}, a, True{}, Pc.Pl.n(p)))), Tw.data(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), st, h, l, r))))

def data(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.data{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +uw1241}:
      data.of(y, t, d, a, uw1241, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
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
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def adr.ptr(+y: Nt.Wd, +t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, u}, hx, lx), +e: {Some{Nt.Wd.adr{a}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match u:
    case False{}:
      (+ox, +qx) = rx
      +v = {Nt.Wd.adr{a} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), qx,
            ((fv, Unit{}), (%Equal.sym(U32, Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), Op.Al(a), cell.lo(t, d, a, False{}, Pc.Pl.n(p))) : Op.Gives(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), _}, st}, h, l, ps, Op.Ah(a), Op.Al(a), st); Tw.adr(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), a, Lm.fits8(a, Re.fit.if(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, False{}}, Nt.Wd.ptr{t, d, a, False{}}, K.p2.fst({Nt.Wd.fit(Nt.Wd.ptr{t, d, a, False{}}) == Some{Nt.Wd.ptr{t, d, a, False{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), ox))), st, h, l, r) : Op.Gives(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, False{}})}, st}, h, l, ps, Op.Ah(a), Op.Al(a), st)))))
    case True{}:
      (+ox, +qx) = rx
      +v = {Nt.Wd.adr{a} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), qx,
            ((fv, Unit{}), (%Equal.sym(U32, Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), Op.Al(a), cell.lo(t, d, a, True{}, Pc.Pl.n(p))) : Op.Gives(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), _}, st}, h, l, ps, Op.Ah(a), Op.Al(a), st); Tw.adr(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), a, Lm.fits8(a, Re.fit.if(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, True{}}, Nt.Wd.ptr{t, d, a, True{}}, K.p2.fst({Nt.Wd.fit(Nt.Wd.ptr{t, d, a, True{}}) == Some{Nt.Wd.ptr{t, d, a, True{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), ox))), st, h, l, r) : Op.Gives(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, True{}})}, st}, h, l, ps, Op.Ah(a), Op.Al(a), st)))))

def adr.fwd(+y: Nt.Wd, +a: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.fwd{a}, hx, lx), +e: {Some{Nt.Wd.adr{a}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.adr{a} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, 1664, Op.Al(a), qx,
        ((fv, Unit{}), Tw.adr(p, ps, 1664, a, Lm.fits8(a, Re.fit.if(Nt.Nat.fits8(a), Nt.Wd.fwd{a}, Nt.Wd.fwd{a}, K.p2.fst({Nt.Wd.fit(Nt.Wd.fwd{a}) == Some{Nt.Wd.fwd{a}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.fwd{a}), ox))), st, h, l, r))))

def adr.arr(+y: Nt.Wd, +a: Nat, +u: Bool, +i: Nat, +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.arr{a, i, j, u}, hx, lx), +e: {Some{Nt.Wd.adr{a}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match u:
    case False{}:
      (+ox, +qx) = rx
      +v = {Nt.Wd.adr{a} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Em.Hi(Em.Flat.kind(i, j), Em.Flag.data()), Op.Al(a), qx,
            ((fv, Unit{}), Tw.adr(p, ps, Em.Hi(Em.Flat.kind(i, j), Em.Flag.data()), a, Lm.fits8(a, K.and.l(Nt.Nat.fits8(a), Nt.Flat.fits(i, j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(i, j), Nt.Wd.arr{a, i, j, False{}}, Nt.Wd.arr{a, i, j, False{}}, K.p2.fst({Nt.Wd.fit(Nt.Wd.arr{a, i, j, False{}}) == Some{Nt.Wd.arr{a, i, j, False{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.arr{a, i, j, False{}}), ox)))), st, h, l, r))))
    case True{}:
      (+ox, +qx) = rx
      +v = {Nt.Wd.adr{a} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Em.Hi(Em.Flat.kind(i, j), Tg.Owned(True{}, Em.Flag.data())), Op.Al(a), qx,
            ((fv, Unit{}), Tw.adr(p, ps, Em.Hi(Em.Flat.kind(i, j), Tg.Owned(True{}, Em.Flag.data())), a, Lm.fits8(a, K.and.l(Nt.Nat.fits8(a), Nt.Flat.fits(i, j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(i, j), Nt.Wd.arr{a, i, j, True{}}, Nt.Wd.arr{a, i, j, True{}}, K.p2.fst({Nt.Wd.fit(Nt.Wd.arr{a, i, j, True{}}) == Some{Nt.Wd.arr{a, i, j, True{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.arr{a, i, j, True{}}), ox)))), st, h, l, r))))

def adr(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.adr{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +uw1257}:
      adr.ptr(y, t, d, a, uw1257, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw1258}:
      adr.arr(y, ax, uw1258, sx, kx, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)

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
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1259}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1260}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1261}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1262}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1263}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1264}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1265}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1266}:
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
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def move.of(+t: Nt.Cell, +d: Bool, +b: Nat, +a: Nat, +u: Bool, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, u}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{a}, hy, ly), +e: {Some{Nt.Wd.ptr{t, d, a, u}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st):
  match u:
    case False{}:
      (+ox, +qx) = rx
      (+oy, +qy) = ry
      +v = {Nt.Wd.ptr{t, d, a, False{}} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, 0}, st}}, h, l, ps, v, st), hx, lx, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, False{}}), qx,
          Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, False{}}), 0}, st}}, h, l, ps, v, st), hy, ly, Op.Ah(a), Op.Al(a), qy,
            Go.with(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, False{}}), 0}, st}}, h, l, ps, st, v, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, False{}}), Op.Al(a), (fv, K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{t, d, b, False{}}) == Some{Nt.Wd.ptr{t, d, b, False{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, False{}}), ox)), cell.move(t, d, b, False{}, a, Pc.Pl.n(p)), Equal.sym(U32, Re.Lw(Pc.Pl.n(p), v), Op.Al(a), cell.lo(t, d, a, False{}, Pc.Pl.n(p))), Tw.move(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, False{}}), a, Lm.fits8(a, Re.fit.if(Nt.Nat.fits8(a), v, v, fv)), st, h, l, r)))))
    case True{}:
      (+ox, +qx) = rx
      (+oy, +qy) = ry
      +v = {Nt.Wd.ptr{t, d, a, True{}} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, 0}, st}}, h, l, ps, v, st), hx, lx, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, True{}}), qx,
          Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, True{}}), 0}, st}}, h, l, ps, v, st), hy, ly, Op.Ah(a), Op.Al(a), qy,
            Go.with(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, True{}}), 0}, st}}, h, l, ps, st, v, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, True{}}), Op.Al(a), (fv, K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{t, d, b, True{}}) == Some{Nt.Wd.ptr{t, d, b, True{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, True{}}), ox)), cell.move(t, d, b, True{}, a, Pc.Pl.n(p)), Equal.sym(U32, Re.Lw(Pc.Pl.n(p), v), Op.Al(a), cell.lo(t, d, a, True{}, Pc.Pl.n(p))), Tw.move(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, True{}}), a, Lm.fits8(a, Re.fit.if(Nt.Nat.fits8(a), v, v, fv)), st, h, l, r)))))

def move.y(+u: Bool, y: Nt.Wd, +t: Nt.Cell, +d: Bool, +b: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, u}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.move{}, Nt.Wd.ptr{t, d, b, u}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st):
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1267}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1268}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1269}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1270}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1271}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1272}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1273}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1274}:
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
      move.of(t, d, b, a, u, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)

def move.arr(+i: Nat, +j: Nat, +b: Nat, +a: Nat, +u: Bool, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, u}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{a}, hy, ly), +e: {Some{Nt.Wd.arr{a, i, j, u}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st):
  match u:
    case False{}:
      (+ox, +qx) = rx
      (+oy, +qy) = ry
      +v = {Nt.Wd.arr{a, i, j, False{}} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, 0}, st}}, h, l, ps, v, st), hx, lx, Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, False{}}), qx,
          Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, False{}}), 0}, st}}, h, l, ps, v, st), hy, ly, Op.Ah(a), Op.Al(a), qy,
            Go.with(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, False{}}), 0}, st}}, h, l, ps, st, v, Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, False{}}), Op.Al(a), (fv, Unit{}), {==}, {==}, Tw.move(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, False{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, False{}}), a, Lm.fits8(a, K.and.l(Nt.Nat.fits8(a), Nt.Flat.fits(i, j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(i, j), v, v, fv))), st, h, l, r)))))
    case True{}:
      (+ox, +qx) = rx
      (+oy, +qy) = ry
      +v = {Nt.Wd.arr{a, i, j, True{}} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, 0}, st}}, h, l, ps, v, st), hx, lx, Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, True{}}), qx,
          Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, True{}}), 0}, st}}, h, l, ps, v, st), hy, ly, Op.Ah(a), Op.Al(a), qy,
            Go.with(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, True{}}), 0}, st}}, h, l, ps, st, v, Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, True{}}), Op.Al(a), (fv, Unit{}), {==}, {==}, Tw.move(p, ps, Re.Hi(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, True{}}), Re.Lw(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, True{}}), a, Lm.fits8(a, K.and.l(Nt.Nat.fits8(a), Nt.Flat.fits(i, j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(i, j), v, v, fv))), st, h, l, r)))))

def move.arr.y(+u: Bool, y: Nt.Wd, +i: Nat, +j: Nat, +b: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, u}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.move{}, Nt.Wd.arr{b, i, j, u}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st):
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1275}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1276}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1277}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1278}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1279}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1280}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1281}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1282}:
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
      move.arr(i, j, b, a, u, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), w, e)

def move(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.move{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +uw1283}:
      move.y(uw1283, y, t, d, a, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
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
    case Nt.Wd.arr{+b, +i, +j, +uw1284}:
      move.arr.y(uw1284, y, i, j, b, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)

# Labels
# ------

def cut(+n: Nu.Nums, +k: Tb.Key(), +m: Nu.Made(n)) -> {Fx.Cut(Nu.Lab(n, k)) == Nu.Lab(n, k) : U32}:
  Tg.few.cut(Nu.Lab(n, k), Re.few(n, k, m))

def label.ptr(+y: Nt.Wd, +k: Tb.Key(), +c: Nat, +d: Bool, +a: Nat, +u: Bool, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u}, hx, lx), +e: {Some{Nt.Wd.lab{k}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match u:
    case False{}:
      (+ox, +qx) = rx
      +v = {Nt.Wd.lab{k} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Em.Wd.ptr.flags(d, c)), Op.Al(a), qx,
            Go.with(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Em.Wd.ptr.flags(d, c)), Op.Al(a)}, st}, h, l, ps, st, v, 656, Nu.Lab(Pc.Pl.n(p), k), (fv, K.p2.fst(Nu.Used(Pc.Pl.n(p), k), K.P2({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}), K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), ox))), {==}, Equal.sym(U32, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Nu.Lab(Pc.Pl.n(p), k), cut(Pc.Pl.n(p), k, m)), Tw.label(p, ps, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Em.Wd.ptr.flags(d, c)), Op.Al(a), Nu.Lab(Pc.Pl.n(p), k), Re.lab.kind(Pc.Pl.n(p), k, Em.Wd.ptr.flags(d, c), m, Tg.owned.seven(False{}, d, c, K.p2.snd({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}, K.p2.snd(Nu.Used(Pc.Pl.n(p), k), K.P2({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}), K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), ox))))), st, h, l, r))))
    case True{}:
      (+ox, +qx) = rx
      +v = {Nt.Wd.lab{k} : Nt.Wd}
      +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
      +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
      Go.of(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Owned(True{}, Em.Wd.ptr.flags(d, c))), Op.Al(a), qx,
            Go.with(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Owned(True{}, Em.Wd.ptr.flags(d, c))), Op.Al(a)}, st}, h, l, ps, st, v, 656, Nu.Lab(Pc.Pl.n(p), k), (fv, K.p2.fst(Nu.Used(Pc.Pl.n(p), k), K.P2({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}), K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, True{}}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, True{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, True{}}), ox))), {==}, Equal.sym(U32, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Nu.Lab(Pc.Pl.n(p), k), cut(Pc.Pl.n(p), k, m)), Tw.label(p, ps, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), Tg.Owned(True{}, Em.Wd.ptr.flags(d, c))), Op.Al(a), Nu.Lab(Pc.Pl.n(p), k), Re.lab.kind(Pc.Pl.n(p), k, Tg.Owned(True{}, Em.Wd.ptr.flags(d, c)), m, Tg.owned.seven(True{}, d, c, K.p2.snd({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}, K.p2.snd(Nu.Used(Pc.Pl.n(p), k), K.P2({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}), K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, True{}}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, True{}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, True{}}), ox))))), st, h, l, r))))

def label.ctor(+y: Nt.Wd, +k: Tb.Key(), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.ctor{k}, hx, lx), +e: {Some{Nt.Wd.lab{k}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.lab{k} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16), 0, qx,
        Go.with(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16), 0}, st}, h, l, ps, st, v, 656, Nu.Lab(Pc.Pl.n(p), k), (fv, K.p2.snd({Nt.Wd.fit(Nt.Wd.ctor{k}) == Some{Nt.Wd.ctor{k}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ctor{k}), ox)), {==}, Equal.sym(U32, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Nu.Lab(Pc.Pl.n(p), k), cut(Pc.Pl.n(p), k, m)), Tw.label(p, ps, Em.Hi(Nu.Lab(Pc.Pl.n(p), k), 16), 0, Nu.Lab(Pc.Pl.n(p), k), Re.lab.kind(Pc.Pl.n(p), k, 16, m, {==}), st, h, l, r))))

def label(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.label{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw1285}:
      label.ptr(y, k, c, d, a, uw1285, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1286}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1287}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1288}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1289}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1290}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1291}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1292}:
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
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def odd.of(+y: Nt.Wd, +k: Tb.Key(), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.lab{k}, hx, lx), +e: {Some{Nt.Wd.odd{k}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.odd{k} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, 656, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), qx,
        Go.with(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{656, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k))}, st}, h, l, ps, st, v, Em.Hi(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 0), 0, (fv, K.p2.snd({Nt.Wd.fit(Nt.Wd.lab{k}) == Some{Nt.Wd.lab{k}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.lab{k}), ox)), Equal.cong(U32, U32, x => Em.Hi(x, 0), Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Nu.Lab(Pc.Pl.n(p), k), cut(Pc.Pl.n(p), k, m)), {==}, Tw.odd(p, ps, 656, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), st, h, l, r))))

def odd(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.odd{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1293}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1294}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1295}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1296}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1297}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1298}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1299}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1300}:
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
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def build.bare(+k: Tb.Key(), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.lab{k}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.num{0n}, hy, ly), +e: {Some{Nt.Wd.ctor{k}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  +v = {Nt.Wd.ctor{k} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(y, 7n), 0}, st}}, h, l, ps, v, st), hx, lx, 656, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{U32.shln(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 7n), 0}, st}}, h, l, ps, v, st), hy, ly, 0, 0, qy,
        Go.with(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, 0}, Con{Fg.El.w{U32.shln(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 7n), 0}, st}}, h, l, ps, st, v, Em.Hi(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 16), 0, (fv, K.p2.snd({Nt.Wd.fit(Nt.Wd.lab{k}) == Some{Nt.Wd.lab{k}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.lab{k}), ox)), Equal.cong(U32, U32, x => Em.Hi(x, 16), Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Nu.Lab(Pc.Pl.n(p), k), cut(Pc.Pl.n(p), k, m)), {==}, Tw.build.bare(p, ps, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), st, h, l, r)))))

def build.cell(+k: Tb.Key(), +q: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.lab{k}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.num{1n+q}, hy, ly), +e: {Nt.Op.fit(Nat.is_lt(q, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+q}, False{}, 0n, False{}}) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  +v = {Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+q}, False{}, 0n, False{}} : Nt.Wd}
  +e1 = {Go.it(Nat.is_lt(q, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+q}, False{}, 0n, False{}}, w, Go.take(Nat.is_lt(q, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+q}, False{}, 0n, False{}}, w, e)) : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(y, 7n), 0}, st}}, h, l, ps, v, st), hx, lx, 656, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{U32.shln(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 7n), 0}, st}}, h, l, ps, v, st), hy, ly, 0, U32.from_nat(1n+q), qy,
        Go.with(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(1n+q)}, Con{Fg.El.w{U32.shln(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 7n), 0}, st}}, h, l, ps, st, v, Em.Hi(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Em.Wd.ptr.flags(False{}, 1n+q)), 0, (fv, (K.p2.snd({Nt.Wd.fit(Nt.Wd.lab{k}) == Some{Nt.Wd.lab{k}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.lab{k}), ox), ({==}, Go.ok(Nat.is_lt(q, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+q}, False{}, 0n, False{}}, w, Go.take(Nat.is_lt(q, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+q}, False{}, 0n, False{}}, w, e))))), Equal.cong(U32, U32, x => Em.Hi(x, Em.Wd.ptr.flags(False{}, 1n+q)), Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Nu.Lab(Pc.Pl.n(p), k), cut(Pc.Pl.n(p), k, m)), {==}, Tw.build.cell(p, ps, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), q, Go.ok(Nat.is_lt(q, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+q}, False{}, 0n, False{}}, w, Go.take(Nat.is_lt(q, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+q}, False{}, 0n, False{}}, w, e)), st, h, l, r)))))

def build.num(c: Nat, +k: Tb.Key(), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.lab{k}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.num{c}, hy, ly), +e: {Nt.Op.build.of(k, c) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st):
  match c:
    case 0n:
      build.bare(k, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case 1n++q:
      build.cell(k, q, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)

def build.y(y: Nt.Wd, +k: Tb.Key(), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.lab{k}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.build{}, Nt.Wd.lab{k}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st):
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1301}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1302}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1303}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1304}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1305}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1306}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1307}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1308}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{+c}:
      build.num(c, k, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)

def build(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.build{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, uw1309}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1310}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1311}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1312}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1313}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1314}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1315}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1316}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{+k}:
      build.y(y, k, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), w, e)

# The U32 of a number
# -------------------

# the code of Op.u32_of_num: the tag of a U32 on a number of 32 bits
def u32_of_num.code(+p: Pc.Pl, +ps: Pc.Is(), +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Op.Gives(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, lx}, st}, h, l, ps, 2192, lx, st):
  Op.as(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, lx}, st}, h, l, ps, st, U32.or(0, 2192), U32.or(lx, 0), 2192, lx, {==}, H.u32.or.zero(lx),
    Pc.frag(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{0, lx}, st}, h, l, Con{Fg.El.w{U32.or(0, 2192), U32.or(lx, 0)}, st}, h, l, r, {==}, {==}))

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
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}:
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
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
