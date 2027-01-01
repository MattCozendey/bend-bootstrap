# Link: operations on kinds and flags
# ===================================
#
# For each such operation: when Native gives a result, the code leaves its word (Go.Good).

import Base
import ../../../../Book/impl.bend as Bk
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/fixed.bend as Fx
import ../../shared/proofs/frag.bend as Fg
import ./table.bend as Tb
import ./nums.bend as Nu
import ./tag.bend as Tg
import ./rel.bend as Re
import ./look.bend as Lk
import ./place.bend as Pc
import ./sim_op.bend as Op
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

# Labels
# ------

def cut(+n: Nu.Nums, +k: Tb.Key(), +m: Nu.Made(n)) -> {Fx.Cut(Nu.Lab(n, k)) == Nu.Lab(n, k) : U32}:
  Tg.few.cut(Nu.Lab(n, k), Re.few(n, k, m))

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
