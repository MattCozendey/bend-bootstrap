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
import ../../../../Compiler/Native/proofs/limits.bend as Lm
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
import ./ops_view.bend as Vw

# Helpers
# -------

def go1(+op: Nt.Op, +w0: Nt.Wd, +v: Nt.Wd, +w: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32,
  +rx: Re.Whole(Pc.Pl.n(p), w0, hx, lx), +e: {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>},
  body: @+ox: Re.Ok(Pc.Pl.n(p), w0) -> @+fv: {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>} ->
    Go.Good(p, Em.Op.fin(op, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w0), Re.Lw(Pc.Pl.n(p), w0)}, st}, h, l, ps, v, st)) ->
  Go.Good(p, Em.Op.fin(op, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  Go.of(p, Em.Op.fin(op, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(op, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, Re.Hi(Pc.Pl.n(p), w0), Re.Lw(Pc.Pl.n(p), w0), qx,
      body(ox, Go.fit(v, w, e, f))))

def arr.lo(+a: Nat, +i: Nat, +j: Nat, u: Bool, +n: Nu.Nums) -> {Re.Lw(n, Nt.Wd.arr{a, i, j, u}) == Op.Al(a) : U32}:
  match u:
    case False{}:
      {==}
    case True{}:
      {==}

def arr.move(+a: Nat, +b: Nat, +i: Nat, +j: Nat, u: Bool, +n: Nu.Nums) -> {Re.Hi(n, Nt.Wd.arr{b, i, j, u}) == Re.Hi(n, Nt.Wd.arr{a, i, j, u}) : U32}:
  match u:
    case False{}:
      {==}
    case True{}:
      {==}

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
  +h = Em.Hi(Lk.Cell.kind(n, t), Tg.Owned(u, Em.Wd.ptr.flags(d, Lk.Cell.count(t))))
  Equal.trans(U32, Re.Hi(n, Nt.Wd.ptr{t, d, a, u}), h, Re.Hi(n, Nt.Wd.ptr{t, d, b, u}), Lk.cell.hi(t, d, a, u, n),
    Equal.sym(U32, Re.Hi(n, Nt.Wd.ptr{t, d, b, u}), h, Lk.cell.hi(t, d, b, u, n)))

# the flag of Data
def cell.data(+t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +n: Nu.Nums, +m: Nu.Made(n), +o: Re.Held(n, t)) -> {U32.or(Re.Hi(n, Nt.Wd.ptr{t, d, a, u}), 16) == Re.Hi(n, Nt.Wd.ptr{t, True{}, a, u}) : U32}:
  +k = Lk.Cell.kind(n, t)
  +c = Lk.Cell.count(t)
  +f0 = Tg.Owned(u, Em.Wd.ptr.flags(d, c))
  +f1 = Tg.Owned(u, Em.Wd.ptr.flags(True{}, c))
  %Equal.sym(U32, Re.Hi(n, Nt.Wd.ptr{t, d, a, u}), Em.Hi(k, f0), Lk.cell.hi(t, d, a, u, n)) : {U32.or(_, 16) == Re.Hi(n, Nt.Wd.ptr{t, True{}, a, u}) : U32}
  %Equal.sym(U32, U32.or(Em.Hi(k, f0), 16), Em.Hi(k, U32.or(f0, 16)), Tg.or(k, f0, 16, Lk.cell.few(t, n, m), Lk.cell.seven(t, d, u, n, o), {==})) : {_ == Re.Hi(n, Nt.Wd.ptr{t, True{}, a, u}) : U32}
  %Equal.sym(U32, U32.or(f0, 16), f1, Tg.owned.more(u, d, c, cell.small(t, n, o))) : {Em.Hi(k, _) == Re.Hi(n, Nt.Wd.ptr{t, True{}, a, u}) : U32}
  Equal.sym(U32, Re.Hi(n, Nt.Wd.ptr{t, True{}, a, u}), Em.Hi(k, f1), Lk.cell.hi(t, True{}, a, u, n))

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

def q1.of(+q: Bk.Quan, +d: Bool, +a: Nat, +u: Bool, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, hx, lx), +e: {Some{Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, False{}}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  +w0 = {Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u} : Nt.Wd}
  +v = {Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, False{}} : Nt.Wd}
  go1(Nt.Op.q1{}, w0, v, w, p, ps, hx, lx, st, h, l, rx, e, f, +_ => +fv =>
    Go.with(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w0), Re.Lw(Pc.Pl.n(p), w0)}, st}, h, l, ps, st, v, U32.or(U32.and(Re.Hi(Pc.Pl.n(p), w0), 63), 896), Re.Lw(Pc.Pl.n(p), w0), (fv, Unit{}),
      (%Equal.sym(U32, Re.Hi(Pc.Pl.n(p), w0), Em.Hi(Em.Kind.pair(q), Tg.Owned(u, Em.Wd.ptr.flags(d, 2n))), Lk.cell.hi(Nt.Cell.pair{q}, d, a, u, Pc.Pl.n(p))) : {U32.or(U32.and(_, 63), 896) == Em.Hi(7, Em.Wd.ptr.flags(d, 2n)) : U32}; pair.q1(q, d, u)),
      cell.lo(Nt.Cell.pair{q}, d, a, u, Pc.Pl.n(p)), Tw.q1(p, ps, Re.Hi(Pc.Pl.n(p), w0), Re.Lw(Pc.Pl.n(p), w0), st, h, l, r)))

def q1.cell(t: Nt.Cell, +y: Nt.Wd, +d: Bool, +a: Nat, +u: Bool, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, u}, hx, lx), +e: {Nt.Op.calc(Nt.Op.q1{}, Nt.Wd.ptr{t, d, a, u}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match t:
    case Nt.Cell.pair{+q}:
      q1.of(q, d, a, u, p, ps, hx, lx, st, h, l, w, r, rx, e, f)
    case Nt.Cell.ctor{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Cell.con{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Cell.fun{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Cell.exp{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Cell.frame{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def q1(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.q1{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.q1{}, v, y), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.q1{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), e,
    +t => +d => +a => +u => Vw.Hit{+e => +rx => q1.cell(t, y, d, a, u, p, ps, hx, lx, st, h, l, w, r, rx, e, f)}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    _ => _ => _ => _ => Vw.Miss{{==}})(rx)

def succ(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.succ{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.succ{}, v, y), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.succ{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}},
    +c => Vw.Hit{+e => +rx => go1(Nt.Op.succ{}, Nt.Wd.nat{c}, Nt.Wd.nat{1n+c}, w, p, ps, hx, lx, st, h, l, rx, e, f, +_ => +fv => ((fv, Unit{}), Tw.succ(p, ps, 2064, c, Lm.fits(1n+c, Re.fit.if(Nt.Nat.fits(1n+c), Nt.Wd.nat{1n+c}, Nt.Wd.nat{1n+c}, fv)), st, h, l, r)))},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => _ => _ => _ => Vw.Miss{{==}})(rx)

def data.of(+t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, u}, hx, lx), +e: {Some{Nt.Wd.ptr{t, True{}, a, u}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  +w0 = {Nt.Wd.ptr{t, d, a, u} : Nt.Wd}
  +v = {Nt.Wd.ptr{t, True{}, a, u} : Nt.Wd}
  go1(Nt.Op.data{}, w0, v, w, p, ps, hx, lx, st, h, l, rx, e, f, +ox => +fv =>
    +snd = K.p2.snd({Nt.Wd.fit(w0) == Some{w0} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), w0), ox)
    Go.with(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w0), Re.Lw(Pc.Pl.n(p), w0)}, st}, h, l, ps, st, v, U32.or(Re.Hi(Pc.Pl.n(p), w0), 16), Re.Lw(Pc.Pl.n(p), w0), (fv, snd),
      cell.data(t, d, a, u, Pc.Pl.n(p), m, snd), Equal.trans(U32, Re.Lw(Pc.Pl.n(p), w0), Op.Al(a), Re.Lw(Pc.Pl.n(p), v), cell.lo(t, d, a, u, Pc.Pl.n(p)), Equal.sym(U32, Re.Lw(Pc.Pl.n(p), v), Op.Al(a), cell.lo(t, True{}, a, u, Pc.Pl.n(p)))),
      Tw.data(p, ps, Re.Hi(Pc.Pl.n(p), w0), Re.Lw(Pc.Pl.n(p), w0), st, h, l, r)))

def data(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.data{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.data{}, v, y), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), e,
    +t => +d => +a => +u => Vw.Hit{+e => +rx => data.of(t, d, a, u, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    _ => _ => _ => _ => Vw.Miss{{==}})(rx)

def adr.of(+w0: Nt.Wd, +a: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Whole(Pc.Pl.n(p), w0, hx, lx), +e: {Some{Nt.Wd.adr{a}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>},
  lo: {Re.Lw(Pc.Pl.n(p), w0) == Op.Al(a) : U32}, fit: @+ox: Re.Ok(Pc.Pl.n(p), w0) -> {Nt.Nat.fits8(a) == True{} : Bool}) -> Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  go1(Nt.Op.adr{}, w0, Nt.Wd.adr{a}, w, p, ps, hx, lx, st, h, l, rx, e, f, +ox => +fv =>
    ((fv, Unit{}), (%Equal.sym(U32, Re.Lw(Pc.Pl.n(p), w0), Op.Al(a), lo) : Op.Gives(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w0), _}, st}, h, l, ps, Op.Ah(a), Op.Al(a), st);
      Tw.adr(p, ps, Re.Hi(Pc.Pl.n(p), w0), a, Lm.fits8(a, fit(ox)), st, h, l, r))))

def adr(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.adr{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.adr{}, v, y), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.adr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), e,
    +t => +d => +a => +u => Vw.Hit{+e => +rx => adr.of(Nt.Wd.ptr{t, d, a, u}, a, p, ps, hx, lx, st, h, l, w, r, rx, e, f, cell.lo(t, d, a, u, Pc.Pl.n(p)), +ox => Re.fit.if(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, u}, Nt.Wd.ptr{t, d, a, u}, K.p2.fst({Nt.Wd.fit(Nt.Wd.ptr{t, d, a, u}) == Some{Nt.Wd.ptr{t, d, a, u}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, u}), ox)))},
    _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    +a => Vw.Hit{+e => +rx => adr.of(Nt.Wd.fwd{a}, a, p, ps, hx, lx, st, h, l, w, r, rx, e, f, {==}, +ox => Re.fit.if(Nt.Nat.fits8(a), Nt.Wd.fwd{a}, Nt.Wd.fwd{a}, K.p2.fst({Nt.Wd.fit(Nt.Wd.fwd{a}) == Some{Nt.Wd.fwd{a}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.fwd{a}), ox)))},
    _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    +ax => +sx => +kx => +u => Vw.Hit{+e => +rx => adr.of(Nt.Wd.arr{ax, sx, kx, u}, ax, p, ps, hx, lx, st, h, l, w, r, rx, e, f, arr.lo(ax, sx, kx, u, Pc.Pl.n(p)), +ox => K.and.l(Nt.Nat.fits8(ax), Nt.Flat.fits(sx, kx), Re.fit.if(Nt.Nat.fits8(ax) && Nt.Flat.fits(sx, kx), Nt.Wd.arr{ax, sx, kx, u}, Nt.Wd.arr{ax, sx, kx, u}, K.p2.fst({Nt.Wd.fit(Nt.Wd.arr{ax, sx, kx, u}) == Some{Nt.Wd.arr{ax, sx, kx, u}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.arr{ax, sx, kx, u}), ox))))})(rx)

def fwd(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.fwd{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.fwd{}, v, y), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +a => Vw.Hit{+e => +rx => go1(Nt.Op.fwd{}, Nt.Wd.adr{a}, Nt.Wd.fwd{a}, w, p, ps, hx, lx, st, h, l, rx, e, f, +_ => +fv => ((fv, Unit{}), Tw.fwd(p, ps, a, Lm.fits8(a, Re.fit.if(Nt.Nat.fits8(a), Nt.Wd.fwd{a}, Nt.Wd.fwd{a}, fv)), st, h, l, r)))},
    _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => _ => _ => _ => Vw.Miss{{==}})(rx)

def move.core(+w0: Nt.Wd, +v: Nt.Wd, +a: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Whole(Pc.Pl.n(p), w0, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{a}, hy, ly), +e: {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>},
  snd: @+ox: Re.Ok(Pc.Pl.n(p), w0) -> Re.Sound(Pc.Pl.n(p), v),
  hi: {Re.Hi(Pc.Pl.n(p), w0) == Re.Hi(Pc.Pl.n(p), v) : U32},
  lo: {Re.Lw(Pc.Pl.n(p), v) == Op.Al(a) : U32},
  fit: @+fv: {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>} -> {Nt.Nat.fits8(a) == True{} : Bool}) ->
  Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (_, +qy) = ry
  +fv = Go.fit(v, w, e, f)
  Go.of(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, st, v, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, 0}, st}}, h, l, ps, v, st), hx, lx, Re.Hi(Pc.Pl.n(p), w0), Re.Lw(Pc.Pl.n(p), w0), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w0), 0}, st}}, h, l, ps, v, st), hy, ly, Op.Ah(a), Op.Al(a), qy,
        Go.with(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w0), 0}, st}}, h, l, ps, st, v, Re.Hi(Pc.Pl.n(p), w0), Op.Al(a), (fv, snd(ox)), hi, Equal.sym(U32, Re.Lw(Pc.Pl.n(p), v), Op.Al(a), lo),
          Tw.move(p, ps, Re.Hi(Pc.Pl.n(p), w0), Re.Lw(Pc.Pl.n(p), w0), a, Lm.fits8(a, fit(fv)), st, h, l, r)))))

def move.y.ptr(+u: Bool, y: Nt.Wd, +t: Nt.Cell, +d: Bool, +b: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, u}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.move{}, Nt.Wd.ptr{t, d, b, u}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st):
  Vw.any(Nt.Wd, y, v => Nt.Op.calc(Nt.Op.move{}, Nt.Wd.ptr{t, d, b, u}, v), w, v => @+ry: Re.Is(Pc.Pl.n(p), v, hy, ly) -> Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +a => Vw.Hit{+e => +ry => move.core(Nt.Wd.ptr{t, d, b, u}, Nt.Wd.ptr{t, d, a, u}, a, p, ps, hx, lx, hy, ly, st, h, l, w, r, rx, ry, e, f,
      +ox => K.p2.snd({Nt.Wd.fit(Nt.Wd.ptr{t, d, b, u}) == Some{Nt.Wd.ptr{t, d, b, u}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ptr{t, d, b, u}), ox),
      cell.move(t, d, b, u, a, Pc.Pl.n(p)), cell.lo(t, d, a, u, Pc.Pl.n(p)), +fv => Re.fit.if(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, u}, Nt.Wd.ptr{t, d, a, u}, fv))},
    _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => _ => _ => _ => Vw.Miss{{==}})(ry)

def move.y.arr(+u: Bool, y: Nt.Wd, +i: Nat, +j: Nat, +b: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.arr{b, i, j, u}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.move{}, Nt.Wd.arr{b, i, j, u}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st):
  Vw.any(Nt.Wd, y, v => Nt.Op.calc(Nt.Op.move{}, Nt.Wd.arr{b, i, j, u}, v), w, v => @+ry: Re.Is(Pc.Pl.n(p), v, hy, ly) -> Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +a => Vw.Hit{+e => +ry => move.core(Nt.Wd.arr{b, i, j, u}, Nt.Wd.arr{a, i, j, u}, a, p, ps, hx, lx, hy, ly, st, h, l, w, r, rx, ry, e, f,
      +_ => Unit{}, arr.move(a, b, i, j, u, Pc.Pl.n(p)), arr.lo(a, i, j, u, Pc.Pl.n(p)), +fv => K.and.l(Nt.Nat.fits8(a), Nt.Flat.fits(i, j), Re.fit.if(Nt.Nat.fits8(a) && Nt.Flat.fits(i, j), Nt.Wd.arr{a, i, j, u}, Nt.Wd.arr{a, i, j, u}, fv)))},
    _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => _ => _ => _ => Vw.Miss{{==}})(ry)

def move(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.move{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.move{}, v, y), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.move{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, 0}, st}}, h, l, ps, w, st), e,
    +t => +d => +b => +u => Vw.Hit{+e => +rx => move.y.ptr(u, y, t, d, b, p, ps, hx, lx, hy, ly, st, h, l, w, r, rx, ry, e, f)},
    _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    +b => +i => +j => +u => Vw.Hit{+e => +rx => move.y.arr(u, y, i, j, b, p, ps, hx, lx, hy, ly, st, h, l, w, r, rx, ry, e, f)})(rx)

# Labels
# ------

def cut(+n: Nu.Nums, +k: Tb.Key(), +m: Nu.Made(n)) -> {Fx.Cut(Nu.Lab(n, k)) == Nu.Lab(n, k) : U32}:
  Tg.few.cut(Nu.Lab(n, k), Re.few(n, k, m))

def label.of(+w0: Nt.Wd, +k: Tb.Key(), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Whole(Pc.Pl.n(p), w0, hx, lx), +e: {Some{Nt.Wd.lab{k}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>},
  used: @+ox: Re.Ok(Pc.Pl.n(p), w0) -> Nu.Used(Pc.Pl.n(p), k),
  shr: @+ox: Re.Ok(Pc.Pl.n(p), w0) -> {U32.shrn(Re.Hi(Pc.Pl.n(p), w0), 7n) == Nu.Lab(Pc.Pl.n(p), k) : U32}) -> Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  go1(Nt.Op.label{}, w0, Nt.Wd.lab{k}, w, p, ps, hx, lx, st, h, l, rx, e, f, +ox => +fv =>
    Go.with(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), w0), Re.Lw(Pc.Pl.n(p), w0)}, st}, h, l, ps, st, Nt.Wd.lab{k}, 656, Nu.Lab(Pc.Pl.n(p), k), (fv, used(ox)),
      {==}, Equal.sym(U32, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Nu.Lab(Pc.Pl.n(p), k), cut(Pc.Pl.n(p), k, m)),
      Tw.label(p, ps, Re.Hi(Pc.Pl.n(p), w0), Re.Lw(Pc.Pl.n(p), w0), Nu.Lab(Pc.Pl.n(p), k), shr(ox), st, h, l, r)))

def label.cell(t: Nt.Cell, +y: Nt.Wd, +d: Bool, +a: Nat, +u: Bool, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, u}, hx, lx), +e: {Nt.Op.calc(Nt.Op.label{}, Nt.Wd.ptr{t, d, a, u}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match t:
    case Nt.Cell.ctor{+k, +c}:
      +w0 = {Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u} : Nt.Wd}
      +f0 = Tg.Owned(u, Em.Wd.ptr.flags(d, c))
      label.of(w0, k, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f,
        +ox => K.p2.fst(Nu.Used(Pc.Pl.n(p), k), K.P2({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}), K.p2.snd({Nt.Wd.fit(w0) == Some{w0} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), w0), ox)),
        +ox => (%Equal.sym(U32, Re.Hi(Pc.Pl.n(p), w0), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), f0), Lk.cell.hi(Nt.Cell.ctor{k, c}, d, a, u, Pc.Pl.n(p))) : {U32.shrn(_, 7n) == Nu.Lab(Pc.Pl.n(p), k) : U32};
          Re.lab.kind(Pc.Pl.n(p), k, f0, m, Tg.owned.seven(u, d, c, K.p2.snd({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}, K.p2.snd(Nu.Used(Pc.Pl.n(p), k), K.P2({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool}), K.p2.snd({Nt.Wd.fit(w0) == Some{w0} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), w0), ox)))))))
    case Nt.Cell.pair{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Cell.con{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Cell.fun{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Cell.exp{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Cell.frame{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def label(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.label{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.label{}, v, y), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.label{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), e,
    +t => +d => +a => +u => Vw.Hit{+e => +rx => label.cell(t, y, d, a, u, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)},
    +k => Vw.Hit{+e => +rx => label.of(Nt.Wd.ctor{k}, k, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f,
      +ox => K.p2.snd({Nt.Wd.fit(Nt.Wd.ctor{k}) == Some{Nt.Wd.ctor{k}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.ctor{k}), ox),
      +_ => Re.lab.kind(Pc.Pl.n(p), k, 16, m, {==}))},
    _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    _ => _ => _ => _ => Vw.Miss{{==}})(rx)

def odd(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.odd{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.odd{}, v, y), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +k => Vw.Hit{+e => +rx => go1(Nt.Op.odd{}, Nt.Wd.lab{k}, Nt.Wd.odd{k}, w, p, ps, hx, lx, st, h, l, rx, e, f, +ox => +fv =>
      Go.with(p, Em.Op.fin(Nt.Op.odd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{656, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k))}, st}, h, l, ps, st, Nt.Wd.odd{k}, Em.Hi(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 0), 0,
        (fv, K.p2.snd({Nt.Wd.fit(Nt.Wd.lab{k}) == Some{Nt.Wd.lab{k}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.lab{k}), ox)),
        Equal.cong(U32, U32, z => Em.Hi(z, 0), Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Nu.Lab(Pc.Pl.n(p), k), cut(Pc.Pl.n(p), k, m)), {==},
        Tw.odd(p, ps, 656, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), st, h, l, r)))},
    Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => _ => _ => _ => Vw.Miss{{==}})(rx)

def build.core(+k: Tb.Key(), +c: Nat, +v: Nt.Wd, +fl: U32, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.lab{k}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.num{c}, hy, ly), +e1: {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>},
  snd: @+ox: Re.Ok(Pc.Pl.n(p), Nt.Wd.lab{k}) -> Re.Sound(Pc.Pl.n(p), v),
  eq: {Re.Hi(Pc.Pl.n(p), v) == Em.Hi(Nu.Lab(Pc.Pl.n(p), k), fl) : U32},
  lo: {Re.Lw(Pc.Pl.n(p), v) == 0 : U32},
  code: Op.Gives(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{U32.shln(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 7n), 0}, st}}, h, l, ps, Em.Hi(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), fl), 0, st)) ->
  Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (_, +qy) = ry
  +fv = Go.fit(v, w, e1, f)
  Go.of(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(y, 7n), 0}, st}}, h, l, ps, v, st), hx, lx, 656, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{U32.shln(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 7n), 0}, st}}, h, l, ps, v, st), hy, ly, 0, U32.from_nat(c), qy,
        Go.with(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{U32.shln(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), 7n), 0}, st}}, h, l, ps, st, v, Em.Hi(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), fl), 0, (fv, snd(ox)),
          Equal.trans(U32, Em.Hi(Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), fl), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), fl), Re.Hi(Pc.Pl.n(p), v), Equal.cong(U32, U32, z => Em.Hi(z, fl), Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), Nu.Lab(Pc.Pl.n(p), k), cut(Pc.Pl.n(p), k, m)), Equal.sym(U32, Re.Hi(Pc.Pl.n(p), v), Em.Hi(Nu.Lab(Pc.Pl.n(p), k), fl), eq)),
          Equal.sym(U32, Re.Lw(Pc.Pl.n(p), v), 0, lo), code))))

def build.num(c: Nat, +k: Tb.Key(), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.lab{k}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.num{c}, hy, ly), +e: {Nt.Op.build.of(k, c) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st):
  match c:
    case 0n:
      build.core(k, 0n, Nt.Wd.ctor{k}, 16, p, ps, hx, lx, hy, ly, st, h, l, w, m, rx, ry, e, f,
        +ox => K.p2.snd({Nt.Wd.fit(Nt.Wd.lab{k}) == Some{Nt.Wd.lab{k}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.lab{k}), ox), {==}, {==},
        Tw.build.bare(p, ps, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), st, h, l, r))
    case 1n++q:
      +v = {Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+q}, False{}, 0n, False{}} : Nt.Wd}
      +tk = Go.take(Nat.is_lt(q, 15n), v, w, e)
      +ok = Go.ok(Nat.is_lt(q, 15n), v, w, tk)
      build.core(k, 1n+q, v, Em.Wd.ptr.flags(False{}, 1n+q), p, ps, hx, lx, hy, ly, st, h, l, w, m, rx, ry, Go.it(Nat.is_lt(q, 15n), v, w, tk), f,
        +ox => (K.p2.snd({Nt.Wd.fit(Nt.Wd.lab{k}) == Some{Nt.Wd.lab{k}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.lab{k}), ox), ({==}, ok)), {==}, {==},
        Tw.build.cell(p, ps, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)), q, ok, st, h, l, r))

def build.y(y: Nt.Wd, +k: Tb.Key(), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.lab{k}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.build{}, Nt.Wd.lab{k}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st):
  Vw.any(Nt.Wd, y, v => Nt.Op.calc(Nt.Op.build{}, Nt.Wd.lab{k}, v), w, v => @+ry: Re.Is(Pc.Pl.n(p), v, hy, ly) -> Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +c => Vw.Hit{+e => +ry => build.num(c, k, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    _ => _ => _ => _ => Vw.Miss{{==}})(ry)

def build(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.build{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.build{}, v, y), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.build{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{U32.shln(lx, 7n), 0}, st}}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, +k => Vw.Hit{+e => +rx => build.y(y, k, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)},
    Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    _ => _ => _ => _ => Vw.Miss{{==}})(rx)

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
      Go.of(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
        Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, 0, U32{x0}, qx,
          ((Go.fit(v, w, e1, f), Unit{}), u32_of_num.code(p, ps, U32{x0}, st, h, l, r))))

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
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.u32_of_num{}, v, y), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.u32_of_num{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +n => Vw.Hit{+e => +rx => u32_of_num.if(Nat.is_eq(U32.to_nat(U32.from_nat(n)), n), n, p, ps, hx, lx, st, h, l, w, r, rx, e, f)}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => _ => _ => _ => Vw.Miss{{==}})(rx)
