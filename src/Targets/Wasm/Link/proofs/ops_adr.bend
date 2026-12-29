# Link: operations on addresses and numbers
# =========================================
#
# For each such operation: when Native gives a result, the code leaves its word (Go.Good).

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./compare.bend as Cm
import ./place.bend as Pc
import ./sim_op.bend as Op
import ./sim_op2.bend as Tw
import ./good.bend as Go
import ./ops_view.bend as Vw

# Addresses and numbers
# ---------------------

def plus.of(+a: Nat, +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{a}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.num{c}, hy, ly), +e: {Some{Nt.Wd.adr{Nat.add(c, a)}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.plus{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  +v = {Nt.Wd.adr{Nat.add(c, a)} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.plus{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.plus{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, y}, st}}, h, l, ps, v, st), hx, lx, Op.Ah(a), Op.Al(a), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.plus{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, ps, v, st), hy, ly, 0, U32.from_nat(c), qy,
        ((fv, Unit{}), Op.plus(p, ps, a, c, Cm.adr.fits(a, Pc.Pl.n(p), ox), Cm.num.fits(c, Pc.Pl.n(p), oy), Lm.fits(Nat.add(c, a), Re.fit.if(Nt.Nat.fits(Nat.add(c, a)), v, v, fv)), st, h, l, r)))))

def plus.y(y: Nt.Wd, +s: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.plus{}, Nt.Wd.adr{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.plus{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  Vw.any(Nt.Wd, y, v => Nt.Op.calc(Nt.Op.plus{}, Nt.Wd.adr{s}, v), w, v => @+ry: Re.Is(Pc.Pl.n(p), v, hy, ly) -> Go.Good(p, Em.Op.fin(Nt.Op.plus{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +c => Vw.Hit{+e => +ry => plus.of(s, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    _ => _ => _ => _ => Vw.Miss{{==}})(ry)

def plus(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.plus{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.plus{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.plus{}, v, y), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.plus{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +a => Vw.Hit{+e => +rx => plus.y(y, a, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => _ => _ => _ => Vw.Miss{{==}})(rx)

def add.of(+a: Nat, +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.num{a}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.num{c}, hy, ly), +e: {Some{Nt.Wd.num{Nat.add(c, a)}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.add{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  +v = {Nt.Wd.num{Nat.add(c, a)} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.add{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.add{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, y}, st}}, h, l, ps, v, st), hx, lx, 0, U32.from_nat(a), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.add{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, v, st), hy, ly, 0, U32.from_nat(c), qy,
        ((fv, Unit{}), Op.add(p, ps, a, c, Cm.num.fits(a, Pc.Pl.n(p), ox), Cm.num.fits(c, Pc.Pl.n(p), oy), Lm.fits(Nat.add(c, a), Re.fit.if(Nt.Nat.fits(Nat.add(c, a)), v, v, fv)), st, h, l, r)))))

def add.y(y: Nt.Wd, +s: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.num{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.add{}, Nt.Wd.num{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.add{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  Vw.any(Nt.Wd, y, v => Nt.Op.calc(Nt.Op.add{}, Nt.Wd.num{s}, v), w, v => @+ry: Re.Is(Pc.Pl.n(p), v, hy, ly) -> Go.Good(p, Em.Op.fin(Nt.Op.add{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +c => Vw.Hit{+e => +ry => add.of(s, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    _ => _ => _ => _ => Vw.Miss{{==}})(ry)

def add(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.add{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.add{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.add{}, v, y), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.add{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +c => Vw.Hit{+e => +rx => add.y(y, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    _ => _ => _ => _ => Vw.Miss{{==}})(rx)

def minus.of(+a: Nat, +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{a}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.num{c}, hy, ly), +e: {Nt.Op.fit(Nat.is_le(c, a), Nt.Wd.adr{Nat.sub(a, c)}) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.minus{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  +v = {Nt.Wd.adr{Nat.sub(a, c)} : Nt.Wd}
  +e1 = {Go.it(Nat.is_le(c, a), Nt.Wd.adr{Nat.sub(a, c)}, w, Go.take(Nat.is_le(c, a), Nt.Wd.adr{Nat.sub(a, c)}, w, e)) : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.minus{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.minus{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, y}, st}}, h, l, ps, v, st), hx, lx, Op.Ah(a), Op.Al(a), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.minus{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, ps, v, st), hy, ly, 0, U32.from_nat(c), qy,
        ((fv, Unit{}), Op.minus(p, ps, a, c, Cm.adr.fits(a, Pc.Pl.n(p), ox), Cm.num.fits(c, Pc.Pl.n(p), oy), Go.ok(Nat.is_le(c, a), Nt.Wd.adr{Nat.sub(a, c)}, w, Go.take(Nat.is_le(c, a), Nt.Wd.adr{Nat.sub(a, c)}, w, e)), Lm.fits(Nat.sub(a, c), Re.fit.if(Nt.Nat.fits(Nat.sub(a, c)), v, v, fv)), st, h, l, r)))))

def minus.y(y: Nt.Wd, +s: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.minus{}, Nt.Wd.adr{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.minus{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  Vw.any(Nt.Wd, y, v => Nt.Op.calc(Nt.Op.minus{}, Nt.Wd.adr{s}, v), w, v => @+ry: Re.Is(Pc.Pl.n(p), v, hy, ly) -> Go.Good(p, Em.Op.fin(Nt.Op.minus{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +c => Vw.Hit{+e => +ry => minus.of(s, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    _ => _ => _ => _ => Vw.Miss{{==}})(ry)

def minus(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.minus{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.minus{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.minus{}, v, y), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.minus{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +a => Vw.Hit{+e => +rx => minus.y(y, a, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => _ => _ => _ => Vw.Miss{{==}})(rx)

def span.of(+a: Nat, +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{a}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{c}, hy, ly), +e: {Nt.Op.fit(Nat.is_le(c, a), Nt.Wd.num{Nat.sub(a, c)}) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.span{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  +v = {Nt.Wd.num{Nat.sub(a, c)} : Nt.Wd}
  +e1 = {Go.it(Nat.is_le(c, a), Nt.Wd.num{Nat.sub(a, c)}, w, Go.take(Nat.is_le(c, a), Nt.Wd.num{Nat.sub(a, c)}, w, e)) : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.span{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.span{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, y}, st}}, h, l, ps, v, st), hx, lx, Op.Ah(a), Op.Al(a), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.span{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, ps, v, st), hy, ly, Op.Ah(c), Op.Al(c), qy,
        ((fv, Unit{}), Op.span(p, ps, a, c, Cm.adr.fits(a, Pc.Pl.n(p), ox), Cm.adr.fits(c, Pc.Pl.n(p), oy), Go.ok(Nat.is_le(c, a), Nt.Wd.num{Nat.sub(a, c)}, w, Go.take(Nat.is_le(c, a), Nt.Wd.num{Nat.sub(a, c)}, w, e)), Lm.fits(Nat.sub(a, c), Re.fit.if(Nt.Nat.fits(Nat.sub(a, c)), v, v, fv)), st, h, l, r)))))

def span.y(y: Nt.Wd, +s: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.span{}, Nt.Wd.adr{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.span{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  Vw.any(Nt.Wd, y, v => Nt.Op.calc(Nt.Op.span{}, Nt.Wd.adr{s}, v), w, v => @+ry: Re.Is(Pc.Pl.n(p), v, hy, ly) -> Go.Good(p, Em.Op.fin(Nt.Op.span{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +a => Vw.Hit{+e => +ry => span.of(s, a, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => _ => _ => _ => Vw.Miss{{==}})(ry)

def span(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.span{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.span{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.span{}, v, y), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.span{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +a => Vw.Hit{+e => +rx => span.y(y, a, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => _ => _ => _ => Vw.Miss{{==}})(rx)

def sub.of(+a: Nat, +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.num{a}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.num{c}, hy, ly), +e: {Nt.Op.fit(Nat.is_le(c, a), Nt.Wd.num{Nat.sub(a, c)}) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.sub{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  +v = {Nt.Wd.num{Nat.sub(a, c)} : Nt.Wd}
  +e1 = {Go.it(Nat.is_le(c, a), Nt.Wd.num{Nat.sub(a, c)}, w, Go.take(Nat.is_le(c, a), Nt.Wd.num{Nat.sub(a, c)}, w, e)) : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.sub{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.sub{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, y}, st}}, h, l, ps, v, st), hx, lx, 0, U32.from_nat(a), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.sub{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, v, st), hy, ly, 0, U32.from_nat(c), qy,
        ((fv, Unit{}), Op.sub(p, ps, a, c, Cm.num.fits(a, Pc.Pl.n(p), ox), Cm.num.fits(c, Pc.Pl.n(p), oy), Go.ok(Nat.is_le(c, a), Nt.Wd.num{Nat.sub(a, c)}, w, Go.take(Nat.is_le(c, a), Nt.Wd.num{Nat.sub(a, c)}, w, e)), Lm.fits(Nat.sub(a, c), Re.fit.if(Nt.Nat.fits(Nat.sub(a, c)), v, v, fv)), st, h, l, r)))))

def sub.y(y: Nt.Wd, +s: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.num{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.sub{}, Nt.Wd.num{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.sub{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  Vw.any(Nt.Wd, y, v => Nt.Op.calc(Nt.Op.sub{}, Nt.Wd.num{s}, v), w, v => @+ry: Re.Is(Pc.Pl.n(p), v, hy, ly) -> Go.Good(p, Em.Op.fin(Nt.Op.sub{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +c => Vw.Hit{+e => +ry => sub.of(s, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    _ => _ => _ => _ => Vw.Miss{{==}})(ry)

def sub(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.sub{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.sub{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.sub{}, v, y), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.sub{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +c => Vw.Hit{+e => +rx => sub.y(y, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    _ => _ => _ => _ => Vw.Miss{{==}})(rx)

def place.adr(p: Nt.Place) -> {Nt.Place.adr(p) == Nt.Wd.adr{Op.Place.word(p)} : Nt.Wd}:
  match p:
    case Nt.Place{_, _}:
      {==}

def at.of(+a: Nat, +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{a}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.num{c}, hy, ly), +e: {Some{Nt.Place.adr(Nt.Place.of(c, a))} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.at{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  +v = {Nt.Wd.adr{Op.Place.word(Nt.Place.of(c, a))} : Nt.Wd}
  +e1 = {(%place.adr(Nt.Place.of(c, a)) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e : {Some{Nt.Wd.adr{Op.Place.word(Nt.Place.of(c, a))}} == Some{w} : Maybe<&2, Nt.Wd>}) : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.at{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.at{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, y}, st}}, h, l, ps, v, st), hx, lx, Op.Ah(a), Op.Al(a), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.at{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, ps, v, st), hy, ly, 0, U32.from_nat(c), qy,
        ((fv, Unit{}), Op.at(p, ps, a, c, Cm.adr.fits(a, Pc.Pl.n(p), ox), Cm.num.fits(c, Pc.Pl.n(p), oy), Lm.fits(Op.Place.word(Nt.Place.of(c, a)), Re.fit.if(Nt.Nat.fits(Op.Place.word(Nt.Place.of(c, a))), v, v, fv)), st, h, l, r)))))

def at.y(y: Nt.Wd, +s: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.at{}, Nt.Wd.adr{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.at{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  Vw.any(Nt.Wd, y, v => Nt.Op.calc(Nt.Op.at{}, Nt.Wd.adr{s}, v), w, v => @+ry: Re.Is(Pc.Pl.n(p), v, hy, ly) -> Go.Good(p, Em.Op.fin(Nt.Op.at{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +c => Vw.Hit{+e => +ry => at.of(s, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    _ => _ => _ => _ => Vw.Miss{{==}})(ry)

def at(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.at{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.at{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.at{}, v, y), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.at{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +a => Vw.Hit{+e => +rx => at.y(y, a, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => _ => _ => _ => Vw.Miss{{==}})(rx)

def slot.of(+a: Nat, +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{a}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.num{c}, hy, ly), +e: {Some{Nt.Wd.slot{a, c}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.slot{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  +v = {Nt.Wd.slot{a, c} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.slot{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.slot{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, y}, st}}, h, l, ps, v, st), hx, lx, Op.Ah(a), Op.Al(a), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.slot{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, ps, v, st), hy, ly, 0, U32.from_nat(c), qy,
        ((fv, Unit{}), Tw.slot(p, ps, a, c, Lm.fits8(a, K.and.l(Nt.Nat.fits8(a), Nt.Nat.fits(c), Re.fit.if(Nt.Nat.fits8(a) && Nt.Nat.fits(c), v, v, fv))), st, h, l, r)))))

def slot.y(y: Nt.Wd, +s: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.slot{}, Nt.Wd.adr{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.slot{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  Vw.any(Nt.Wd, y, v => Nt.Op.calc(Nt.Op.slot{}, Nt.Wd.adr{s}, v), w, v => @+ry: Re.Is(Pc.Pl.n(p), v, hy, ly) -> Go.Good(p, Em.Op.fin(Nt.Op.slot{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +c => Vw.Hit{+e => +ry => slot.of(s, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    _ => _ => _ => _ => Vw.Miss{{==}})(ry)

def slot(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.slot{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.slot{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.slot{}, v, y), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.slot{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +a => Vw.Hit{+e => +rx => slot.y(y, a, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => _ => _ => _ => Vw.Miss{{==}})(rx)

def half.of(+y: Nt.Wd, +a: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.num{a}, hx, lx), +e: {Some{Nt.Wd.num{Nt.Nat.half(a)}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.half{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.num{Nt.Nat.half(a)} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.half{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.half{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, 0, U32.from_nat(a), qx,
        ((fv, Unit{}), Op.half(p, ps, a, Cm.num.fits(a, Pc.Pl.n(p), ox), Lm.fits(Nt.Nat.half(a), Re.fit.if(Nt.Nat.fits(Nt.Nat.half(a)), v, v, fv)), st, h, l, r))))

def half(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.half{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.half{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.half{}, v, y), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.half{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +c => Vw.Hit{+e => +rx => half.of(y, c, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    _ => _ => _ => _ => Vw.Miss{{==}})(rx)

def words.of(+y: Nt.Wd, +a: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.num{a}, hx, lx), +e: {Some{Nt.Wd.num{Nt.Byte.words(a)}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.words{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +v = {Nt.Wd.num{Nt.Byte.words(a)} : Nt.Wd}
  +e1 = {e : {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}}
  +fv = {Go.fit(v, w, e1, f) : {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>}}
  Go.of(p, Em.Op.fin(Nt.Op.words{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, v, w, e1,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.words{}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, v, st), hx, lx, 0, U32.from_nat(a), qx,
        ((fv, Unit{}), Op.words(p, ps, a, Cm.num.fits(a, Pc.Pl.n(p), ox), Lm.fits(Nt.Byte.words(a), Re.fit.if(Nt.Nat.fits(Nt.Byte.words(a)), v, v, fv)), st, h, l, r))))

def words(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.words{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.words{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  Vw.any(Nt.Wd, x, v => Nt.Op.calc(Nt.Op.words{}, v, y), w, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Go.Good(p, Em.Op.fin(Nt.Op.words{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), e,
    _ => _ => _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}},
    +c => Vw.Hit{+e => +rx => words.of(y, c, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)}, _ => _ => Vw.Miss{{==}}, _ => Vw.Miss{{==}}, _ => _ => Vw.Miss{{==}},
    _ => _ => _ => _ => Vw.Miss{{==}})(rx)
