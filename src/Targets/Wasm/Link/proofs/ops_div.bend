# Link: quotients and remainders
# ==============================
#
# For each such operation: when Native gives a result, the code leaves its word (Go.Good).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ../../shared/proofs/valid.bend as V
import ../../../../Shared/proofs/divide.bend as Dv
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./look.bend as Lk
import ./compare.bend as Cm
import ./place.bend as Pc
import ./rels.bend as Rl
import ./sim_div.bend as Sv
import ./good.bend as Go
import ./ops_nat.bend as Bt
import ./ops_view.bend as Vw

# Nats
# ----

def nat_div.of(+a: Nat, +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{a}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{c}, hy, ly),
  +e: {Some{Nt.Wd.nat.if(Nt.Nat.fits(Nat.div(a, c)), Nat.div(a, c))} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  +fa = Cm.nat.fits(a, Pc.Pl.n(p), ox)
  +fq = {Lm.fits.back(Nat.div(a, c), Dv.div.fits(32n, a, c, fa)) : {Nt.Nat.fits(Nat.div(a, c)) == True{} : Bool}}
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, st, Nt.Wd.nat{Nat.div(a, c)}, w, (%Bt.nat.is(Nat.div(a, c), fq) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e : {Some{Nt.Wd.nat{Nat.div(a, c)}} == Some{w} : Maybe<&2, Nt.Wd>}),
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, y}, st}}, h, l, ps, Nt.Wd.nat{Nat.div(a, c)}, st), hx, lx, 2064, U32.from_nat(a), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, Nt.Wd.nat{Nat.div(a, c)}, st), hy, ly, 2064, U32.from_nat(c), qy,
        ((Bt.nat.ok(Nat.div(a, c), fq), Unit{}), Sv.div.of(p, ps, Em.Kind.nat(), 2064, a, c, fa, Cm.nat.fits(c, Pc.Pl.n(p), oy), st, h, l, r)))))

def nat_div.y(y: Nt.Wd, +s: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_div{}}, Nt.Wd.nat{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  Vw.two.nat(y, Nt.Number.nat{s}, w, Nt.Prim.nat_div{}, v => @+ry: Re.Is(Pc.Pl.n(p), v, hy, ly) -> @+e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_div{}}, Nt.Wd.nat{s}, v) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st),
    {==}, c => {==}, c => d => {==},
    +c => +ry => +e => nat_div.of(s, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f), e)(ry, e)

def nat_div(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_div{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  Vw.one.nat(x, y, w, Nt.Prim.nat_div{}, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> @+e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_div{}}, v, y) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st),
    c => b => {==}, c => d => b => {==},
    +c => +rx => +e => nat_div.y(y, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f), e)(rx, e)

def nat_mod.of(+a: Nat, +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{a}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{c}, hy, ly),
  +e: {Some{Nt.Wd.nat.if(Nt.Nat.fits(Nat.mod(a, c)), Nat.mod(a, c))} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  +fa = Cm.nat.fits(a, Pc.Pl.n(p), ox)
  +fq = {Lm.fits.back(Nat.mod(a, c), Dv.mod.fits(32n, a, c, fa)) : {Nt.Nat.fits(Nat.mod(a, c)) == True{} : Bool}}
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, st, Nt.Wd.nat{Nat.mod(a, c)}, w, (%Bt.nat.is(Nat.mod(a, c), fq) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e : {Some{Nt.Wd.nat{Nat.mod(a, c)}} == Some{w} : Maybe<&2, Nt.Wd>}),
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, y}, st}}, h, l, ps, Nt.Wd.nat{Nat.mod(a, c)}, st), hx, lx, 2064, U32.from_nat(a), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, Nt.Wd.nat{Nat.mod(a, c)}, st), hy, ly, 2064, U32.from_nat(c), qy,
        ((Bt.nat.ok(Nat.mod(a, c), fq), Unit{}), Sv.rem.of(p, ps, Em.Kind.nat(), 2064, a, c, fa, Cm.nat.fits(c, Pc.Pl.n(p), oy), st, h, l, r)))))

def nat_mod.y(y: Nt.Wd, +s: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_mod{}}, Nt.Wd.nat{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  Vw.two.nat(y, Nt.Number.nat{s}, w, Nt.Prim.nat_mod{}, v => @+ry: Re.Is(Pc.Pl.n(p), v, hy, ly) -> @+e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_mod{}}, Nt.Wd.nat{s}, v) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st),
    {==}, c => {==}, c => d => {==},
    +c => +ry => +e => nat_mod.of(s, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f), e)(ry, e)

def nat_mod(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_mod{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  Vw.one.nat(x, y, w, Nt.Prim.nat_mod{}, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> @+e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_mod{}}, v, y) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st),
    c => b => {==}, c => d => b => {==},
    +c => +rx => +e => nat_mod.y(y, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f), e)(rx, e)

# U32s
# ----

def u32_div.of(+x0: Word(32n), +y0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{y0}, hy, ly), +e: {Some{Nt.Number.wd(Nt.Number.u32{U32.div(U32{x0}, U32{y0})})} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, st, Nt.Wd.u32{Bt.bits(U32.div(U32{x0}, U32{y0}))}, w, (%Bt.bits.wd(U32.div(U32{x0}, U32{y0})) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e : {Some{Nt.Wd.u32{Bt.bits(U32.div(U32{x0}, U32{y0}))}} == Some{w} : Maybe<&2, Nt.Wd>}),
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, y}, st}}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.div(U32{x0}, U32{y0}))}, st), hx, lx, 2192, U32{x0}, qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32{x0}}, st}}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.div(U32{x0}, U32{y0}))}, st), hy, ly, 2192, U32{y0}, qy,
        Go.with(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{y0}}, Con{Fg.El.w{0, U32{x0}}, st}}, h, l, ps, st, Nt.Wd.u32{Bt.bits(U32.div(U32{x0}, U32{y0}))}, 2192, U32.div(U32{x0}, U32{y0}), ({==}, Unit{}), {==}, Bt.bits.of(U32.div(U32{x0}, U32{y0})), Sv.u32_div(p, ps, U32{x0}, U32{y0}, st, h, l, r)))))

def u32_div.y(y: Nt.Wd, +s: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_div{}}, Nt.Wd.u32{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  Vw.two.u32(y, Nt.Number.u32{U32{s}}, w, Nt.Prim.u32_div{}, v => @+ry: Re.Is(Pc.Pl.n(p), v, hy, ly) -> @+e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_div{}}, Nt.Wd.u32{s}, v) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st),
    {==}, c => {==}, c => d => {==},
    +x0 => +ry => +e => u32_div.of(s, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f), e)(ry, e)

def u32_div(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_div{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  Vw.one.u32(x, y, w, Nt.Prim.u32_div{}, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> @+e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_div{}}, v, y) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st),
    c => b => {==}, c => d => b => {==},
    +x0 => +rx => +e => u32_div.y(y, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f), e)(rx, e)

def u32_mod.of(+x0: Word(32n), +y0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{y0}, hy, ly), +e: {Some{Nt.Number.wd(Nt.Number.u32{U32.mod(U32{x0}, U32{y0})})} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, st, Nt.Wd.u32{Bt.bits(U32.mod(U32{x0}, U32{y0}))}, w, (%Bt.bits.wd(U32.mod(U32{x0}, U32{y0})) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e : {Some{Nt.Wd.u32{Bt.bits(U32.mod(U32{x0}, U32{y0}))}} == Some{w} : Maybe<&2, Nt.Wd>}),
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, y}, st}}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.mod(U32{x0}, U32{y0}))}, st), hx, lx, 2192, U32{x0}, qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32{x0}}, st}}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.mod(U32{x0}, U32{y0}))}, st), hy, ly, 2192, U32{y0}, qy,
        Go.with(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{y0}}, Con{Fg.El.w{0, U32{x0}}, st}}, h, l, ps, st, Nt.Wd.u32{Bt.bits(U32.mod(U32{x0}, U32{y0}))}, 2192, U32.mod(U32{x0}, U32{y0}), ({==}, Unit{}), {==}, Bt.bits.of(U32.mod(U32{x0}, U32{y0})), Sv.u32_mod(p, ps, U32{x0}, U32{y0}, st, h, l, r)))))

def u32_mod.y(y: Nt.Wd, +s: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_mod{}}, Nt.Wd.u32{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  Vw.two.u32(y, Nt.Number.u32{U32{s}}, w, Nt.Prim.u32_mod{}, v => @+ry: Re.Is(Pc.Pl.n(p), v, hy, ly) -> @+e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_mod{}}, Nt.Wd.u32{s}, v) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st),
    {==}, c => {==}, c => d => {==},
    +x0 => +ry => +e => u32_mod.of(s, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f), e)(ry, e)

def u32_mod(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_mod{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  Vw.one.u32(x, y, w, Nt.Prim.u32_mod{}, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> @+e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_mod{}}, v, y) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st),
    c => b => {==}, c => d => b => {==},
    +x0 => +rx => +e => u32_mod.y(y, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f), e)(rx, e)
