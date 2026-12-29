# Link: arithmetic on Nats
# ========================
#
# For each such operation: when Native gives a result, the code leaves its word (Go.Good).

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./compare.bend as Cm
import ./place.bend as Pc
import ./sim_op.bend as Op
import ./sim_prim.bend as Pn
import ./good.bend as Go
import ./ops_view.bend as Vw

# Results
# -------

# a Nat, or none{} when no word holds it
def nat.res(b: Bool, +M: Nat, +p: Pc.Pl, -xs: Pc.Is(), -su: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(), -st: Pc.Els(), +eb: {Nt.Nat.fits(M) == b : Bool}, g: Op.Gives(p, xs, su, h, l, ps, Pn.Nh(b), Pn.Nl(b, M), st)) -> Go.Good(p, xs, su, h, l, ps, Nt.Wd.nat.if(b, M), st):
  match b:
    case True{}:
      (((%Equal.sym(Bool, Nt.Nat.fits(M), True{}, eb) : {Nt.Op.fit(_, Nt.Wd.nat{M}) == Some{Nt.Wd.nat{M}} : Maybe<&2, Nt.Wd>}; {==} : {Nt.Wd.fit(Nt.Wd.nat{M}) == Some{Nt.Wd.nat{M}} : Maybe<&2, Nt.Wd>}), Unit{}), g)
    case False{}:
      (({==}, Unit{}), g)

# a Nat that fits
def nat.is(+M: Nat, h: {Nt.Nat.fits(M) == True{} : Bool}) -> {Nt.Wd.nat.if(Nt.Nat.fits(M), M) == Nt.Wd.nat{M} : Nt.Wd}:
  %Equal.sym(Bool, Nt.Nat.fits(M), True{}, h) : {Nt.Wd.nat.if(_, M) == Nt.Wd.nat{M} : Nt.Wd}
  {==}

def nat.ok(+M: Nat, h: {Nt.Nat.fits(M) == True{} : Bool}) -> {Nt.Wd.fit(Nt.Wd.nat{M}) == Some{Nt.Wd.nat{M}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nt.Nat.fits(M), True{}, h) : {Nt.Op.fit(_, Nt.Wd.nat{M}) == Some{Nt.Wd.nat{M}} : Maybe<&2, Nt.Wd>}
  {==}

# the bits of a U32
def bits(u: U32) -> Word(32n):
  match u:
    case U32{w}:
      w

def bits.of(u: U32) -> {u == U32{bits(u)} : U32}:
  match u:
    case U32{_}:
      {==}

def bits.wd(u: U32) -> {Nt.Number.wd(Nt.Number.u32{u}) == Nt.Wd.u32{bits(u)} : Nt.Wd}:
  match u:
    case U32{_}:
      {==}

def sub.fits.if(b: Bool, +a: Nat, +c: Nat, +e: {Nat.is_le(c, a) == b : Bool}, h: {N.fits(32n, a) == True{} : Bool}) -> {N.fits(32n, Nat.sub(a, c)) == True{} : Bool}:
  match b:
    case True{}:
      N.fits.part(c, 32n, Nat.sub(a, c), (%Equal.sym(Nat, Nat.add(c, Nat.sub(a, c)), a, K.le.sub(c, a, e)) : {N.fits(32n, _) == True{} : Bool}; h : {N.fits(32n, Nat.add(c, Nat.sub(a, c))) == True{} : Bool}))
    case False{}:
      %Equal.sym(Nat, Nat.sub(a, c), 0n, Pn.sub.none(a, c, e)) : {N.fits(32n, _) == True{} : Bool}
      {==}

def sub.fits(+a: Nat, +c: Nat, h: {N.fits(32n, a) == True{} : Bool}) -> {Nt.Nat.fits(Nat.sub(a, c)) == True{} : Bool}:
  Lm.fits.back(Nat.sub(a, c), sub.fits.if(Nat.is_le(c, a), a, c, {==}, h))

# Nats
# ----

def nat_add.of(+a: Nat, +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{a}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{c}, hy, ly), +e: {Some{Nt.Wd.nat.if(Nt.Nat.fits(Nat.add(a, c)), Nat.add(a, c))} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, Nt.Wd.nat.if(Nt.Nat.fits(Nat.add(a, c)), Nat.add(a, c)), w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, y}, st}}, h, l, ps, Nt.Wd.nat.if(Nt.Nat.fits(Nat.add(a, c)), Nat.add(a, c)), st), hx, lx, 2064, U32.from_nat(a), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{2064, U32.from_nat(a)}, st}}, h, l, ps, Nt.Wd.nat.if(Nt.Nat.fits(Nat.add(a, c)), Nat.add(a, c)), st), hy, ly, 2064, U32.from_nat(c), qy,
        nat.res(Nt.Nat.fits(Nat.add(a, c)), Nat.add(a, c), p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{2064, U32.from_nat(a)}, st}}, h, l, ps, st, {==}, Pn.nat_add(p, ps, a, c, Cm.nat.fits(a, Pc.Pl.n(p), ox), Cm.nat.fits(c, Pc.Pl.n(p), oy), st, h, l, r)))))

def nat_add.y(y: Nt.Wd, +s: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_add{}}, Nt.Wd.nat{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  Vw.two.nat(y, Nt.Number.nat{s}, w, Nt.Prim.nat_add{}, v => @+ry: Re.Is(Pc.Pl.n(p), v, hy, ly) -> @+e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_add{}}, Nt.Wd.nat{s}, v) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st),
    {==}, c => {==}, c => d => {==},
    +c => +ry => +e => nat_add.of(s, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f), e)(ry, e)

def nat_add(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_add{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  Vw.one.nat(x, y, w, Nt.Prim.nat_add{}, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> @+e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_add{}}, v, y) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st),
    c => b => {==}, c => d => b => {==},
    +c => +rx => +e => nat_add.y(y, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f), e)(rx, e)

def nat_mul.of(+a: Nat, +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{a}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{c}, hy, ly), +e: {Some{Nt.Wd.nat.if(Nt.Nat.fits(Nat.mul(a, c)), Nat.mul(a, c))} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, st, Nt.Wd.nat.if(Nt.Nat.fits(Nat.mul(a, c)), Nat.mul(a, c)), w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, y}, st}}, h, l, ps, Nt.Wd.nat.if(Nt.Nat.fits(Nat.mul(a, c)), Nat.mul(a, c)), st), hx, lx, 2064, U32.from_nat(a), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, Nt.Wd.nat.if(Nt.Nat.fits(Nat.mul(a, c)), Nat.mul(a, c)), st), hy, ly, 2064, U32.from_nat(c), qy,
        nat.res(Nt.Nat.fits(Nat.mul(a, c)), Nat.mul(a, c), p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, st, {==}, Pn.nat_mul(p, ps, a, c, Cm.nat.fits(a, Pc.Pl.n(p), ox), Cm.nat.fits(c, Pc.Pl.n(p), oy), st, h, l, r)))))

def nat_mul.y(y: Nt.Wd, +s: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_mul{}}, Nt.Wd.nat{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  Vw.two.nat(y, Nt.Number.nat{s}, w, Nt.Prim.nat_mul{}, v => @+ry: Re.Is(Pc.Pl.n(p), v, hy, ly) -> @+e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_mul{}}, Nt.Wd.nat{s}, v) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st),
    {==}, c => {==}, c => d => {==},
    +c => +ry => +e => nat_mul.of(s, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f), e)(ry, e)

def nat_mul(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_mul{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  Vw.one.nat(x, y, w, Nt.Prim.nat_mul{}, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> @+e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_mul{}}, v, y) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st),
    c => b => {==}, c => d => b => {==},
    +c => +rx => +e => nat_mul.y(y, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f), e)(rx, e)

def nat_sub.of(+a: Nat, +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{a}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{c}, hy, ly), +e: {Some{Nt.Wd.nat.if(Nt.Nat.fits(Nat.sub(a, c)), Nat.sub(a, c))} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, Nt.Wd.nat{Nat.sub(a, c)}, w, (%nat.is(Nat.sub(a, c), sub.fits(a, c, Cm.nat.fits(a, Pc.Pl.n(p), ox))) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e : {Some{Nt.Wd.nat{Nat.sub(a, c)}} == Some{w} : Maybe<&2, Nt.Wd>}),
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, y}, st}}, h, l, ps, Nt.Wd.nat{Nat.sub(a, c)}, st), hx, lx, 2064, U32.from_nat(a), qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{2064, U32.from_nat(a)}, st}}, h, l, ps, Nt.Wd.nat{Nat.sub(a, c)}, st), hy, ly, 2064, U32.from_nat(c), qy,
        ((nat.ok(Nat.sub(a, c), sub.fits(a, c, Cm.nat.fits(a, Pc.Pl.n(p), ox))), Unit{}), Pn.nat_sub(p, ps, a, c, Cm.nat.fits(a, Pc.Pl.n(p), ox), Cm.nat.fits(c, Pc.Pl.n(p), oy), st, h, l, r)))))

def nat_sub.y(y: Nt.Wd, +s: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_sub{}}, Nt.Wd.nat{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  Vw.two.nat(y, Nt.Number.nat{s}, w, Nt.Prim.nat_sub{}, v => @+ry: Re.Is(Pc.Pl.n(p), v, hy, ly) -> @+e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_sub{}}, Nt.Wd.nat{s}, v) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st),
    {==}, c => {==}, c => d => {==},
    +c => +ry => +e => nat_sub.of(s, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f), e)(ry, e)

def nat_sub(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_sub{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  Vw.one.nat(x, y, w, Nt.Prim.nat_sub{}, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> @+e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_sub{}}, v, y) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st),
    c => b => {==}, c => d => b => {==},
    +c => +rx => +e => nat_sub.y(y, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f), e)(rx, e)

def nat_double.of(+y: Nt.Wd, +a: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{a}, hx, lx), +e: {Some{Nt.Wd.nat.if(Nt.Nat.fits(Nat.double(a)), Nat.double(a))} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_double{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_double{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.nat.if(Nt.Nat.fits(Nat.double(a)), Nat.double(a)), w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_double{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, Nt.Wd.nat.if(Nt.Nat.fits(Nat.double(a)), Nat.double(a)), st), hx, lx, 2064, U32.from_nat(a), qx,
        nat.res(Nt.Nat.fits(Nat.double(a)), Nat.double(a), p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_double{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(a)}, st}, h, l, ps, st, {==}, Pn.nat_double(p, ps, a, Cm.nat.fits(a, Pc.Pl.n(p), ox), st, h, l, r))))

def nat_double(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_double{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_double{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  Vw.one.nat(x, y, w, Nt.Prim.nat_double{}, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> @+e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_double{}}, v, y) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_double{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st),
    c => b => {==}, c => d => b => {==},
    +c => +rx => +e => nat_double.of(y, c, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f), e)(rx, e)

def nat_pred.of(+y: Nt.Wd, +a: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{1n+a}, hx, lx), +e: {Some{Nt.Wd.nat.if(Nt.Nat.fits(a), a)} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_pred{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_pred{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.nat{a}, w, (%nat.is(a, Lm.fits.back(a, N.fits.pred(32n, a, Cm.nat.fits(1n+a, Pc.Pl.n(p), ox)))) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e : {Some{Nt.Wd.nat{a}} == Some{w} : Maybe<&2, Nt.Wd>}),
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_pred{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, Nt.Wd.nat{a}, st), hx, lx, 2064, U32.from_nat(1n+a), qx,
        ((nat.ok(a, Lm.fits.back(a, N.fits.pred(32n, a, Cm.nat.fits(1n+a, Pc.Pl.n(p), ox)))), Unit{}), Pn.nat_pred(p, ps, a, Cm.nat.fits(1n+a, Pc.Pl.n(p), ox), st, h, l, r))))

def nat_pred.go(n: Nat, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{n}, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_pred{}}, Nt.Wd.nat{n}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_pred{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match n:
    case 0n:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_pred{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case 1n++c:
      nat_pred.of(y, c, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)

def nat_pred(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_pred{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_pred{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  Vw.one.nat(x, y, w, Nt.Prim.nat_pred{}, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> @+e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.nat_pred{}}, v, y) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_pred{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st),
    c => b => {==}, c => d => b => {==},
    +n => +rx => +e => nat_pred.go(n, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f), e)(rx, e)
