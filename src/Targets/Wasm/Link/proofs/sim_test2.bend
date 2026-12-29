# Link: the code of a test does what the test says, for all tests
# ================================================================
#
# The code of a test comes in two parts, after the word x (mid) and after the word y (fin).
# mid leaves something of x on the stack (Mid), and fin the Bool that Native gives.

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../shared/proofs/fixed.bend as Fx
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./table.bend as Tb
import ./nums.bend as Nu
import ./rel.bend as Re
import ./look.bend as Lk
import ./range.bend as Ra
import ./kinds.bend as Kd
import ./equal.bend as Eq
import ./compare.bend as Cm
import ./rels.bend as Rl
import ./ctors.bend as Ct
import ./finds.bend as Fi
import ./place.bend as Pc
import ./short.bend as Sh
import ./seen.bend as Se
import ../../../../Shared/proofs/u32.bend as U321

# Whole words
# -----------

def rfl(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.rfl{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.rfl{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.rfl{}, y, n, hx, lx, b, rx, e)
  +ee = {(%Equal.sym(U32, hx, Re.Hi(n, x), Fi.hx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(_, 272), U32.is_eq(lx, 0)) == b : Bool};
      %Equal.sym(U32, lx, Re.Lw(n, x), Fi.lx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(Re.Hi(n, x), 272), U32.is_eq(_, 0)) == b : Bool};
      Eq.rfl(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e) : {Bool.and(U32.is_eq(hx, 272), U32.is_eq(lx, 0)) == b : Bool}) : {Bool.and(U32.is_eq(hx, 272), U32.is_eq(lx, 0)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Test.fin(Nt.Test.rfl{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.word(p, 272, 0, ps, hx, lx, st, h, l, r)

def nil(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.nil{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.nil{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.nil{}, y, n, hx, lx, b, rx, e)
  +ee = {(%Equal.sym(U32, hx, Re.Hi(n, x), Fi.hx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(_, 512), U32.is_eq(lx, 0)) == b : Bool};
      %Equal.sym(U32, lx, Re.Lw(n, x), Fi.lx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(Re.Hi(n, x), 512), U32.is_eq(_, 0)) == b : Bool};
      Eq.nil(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e) : {Bool.and(U32.is_eq(hx, 512), U32.is_eq(lx, 0)) == b : Bool}) : {Bool.and(U32.is_eq(hx, 512), U32.is_eq(lx, 0)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Test.fin(Nt.Test.nil{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.word(p, 512, 0, ps, hx, lx, st, h, l, r)

def none(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.none{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.none{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.none{}, y, n, hx, lx, b, rx, e)
  +ee = {(%Equal.sym(U32, hx, Re.Hi(n, x), Fi.hx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(_, 4294967295), U32.is_eq(lx, 4294967295)) == b : Bool};
      %Equal.sym(U32, lx, Re.Lw(n, x), Fi.lx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(Re.Hi(n, x), 4294967295), U32.is_eq(_, 4294967295)) == b : Bool};
      Eq.none(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e) : {Bool.and(U32.is_eq(hx, 4294967295), U32.is_eq(lx, 4294967295)) == b : Bool}) : {Bool.and(U32.is_eq(hx, 4294967295), U32.is_eq(lx, 4294967295)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Test.fin(Nt.Test.none{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.none(p, ps, hx, lx, st, h, l, r)

def lab(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.lab{k}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.lab{k}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.lab{k}, y, n, hx, lx, b, rx, e)
  +ee = {(%Equal.sym(U32, hx, Re.Hi(n, x), Fi.hx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(_, 656), U32.is_eq(lx, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)))) == b : Bool};
      %Equal.sym(U32, lx, Re.Lw(n, x), Fi.lx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(Re.Hi(n, x), 656), U32.is_eq(_, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)))) == b : Bool};
      Eq.lab(x, n, y, b, m, k, uk, Se.Whole.ok(n, x, hx, lx, w), e) : {Bool.and(U32.is_eq(hx, 656), U32.is_eq(lx, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)))) == b : Bool}) : {Bool.and(U32.is_eq(hx, 656), U32.is_eq(lx, Fx.Cut(Nu.Lab(Pc.Pl.n(p), k)))) == b : Bool}}
  %ee : Sh.Fin(p, Em.Test.fin(Nt.Test.lab{k}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.lab(p, k, ps, hx, lx, st, h, l, r)

def small(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.small{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.small{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.small{}, y, n, hx, lx, b, rx, e)
  +ee = {(%Equal.sym(Bool, U321.Lt(H.minus(hx, 2064, U32.is_ge(lx, 0)), U32.sub(lx, 0), 0, 4294967295), Bool.and(U32.is_eq(U32.sub(hx, 2064), 0), U32.is_lt(lx, 4294967295)), Cm.small.of(hx, lx)) : {_ == b : Bool};
      %Equal.sym(U32, hx, Re.Hi(n, x), Fi.hx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(U32.sub(_, 2064), 0), U32.is_lt(lx, 4294967295)) == b : Bool};
      %Equal.sym(U32, lx, Re.Lw(n, x), Fi.lx.eq(x, n, hx, lx, w)) : {Bool.and(U32.is_eq(U32.sub(Re.Hi(n, x), 2064), 0), U32.is_lt(_, 4294967295)) == b : Bool};
      Cm.small(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e) : {U321.Lt(H.minus(hx, 2064, U32.is_ge(lx, 0)), U32.sub(lx, 0), 0, 4294967295) == b : Bool}) : {U321.Lt(H.minus(hx, 2064, U32.is_ge(lx, 0)), U32.sub(lx, 0), 0, 4294967295) == b : Bool}}
  %ee : Sh.Fin(p, Em.Test.fin(Nt.Test.small{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.small(p, ps, hx, lx, st, h, l, r)

# Two words
# ---------

def eq(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.eq{}, x, y) == Some{b} : Maybe<&2, Bool>}, +hy: U32, +ly: U32, ry: Re.Is(Pc.Pl.n(p), y, hy, ly)) -> Sh.Fin(p, Em.Test.fin(Nt.Test.eq{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, b, st):
  %Cm.eq(x, y, Pc.Pl.n(p), hx, lx, hy, ly, b, m, rx, ry, e) : Sh.Fin(p, Em.Test.fin(Nt.Test.eq{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, _, st)
  Sh.eq(p, ps, hx, lx, hy, ly, st, h, l, r)

def lt(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.lt{}, x, y) == Some{b} : Maybe<&2, Bool>}, +hy: U32, +ly: U32, ry: Re.Is(Pc.Pl.n(p), y, hy, ly)) -> Sh.Fin(p, Em.Test.fin(Nt.Test.lt{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, b, st):
  %Cm.lt(x, y, Pc.Pl.n(p), hx, lx, hy, ly, b, m, rx, ry, e) : Sh.Fin(p, Em.Test.fin(Nt.Test.lt{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, _, st)
  Sh.lt(p, ps, hx, lx, hy, ly, st, h, l, r)

def same(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.same{}, x, y) == Some{b} : Maybe<&2, Bool>}, +hy: U32, +ly: U32, ry: Re.Is(Pc.Pl.n(p), y, hy, ly)) -> Sh.Fin(p, Em.Test.fin(Nt.Test.same{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, b, st):
  %Cm.same(x, y, Pc.Pl.n(p), hx, lx, hy, ly, b, m, rx, ry, e) : Sh.Fin(p, Em.Test.fin(Nt.Test.same{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, _, st)
  Sh.eq(p, ps, hx, lx, hy, ly, st, h, l, r)

def rel.eq(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, x, y) == Some{b} : Maybe<&2, Bool>}, +hy: U32, +ly: U32, ry: Re.Is(Pc.Pl.n(p), y, hy, ly)) -> Sh.Fin(p, Em.Test.fin(Nt.Test.rel{Nt.Rel.eq{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, b, st):
  %Rl.eq(x, y, Pc.Pl.n(p), hx, lx, hy, ly, b, m, rx, ry, e) : Sh.Fin(p, Em.Test.fin(Nt.Test.rel{Nt.Rel.eq{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, _, st)
  Sh.eq(p, ps, hx, lx, hy, ly, st, h, l, r)

def rel.lt(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, x, y) == Some{b} : Maybe<&2, Bool>}, +hy: U32, +ly: U32, ry: Re.Is(Pc.Pl.n(p), y, hy, ly)) -> Sh.Fin(p, Em.Test.fin(Nt.Test.rel{Nt.Rel.lt{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, b, st):
  %Rl.lt(x, y, Pc.Pl.n(p), hx, lx, hy, ly, b, m, rx, ry, e) : Sh.Fin(p, Em.Test.fin(Nt.Test.rel{Nt.Rel.lt{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, _, st)
  Sh.lt(p, ps, hx, lx, hy, ly, st, h, l, r)

def rel.bit(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.rel{Nt.Rel.bit{}}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.rel{Nt.Rel.bit{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  %Rl.bit(x, Pc.Pl.n(p), hx, lx, y, b, rx, e) : Sh.Fin(p, Em.Test.fin(Nt.Test.rel{Nt.Rel.bit{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.bit(p, ps, hx, lx, st, h, l, r)

# A Bool and a Word
# -----------------

def unbit.if(a: Bool, b: Bool) -> {Bool.or(a, b) == Maybe.is_some(&2, Bool, Pg.Program.unbit.if(a, b)) : Bool}:
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# x is the constructor True or the constructor False
def bool.of(x: Nt.Wd) -> {Bool.or(Ct.Bare(x, Nt.Name.bool(True{})), Ct.Bare(x, Nt.Name.bool(False{}))) == Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) : Bool}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{+k}:
      unbit.if(Sd.Name.is_eq(k, Pg.Program.name.true()), Sd.Name.is_eq(k, Pg.Program.name.false()))
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def ok.out(c: Bool, -a: Maybe<&2, Bool>, -b: Bool, e: {Nt.Test.run.if(c, a) == Some{b} : Maybe<&2, Bool>}) -> {a == Some{b} : Maybe<&2, Bool>}:
  match c:
    case True{}:
      e
    case False{}:
      K.none.some(Bool, {a == Some{b} : Maybe<&2, Bool>}, b, e)

def vis.bits(x: Nt.Wd, -y: Nt.Wd, -b: Bool, e: {Nt.Test.run(Nt.Test.bits{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.is_value(x) == True{} : Bool}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.adr{_}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.num{_}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.raw{_}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def bits.mid(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.bits{}, x, y) == Some{b} : Maybe<&2, Bool>}, +ut: Nu.Used(Pc.Pl.n(p), Nt.Name.bool(True{})), +uf: Nu.Used(Pc.Pl.n(p), Nt.Name.bool(False{}))) -> Sh.Fin(p, Em.Is.bool(Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.bits{}, y, n, hx, lx, b, rx, e)
  +v = vis.bits(x, y, b, e)
  +ee = {(%Equal.sym(Bool, Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(True{})), 16)), U32.is_eq(lx, 0)), Ct.Bare(x, Nt.Name.bool(True{})), Fi.bare(x, n, hx, lx, m, w, v, Nt.Name.bool(True{}), ut)) : {Bool.or(_, Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(False{})), 16)), U32.is_eq(lx, 0))) == Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) : Bool};
      %Equal.sym(Bool, Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(False{})), 16)), U32.is_eq(lx, 0)), Ct.Bare(x, Nt.Name.bool(False{})), Fi.bare(x, n, hx, lx, m, w, v, Nt.Name.bool(False{}), uf)) : {Bool.or(Ct.Bare(x, Nt.Name.bool(True{})), _) == Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) : Bool};
      bool.of(x) : {Bool.or(Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(True{})), 16)), U32.is_eq(lx, 0)), Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(False{})), 16)), U32.is_eq(lx, 0))) == Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) : Bool}) : {Bool.or(Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(True{})), 16)), U32.is_eq(lx, 0)), Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(False{})), 16)), U32.is_eq(lx, 0))) == Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) : Bool}}
  %ee : Sh.Fin(p, Em.Is.bool(Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Pc.frag(p, Em.Is.bool(Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(True{})), 16), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(False{})), 16), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(True{})), 16)), U32.is_eq(lx, 0)), Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(False{})), 16)), U32.is_eq(lx, 0)))}, st}, hx, lx, r, {==}, {==})

def bits.of(y: Nt.Wd, +x: Nt.Wd, +n: Nu.Nums, +m: Nu.Made(n), +b: Bool, +hy: U32, +ly: U32, +ry: Re.Is(n, y, hy, ly), +e: {Nt.Test.calc(Nt.Test.bits{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(U32.shrn(hy, 7n), 18, 32)) == b : Bool}:
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw1683}:
      (o, _) = ry
      (_, h0) = o
      (u, _) = h0
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw1683}), Se.kind(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw1683}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 18, 32), False{}, Ra.lab(n, k, 18n, 32n, m, u, {==}, {==}, r => {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), _) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw1684}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw1684}), Se.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw1684}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw1685}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw1685}), Se.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw1685}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw1686}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw1686}), Se.kind(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw1686}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw1687}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw1687}), Se.kind(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw1687}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw1688}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw1688}), Se.kind(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw1688}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw1689}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw1689}), Se.kind(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw1689}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw1690}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw1690}), Se.kind(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw1690}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ctor{+k}:
      (o, _) = ry
      (_, u) = o
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.ctor{k}), Se.kind(n, Nt.Wd.ctor{k}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 18, 32), False{}, Ra.lab(n, k, 18n, 32n, m, u, {==}, {==}, r => {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), _) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.odd{+k}:
      (o, _) = ry
      (_, u) = o
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.odd{k}), Se.kind(n, Nt.Wd.odd{k}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      %Equal.sym(Bool, Ra.Range(Nu.Lab(n, k), 18, 32), False{}, Ra.lab(n, k, 18n, 32n, m, u, {==}, {==}, r => {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), _) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.lab{+k}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.lab{k}), Se.kind(n, Nt.Wd.lab{k}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.rfl{}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.rfl{}), Se.kind(n, Nt.Wd.rfl{}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.opq{}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.opq{}), Se.kind(n, Nt.Wd.opq{}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.nil{}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.nil{}), Se.kind(n, Nt.Wd.nil{}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.nat{+c}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.nat{c}), Se.kind(n, Nt.Wd.nat{c}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.word{+c, +x0}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.word{c, x0}), Se.kind(n, Nt.Wd.word{c, x0}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      %Equal.sym(Bool, Ra.Range(Em.Kind.word(c), 18, 32), Nat.is_lt(c, 32n), Kd.word.room(c, Kd.size(n, c, x0, Se.Whole.ok(n, Nt.Wd.word{c, x0}, hy, ly, ry)))) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), _) == b : Bool}
      K.some.inj(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Nat.is_lt(c, 32n)), b, e)
    case Nt.Wd.u32{+x0}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.u32{x0}), Se.kind(n, Nt.Wd.u32{x0}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.fun{+f}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.fun{f}), Se.kind(n, Nt.Wd.fun{f}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.exp{+f}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.exp{f}), Se.kind(n, Nt.Wd.exp{f}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(U32.shrn(hy, 7n), 18, 32)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(U32.shrn(hy, 7n), 18, 32)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(U32.shrn(hy, 7n), 18, 32)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(U32.shrn(hy, 7n), 18, 32)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(U32.shrn(hy, 7n), 18, 32)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(U32.shrn(hy, 7n), 18, 32)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(U32.shrn(hy, 7n), 18, 32)) == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(U32.shrn(hy, 7n), 18, 32)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw1691}:
      %Equal.sym(U32, U32.shrn(hy, 7n), Lk.Wd.kind(n, Nt.Wd.arr{ax, sx, kx, uw1691}), Se.kind(n, Nt.Wd.arr{ax, sx, kx, uw1691}, hy, ly, m, ry, {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(_, 18, 32)) == b : Bool}
      %Equal.sym(Bool, Ra.Range(Em.Flat.kind(sx, kx), 18, 32), False{}, Ra.past(Em.Flat.kind(sx, kx), 18n, 32n, Re.arr.big(n, ax, sx, kx, uw1691, Se.Whole.ok(n, Nt.Wd.arr{ax, sx, kx, uw1691}, hy, ly, ry)), {==}, {==}, r => {==})) : {Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), _) == b : Bool}
      Equal.trans(Bool, Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), False{}), False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.some.inj(Bool, False{}, b, e))

def bits.fin(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.bits{}, x, y) == Some{b} : Maybe<&2, Bool>}, +hy: U32, +ly: U32, +ry: Re.Is(Pc.Pl.n(p), y, hy, ly)) -> Sh.Fin(p, Em.Test.fin(Nt.Test.bits{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.t{Maybe.is_some(&2, Bool, Nt.Wd.bit(x))}, st}}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  %bits.of(y, x, n, m, b, hy, ly, ry, ok.out(Nt.Test.is_ok(Nt.Test.bits{}, Nt.Wd.sort(x)), Nt.Test.calc(Nt.Test.bits{}, x, y), b, e)) : Sh.Fin(p, Em.Test.fin(Nt.Test.bits{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.t{Maybe.is_some(&2, Bool, Nt.Wd.bit(x))}, st}}, h, l, ps, _, st)
  Pc.frag(p, Em.Test.fin(Nt.Test.bits{}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 18}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{hy, ly}, Con{Fg.El.t{Maybe.is_some(&2, Bool, Nt.Wd.bit(x))}, st}}, h, l, Con{Fg.El.t{Bool.and(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), Ra.Range(U32.shrn(hy, 7n), 18, 32))}, st}, h, l, r, {==}, {==})
