# Link: the code of a test does what the test says
# ================================================
#
# One lemma for each test: when Native says b, the code of the test leaves b on the stack.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./tag.bend as Tg
import ./rel.bend as Re
import ./look.bend as Lk
import ./range.bend as Ra
import ./kinds.bend as Kd
import ./flat.bend as Ft
import ./place.bend as Pc
import ./short.bend as Sh
import ./seen.bend as Se
import ../../../../Shared/proofs/u32.bend as U321

# Tests of the kind
# -----------------

def fun(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.fun{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.fun{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.fun{}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.fun{}, y, b, {==}, e)
  %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), 10), U32.is_eq(Lk.Wd.kind(n, x), 10), b, Equal.cong(U32, Bool, k => U32.is_eq(k, 10), U32.shrn(hx, 7n), Lk.Wd.kind(n, x), Se.kind(n, x, hx, lx, m, w, t)), Kd.fun(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.fun{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.kind(p, 10, ps, hx, lx, st, h, l, r)

def exp(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.exp{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.exp{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.exp{}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.exp{}, y, b, {==}, e)
  %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), 11), U32.is_eq(Lk.Wd.kind(n, x), 11), b, Equal.cong(U32, Bool, k => U32.is_eq(k, 11), U32.shrn(hx, 7n), Lk.Wd.kind(n, x), Se.kind(n, x, hx, lx, m, w, t)), Kd.exp(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.exp{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.kind(p, 11, ps, hx, lx, st, h, l, r)

def is_lab(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.is_lab{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.is_lab{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.is_lab{}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.is_lab{}, y, b, {==}, e)
  %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), 5), U32.is_eq(Lk.Wd.kind(n, x), 5), b, Equal.cong(U32, Bool, k => U32.is_eq(k, 5), U32.shrn(hx, 7n), Lk.Wd.kind(n, x), Se.kind(n, x, hx, lx, m, w, t)), Kd.is_lab(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.is_lab{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.kind(p, 5, ps, hx, lx, st, h, l, r)

def con(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.con{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.con{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.con{}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.con{}, y, b, {==}, e)
  %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), 9), U32.is_eq(Lk.Wd.kind(n, x), 9), b, Equal.cong(U32, Bool, k => U32.is_eq(k, 9), U32.shrn(hx, 7n), Lk.Wd.kind(n, x), Se.kind(n, x, hx, lx, m, w, t)), Kd.con(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.con{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.kind(p, 9, ps, hx, lx, st, h, l, r)

def fwd(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.fwd{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.fwd{}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.fwd{}, y, b, {==}, e)
  %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), 13), U32.is_eq(Lk.Wd.kind(n, x), 13), b, Equal.cong(U32, Bool, k => U32.is_eq(k, 13), U32.shrn(hx, 7n), Lk.Wd.kind(n, x), Se.kind(n, x, hx, lx, m, w, t)), Kd.fwd(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.fwd{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.kind(p, 13, ps, hx, lx, st, h, l, r)

def pair.q0(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.pair{Bk.Quan.Q0{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.pair{Bk.Quan.Q0{}}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.pair{Bk.Quan.Q0{}}, y, b, {==}, e)
  %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), 6), U32.is_eq(Lk.Wd.kind(n, x), 6), b, Equal.cong(U32, Bool, k => U32.is_eq(k, 6), U32.shrn(hx, 7n), Lk.Wd.kind(n, x), Se.kind(n, x, hx, lx, m, w, t)), Kd.pair.q0(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.pair{Bk.Quan.Q0{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.kind(p, 6, ps, hx, lx, st, h, l, r)

def pair.q1(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.pair{Bk.Quan.Q1{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.pair{Bk.Quan.Q1{}}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.pair{Bk.Quan.Q1{}}, y, b, {==}, e)
  %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), 7), U32.is_eq(Lk.Wd.kind(n, x), 7), b, Equal.cong(U32, Bool, k => U32.is_eq(k, 7), U32.shrn(hx, 7n), Lk.Wd.kind(n, x), Se.kind(n, x, hx, lx, m, w, t)), Kd.pair.q1(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.pair{Bk.Quan.Q1{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.kind(p, 7, ps, hx, lx, st, h, l, r)

def pair.q2(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.pair{Bk.Quan.Q2{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.pair{Bk.Quan.Q2{}}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.pair{Bk.Quan.Q2{}}, y, b, {==}, e)
  %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), 8), U32.is_eq(Lk.Wd.kind(n, x), 8), b, Equal.cong(U32, Bool, k => U32.is_eq(k, 8), U32.shrn(hx, 7n), Lk.Wd.kind(n, x), Se.kind(n, x, hx, lx, m, w, t)), Kd.pair.q2(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.pair{Bk.Quan.Q2{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.kind(p, 8, ps, hx, lx, st, h, l, r)

def nat(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.num{Nt.Num.nat{}}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.num{Nt.Num.nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.num{Nt.Num.nat{}}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.num{Nt.Num.nat{}}, y, b, {==}, e)
  %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), 16), U32.is_eq(Lk.Wd.kind(n, x), 16), b, Equal.cong(U32, Bool, k => U32.is_eq(k, 16), U32.shrn(hx, 7n), Lk.Wd.kind(n, x), Se.kind(n, x, hx, lx, m, w, t)), Kd.nat(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.num{Nt.Num.nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.kind(p, 16, ps, hx, lx, st, h, l, r)

def u32(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.num{Nt.Num.u32{}}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.num{Nt.Num.u32{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.num{Nt.Num.u32{}}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.num{Nt.Num.u32{}}, y, b, {==}, e)
  %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), 17), U32.is_eq(Lk.Wd.kind(n, x), 17), b, Equal.cong(U32, Bool, k => U32.is_eq(k, 17), U32.shrn(hx, 7n), Lk.Wd.kind(n, x), Se.kind(n, x, hx, lx, m, w, t)), Kd.u32(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.num{Nt.Num.u32{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.kind(p, 17, ps, hx, lx, st, h, l, r)

def word(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +j: Nat, +hj: {Nat.is_le(j, 32n) == True{} : Bool}, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.num{Nt.Num.word{j}}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.num{Nt.Num.word{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.num{Nt.Num.word{j}}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.num{Nt.Num.word{j}}, y, b, {==}, e)
  %Equal.trans(Bool, U32.is_eq(U32.shrn(hx, 7n), Em.Kind.word(j)), U32.is_eq(Lk.Wd.kind(n, x), Em.Kind.word(j)), b, Equal.cong(U32, Bool, k => U32.is_eq(k, Em.Kind.word(j)), U32.shrn(hx, 7n), Lk.Wd.kind(n, x), Se.kind(n, x, hx, lx, m, w, t)), Kd.word(x, n, y, b, j, hj, m, Se.Whole.ok(n, x, hx, lx, w), e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.num{Nt.Num.word{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.kind(p, Em.Kind.word(j), ps, hx, lx, st, h, l, r)

def is_pair(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.is_pair{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.is_pair{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.is_pair{}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.is_pair{}, y, b, {==}, e)
  %Equal.trans(Bool, Ra.Range(U32.shrn(hx, 7n), 6, 3), Ra.Range(Lk.Wd.kind(n, x), 6, 3), b, Equal.cong(U32, Bool, k => Ra.Range(k, 6, 3), U32.shrn(hx, 7n), Lk.Wd.kind(n, x), Se.kind(n, x, hx, lx, m, w, t)), Kd.is_pair(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.is_pair{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.kinds(p, 6, 3, ps, hx, lx, st, h, l, r)

def live(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.live{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.live{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.live{}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.live{}, y, b, {==}, e)
  %Equal.trans(Bool, Ra.Range(U32.shrn(hx, 7n), 7, 2), Ra.Range(Lk.Wd.kind(n, x), 7, 2), b, Equal.cong(U32, Bool, k => Ra.Range(k, 7, 2), U32.shrn(hx, 7n), Lk.Wd.kind(n, x), Se.kind(n, x, hx, lx, m, w, t)), Kd.live(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.live{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.kinds(p, 7, 2, ps, hx, lx, st, h, l, r)

# Tests of flags
# --------------

def data(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.data{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.data{}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.data{}, y, b, {==}, e)
  +k = Se.Whole.ok(n, x, hx, lx, w)
  +a = U321.Bit(U32.shrn(hx, 4n))
  +c = U321.Bit(U32.shrn(Lk.Wd.flags(x), 4n))
  %Equal.trans(Bool, a, c, b, (%Equal.sym(U32, hx, Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), Se.high(n, x, hx, lx, w, t)) : {U321.Bit(U32.shrn(_, 4n)) == c : Bool};
      Tg.data(Lk.Wd.kind(n, x), Lk.Wd.flags(x), Lk.few(x, n, m, k), Lk.seven(x, n, k)) : {a == c : Bool}), Kd.data(x, n, y, b, k, e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.data{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.data(p, ps, hx, lx, st, h, l, r)

def ptr(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.ptr{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.ptr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.ptr{}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.ptr{}, y, b, {==}, e)
  +k = Se.Whole.ok(n, x, hx, lx, w)
  +a = U321.Bit(U32.shrn(hx, 5n))
  +c = U321.Bit(U32.shrn(Lk.Wd.flags(x), 5n))
  %Equal.trans(Bool, a, c, b, (%Equal.sym(U32, hx, Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), Se.high(n, x, hx, lx, w, t)) : {U321.Bit(U32.shrn(_, 5n)) == c : Bool};
      Tg.ptr(Lk.Wd.kind(n, x), Lk.Wd.flags(x), Lk.few(x, n, m, k), Lk.seven(x, n, k)) : {a == c : Bool}), Kd.ptr(x, n, y, b, k, e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.ptr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.ptr(p, ps, hx, lx, st, h, l, r)

def unique(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.unique{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.unique{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.unique{}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.unique{}, y, b, {==}, e)
  +k = Se.Whole.ok(n, x, hx, lx, w)
  +a = U321.Bit(U32.shrn(hx, 6n))
  +c = U321.Bit(U32.shrn(Lk.Wd.flags(x), 6n))
  %Equal.trans(Bool, a, c, b, (%Equal.sym(U32, hx, Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), Se.high(n, x, hx, lx, w, t)) : {U321.Bit(U32.shrn(_, 6n)) == c : Bool};
      Tg.unique(Lk.Wd.kind(n, x), Lk.Wd.flags(x), Lk.few(x, n, m, k), Lk.seven(x, n, k)) : {a == c : Bool}), Kd.unique(x, n, y, b, k, e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.unique{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.unique(p, ps, hx, lx, st, h, l, r)

# Constructors
# ------------

# a word is below the first one of the kind j when its kind is
def lt.first(+h: U32, +l: U32, +k: U32, +f: U32, +j: U32, eh: {h == Em.Hi(k, f) : U32}, hk: Tg.Few(k), hf: Tg.Seven(f), hj: Tg.Few(j)) -> {U321.Lt(h, l, Em.Hi(j, 0), 0) == U32.is_lt(k, j) : Bool}:
  +g = Em.Hi(j, 0)
  %Equal.sym(Bool, U32.is_lt(l, 0), False{}, Tg.ge.lt(U32.cmp(l, 0), H.ge.zero(l))) : {Bool.or(U32.is_lt(h, g), Bool.and(U32.is_eq(h, g), _)) == U32.is_lt(k, j) : Bool}
  %Equal.sym(Bool, Bool.and(U32.is_eq(h, g), False{}), False{}, K.and.f(U32.is_eq(h, g))) : {Bool.or(U32.is_lt(h, g), _) == U32.is_lt(k, j) : Bool}
  %Equal.sym(Bool, Bool.or(U32.is_lt(h, g), False{}), U32.is_lt(h, g), K.or.f(U32.is_lt(h, g))) : {_ == U32.is_lt(k, j) : Bool}
  %Equal.sym(U32, h, Em.Hi(k, f), eh) : {U32.is_lt(_, g) == U32.is_lt(k, j) : Bool}
  Tg.lt(k, f, j, hk, hf, hj)

def below(+n: Nu.Nums, +x: Nt.Wd, +hx: U32, +lx: U32, +j: U32, +m: Nu.Made(n), +w: Re.Whole(n, x, hx, lx), +t: {Lk.Wd.is_tagged(x) == True{} : Bool}, hj: Tg.Few(j)) -> {U321.Lt(hx, lx, Em.Hi(j, 0), 0) == U32.is_lt(Lk.Wd.kind(n, x), j) : Bool}:
  +k = Se.Whole.ok(n, x, hx, lx, w)
  lt.first(hx, lx, Lk.Wd.kind(n, x), Lk.Wd.flags(x), j, Se.high(n, x, hx, lx, w, t), Lk.few(x, n, m, k), Lk.seven(x, n, k), hj)

def is_ctor(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.is_ctor{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.is_ctor{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.is_ctor{}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.is_ctor{}, y, b, {==}, e)
  %Equal.trans(Bool, Bool.not(U321.Lt(hx, lx, 2048, 0)), Bool.not(U32.is_lt(Lk.Wd.kind(n, x), 16)), b, Equal.cong(Bool, Bool, c => Bool.not(c), U321.Lt(hx, lx, 2048, 0), U32.is_lt(Lk.Wd.kind(n, x), 16), below(n, x, hx, lx, 16, m, w, t, {==})), Kd.is_ctor(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.is_ctor{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.is_ctor(p, ps, hx, lx, st, h, l, r)

def arr(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Test.run(Nt.Test.arr{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Test.fin(Nt.Test.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +n = Pc.Pl.n(p)
  +w = Se.whole(x, Nt.Test.arr{}, y, n, hx, lx, b, rx, e)
  +t = Se.tagged(x, Nt.Test.arr{}, y, b, {==}, e)
  %Equal.trans(Bool, Ft.Has(U32.shrn(hx, 7n)), Ft.Has(Lk.Wd.kind(n, x)), b, Equal.cong(U32, Bool, k => Ft.Has(k), U32.shrn(hx, 7n), Lk.Wd.kind(n, x), Se.kind(n, x, hx, lx, m, w, t)), Kd.arr(x, n, y, b, m, Se.Whole.ok(n, x, hx, lx, w), e)) :
    Sh.Fin(p, Em.Test.fin(Nt.Test.arr{}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  Sh.arr(p, ps, hx, lx, st, h, l, r)
