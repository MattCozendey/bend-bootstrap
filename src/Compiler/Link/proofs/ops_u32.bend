# Link: arithmetic on U32s and Words
# ==================================
#
# For each such operation: when Native gives a result, the code leaves its word (Go.Good).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/limits.bend as Lm
import ../../shared/wasm/counts.bend as Ct
import ../../shared/wasm/valid.bend as V
import ../../shared/wasm/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./look.bend as Lk
import ./compare.bend as Cm
import ./place.bend as Pc
import ./rels.bend as Rl
import ./sim_op3.bend as Wo
import ./sim_prim2.bend as Pu
import ./good.bend as Go
import ./ops_nat.bend as Bt

# U32s
# ----

def u32_add.of(+x0: Word(32n), +y0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{y0}, hy, ly), +e: {Some{Nt.Wd.u32{Bt.bits(U32.add(U32{x0}, U32{y0}))}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, st, Nt.Wd.u32{Bt.bits(U32.add(U32{x0}, U32{y0}))}, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{y}, st}}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.add(U32{x0}, U32{y0}))}, st), hx, lx, 1104, U32{x0}, qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.u{U32{x0}}, st}}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.add(U32{x0}, U32{y0}))}, st), hy, ly, 1104, U32{y0}, qy,
        (({==}, Unit{}), Pu.u32_add(p, ps, U32{x0}, U32{y0}, st, h, l, r)))))

def u32_add.y(y: Nt.Wd, +s: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_add{}}, Nt.Wd.u32{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st):
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{+x0}:
      u32_add.of(s, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)

def u32_add.no_nat(y: Nt.Wd, +c: Nat) -> {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_add{}}, Nt.Wd.nat{c}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Nt.Wd.ptr{_, _, _}:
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
    case Nt.Wd.arr{_, _, _}:
      {==}

def u32_add.no_word(y: Nt.Wd, +c: Nat, +x0: Word(c)) -> {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_add{}}, Nt.Wd.word{c, x0}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Nt.Wd.ptr{_, _, _}:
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
    case Nt.Wd.arr{_, _, _}:
      {==}

def u32_add(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_add{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{+c}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, (%u32_add.no_nat(y, c) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.word{+c, +x0}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, (%u32_add.no_word(y, c, x0) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.u32{+x0}:
      u32_add.y(y, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)

def u32_sub.of(+x0: Word(32n), +y0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{y0}, hy, ly), +e: {Some{Nt.Wd.u32{Bt.bits(U32.sub(U32{x0}, U32{y0}))}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, st, Nt.Wd.u32{Bt.bits(U32.sub(U32{x0}, U32{y0}))}, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{y}, st}}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.sub(U32{x0}, U32{y0}))}, st), hx, lx, 1104, U32{x0}, qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.u{U32{x0}}, st}}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.sub(U32{x0}, U32{y0}))}, st), hy, ly, 1104, U32{y0}, qy,
        (({==}, Unit{}), Pu.u32_sub(p, ps, U32{x0}, U32{y0}, st, h, l, r)))))

def u32_sub.y(y: Nt.Wd, +s: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_sub{}}, Nt.Wd.u32{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st):
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{+x0}:
      u32_sub.of(s, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)

def u32_sub.no_nat(y: Nt.Wd, +c: Nat) -> {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_sub{}}, Nt.Wd.nat{c}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Nt.Wd.ptr{_, _, _}:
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
    case Nt.Wd.arr{_, _, _}:
      {==}

def u32_sub.no_word(y: Nt.Wd, +c: Nat, +x0: Word(c)) -> {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_sub{}}, Nt.Wd.word{c, x0}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Nt.Wd.ptr{_, _, _}:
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
    case Nt.Wd.arr{_, _, _}:
      {==}

def u32_sub(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_sub{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{+c}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, (%u32_sub.no_nat(y, c) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.word{+c, +x0}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, (%u32_sub.no_word(y, c, x0) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.u32{+x0}:
      u32_sub.y(y, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)

def u32_mul.of(+x0: Word(32n), +y0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{y0}, hy, ly), +e: {Some{Nt.Wd.u32{Bt.bits(U32.mul(U32{x0}, U32{y0}))}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, st, Nt.Wd.u32{Bt.bits(U32.mul(U32{x0}, U32{y0}))}, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{y}, st}}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.mul(U32{x0}, U32{y0}))}, st), hx, lx, 1104, U32{x0}, qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.u{U32{x0}}, st}}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.mul(U32{x0}, U32{y0}))}, st), hy, ly, 1104, U32{y0}, qy,
        (({==}, Unit{}), Pu.u32_mul(p, ps, U32{x0}, U32{y0}, st, h, l, r)))))

def u32_mul.y(y: Nt.Wd, +s: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_mul{}}, Nt.Wd.u32{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st):
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{+x0}:
      u32_mul.of(s, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)

def u32_mul.no_nat(y: Nt.Wd, +c: Nat) -> {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_mul{}}, Nt.Wd.nat{c}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Nt.Wd.ptr{_, _, _}:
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
    case Nt.Wd.arr{_, _, _}:
      {==}

def u32_mul.no_word(y: Nt.Wd, +c: Nat, +x0: Word(c)) -> {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_mul{}}, Nt.Wd.word{c, x0}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Nt.Wd.ptr{_, _, _}:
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
    case Nt.Wd.arr{_, _, _}:
      {==}

def u32_mul(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_mul{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{+c}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, (%u32_mul.no_nat(y, c) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.word{+c, +x0}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, (%u32_mul.no_word(y, c, x0) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.u32{+x0}:
      u32_mul.y(y, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.u{lx}, st}}, h, l, ps, w, st), w, e)

def u32_and.of(+x0: Word(32n), +y0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{y0}, hy, ly), +e: {Some{Nt.Wd.u32{Bt.bits(U32.and(U32{x0}, U32{y0}))}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, Nt.Wd.u32{Bt.bits(U32.and(U32{x0}, U32{y0}))}, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, y}, st}}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.and(U32{x0}, U32{y0}))}, st), hx, lx, 1104, U32{x0}, qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{1104, U32{x0}}, st}}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.and(U32{x0}, U32{y0}))}, st), hy, ly, 1104, U32{y0}, qy,
        (({==}, Unit{}), Pu.u32_and(p, ps, U32{x0}, U32{y0}, st, h, l, r)))))

def u32_and.y(y: Nt.Wd, +s: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_and{}}, Nt.Wd.u32{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{+x0}:
      u32_and.of(s, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)

def u32_and.no_nat(y: Nt.Wd, +c: Nat) -> {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_and{}}, Nt.Wd.nat{c}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Nt.Wd.ptr{_, _, _}:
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
    case Nt.Wd.arr{_, _, _}:
      {==}

def u32_and.no_word(y: Nt.Wd, +c: Nat, +x0: Word(c)) -> {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_and{}}, Nt.Wd.word{c, x0}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Nt.Wd.ptr{_, _, _}:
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
    case Nt.Wd.arr{_, _, _}:
      {==}

def u32_and(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_and{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{+c}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, (%u32_and.no_nat(y, c) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.word{+c, +x0}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, (%u32_and.no_word(y, c, x0) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.u32{+x0}:
      u32_and.y(y, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)

def u32_or.of(+x0: Word(32n), +y0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{y0}, hy, ly), +e: {Some{Nt.Wd.u32{Bt.bits(U32.or(U32{x0}, U32{y0}))}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, Nt.Wd.u32{Bt.bits(U32.or(U32{x0}, U32{y0}))}, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, y}, st}}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.or(U32{x0}, U32{y0}))}, st), hx, lx, 1104, U32{x0}, qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{1104, U32{x0}}, st}}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.or(U32{x0}, U32{y0}))}, st), hy, ly, 1104, U32{y0}, qy,
        (({==}, Unit{}), Pu.u32_or(p, ps, U32{x0}, U32{y0}, st, h, l, r)))))

def u32_or.y(y: Nt.Wd, +s: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_or{}}, Nt.Wd.u32{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{+x0}:
      u32_or.of(s, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)

def u32_or.no_nat(y: Nt.Wd, +c: Nat) -> {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_or{}}, Nt.Wd.nat{c}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Nt.Wd.ptr{_, _, _}:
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
    case Nt.Wd.arr{_, _, _}:
      {==}

def u32_or.no_word(y: Nt.Wd, +c: Nat, +x0: Word(c)) -> {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_or{}}, Nt.Wd.word{c, x0}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Nt.Wd.ptr{_, _, _}:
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
    case Nt.Wd.arr{_, _, _}:
      {==}

def u32_or(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_or{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{+c}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, (%u32_or.no_nat(y, c) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.word{+c, +x0}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, (%u32_or.no_word(y, c, x0) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.u32{+x0}:
      u32_or.y(y, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)

def u32_xor.of(+x0: Word(32n), +y0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{y0}, hy, ly), +e: {Some{Nt.Wd.u32{Bt.bits(U32.xor(U32{x0}, U32{y0}))}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, Nt.Wd.u32{Bt.bits(U32.xor(U32{x0}, U32{y0}))}, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, y}, st}}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.xor(U32{x0}, U32{y0}))}, st), hx, lx, 1104, U32{x0}, qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{1104, U32{x0}}, st}}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.xor(U32{x0}, U32{y0}))}, st), hy, ly, 1104, U32{y0}, qy,
        (({==}, Unit{}), Pu.u32_xor(p, ps, U32{x0}, U32{y0}, st, h, l, r)))))

def u32_xor.y(y: Nt.Wd, +s: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_xor{}}, Nt.Wd.u32{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{+x0}:
      u32_xor.of(s, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)

def u32_xor.no_nat(y: Nt.Wd, +c: Nat) -> {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_xor{}}, Nt.Wd.nat{c}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Nt.Wd.ptr{_, _, _}:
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
    case Nt.Wd.arr{_, _, _}:
      {==}

def u32_xor.no_word(y: Nt.Wd, +c: Nat, +x0: Word(c)) -> {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_xor{}}, Nt.Wd.word{c, x0}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Nt.Wd.ptr{_, _, _}:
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
    case Nt.Wd.arr{_, _, _}:
      {==}

def u32_xor(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_xor{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{+c}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, (%u32_xor.no_nat(y, c) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.word{+c, +x0}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, (%u32_xor.no_word(y, c, x0) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.u32{+x0}:
      u32_xor.y(y, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, w, st), w, e)

def u32_not.of(+y: Nt.Wd, +x0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +e: {Some{Nt.Wd.u32{Bt.bits(U32.not(U32{x0}))}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.u32{Bt.bits(U32.not(U32{x0}))}, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.not(U32{x0}))}, st), hx, lx, 1104, U32{x0}, qx,
        (({==}, Unit{}), Pu.u32_not(p, ps, U32{x0}, st, h, l, r))))

def u32_not(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_not{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{+x0}:
      u32_not.of(y, x0, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def u32_inc.of(+y: Nt.Wd, +x0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +e: {Some{Nt.Wd.u32{Bt.bits(U32.inc(U32{x0}))}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.u32{Bt.bits(U32.inc(U32{x0}))}, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.inc(U32{x0}))}, st), hx, lx, 1104, U32{x0}, qx,
        (({==}, Unit{}), Pu.u32_inc(p, ps, U32{x0}, st, h, l, r))))

def u32_inc(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_inc{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{+x0}:
      u32_inc.of(y, x0, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def u32_shl.of(+y: Nt.Wd, +x0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +e: {Some{Nt.Wd.u32{Bt.bits(U32.shl(U32{x0}))}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.u32{Bt.bits(U32.shl(U32{x0}))}, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.shl(U32{x0}))}, st), hx, lx, 1104, U32{x0}, qx,
        (({==}, Unit{}), Pu.u32_shl(p, ps, U32{x0}, st, h, l, r))))

def u32_shl(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shl{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{+x0}:
      u32_shl.of(y, x0, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def u32_shr.of(+y: Nt.Wd, +x0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +e: {Some{Nt.Wd.u32{Bt.bits(U32.shr(U32{x0}))}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.u32{Bt.bits(U32.shr(U32{x0}))}, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.shr(U32{x0}))}, st), hx, lx, 1104, U32{x0}, qx,
        (({==}, Unit{}), Pu.u32_shr(p, ps, U32{x0}, st, h, l, r))))

def u32_shr(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shr{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{+x0}:
      u32_shr.of(y, x0, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def u32_shln.of(+x0: Word(32n), +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{c}, hy, ly), +e: {Some{Nt.Number.wd(Nt.Number.u32{U32.shln(U32{x0}, c)})} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, st, Nt.Wd.u32{Bt.bits(U32.shln(U32{x0}, c))}, w, (%Bt.bits.wd(U32.shln(U32{x0}, c)) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e : {Some{Nt.Wd.u32{Bt.bits(U32.shln(U32{x0}, c))}} == Some{w} : Maybe<&2, Nt.Wd>}),
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, y}, st}}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.shln(U32{x0}, c))}, st), hx, lx, 1104, U32{x0}, qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32{x0}}, st}}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.shln(U32{x0}, c))}, st), hy, ly, 1040, U32.from_nat(c), qy,
        Go.with(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{1040, U32.from_nat(c)}, Con{Fg.El.w{0, U32{x0}}, st}}, h, l, ps, st, Nt.Wd.u32{Bt.bits(U32.shln(U32{x0}, c))}, 1104, U32.shln(U32{x0}, c), ({==}, Unit{}), {==}, Bt.bits.of(U32.shln(U32{x0}, c)), Pu.u32_shln(p, ps, U32{x0}, c, Cm.nat.fits(c, Pc.Pl.n(p), oy), st, h, l, r)))))

def u32_shln.y(y: Nt.Wd, +s: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Wd.u32{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{+c}:
      u32_shln.of(s, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)

def u32_shln.no_nat(y: Nt.Wd, +c: Nat) -> {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Wd.nat{c}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Nt.Wd.ptr{_, _, _}:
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
    case Nt.Wd.arr{_, _, _}:
      {==}

def u32_shln.no_word(y: Nt.Wd, +c: Nat, +x0: Word(c)) -> {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Wd.word{c, x0}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Nt.Wd.ptr{_, _, _}:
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
    case Nt.Wd.arr{_, _, _}:
      {==}

def u32_shln(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{+c}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, (%u32_shln.no_nat(y, c) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.word{+c, +x0}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, (%u32_shln.no_word(y, c, x0) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.u32{+x0}:
      u32_shln.y(y, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)

def u32_shrn.of(+x0: Word(32n), +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{c}, hy, ly), +e: {Some{Nt.Number.wd(Nt.Number.u32{U32.shrn(U32{x0}, c)})} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, st, Nt.Wd.u32{Bt.bits(U32.shrn(U32{x0}, c))}, w, (%Bt.bits.wd(U32.shrn(U32{x0}, c)) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e : {Some{Nt.Wd.u32{Bt.bits(U32.shrn(U32{x0}, c))}} == Some{w} : Maybe<&2, Nt.Wd>}),
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, y}, st}}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.shrn(U32{x0}, c))}, st), hx, lx, 1104, U32{x0}, qx,
      Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{0, U32{x0}}, st}}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.shrn(U32{x0}, c))}, st), hy, ly, 1040, U32.from_nat(c), qy,
        Go.with(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{1040, U32.from_nat(c)}, Con{Fg.El.w{0, U32{x0}}, st}}, h, l, ps, st, Nt.Wd.u32{Bt.bits(U32.shrn(U32{x0}, c))}, 1104, U32.shrn(U32{x0}, c), ({==}, Unit{}), {==}, Bt.bits.of(U32.shrn(U32{x0}, c)), Pu.u32_shrn(p, ps, U32{x0}, c, Cm.nat.fits(c, Pc.Pl.n(p), oy), st, h, l, r)))))

def u32_shrn.y(y: Nt.Wd, +s: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{s}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Wd.u32{s}, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  match y:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{+c}:
      u32_shrn.of(s, c, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)

def u32_shrn.no_nat(y: Nt.Wd, +c: Nat) -> {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Wd.nat{c}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Nt.Wd.ptr{_, _, _}:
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
    case Nt.Wd.arr{_, _, _}:
      {==}

def u32_shrn.no_word(y: Nt.Wd, +c: Nat, +x0: Word(c)) -> {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Wd.word{c, x0}, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Nt.Wd.ptr{_, _, _}:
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
    case Nt.Wd.arr{_, _, _}:
      {==}

def u32_shrn(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{+c}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, (%u32_shrn.no_nat(y, c) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.word{+c, +x0}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, (%u32_shrn.no_word(y, c, x0) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.u32{+x0}:
      u32_shrn.y(y, x0, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{0, lx}, st}}, h, l, ps, w, st), w, e)

# Other kinds
# -----------

def u32_to_nat.of(+y: Nt.Wd, +x0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +e: {Some{Nt.Wd.nat.if(Nt.Nat.fits(U32.to_nat(U32{x0})), U32.to_nat(U32{x0}))} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.nat{U32.to_nat(U32{x0})}, w, (%Bt.nat.is(U32.to_nat(U32{x0}), Lm.fits.u32(U32{x0})) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e : {Some{Nt.Wd.nat{U32.to_nat(U32{x0})}} == Some{w} : Maybe<&2, Nt.Wd>}),
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, Nt.Wd.nat{U32.to_nat(U32{x0})}, st), hx, lx, 1104, U32{x0}, qx,
        Go.with(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{1104, U32{x0}}, st}, h, l, ps, st, Nt.Wd.nat{U32.to_nat(U32{x0})}, 1040, U32{x0}, (Bt.nat.ok(U32.to_nat(U32{x0}), Lm.fits.u32(U32{x0})), Unit{}), {==}, Equal.sym(U32, U32.from_nat(U32.to_nat(U32{x0})), U32{x0}, V.back(U32{x0})), Pu.u32_to_nat(p, ps, U32{x0}, st, h, l, r))))

def u32_to_nat(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{+x0}:
      u32_to_nat.of(y, x0, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def u32_count.of(+c: Nt.Count, +y: Nt.Wd, +x0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +e: {Some{Nt.Wd.nat.if(Nt.Nat.fits(Nt.Count.get(c, U32{x0})), Nt.Count.get(c, U32{x0}))} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  +g = {Ct.fits(c, U32{x0}) : {Nt.Nat.fits(Nt.Count.get(c, U32{x0})) == True{} : Bool}}
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.nat{Nt.Count.get(c, U32{x0})}, w, (%Bt.nat.is(Nt.Count.get(c, U32{x0}), g) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e : {Some{Nt.Wd.nat{Nt.Count.get(c, U32{x0})}} == Some{w} : Maybe<&2, Nt.Wd>}),
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, Nt.Wd.nat{Nt.Count.get(c, U32{x0})}, st), hx, lx, 1104, U32{x0}, qx,
        Go.with(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{1104, U32{x0}}, st}, h, l, ps, st, Nt.Wd.nat{Nt.Count.get(c, U32{x0})}, 1040, U32.from_nat(Nt.Count.get(c, U32{x0})), (Bt.nat.ok(Nt.Count.get(c, U32{x0}), g), Unit{}), {==}, {==}, Pu.u32_count(c, p, ps, U32{x0}, st, h, l, r))))

def u32_count(x: Nt.Wd, +c: Nt.Count, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_count{c}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{+x0}:
      u32_count.of(c, y, x0, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_count{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def u32_from_nat.of(+y: Nt.Wd, +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{c}, hx, lx), +e: {Some{Nt.Number.wd(Nt.Number.u32{U32.from_nat(c)})} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.u32{Bt.bits(U32.from_nat(c))}, w, (%Bt.bits.wd(U32.from_nat(c)) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e : {Some{Nt.Wd.u32{Bt.bits(U32.from_nat(c))}} == Some{w} : Maybe<&2, Nt.Wd>}),
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, Nt.Wd.u32{Bt.bits(U32.from_nat(c))}, st), hx, lx, 1040, U32.from_nat(c), qx,
        Go.with(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{1040, U32.from_nat(c)}, st}, h, l, ps, st, Nt.Wd.u32{Bt.bits(U32.from_nat(c))}, 1104, U32.from_nat(c), ({==}, Unit{}), {==}, Bt.bits.of(U32.from_nat(c)), Pu.u32_from_nat(p, ps, U32.from_nat(c), st, h, l, r))))

def u32_from_nat(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{+c}:
      u32_from_nat.of(y, c, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def u32_fit.of(+y: Nt.Wd, +c: Nat, +g: {Nat.is_le(c, 32n) == True{} : Bool}, +x0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +e: {Some{Nt.Wd.word{c, Sd.Word.resize(32n, c, x0)}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.word{c, Sd.Word.resize(32n, c, x0)}, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, Nt.Wd.word{c, Sd.Word.resize(32n, c, x0)}, st), hx, lx, 1104, U32{x0}, qx,
        (((%Equal.sym(Bool, Nat.is_le(c, 32n), True{}, g) : {Nt.Op.fit(_, Nt.Wd.word{c, Sd.Word.resize(32n, c, x0)}) == Some{Nt.Wd.word{c, Sd.Word.resize(32n, c, x0)}} : Maybe<&2, Nt.Wd>}; {==} : {Nt.Wd.fit(Nt.Wd.word{c, Sd.Word.resize(32n, c, x0)}) == Some{Nt.Wd.word{c, Sd.Word.resize(32n, c, x0)}} : Maybe<&2, Nt.Wd>}), Unit{}), Pu.u32_fit(p, ps, x0, c, st, h, l, r))))

def u32_fit.if(b: Bool, +y: Nt.Wd, +c: Nat, +x0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +ec: {Nat.is_le(c, 32n) == b : Bool}, +e: {Maybe.map(&2, Nt.Number, Nt.Wd, r => Nt.Number.wd(r), Nt.Number.if(b, Nt.Number.word{c, Sd.Word.resize(32n, c, x0)})) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match b:
    case True{}:
      u32_fit.of(y, c, ec, x0, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case False{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def u32_fit(x: Nt.Wd, +y: Nt.Wd, +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_fit{j}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{+x0}:
      u32_fit.if(Nat.is_le(j, 32n), y, j, x0, p, ps, hx, lx, st, h, l, w, r, m, rx, {==}, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def whole(n: Nat, w: Word(n)) -> {Sd.Word.resize(n, n, w) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      Equal.cong(Word(p), Word(1n+p), x => WCon{b, x}, Sd.Word.resize(p, p, t), t, whole(p, t))

def u32_word.of(+y: Nt.Wd, +x0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +e: {Some{Nt.Wd.word{32n, x0}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.word{32n, x0}, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, Nt.Wd.word{32n, x0}, st), hx, lx, 1104, U32{x0}, qx,
        Go.with(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{1104, U32{x0}}, st}, h, l, ps, st, Nt.Wd.word{32n, x0}, 3216, U32{x0}, ({==}, Unit{}), {==}, Equal.cong(Word(32n), U32, x => U32{x}, x0, Sd.Word.resize(32n, 32n, x0), Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, x0), x0, whole(32n, x0))), Pu.u32_word(p, ps, U32{x0}, st, h, l, r))))

def u32_word(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_word{}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.u32{+x0}:
      u32_word.of(y, x0, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def word_nat.of(+y: Nt.Wd, +c: Nat, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hx, lx), +e: {Some{Nt.Wd.nat.if(Nt.Nat.fits(N.to(c, x0)), N.to(c, x0))} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.nat{N.to(c, x0)}, w, (%Bt.nat.is(N.to(c, x0), Lm.fits.back(N.to(c, x0), Wo.fits(c, x0, Lk.word.fits(c, x0, Nt.Wd.word{c, x0}, K.p2.fst({Nt.Wd.fit(Nt.Wd.word{c, x0}) == Some{Nt.Wd.word{c, x0}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.word{c, x0}), ox))))) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e : {Some{Nt.Wd.nat{N.to(c, x0)}} == Some{w} : Maybe<&2, Nt.Wd>}),
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, Nt.Wd.nat{N.to(c, x0)}, st), hx, lx, Rl.Hw(c), Wo.Low(c, x0), qx,
        Go.with(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x0)}, st}, h, l, ps, st, Nt.Wd.nat{N.to(c, x0)}, 1040, Wo.Low(c, x0), (Bt.nat.ok(N.to(c, x0), Lm.fits.back(N.to(c, x0), Wo.fits(c, x0, Lk.word.fits(c, x0, Nt.Wd.word{c, x0}, K.p2.fst({Nt.Wd.fit(Nt.Wd.word{c, x0}) == Some{Nt.Wd.word{c, x0}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.word{c, x0}), ox))))), Unit{}), {==}, Wo.low(c, x0, Lk.word.fits(c, x0, Nt.Wd.word{c, x0}, K.p2.fst({Nt.Wd.fit(Nt.Wd.word{c, x0}) == Some{Nt.Wd.word{c, x0}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.word{c, x0}), ox))), Pu.word_nat(p, ps, Wo.Low(c, x0), c, Lk.word.fits(c, x0, Nt.Wd.word{c, x0}, K.p2.fst({Nt.Wd.fit(Nt.Wd.word{c, x0}) == Some{Nt.Wd.word{c, x0}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.word{c, x0}), ox)), st, h, l, r))))

def word_nat.if(b: Bool, +y: Nt.Wd, +j: Nat, +c: Nat, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hx, lx), +ec: {Nat.is_eq(j, c) == b : Bool}, +e: {Maybe.map(&2, Nt.Number, Nt.Wd, r => Nt.Number.wd(r), Nt.Number.if(b, Nt.Number.nat{Word.to_nat(c, x0)})) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match b:
    case True{}:
      %Equal.sym(Nat, j, c, K.eq.nat(j, c, ec)) : Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{_}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st)
      word_nat.of(y, c, x0, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case False{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def word_nat(x: Nt.Wd, +y: Nt.Wd, +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.word_nat{j}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{+c, +x0}:
      word_nat.if(Nat.is_eq(j, c), y, j, c, x0, p, ps, hx, lx, st, h, l, w, r, m, rx, {==}, e, f)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def word_u32.of(+y: Nt.Wd, +c: Nat, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hx, lx), +e: {Some{Nt.Wd.u32{Sd.Word.resize(c, 32n, x0)}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.u32{Sd.Word.resize(c, 32n, x0)}, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, Nt.Wd.u32{Sd.Word.resize(c, 32n, x0)}, st), hx, lx, Rl.Hw(c), Wo.Low(c, x0), qx,
        (({==}, Unit{}), Pu.word_u32(p, ps, Wo.Low(c, x0), c, Lk.word.fits(c, x0, Nt.Wd.word{c, x0}, K.p2.fst({Nt.Wd.fit(Nt.Wd.word{c, x0}) == Some{Nt.Wd.word{c, x0}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.word{c, x0}), ox)), st, h, l, r))))

def word_u32.if(b: Bool, +y: Nt.Wd, +j: Nat, +c: Nat, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hx, lx), +ec: {Nat.is_eq(j, c) == b : Bool}, +e: {Maybe.map(&2, Nt.Number, Nt.Wd, r => Nt.Number.wd(r), Nt.Number.if(b, Nt.Number.u32{Wo.Low(c, x0)})) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match b:
    case True{}:
      %Equal.sym(Nat, j, c, K.eq.nat(j, c, ec)) : Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{_}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st)
      word_u32.of(y, c, x0, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case False{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def word_u32(x: Nt.Wd, +y: Nt.Wd, +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.word_u32{j}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{+c, +x0}:
      word_u32.if(Nat.is_eq(j, c), y, j, c, x0, p, ps, hx, lx, st, h, l, w, r, m, rx, {==}, e, f)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def word_tail.of(+y: Nt.Wd, +c: Nat, +b0: Bool, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{1n+c, WCon{b0, x0}}, hx, lx), +e: {Some{Nt.Wd.word{c, x0}} == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.word{c, x0}, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, Nt.Wd.word{c, x0}, st), hx, lx, Rl.Hw(1n+c), Wo.Low(1n+c, WCon{b0, x0}), qx,
        Go.with(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(1n+c), Wo.Low(1n+c, WCon{b0, x0})}, st}, h, l, ps, st, Nt.Wd.word{c, x0}, Rl.Hw(c), U32.shr(Wo.Low(1n+c, WCon{b0, x0})), ((%Equal.sym(Bool, Nat.is_le(c, 32n), True{}, K.lt.weak(c, 32n, K.le.lt(c, 32n, Lk.word.fits(1n+c, WCon{b0, x0}, Nt.Wd.word{1n+c, WCon{b0, x0}}, K.p2.fst({Nt.Wd.fit(Nt.Wd.word{1n+c, WCon{b0, x0}}) == Some{Nt.Wd.word{1n+c, WCon{b0, x0}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.word{1n+c, WCon{b0, x0}}), ox))))) : {Nt.Op.fit(_, Nt.Wd.word{c, x0}) == Some{Nt.Wd.word{c, x0}} : Maybe<&2, Nt.Wd>}; {==} : {Nt.Wd.fit(Nt.Wd.word{c, x0}) == Some{Nt.Wd.word{c, x0}} : Maybe<&2, Nt.Wd>}), Unit{}), {==}, Pu.tail.low(b0, c, x0, K.le.lt(c, 32n, Lk.word.fits(1n+c, WCon{b0, x0}, Nt.Wd.word{1n+c, WCon{b0, x0}}, K.p2.fst({Nt.Wd.fit(Nt.Wd.word{1n+c, WCon{b0, x0}}) == Some{Nt.Wd.word{1n+c, WCon{b0, x0}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.word{1n+c, WCon{b0, x0}}), ox)))), Pu.word_tail(p, ps, Rl.Hw(1n+c), Wo.Low(1n+c, WCon{b0, x0}), c, st, h, l, r))))

def word_tail.if(b: Bool, +y: Nt.Wd, +j: Nat, +c: Nat, +b0: Bool, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{1n+c, WCon{b0, x0}}, hx, lx), +ec: {Nat.is_eq(j, c) == b : Bool}, +e: {Maybe.map(&2, Nt.Number, Nt.Wd, r => Nt.Number.wd(r), Nt.Number.if(b, Nt.Number.word{c, x0})) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match b:
    case True{}:
      %Equal.sym(Nat, j, c, K.eq.nat(j, c, ec)) : Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{_}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st)
      word_tail.of(y, c, b0, x0, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case False{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def word_tail(x: Nt.Wd, +y: Nt.Wd, +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.word_tail{j}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.nat{1n+_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      word_tail.if(Nat.is_eq(j, c), y, j, c, b0, x0, p, ps, hx, lx, st, h, l, w, r, m, rx, {==}, e, f)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
