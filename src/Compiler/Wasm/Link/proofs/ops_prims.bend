# Link: what the operations on numbers give
# =========================================
#
# Each operation of Native on its typed operands (Nt.Prim.value): the code leaves the word of what it
# gives. The halves of an operand are its own ones (Known): Native's table says which words it takes.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/f32.bend as F32
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/limits.bend as Lm
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../Native/impl.bend as Nt
import ../../../Native/proofs/calc.bend as Nc
import ../../Emit/impl.bend as Em
import ../../shared/proofs/frag.bend as Fg
import ../../../../Shared/proofs/half.bend as H
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../shared/proofs/code.bend as C
import ./nums.bend as Nu
import ./rel.bend as Re
import ./look.bend as Lk
import ./compare.bend as Cm
import ./place.bend as Pc
import ./rels.bend as Rl
import ./sim_op.bend as Op
import ./sim_op3.bend as Wo
import ./sim_prim.bend as Pn
import ./sim_prim2.bend as Pu
import ./sim_div.bend as Sv
import ./sim_tests.bend as Se
import ./good.bend as Go
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/counts.bend as Ct
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/sized.bend as Zsized
import ./kinds.bend as Skinds
import ../../../../Shared/proofs/sums.bend as Sum
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/logic.bend as Log
import ../../../../Shared/proofs/word.bend as Wor
import ../../../../Shared/proofs/amount.bend as Amo
import ../../../../Shared/proofs/numop.bend as Num
import ../../../../Shared/num/int.bend as Int

# Operands
# --------

# G holds for the halves of the v of the shape t: of its own ones, when it is no word of any shape
def Known(t: Nt.Arg, v: Nt.Arg.Of(t), +n: Nu.Nums, +hx: U32, +lx: U32, G: U32 -> U32 -> Type) -> Type:
  match t v:
    case Nt.Arg.none{} _: G(hx, lx)
    case Nt.Arg.any{} +w: @+o: Re.Is(n, w, hx, lx) -> G(hx, lx)
    case Nt.Arg.nat{} +v0: @+o: Re.Ok(n, Nt.Arg.wd(Nt.Arg.nat{}, v0, Nt.Wd.none{})) -> G(Re.Hi(n, Nt.Arg.wd(Nt.Arg.nat{}, v0, Nt.Wd.none{})), Re.Lw(n, Nt.Arg.wd(Nt.Arg.nat{}, v0, Nt.Wd.none{})))
    case Nt.Arg.u32{} +v0: @+o: Re.Ok(n, Nt.Arg.wd(Nt.Arg.u32{}, v0, Nt.Wd.none{})) -> G(Re.Hi(n, Nt.Arg.wd(Nt.Arg.u32{}, v0, Nt.Wd.none{})), Re.Lw(n, Nt.Arg.wd(Nt.Arg.u32{}, v0, Nt.Wd.none{})))
    case Nt.Arg.word{} +v0: @+o: Re.Ok(n, Nt.Arg.wd(Nt.Arg.word{}, v0, Nt.Wd.none{})) -> G(Re.Hi(n, Nt.Arg.wd(Nt.Arg.word{}, v0, Nt.Wd.none{})), Re.Lw(n, Nt.Arg.wd(Nt.Arg.word{}, v0, Nt.Wd.none{})))
    case Nt.Arg.number{} +v0: @+o: Re.Ok(n, Nt.Arg.wd(Nt.Arg.number{}, v0, Nt.Wd.none{})) -> G(Re.Hi(n, Nt.Arg.wd(Nt.Arg.number{}, v0, Nt.Wd.none{})), Re.Lw(n, Nt.Arg.wd(Nt.Arg.number{}, v0, Nt.Wd.none{})))
    case Nt.Arg.adr{} +v0: @+o: Re.Ok(n, Nt.Arg.wd(Nt.Arg.adr{}, v0, Nt.Wd.none{})) -> G(Re.Hi(n, Nt.Arg.wd(Nt.Arg.adr{}, v0, Nt.Wd.none{})), Re.Lw(n, Nt.Arg.wd(Nt.Arg.adr{}, v0, Nt.Wd.none{})))
    case Nt.Arg.num{} +v0: @+o: Re.Ok(n, Nt.Arg.wd(Nt.Arg.num{}, v0, Nt.Wd.none{})) -> G(Re.Hi(n, Nt.Arg.wd(Nt.Arg.num{}, v0, Nt.Wd.none{})), Re.Lw(n, Nt.Arg.wd(Nt.Arg.num{}, v0, Nt.Wd.none{})))
    case Nt.Arg.lab{} +v0: @+o: Re.Ok(n, Nt.Arg.wd(Nt.Arg.lab{}, v0, Nt.Wd.none{})) -> G(Re.Hi(n, Nt.Arg.wd(Nt.Arg.lab{}, v0, Nt.Wd.none{})), Re.Lw(n, Nt.Arg.wd(Nt.Arg.lab{}, v0, Nt.Wd.none{})))
    case Nt.Arg.ptr{} +v0: @+o: Re.Ok(n, Nt.Arg.wd(Nt.Arg.ptr{}, v0, Nt.Wd.none{})) -> G(Re.Hi(n, Nt.Arg.wd(Nt.Arg.ptr{}, v0, Nt.Wd.none{})), Re.Lw(n, Nt.Arg.wd(Nt.Arg.ptr{}, v0, Nt.Wd.none{})))
    case Nt.Arg.arr{} +v0: @+o: Re.Ok(n, Nt.Arg.wd(Nt.Arg.arr{}, v0, Nt.Wd.none{})) -> G(Re.Hi(n, Nt.Arg.wd(Nt.Arg.arr{}, v0, Nt.Wd.none{})), Re.Lw(n, Nt.Arg.wd(Nt.Arg.arr{}, v0, Nt.Wd.none{})))

# no operand of the shape none
def Operand(t: Nt.Arg, +n: Nu.Nums, +w: Nt.Wd, +hx: U32, +lx: U32) -> Data:
  Se.Second(Nt.Arg.is_word(t), n, w, hx, lx)

def whole(+n: Nu.Nums, +w: Nt.Wd, +hx: U32, +lx: U32, -G: U32 -> U32 -> Type, r: Re.Whole(n, w, hx, lx), k: @+o: Re.Ok(n, w) -> G(Re.Hi(n, w), Re.Lw(n, w))) -> G(hx, lx):
  (o, q) = r
  (eh, el) = q
  %Equal.sym(U32, hx, Re.Hi(n, w), eh) : G(_, lx)
  %Equal.sym(U32, lx, Re.Lw(n, w), el) : G(Re.Hi(n, w), _)
  k(o)

def known(t: Nt.Arg, v: Nt.Arg.Of(t), +x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, -G: U32 -> U32 -> Type, r: Operand(t, n, Nt.Arg.wd(t, v, x), hx, lx), k: Known(t, v, n, hx, lx, G)) -> G(hx, lx):
  match t v:
    case Nt.Arg.none{} _: k
    case Nt.Arg.any{} +w: k(r)
    case Nt.Arg.nat{} +x: whole(n, Nt.Wd.nat{x}, hx, lx, G, r, k)
    case Nt.Arg.u32{} U32{+x}: whole(n, Nt.Wd.u32{x}, hx, lx, G, r, k)
    case Nt.Arg.word{} Nt.Bits{+c, +x}: whole(n, Nt.Wd.word{c, x}, hx, lx, G, r, k)
    case Nt.Arg.number{} Nt.Number.nat{+x}: whole(n, Nt.Wd.nat{x}, hx, lx, G, r, k)
    case Nt.Arg.number{} Nt.Number.u32{U32{+x}}: whole(n, Nt.Wd.u32{x}, hx, lx, G, r, k)
    case Nt.Arg.number{} Nt.Number.word{+c, +x}: whole(n, Nt.Wd.word{c, x}, hx, lx, G, r, k)
    case Nt.Arg.adr{} +x: whole(n, Nt.Wd.adr{x}, hx, lx, G, r, k)
    case Nt.Arg.num{} +x: whole(n, Nt.Wd.num{x}, hx, lx, G, r, k)
    case Nt.Arg.lab{} +x: whole(n, Nt.Wd.lab{x}, hx, lx, G, r, k)
    case Nt.Arg.ptr{} Nt.Ptr{+c, +d, +a, +u}: whole(n, Nt.Wd.ptr{c, d, a, u}, hx, lx, G, r, k)
    case Nt.Arg.arr{} Nt.Arr{+a, +s, +j, +u}: whole(n, Nt.Wd.arr{a, s, j, u}, hx, lx, G, r, k)

# Results
# -------

# the word that Native gives fits, if it gives one
def Fits(m: Maybe<&2, Nt.Wd>) -> Data:
  match m:
    case Some{+w}: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}
    case None{}: Unit

# the code of o leaves the word that Native gives, if it gives one
def Gives(+p: Pc.Pl, +ps: Pc.Is(), -su: Pc.Els(), -st: Pc.Els(), -h: U32, -l: U32, +o: Nt.Op, m: Maybe<&2, Nt.Wd>) -> Data:
  match m:
    case Some{+w}: Go.Good(p, Em.Op.fin(o, Pc.Pl.t(p), ps), su, h, l, ps, w, st)
    case None{}: Unit

def Done(+p: Pc.Pl, +ps: Pc.Is(), -su: Pc.Els(), -st: Pc.Els(), -h: U32, -l: U32, +o: Nt.Op, +m: Maybe<&2, Nt.Wd>) -> Type:
  @+f: Fits(m) -> Gives(p, ps, su, st, h, l, o, m)

# a number that fits, and one that may not
def nat.res(b: Bool, +M: Nat, +p: Pc.Pl, -xs: Pc.Is(), -su: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(), -st: Pc.Els(), +eb: {Nt.Nat.fits(M) == b : Bool}, g: Op.Gives(p, xs, su, h, l, ps, Pn.Nh(b), Pn.Nl(b, M), st)) -> Go.Good(p, xs, su, h, l, ps, Nt.Wd.nat.if(b, M), st):
  match b:
    case True{}:
      (((%Equal.sym(Bool, Nt.Nat.fits(M), b, eb) : {Nt.Op.fit(_, Nt.Wd.nat{M}) == Some{Nt.Wd.nat{M}} : Maybe<&2, Nt.Wd>}; {==} : {Nt.Wd.fit(Nt.Wd.nat{M}) == Some{Nt.Wd.nat{M}} : Maybe<&2, Nt.Wd>}), Unit{}), g)
    case False{}:
      (({==}, Unit{}), g)

def bits.of(u: U32) -> {u == U32{F32.Float32.bits(u)} : U32}:
  match u:
    case U32{_}:
      {==}

def bits.wd(u: U32) -> {Nt.Number.wd(Nt.Number.u32{u}) == Nt.Wd.u32{F32.Float32.bits(u)} : Nt.Wd}:
  match u:
    case U32{_}:
      {==}

def nat.fine(+M: Nat, +p: Pc.Pl, -xs: Pc.Is(), -su: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(), -st: Pc.Els(), +e: K.Yes(Nt.Nat.fits(M)), g: Op.Gives(p, xs, su, h, l, ps, 2064, U32.from_nat(M), st)) -> Go.Good(p, xs, su, h, l, ps, Nt.Wd.nat.if(Nt.Nat.fits(M), M), st):
  %Equal.sym(Bool, Nt.Nat.fits(M), True{}, e) : Go.Good(p, xs, su, h, l, ps, Nt.Wd.nat.if(_, M), st)
  nat.res(True{}, M, p, xs, su, h, l, ps, st, e, g)

def u32.res(x: U32, +p: Pc.Pl, -xs: Pc.Is(), -su: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(), -st: Pc.Els(), g: Op.Gives(p, xs, su, h, l, ps, 2192, x, st)) -> Go.Good(p, xs, su, h, l, ps, Nt.Number.wd(Nt.Number.u32{x}), st):
  match x:
    case U32{_}:
      (({==}, Unit{}), g)

# a word that fits has few bits

# a number that there is when b, for the same c and j
def number.if(b: Bool, -x: Nt.Number, +p: Pc.Pl, +ps: Pc.Is(), -su: Pc.Els(), -st: Pc.Els(), -h: U32, -l: U32, +o: Nt.Op, k: @+e: K.Yes(b) -> Done(p, ps, su, st, h, l, o, Some{Nt.Number.wd(x)})) ->
  Done(p, ps, su, st, h, l, o, Nt.Number.some(Nt.Number.if(b, x))):
  match b:
    case True{}: k({==})
    case False{}: _ => Unit{}

# Each operation
# --------------

def Fin(+q: Nt.Prim, +p: Pc.Pl, +ps: Pc.Is()) -> Pc.Is():
  Em.Op.fin(Nt.Op.prim{q}, Pc.Pl.t(p), ps)

# what mid leaves of the word x
def Prim.Mid(q: Nt.Prim, hx: U32, lx: U32) -> Fg.El:
  match q:
    case Nt.Prim.nat_mul{}: Fg.El.w{0, lx}
    case Nt.Prim.nat_div{}: Fg.El.w{0, lx}
    case Nt.Prim.nat_mod{}: Fg.El.w{0, lx}
    case Nt.Prim.u32_div{}: Fg.El.w{0, lx}
    case Nt.Prim.u32_mod{}: Fg.El.w{0, lx}
    case Nt.Prim.u32_shln{}: Fg.El.w{0, lx}
    case Nt.Prim.u32_shrn{}: Fg.El.w{0, lx}
    case Nt.Prim.u32_add{}: Fg.El.u{lx}
    case Nt.Prim.u32_sub{}: Fg.El.u{lx}
    case Nt.Prim.u32_mul{}: Fg.El.u{lx}
    case _: Fg.El.w{hx, lx}

# floats: of words of 32 bits
def flo.hi(+n: Nat, e: K.Yes(Nat.is_eq(n, 32n))) -> {Rl.Hw(n) == 6416 : U32}:
  %Equal.sym(Nat, n, 32n, K.eq.nat(n, 32n, e)) : {Rl.Hw(_) == 6416 : U32}
  {==}

def Flo.Fin(+o: F32.Flo, +p: Pc.Pl, +ps: Pc.Is()) -> Pc.Is():
  Em.Op.fin(Nt.Op.prim{Nt.Prim.f32{o}}, Pc.Pl.t(p), ps)

def flo.gives(two: Bool, +o: F32.Flo, +c: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +su: Pc.Els(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), k: {F32.Flo.is_two(o) == two : Bool}, e: {Fg.Flo.exec(two, o, su) == Some{Fg.Mc{Con{Fg.El.w{0, U32{c}}, st}, 0, U32{c}}} : Maybe<&2, Fg.Mc>}) ->
  Go.Good(p, Flo.Fin(o, p, ps), su, h, l, ps, Nt.Wd.word{32n, c}, st):
  +t2: Fg.Fr = Fg.Fr.as{C.As.i64{6416, 0}}
  +t1: Fg.El = Fg.El.w{U32.or(0, 6416), U32.or(U32{c}, 0)}
  Go.with(p, Flo.Fin(o, p, ps), su, h, l, ps, st, Nt.Wd.word{32n, c}, 6416, U32{c}, ({==}, Unit{}), {==}, (%Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, c), c, Zsized.same(32n, c)) : {U32{c} == U32{_} : U32}; {==}),
    Op.as(p, Flo.Fin(o, p, ps), su, h, l, ps, st, U32.or(0, 6416), U32.or(U32{c}, 0), 6416, U32{c}, {==}, H.u32.or.zero(U32{c}),
      Pc.frag(p, Flo.Fin(o, p, ps), ps, [Fg.Fr.flo{o}, t2, Fg.as.bin()], su, h, l, Con{t1, st}, 0, U32{c}, r, {==}, (%Equal.sym(Bool, F32.Flo.is_two(o), two, k) : {Fg.Then.mc(Fg.Flo.exec(_, o, su), st1 => h2 => l2 => Fg.Fr.exec([t2, Fg.as.bin()], st1, h2, l2)) == Some{Fg.Mc{Con{t1, st}, 0, U32{c}}} : Maybe<&2, Fg.Mc>}; %Equal.sym(Maybe<&2, Fg.Mc>, Fg.Flo.exec(two, o, su), Some{Fg.Mc{Con{Fg.El.w{0, U32{c}}, st}, 0, U32{c}}}, e) : {Fg.Then.mc(_, st1 => h2 => l2 => Fg.Fr.exec([t2, Fg.as.bin()], st1, h2, l2)) == Some{Fg.Mc{Con{t1, st}, 0, U32{c}}} : Maybe<&2, Fg.Mc>}; {==}))))

# an operation on two numbers of which one is no float
def no.x(fy: Maybe<&2, Word(32n)>, -o: F32.Flo) -> {Nt.Number.some(Nt.Flo.number(True{}, o, None{}, fy)) == None{} : Maybe<&2, Nt.Wd>}:
  match fy:
    case Some{_}: {==}
    case None{}: {==}

def no.y(fx: Maybe<&2, Word(32n)>, -o: F32.Flo) -> {Nt.Number.some(Nt.Flo.number(True{}, o, fx, None{})) == None{} : Maybe<&2, Nt.Wd>}:
  match fx:
    case Some{_}: {==}
    case None{}: {==}

def flo.no(+m: Maybe<&2, Nt.Wd>, e: {m == None{} : Maybe<&2, Nt.Wd>}, +o: F32.Flo, +a: Nt.Wd, +b: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), -st: Pc.Els(), -h: U32, -l: U32) ->
  Done(p, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), b), Re.Lw(Pc.Pl.n(p), b)}, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), a), Re.Lw(Pc.Pl.n(p), a)}, st}}, st, h, l, Nt.Op.prim{Nt.Prim.f32{o}}, m):
  %Equal.sym(Maybe<&2, Nt.Wd>, m, None{}, e) : Done(p, ps, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), b), Re.Lw(Pc.Pl.n(p), b)}, Con{Fg.El.w{Re.Hi(Pc.Pl.n(p), a), Re.Lw(Pc.Pl.n(p), a)}, st}}, st, h, l, Nt.Op.prim{Nt.Prim.f32{o}}, _)
  _ => Unit{}

def flo(two: Bool, +o: F32.Flo, a: Nt.Number, b: Nt.Arg.Of(Bool.pick(Nt.Arg, two, Nt.Arg.number{}, Nt.Arg.none{})), +k: {F32.Flo.is_two(o) == two : Bool}, +hx: U32, +lx: U32, +hy: U32, +ly: U32, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) ->
  Known(Nt.Arg.number{}, a, Pc.Pl.n(p), hx, lx, hx => lx => Known(Bool.pick(Nt.Arg, two, Nt.Arg.number{}, Nt.Arg.none{}), b, Pc.Pl.n(p), hy, ly, hy => ly =>
    Done(p, ps, Se.Opnds(Nt.Arg.is_word(Bool.pick(Nt.Arg, two, Nt.Arg.number{}, Nt.Arg.none{})), hy, ly, Fg.El.w{hx, lx}, st), st, h, l, Nt.Op.prim{Nt.Prim.f32{o}}, Nt.Number.some(Nt.Flo.value(two, o, a, b))))):
  match two a b:
    case True{} Nt.Number.word{+n, +x} Nt.Number.word{+m, +y}: _ => _ => {\{True: \{True: eb2 => ec2 => (_ => (%Equal.sym(U32, Rl.Hw(n), 6416, flo.hi(n, eb2)) : Go.Good(p, Fin(Nt.Prim.f32{o}, p, ps), Con{Fg.El.w{Rl.Hw(m), Wo.Low(m, y)}, Con{Fg.El.w{_, Wo.Low(n, x)}, st}}, h, l, ps, Nt.Wd.word{32n, F32.Flo.run(o, Sd.Word.resize(n, 32n, x), Sd.Word.resize(m, 32n, y))}, st); %Equal.sym(U32, Rl.Hw(m), 6416, flo.hi(m, ec2)) : Go.Good(p, Fin(Nt.Prim.f32{o}, p, ps), Con{Fg.El.w{_, Wo.Low(m, y)}, Con{Fg.El.w{6416, Wo.Low(n, x)}, st}}, h, l, ps, Nt.Wd.word{32n, F32.Flo.run(o, Sd.Word.resize(n, 32n, x), Sd.Word.resize(m, 32n, y))}, st); flo.gives(True{}, o, F32.Flo.run(o, Sd.Word.resize(n, 32n, x), Sd.Word.resize(m, 32n, y)), p, ps, Con{Fg.El.w{6416, Wo.Low(m, y)}, Con{Fg.El.w{6416, Wo.Low(n, x)}, st}}, st, h, l, r, k, {==}))); \{False: eb2 => ec2 => (_ => Unit{}); \{}}}; \{False: \{True: eb2 => ec2 => (_ => Unit{}); \{False: eb2 => ec2 => (_ => Unit{}); \{}}}; \{}}} : @b3: Bool -> @c2: Bool -> @+eb2: {Nat.is_eq(n, 32n) == b3 : Bool} -> @+ec2: {Nat.is_eq(m, 32n) == c2 : Bool} -> Done(p, ps, Con{Fg.El.w{Rl.Hw(m), Wo.Low(m, y)}, Con{Fg.El.w{Rl.Hw(n), Wo.Low(n, x)}, st}}, st, h, l, Nt.Op.prim{Nt.Prim.f32{o}}, Nt.Number.some(Nt.Flo.number(True{}, o, Nt.Float.if(b3, Sd.Word.resize(n, 32n, x)), Nt.Float.if(c2, Sd.Word.resize(m, 32n, y)))))}(Nat.is_eq(n, 32n), Nat.is_eq(m, 32n), {==}, {==})
    case True{} Nt.Number.word{+n, +x} Nt.Number.nat{+m}: _ => _ => flo.no(Nt.Number.some(Nt.Flo.number(True{}, o, Nt.Float.if(Nat.is_eq(n, 32n), Sd.Word.resize(n, 32n, x)), None{})), no.y(Nt.Float.if(Nat.is_eq(n, 32n), Sd.Word.resize(n, 32n, x)), o), o, Nt.Wd.word{n, x}, Nt.Wd.nat{m}, p, ps, st, h, l)
    case True{} Nt.Number.word{+n, +x} Nt.Number.u32{U32{+m}}: _ => _ => flo.no(Nt.Number.some(Nt.Flo.number(True{}, o, Nt.Float.if(Nat.is_eq(n, 32n), Sd.Word.resize(n, 32n, x)), None{})), no.y(Nt.Float.if(Nat.is_eq(n, 32n), Sd.Word.resize(n, 32n, x)), o), o, Nt.Wd.word{n, x}, Nt.Wd.u32{m}, p, ps, st, h, l)
    case True{} Nt.Number.nat{+n} Nt.Number.word{+m, +y}: _ => _ => flo.no(Nt.Number.some(Nt.Flo.number(True{}, o, None{}, Nt.Float.if(Nat.is_eq(m, 32n), Sd.Word.resize(m, 32n, y)))), no.x(Nt.Float.if(Nat.is_eq(m, 32n), Sd.Word.resize(m, 32n, y)), o), o, Nt.Wd.nat{n}, Nt.Wd.word{m, y}, p, ps, st, h, l)
    case True{} Nt.Number.u32{U32{+n}} Nt.Number.word{+m, +y}: _ => _ => flo.no(Nt.Number.some(Nt.Flo.number(True{}, o, None{}, Nt.Float.if(Nat.is_eq(m, 32n), Sd.Word.resize(m, 32n, y)))), no.x(Nt.Float.if(Nat.is_eq(m, 32n), Sd.Word.resize(m, 32n, y)), o), o, Nt.Wd.u32{n}, Nt.Wd.word{m, y}, p, ps, st, h, l)
    case True{} Nt.Number.nat{_} Nt.Number.nat{_}: _ => _ => _ => Unit{}
    case True{} Nt.Number.nat{_} Nt.Number.u32{_}: _ => _ => _ => Unit{}
    case True{} Nt.Number.u32{_} Nt.Number.nat{_}: _ => _ => _ => Unit{}
    case True{} Nt.Number.u32{_} Nt.Number.u32{_}: _ => _ => _ => Unit{}
    case False{} Nt.Number.word{+n, +x} _: _ => By.bool.of(Nat.is_eq(n, 32n), b2 => Done(p, ps, Con{Fg.El.w{Rl.Hw(n), Wo.Low(n, x)}, st}, st, h, l, Nt.Op.prim{Nt.Prim.f32{o}}, Nt.Number.some(Nt.Flo.number(False{}, o, Nt.Float.if(b2, Sd.Word.resize(n, 32n, x)), None{}))), +eb => _ => (%Equal.sym(U32, Rl.Hw(n), 6416, flo.hi(n, eb)) : Go.Good(p, Fin(Nt.Prim.f32{o}, p, ps), Con{Fg.El.w{_, Wo.Low(n, x)}, st}, h, l, ps, Nt.Wd.word{32n, F32.Flo.run(o, Sd.Word.resize(n, 32n, x), Sd.Word.resize(n, 32n, x))}, st); flo.gives(False{}, o, F32.Flo.run(o, Sd.Word.resize(n, 32n, x), Sd.Word.resize(n, 32n, x)), p, ps, Con{Fg.El.w{6416, Wo.Low(n, x)}, st}, st, h, l, r, k, {==})), eb => _ => Unit{})
    case False{} Nt.Number.nat{_} _: _ => _ => Unit{}
    case False{} Nt.Number.u32{_} _: _ => _ => Unit{}

# what a number operation does for numbers of its shapes
def prim(q: Nt.Prim, a: Nt.Arg.Of(Nt.Prim.first(q)), b: Nt.Arg.Of(Nt.Prim.second(q)), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) ->
  Known(Nt.Prim.first(q), a, Pc.Pl.n(p), hx, lx, hx => lx => Known(Nt.Prim.second(q), b, Pc.Pl.n(p), hy, ly, hy => ly =>
    Done(p, ps, Se.Opnds(Nt.Prim.is_two(q), hy, ly, Prim.Mid(q, hx, lx), st), st, h, l, Nt.Op.prim{q}, Nt.Number.some(Nt.Prim.value(q, a, b))))):
  match q a b:
    case Nt.Prim.nat_add{} +a +b: +ox => +oy => _ => nat.res(Nt.Nat.fits(Nat.add(a, b)), Nat.add(a, b), p, Fin(Nt.Prim.nat_add{}, p, ps), Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{2064, U32.from_nat(a)}, st}}, h, l, ps, st, {==}, Op.both(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{2064, U32.from_nat(a)}, st}}, h, l, ps, st, Pn.Sum.hi(a, U32.and(U32.from_nat(b), 4294967295)), Pn.Sum.lo(a, U32.and(U32.from_nat(b), 4294967295)), Pn.Nh(Nt.Nat.fits(Nat.add(a, b))), Pn.Nl(Nt.Nat.fits(Nat.add(a, b)), Nat.add(a, b)), Pn.sum.of(a, b, U32.and(U32.from_nat(b), 4294967295), H.u32.and.ones(U32.from_nat(b)), Cm.nat.fits(a, Pc.Pl.n(p), ox), Cm.nat.fits(b, Pc.Pl.n(p), oy)), Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_add{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}, Fg.Fr.tee{}, Fg.Fr.as{C.As.mask{C.Mask.ones{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 2064}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}], Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{2064, U32.from_nat(a)}, st}}, h, l, Con{Fg.El.w{Pn.Sum.hi(a, U32.and(U32.from_nat(b), 4294967295)), Pn.Sum.lo(a, U32.and(U32.from_nat(b), 4294967295))}, st}, H.plus(2064, 0, H.carry(U32.from_nat(a), U32.and(U32.from_nat(b), 4294967295))), U32.add(U32.from_nat(a), U32.and(U32.from_nat(b), 4294967295)), r, {==}, {==})))
    case Nt.Prim.nat_mul{} +a +b: +ox => +oy => _ => nat.res(Nt.Nat.fits(Nat.mul(a, b)), Nat.mul(a, b), p, Fin(Nt.Prim.nat_mul{}, p, ps), Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, st, {==}, Op.both(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, st, Bool.pick(U32, U32.is_zero(H.hi(Pn.Prod(U32.from_nat(a), U32.and(U32.from_nat(b), 4294967295)))), U32.or(H.hi(Pn.Prod(U32.from_nat(a), U32.and(U32.from_nat(b), 4294967295))), 2064), 4294967295), Bool.pick(U32, U32.is_zero(H.hi(Pn.Prod(U32.from_nat(a), U32.and(U32.from_nat(b), 4294967295)))), U32.or(H.lo(Pn.Prod(U32.from_nat(a), U32.and(U32.from_nat(b), 4294967295))), 0), 4294967295), Pn.Nh(Nt.Nat.fits(Nat.mul(a, b))), Pn.Nl(Nt.Nat.fits(Nat.mul(a, b)), Nat.mul(a, b)), (+p2 = Nat.mul(a, b); +g = Sum.fits.mul(32n, 32n, a, b, Cm.nat.fits(a, Pc.Pl.n(p), ox), Cm.nat.fits(b, Pc.Pl.n(p), oy)); +w = Pn.Prod(U32.from_nat(a), U32.and(U32.from_nat(b), 4294967295)); +ew = {(%Equal.sym(U32, U32.from_nat(a), Sum.U(a), {==}) : {Pn.Prod(_, U32.and(U32.from_nat(b), 4294967295)) == N.from(64n, p2) : Word(64n)}; %Equal.sym(U32, U32.and(U32.from_nat(b), 4294967295), Sum.U(b), H.u32.and.ones(U32.from_nat(b))) : {Pn.Prod(Sum.U(a), _) == N.from(64n, p2) : Word(64n)}; Sum.mul64(a, b, Cm.nat.fits(a, Pc.Pl.n(p), ox), Cm.nat.fits(b, Pc.Pl.n(p), oy)) : {w == N.from(64n, p2) : Word(64n)}) : {w == N.from(64n, p2) : Word(64n)}}; +z = {(%Equal.sym(Word(64n), w, N.from(64n, p2), ew) : {U32.is_zero(H.hi(_)) == N.fits(32n, p2) : Bool}; Sum.hi.zero(p2, g) : {U32.is_zero(H.hi(w)) == N.fits(32n, p2) : Bool}) : {U32.is_zero(H.hi(w)) == N.fits(32n, p2) : Bool}}; %Equal.sym(Bool, U32.is_zero(H.hi(w)), N.fits(32n, p2), z) : K.P2({Bool.pick(U32, _, U32.or(H.hi(w), 2064), 4294967295) == Pn.Nh(Nt.Nat.fits(p2)) : U32}, {Bool.pick(U32, _, U32.or(H.lo(w), 0), 4294967295) == Pn.Nl(Nt.Nat.fits(p2), p2) : U32}); %Equal.sym(Bool, Nt.Nat.fits(p2), N.fits(32n, p2), Lm.fits.eq(p2)) : K.P2({Bool.pick(U32, N.fits(32n, p2), U32.or(H.hi(w), 2064), 4294967295) == Pn.Nh(_) : U32}, {Bool.pick(U32, N.fits(32n, p2), U32.or(H.lo(w), 0), 4294967295) == Pn.Nl(_, p2) : U32}); By.bool.of(N.fits(32n, p2), b2 => K.P2({Bool.pick(U32, b2, U32.or(H.hi(w), 2064), 4294967295) == Pn.Nh(b2) : U32}, {Bool.pick(U32, b2, U32.or(H.lo(w), 0), 4294967295) == Pn.Nl(b2, p2) : U32}), +e => ((%Equal.sym(Word(64n), w, N.from(64n, p2), ew) : {U32.or(H.hi(_), 2064) == 2064 : U32}; %Num.wide(p2, e) : {U32.or(H.hi(_), 2064) == 2064 : U32}; %Equal.sym(U32, H.hi(H.W64(0, Sum.U(p2))), 0, H.hi.of(0, Sum.U(p2))) : {U32.or(_, 2064) == 2064 : U32}; {==} : {U32.or(H.hi(w), 2064) == 2064 : U32}), Equal.trans(U32, U32.or(H.lo(w), 0), H.lo(w), Sum.U(p2), H.u32.or.zero(H.lo(w)), (%Equal.sym(Word(64n), w, N.from(64n, p2), ew) : {H.lo(_) == Sum.U(p2) : U32}; Num.wide.lo(p2) : {H.lo(w) == Sum.U(p2) : U32}))), e => ({==}, {==}))), Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mul{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.mul{}}}}, Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{2064, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}, Fg.Fr.as{C.As.mask{C.Mask.ones{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.eqz{}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}], Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, Con{Fg.El.w{Bool.pick(U32, U32.is_zero(H.hi(Pn.Prod(U32.from_nat(a), U32.and(U32.from_nat(b), 4294967295)))), U32.or(H.hi(Pn.Prod(U32.from_nat(a), U32.and(U32.from_nat(b), 4294967295))), 2064), 4294967295), Bool.pick(U32, U32.is_zero(H.hi(Pn.Prod(U32.from_nat(a), U32.and(U32.from_nat(b), 4294967295)))), U32.or(H.lo(Pn.Prod(U32.from_nat(a), U32.and(U32.from_nat(b), 4294967295))), 0), 4294967295)}, st}, H.hi(Pn.Prod(U32.from_nat(a), U32.and(U32.from_nat(b), 4294967295))), H.lo(Pn.Prod(U32.from_nat(a), U32.and(U32.from_nat(b), 4294967295))), r, {==}, {==})))
    case Nt.Prim.nat_sub{} +a +b: +ox => +oy => _ => nat.fine(Nat.sub(a, b), p, Fin(Nt.Prim.nat_sub{}, p, ps), Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{2064, U32.from_nat(a)}, st}}, h, l, ps, st, Lm.fits.back(Nat.sub(a, b), By.bool.of(Nat.is_le(b, a), b2 => K.Yes(N.fits(32n, Nat.sub(a, b))), +e2 => N.fits.part(b, 32n, Nat.sub(a, b), (%Equal.sym(Nat, Nat.add(b, Nat.sub(a, b)), a, K.le.sub(b, a, e2)) : K.Yes(N.fits(32n, _)); Cm.nat.fits(a, Pc.Pl.n(p), ox) : K.Yes(N.fits(32n, Nat.add(b, Nat.sub(a, b)))))), e2 => (%Equal.sym(Nat, Nat.sub(a, b), 0n, K.sub.no(b, a, e2)) : K.Yes(N.fits(32n, _)); {==}))), Op.both(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{2064, U32.from_nat(a)}, st}}, h, l, ps, st, Pn.Diff.hi(a, b), Pn.Diff.lo(a, b), 2064, U32.from_nat(Nat.sub(a, b)), (%Equal.sym(Bool, Int.Int.is_ge_s(64n, H.W64(H.minus(2064, 2064, U32.is_ge(U32.from_nat(a), U32.from_nat(b))), U32.sub(U32.from_nat(a), U32.from_nat(b))), H.W64(0, 0)), Bool.not(H.sign(H.minus(2064, 2064, U32.is_ge(U32.from_nat(a), U32.from_nat(b))))), Amo.is_ge.zero(H.minus(2064, 2064, U32.is_ge(U32.from_nat(a), U32.from_nat(b))), U32.sub(U32.from_nat(a), U32.from_nat(b)))) : K.P2({U32.or(Bool.pick(U32, _, H.minus(2064, 2064, U32.is_ge(U32.from_nat(a), U32.from_nat(b))), 0), 2064) == 2064 : U32}, {U32.or(Bool.pick(U32, _, U32.sub(U32.from_nat(a), U32.from_nat(b)), 0), 0) == U32.from_nat(Nat.sub(a, b)) : U32}); %Equal.sym(U32, H.minus(2064, 2064, U32.is_ge(U32.from_nat(a), U32.from_nat(b))), Bool.pick(U32, U32.is_ge(Sum.U(a), Sum.U(b)), 0, 4294967295), Amo.minus.same(2064, U32.is_ge(Sum.U(a), Sum.U(b)))) : K.P2({U32.or(Bool.pick(U32, Bool.not(H.sign(_)), _, 0), 2064) == 2064 : U32}, {U32.or(Bool.pick(U32, Bool.not(H.sign(_)), U32.sub(U32.from_nat(a), U32.from_nat(b)), 0), 0) == U32.from_nat(Nat.sub(a, b)) : U32}); %Equal.sym(Cmp, U32.cmp(Sum.U(a), Sum.U(b)), Nat.cmp(a, b), Sum.cmp(a, b, Cm.nat.fits(a, Pc.Pl.n(p), ox), Cm.nat.fits(b, Pc.Pl.n(p), oy))) : K.P2({U32.or(Bool.pick(U32, Bool.not(H.sign(Bool.pick(U32, Cmp.is_ge(_), 0, 4294967295))), Bool.pick(U32, Cmp.is_ge(_), 0, 4294967295), 0), 2064) == 2064 : U32}, {U32.or(Bool.pick(U32, Bool.not(H.sign(Bool.pick(U32, Cmp.is_ge(_), 0, 4294967295))), U32.sub(U32.from_nat(a), U32.from_nat(b)), 0), 0) == U32.from_nat(Nat.sub(a, b)) : U32}); %Equal.sym(Bool, Cmp.is_ge(Nat.cmp(a, b)), Nat.is_le(b, a), Dv.ge.le(a, b)) : K.P2({U32.or(Bool.pick(U32, Bool.not(H.sign(Bool.pick(U32, _, 0, 4294967295))), Bool.pick(U32, _, 0, 4294967295), 0), 2064) == 2064 : U32}, {U32.or(Bool.pick(U32, Bool.not(H.sign(Bool.pick(U32, _, 0, 4294967295))), U32.sub(U32.from_nat(a), U32.from_nat(b)), 0), 0) == U32.from_nat(Nat.sub(a, b)) : U32}); By.bool.of(Nat.is_le(b, a), b2 => K.P2({U32.or(Bool.pick(U32, Bool.not(H.sign(Bool.pick(U32, b2, 0, 4294967295))), Bool.pick(U32, b2, 0, 4294967295), 0), 2064) == 2064 : U32}, {U32.or(Bool.pick(U32, Bool.not(H.sign(Bool.pick(U32, b2, 0, 4294967295))), U32.sub(U32.from_nat(a), U32.from_nat(b)), 0), 0) == U32.from_nat(Nat.sub(a, b)) : U32}), +e => ({==}, (%Sum.sub(a, b, e) : {U32.or(U32.sub(U32.from_nat(a), U32.from_nat(b)), 0) == _ : U32}; H.u32.or.zero(U32.sub(U32.from_nat(a), U32.from_nat(b))))), e => ({==}, (%Equal.sym(Nat, Nat.sub(a, b), 0n, K.sub.no(b, a, e)) : {Sum.U(0n) == Sum.U(_) : U32}; {==})))), Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_sub{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.ge{True{}}}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}, Fg.Fr.as{C.As.i64{2064, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{2064, U32.from_nat(a)}, st}}, h, l, Con{Fg.El.w{Pn.Diff.hi(a, b), Pn.Diff.lo(a, b)}, st}, H.minus(2064, 2064, U32.is_ge(U32.from_nat(a), U32.from_nat(b))), U32.sub(U32.from_nat(a), U32.from_nat(b)), r, {==}, {==})))
    case Nt.Prim.nat_div{} +a +b: +ox => +oy => _ => nat.fine(Nat.div(a, b), p, Fin(Nt.Prim.nat_div{}, p, ps), Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, st, Lm.fits.back(Nat.div(a, b), Dv.div.fits(32n, a, b, Cm.nat.fits(a, Pc.Pl.n(p), ox))), Sv.div.of(p, ps, Em.Kind.nat(), 2064, a, b, Cm.nat.fits(a, Pc.Pl.n(p), ox), Cm.nat.fits(b, Pc.Pl.n(p), oy), st, h, l, r))
    case Nt.Prim.nat_mod{} +a +b: +ox => +oy => _ => nat.fine(Nat.mod(a, b), p, Fin(Nt.Prim.nat_mod{}, p, ps), Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, st, Lm.fits.back(Nat.mod(a, b), Dv.mod.fits(32n, a, b, Cm.nat.fits(a, Pc.Pl.n(p), ox))), Sv.rem.of(p, ps, Em.Kind.nat(), 2064, a, b, Cm.nat.fits(a, Pc.Pl.n(p), ox), Cm.nat.fits(b, Pc.Pl.n(p), oy), st, h, l, r))
    case Nt.Prim.nat_double{} +a _: +ox => _ => nat.res(Nt.Nat.fits(Nat.double(a)), Nat.double(a), p, Fin(Nt.Prim.nat_double{}, p, ps), Con{Fg.El.w{2064, U32.from_nat(a)}, st}, h, l, ps, st, {==}, Op.both(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_double{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(a)}, st}, h, l, ps, st, Pn.Sum.hi(a, U32.and(U32.from_nat(a), 4294967295)), Pn.Sum.lo(a, U32.and(U32.from_nat(a), 4294967295)), Pn.Nh(Nt.Nat.fits(Nat.double(a))), Pn.Nl(Nt.Nat.fits(Nat.double(a)), Nat.double(a)), (%Equal.sym(Nat, Nat.double(a), Nat.add(a, a), Num.twice(a)) : K.P2({Pn.Sum.hi(a, U32.and(U32.from_nat(a), 4294967295)) == Pn.Nh(Nt.Nat.fits(_)) : U32}, {Pn.Sum.lo(a, U32.and(U32.from_nat(a), 4294967295)) == Pn.Nl(Nt.Nat.fits(_), _) : U32}); Pn.sum.of(a, a, U32.and(U32.from_nat(a), 4294967295), H.u32.and.ones(U32.from_nat(a)), Cm.nat.fits(a, Pc.Pl.n(p), ox), Cm.nat.fits(a, Pc.Pl.n(p), ox)) : K.P2({Pn.Sum.hi(a, U32.and(U32.from_nat(a), 4294967295)) == Pn.Nh(Nt.Nat.fits(Nat.double(a))) : U32}, {Pn.Sum.lo(a, U32.and(U32.from_nat(a), 4294967295)) == Pn.Nl(Nt.Nat.fits(Nat.double(a)), Nat.double(a)) : U32})), Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_double{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}, Fg.Fr.tee{}, Fg.Fr.as{C.As.mask{C.Mask.ones{}}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 2064}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}], Con{Fg.El.w{2064, U32.from_nat(a)}, st}, h, l, Con{Fg.El.w{Pn.Sum.hi(a, U32.and(U32.from_nat(a), 4294967295)), Pn.Sum.lo(a, U32.and(U32.from_nat(a), 4294967295))}, st}, H.plus(2064, 0, H.carry(U32.from_nat(a), U32.and(U32.from_nat(a), 4294967295))), U32.add(U32.from_nat(a), U32.and(U32.from_nat(a), 4294967295)), r, {==}, {==})))
    case Nt.Prim.nat_pred{} 0n _: _ => _ => Unit{}
    case Nt.Prim.nat_pred{} 1n+(+a) _: +ox => _ => nat.fine(a, p, Fin(Nt.Prim.nat_pred{}, p, ps), Con{Fg.El.w{2064, U32.from_nat(1n+a)}, st}, h, l, ps, st, Lm.fits.back(a, N.fits.pred(32n, a, Cm.nat.fits(1n+a, Pc.Pl.n(p), ox))), Pn.nat_pred(p, ps, a, Cm.nat.fits(1n+a, Pc.Pl.n(p), ox), st, h, l, r))
    case Nt.Prim.u32_add{} U32{+a} U32{+b}: _ => _ => _ => u32.res(U32.add(U32{a}, U32{b}), p, Fin(Nt.Prim.u32_add{}, p, ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.u{U32{a}}, st}}, h, l, ps, st, Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.u{U32{a}}, st}}, h, l, ps, st, 2192, U32.or(U32.add(U32{a}, U32{b}), 0), 2192, U32.add(U32{a}, U32{b}), {==}, H.u32.or.zero(U32.add(U32{a}, U32{b})), Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_add{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.add{}}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.u{U32{a}}, st}}, h, l, Con{Fg.El.w{2192, U32.or(U32.add(U32{a}, U32{b}), 0)}, st}, h, l, r, {==}, {==})))
    case Nt.Prim.u32_sub{} U32{+a} U32{+b}: _ => _ => _ => u32.res(U32.sub(U32{a}, U32{b}), p, Fin(Nt.Prim.u32_sub{}, p, ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.u{U32{a}}, st}}, h, l, ps, st, Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.u{U32{a}}, st}}, h, l, ps, st, 2192, U32.or(U32.sub(U32{a}, U32{b}), 0), 2192, U32.sub(U32{a}, U32{b}), {==}, H.u32.or.zero(U32.sub(U32{a}, U32{b})), Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_sub{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.u{U32{a}}, st}}, h, l, Con{Fg.El.w{2192, U32.or(U32.sub(U32{a}, U32{b}), 0)}, st}, h, l, r, {==}, {==})))
    case Nt.Prim.u32_mul{} U32{+a} U32{+b}: _ => _ => _ => u32.res(U32.mul(U32{a}, U32{b}), p, Fin(Nt.Prim.u32_mul{}, p, ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.u{U32{a}}, st}}, h, l, ps, st, Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.u{U32{a}}, st}}, h, l, ps, st, 2192, U32.or(U32.mul(U32{a}, U32{b}), 0), 2192, U32.mul(U32{a}, U32{b}), {==}, H.u32.or.zero(U32.mul(U32{a}, U32{b})), Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mul{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.mul{}}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.u{U32{a}}, st}}, h, l, Con{Fg.El.w{2192, U32.or(U32.mul(U32{a}, U32{b}), 0)}, st}, h, l, r, {==}, {==})))
    case Nt.Prim.u32_and{} U32{+a} U32{+b}: _ => _ => _ => u32.res(U32.and(U32{a}, U32{b}), p, Fin(Nt.Prim.u32_and{}, p, ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.w{2192, U32{a}}, st}}, h, l, ps, st, Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_and{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}], Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.w{2192, U32{a}}, st}}, h, l, Con{Fg.El.w{2192, U32.and(U32{a}, U32{b})}, st}, h, l, r, {==}, {==}))
    case Nt.Prim.u32_or{} U32{+a} U32{+b}: _ => _ => _ => u32.res(U32.or(U32{a}, U32{b}), p, Fin(Nt.Prim.u32_or{}, p, ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.w{2192, U32{a}}, st}}, h, l, ps, st, Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_or{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.w{2192, U32{a}}, st}}, h, l, Con{Fg.El.w{2192, U32.or(U32{a}, U32{b})}, st}, h, l, r, {==}, {==}))
    case Nt.Prim.u32_xor{} U32{+a} U32{+b}: _ => _ => _ => u32.res(U32.xor(U32{a}, U32{b}), p, Fin(Nt.Prim.u32_xor{}, p, ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.w{2192, U32{a}}, st}}, h, l, ps, st, Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.w{2192, U32{a}}, st}}, h, l, ps, st, 2192, U32.or(U32.xor(U32{a}, U32{b}), 0), 2192, U32.xor(U32{a}, U32{b}), {==}, H.u32.or.zero(U32.xor(U32{a}, U32{b})), Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_xor{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.xor{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.w{2192, U32{a}}, st}}, h, l, Con{Fg.El.w{2192, U32.or(U32.xor(U32{a}, U32{b}), 0)}, st}, h, l, r, {==}, {==})))
    case Nt.Prim.u32_div{} U32{+a} U32{+b}: _ => _ => _ => u32.res(U32.div(U32{a}, U32{b}), p, Fin(Nt.Prim.u32_div{}, p, ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.w{0, U32{a}}, st}}, h, l, ps, st, (+a2 = U32.to_nat(U32{a}); +b2 = U32.to_nat(U32{b}); %U321.back(U32{a}) : Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.w{0, _}, st}}, h, l, ps, 2192, U32.div(_, U32{b}), st); %U321.back(U32{b}) : Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, _}, Con{Fg.El.w{0, Sum.U(a2)}, st}}, h, l, ps, 2192, U32.div(Sum.U(a2), _), st); %Equal.sym(U32, U32.div(Sum.U(a2), Sum.U(b2)), Sum.U(Nat.div(a2, b2)), Dv.u32.div(a2, b2, Dou.fits.u32(U32{a}), Dou.fits.u32(U32{b}))) : Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, Sum.U(b2)}, Con{Fg.El.w{0, Sum.U(a2)}, st}}, h, l, ps, 2192, _, st); Sv.div.of(p, ps, Em.Kind.u32(), 2192, a2, b2, Dou.fits.u32(U32{a}), Dou.fits.u32(U32{b}), st, h, l, r)))
    case Nt.Prim.u32_mod{} U32{+a} U32{+b}: _ => _ => _ => u32.res(U32.mod(U32{a}, U32{b}), p, Fin(Nt.Prim.u32_mod{}, p, ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.w{0, U32{a}}, st}}, h, l, ps, st, (+a2 = U32.to_nat(U32{a}); +b2 = U32.to_nat(U32{b}); %U321.back(U32{a}) : Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.w{0, _}, st}}, h, l, ps, 2192, U32.mod(_, U32{b}), st); %U321.back(U32{b}) : Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, _}, Con{Fg.El.w{0, Sum.U(a2)}, st}}, h, l, ps, 2192, U32.mod(Sum.U(a2), _), st); %Equal.sym(U32, U32.mod(Sum.U(a2), Sum.U(b2)), Sum.U(Nat.mod(a2, b2)), Dv.u32.mod(a2, b2, Dou.fits.u32(U32{a}), Dou.fits.u32(U32{b}))) : Op.Gives(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, Sum.U(b2)}, Con{Fg.El.w{0, Sum.U(a2)}, st}}, h, l, ps, 2192, _, st); Sv.rem.of(p, ps, Em.Kind.u32(), 2192, a2, b2, Dou.fits.u32(U32{a}), Dou.fits.u32(U32{b}), st, h, l, r)))
    case Nt.Prim.u32_not{} U32{+a} _: _ => _ => u32.res(U32.not(U32{a}), p, Fin(Nt.Prim.u32_not{}, p, ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, st, Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, st, 2192, U32.xor(U32{a}, 4294967295), 2192, U32.not(U32{a}), {==}, {\{U32: +w => (%Log.xor.ones(32n, w) : {U32{Word.xor(32n, w, Wor.ones(32n))} == U32{_} : U32}; {==}); \{}} : @x2: U32 -> {U32.xor(x2, 4294967295) == U32.not(x2) : U32}}(U32{a}), Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_not{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.xor{}}}}], Con{Fg.El.w{2192, U32{a}}, st}, h, l, Con{Fg.El.w{2192, U32.xor(U32{a}, 4294967295)}, st}, h, l, r, {==}, {==})))
    case Nt.Prim.u32_inc{} U32{+a} _: _ => _ => u32.res(U32.inc(U32{a}), p, Fin(Nt.Prim.u32_inc{}, p, ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, st, Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, st, 2192, U32.or(U32.add(U32{a}, 1), 0), 2192, U32.inc(U32{a}), {==}, Equal.trans(U32, U32.or(U32.add(U32{a}, 1), 0), U32.add(U32{a}, 1), U32.inc(U32{a}), H.u32.or.zero(U32.add(U32{a}, 1)), {\{U32: +w => (%N.zero.add(32n, w) : {U32.add(U32{w}, 1) == U32{Word.inc(32n, _)} : U32}; %N.inc.add(32n, Word.zero(32n), w) : {U32.add(U32{w}, 1) == U32{_} : U32}; U32.add_comm(U32{w}, 1)); \{}} : @x2: U32 -> {U32.add(x2, 1) == U32.inc(x2) : U32}}(U32{a})), Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_inc{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.i32{1}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.add{}}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, U32{a}}, st}, h, l, Con{Fg.El.w{2192, U32.or(U32.add(U32{a}, 1), 0)}, st}, h, l, r, {==}, {==})))
    case Nt.Prim.u32_shl{} U32{+a} _: _ => _ => u32.res(U32.shl(U32{a}), p, Fin(Nt.Prim.u32_shl{}, p, ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, st, Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, st, 2192, U32.or(U32.shl(U32{a}), 0), 2192, U32.shl(U32{a}), {==}, H.u32.or.zero(U32.shl(U32{a})), Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shl{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.i32{1}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.shl{}}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, U32{a}}, st}, h, l, Con{Fg.El.w{2192, U32.or(U32.shl(U32{a}), 0)}, st}, h, l, r, {==}, {==})))
    case Nt.Prim.u32_shr{} U32{+a} _: _ => _ => u32.res(U32.shr(U32{a}), p, Fin(Nt.Prim.u32_shr{}, p, ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, st, Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, st, 2192, U32.or(U32.shr(U32{a}), 0), 2192, U32.shr(U32{a}), {==}, H.u32.or.zero(U32.shr(U32{a})), Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shr{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.i32{1}}, Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, U32{a}}, st}, h, l, Con{Fg.El.w{2192, U32.or(U32.shr(U32{a}), 0)}, st}, h, l, r, {==}, {==})))
    case Nt.Prim.u32_shln{} U32{+a} +b: _ => +oy => _ => u32.res(U32.shln(U32{a}, b), p, Fin(Nt.Prim.u32_shln{}, p, ps), Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{0, U32{a}}, st}}, h, l, ps, st, Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{0, U32{a}}, st}}, h, l, ps, st, 2192, U32.or(Bool.pick(U32, U32.is_lt(U32.and(U32.from_nat(b), 4294967295), 64), Fg.Shl.lo(Fg.Amount(2064, U32.from_nat(b)), U32{a}), 0), 0), 2192, U32.shln(U32{a}, b), {==}, (%Equal.sym(U32, U32.and(U32.from_nat(b), 4294967295), U32.from_nat(b), H.u32.and.ones(U32.from_nat(b))) : {U32.or(Bool.pick(U32, U32.is_lt(_, 64), Fg.Shl.lo(Fg.Amount(2064, U32.from_nat(b)), U32{a}), 0), 0) == U32.shln(U32{a}, b) : U32}; %Equal.sym(Bool, U32.is_lt(Sum.U(b), 64), Nat.is_lt(b, 64n), Pu.lt64(b, Cm.nat.fits(b, Pc.Pl.n(p), oy))) : {U32.or(Bool.pick(U32, _, Fg.Shl.lo(Fg.Amount(2064, U32.from_nat(b)), U32{a}), 0), 0) == U32.shln(U32{a}, b) : U32}; By.bool.of(Nat.is_lt(b, 64n), b2 => {U32.or(Bool.pick(U32, b2, Fg.Shl.lo(Fg.Amount(2064, Sum.U(b)), U32{a}), 0), 0) == U32.shln(U32{a}, b) : U32}, +e => (%Equal.sym(Nat, Fg.Amount(2064, Sum.U(b)), b, Fg.amount(2064, b, e, Cm.nat.fits(b, Pc.Pl.n(p), oy))) : {U32.or(Fg.Shl.lo(_, U32{a}), 0) == U32.shln(U32{a}, b) : U32}; (%By.bool.of(Nat.is_lt(b, 32n), c2 => {Bool.pick(U32, c2, U32.shln(U32{a}, b), 0) == U32.shln(U32{a}, b) : U32}, +e => {==}, e => (%Fg.rest.of(b, e) : {0 == U32.shln(U32{a}, _) : U32}; Equal.sym(U32, U32.shln(U32{a}, Nat.add(32n, Nat.sub(b, 32n))), 0, Amo.shln.big(U32{a}, Nat.sub(b, 32n))))) : {U32.or(Fg.Shl.lo(b, U32{a}), 0) == _ : U32}; H.u32.or.zero(Fg.Shl.lo(b, U32{a})))), e => (%Pu.past64(b, e) : {0 == U32.shln(U32{a}, _) : U32}; Equal.sym(U32, U32.shln(U32{a}, Nat.add(32n, Nat.sub(b, 32n))), 0, Amo.shln.big(U32{a}, Nat.sub(b, 32n)))))), Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shl{}}}}, Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, 64}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}, Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{0, U32{a}}, st}}, h, l, Con{Fg.El.w{2192, U32.or(Bool.pick(U32, U32.is_lt(U32.and(U32.from_nat(b), 4294967295), 64), Fg.Shl.lo(Fg.Amount(2064, U32.from_nat(b)), U32{a}), 0), 0)}, st}, 2064, U32.from_nat(b), r, {==}, {==})))
    case Nt.Prim.u32_shrn{} U32{+a} +b: _ => oy => _ => u32.res(U32.shrn(U32{a}, b), p, Fin(Nt.Prim.u32_shrn{}, p, ps), Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{0, U32{a}}, st}}, h, l, ps, st, Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{0, U32{a}}, st}}, h, l, ps, st, 2192, U32.or(Bool.pick(U32, U32.is_lt(U32.and(U32.from_nat(b), 4294967295), 64), Fg.Shr.lo(Fg.Amount(2064, U32.from_nat(b)), 0, U32{a}), 0), 0), 2192, U32.shrn(U32{a}, b), {==}, (%Equal.sym(U32, U32.and(U32.from_nat(b), 4294967295), U32.from_nat(b), H.u32.and.ones(U32.from_nat(b))) : {U32.or(Bool.pick(U32, U32.is_lt(_, 64), Fg.Shr.lo(Fg.Amount(2064, U32.from_nat(b)), 0, U32{a}), 0), 0) == U32.shrn(U32{a}, b) : U32}; %Equal.sym(Bool, U32.is_lt(Sum.U(b), 64), Nat.is_lt(b, 64n), Pu.lt64(b, Cm.nat.fits(b, Pc.Pl.n(p), oy))) : {U32.or(Bool.pick(U32, _, Fg.Shr.lo(Fg.Amount(2064, U32.from_nat(b)), 0, U32{a}), 0), 0) == U32.shrn(U32{a}, b) : U32}; By.bool.of(Nat.is_lt(b, 64n), b2 => {U32.or(Bool.pick(U32, b2, Fg.Shr.lo(Fg.Amount(2064, Sum.U(b)), 0, U32{a}), 0), 0) == U32.shrn(U32{a}, b) : U32}, +e => (%Equal.sym(Nat, Fg.Amount(2064, Sum.U(b)), b, Fg.amount(2064, b, e, Cm.nat.fits(b, Pc.Pl.n(p), oy))) : {U32.or(Fg.Shr.lo(_, 0, U32{a}), 0) == U32.shrn(U32{a}, b) : U32}; (%K.p2.snd({Fg.Shr.hi(b, 0, U32{a}) == 0 : U32}, {Fg.Shr.lo(b, 0, U32{a}) == U32.shrn(U32{a}, b) : U32}, Fg.shr.lo(b, U32{a})) : {U32.or(Fg.Shr.lo(b, 0, U32{a}), 0) == _ : U32}; H.u32.or.zero(Fg.Shr.lo(b, 0, U32{a})))), e => (%Pu.past64(b, e) : {0 == U32.shrn(U32{a}, _) : U32}; Equal.sym(U32, U32.shrn(U32{a}, Nat.add(32n, Nat.sub(b, 32n))), 0, Amo.shrn.big(U32{a}, Nat.sub(b, 32n)))))), Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.tee{}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.get{}, Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, 64}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}, Fg.Fr.as{C.As.op{C.Op.select{}}}, Fg.Fr.as{C.As.op{C.Op.wrap{}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}, Fg.Fr.as{C.As.i64{2192, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{0, U32{a}}, st}}, h, l, Con{Fg.El.w{2192, U32.or(Bool.pick(U32, U32.is_lt(U32.and(U32.from_nat(b), 4294967295), 64), Fg.Shr.lo(Fg.Amount(2064, U32.from_nat(b)), 0, U32{a}), 0), 0)}, st}, 2064, U32.from_nat(b), r, {==}, {==})))
    case Nt.Prim.u32_from_nat{} +a _: _ => _ => u32.res(U32.from_nat(a), p, Fin(Nt.Prim.u32_from_nat{}, p, ps), Con{Fg.El.w{2064, U32.from_nat(a)}, st}, h, l, ps, st, Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(a)}, st}, h, l, ps, st, H.plus(2064, 128, H.carry(U32.from_nat(a), 0)), U32.add(U32.from_nat(a), 0), 2192, U32.from_nat(a), Pu.up(2064, 128, 2192, U32.from_nat(a), {==}), H.u32.add.zero(U32.from_nat(a)), Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{128, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}], Con{Fg.El.w{2064, U32.from_nat(a)}, st}, h, l, Con{Fg.El.w{H.plus(2064, 128, H.carry(U32.from_nat(a), 0)), U32.add(U32.from_nat(a), 0)}, st}, h, l, r, {==}, {==})))
    case Nt.Prim.u32_to_nat{} U32{+a} _: _ => _ => nat.fine(U32.to_nat(U32{a}), p, Fin(Nt.Prim.u32_to_nat{}, p, ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, st, Lm.fits.u32(U32{a}),
      (%Equal.sym(U32, U32.from_nat(U32.to_nat(U32{a})), U32{a}, U321.back(U32{a})) : Op.Gives(p, Fin(Nt.Prim.u32_to_nat{}, p, ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, 2064, _, st); Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, st, H.minus(2192, 128, U32.is_ge(U32{a}, 0)), U32.sub(U32{a}, 0), 2064, U32{a}, Pu.down(2192, 128, 2064, U32{a}, {==}), H.u32.sub.zero(U32{a}), Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{128, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}], Con{Fg.El.w{2192, U32{a}}, st}, h, l, Con{Fg.El.w{H.minus(2192, 128, U32.is_ge(U32{a}, 0)), U32.sub(U32{a}, 0)}, st}, h, l, r, {==}, {==}))))
    case Nt.Prim.u32_count{+c} U32{+a} _: _ => _ => nat.fine(Nt.Count.get(c, U32{a}), p, Fin(Nt.Prim.u32_count{c}, p, ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, st, Ct.fits(c, U32{a}), Pu.u32_count(c, p, ps, U32{a}, st, h, l, r))
    case Nt.Prim.u32_fit{+m} U32{+a} _: _ => number.if(Nat.is_le(m, 32n), Nt.Number.word{m, Sd.Word.resize(32n, m, a)}, p, ps, Con{Fg.El.w{2192, U32{a}}, st}, st, h, l, Nt.Op.prim{Nt.Prim.u32_fit{m}}, _ => f => ((f, Unit{}), Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{m}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, st, U32.or(0, Rl.Hw(m)), U32.or(U32.and(U32{a}, Em.Kind.mask(m)), 0), Rl.Hw(m), Wo.Low(m, Sd.Word.resize(32n, m, a)), H.u32.zero.or(Rl.Hw(m)), (%Pu.mask.and(32n, m, a) : {U32.or(U32.and(U32{a}, Em.Kind.mask(m)), 0) == U32{_} : U32}; H.u32.or.zero(U32.and(U32{a}, Em.Kind.mask(m)))), Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{m}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{0, Em.Kind.mask(m)}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{Rl.Hw(m), 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{2192, U32{a}}, st}, h, l, Con{Fg.El.w{U32.or(0, Rl.Hw(m)), U32.or(U32.and(U32{a}, Em.Kind.mask(m)), 0)}, st}, h, l, r, {==}, {==}))))
    case Nt.Prim.u32_word{} U32{+a} _: _ => +f => ((f, Unit{}), (%Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, a), a, Zsized.same(32n, a)) : Op.Gives(p, Fin(Nt.Prim.u32_word{}, p, ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, 6416, U32{_}, st); Pu.u32_word(p, ps, U32{a}, st, h, l, r)))
    case Nt.Prim.word_u32{+m} Nt.Bits{+c, +x} _: +ox => number.if(Nat.is_eq(m, c), Nt.Number.u32{U32{Sd.Word.resize(c, 32n, x)}}, p, ps, Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x)}, st}, st, h, l, Nt.Op.prim{Nt.Prim.word_u32{m}}, e => +f =>
      %Equal.sym(Nat, m, c, K.eq.nat(m, c, e)) : Go.Good(p, Fin(Nt.Prim.word_u32{_}, p, ps), Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x)}, st}, h, l, ps, Nt.Number.wd(Nt.Number.u32{U32{Sd.Word.resize(c, 32n, x)}}), st)
      (({==}, Unit{}), Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x)}, st}, h, l, ps, st, H.minus(Rl.Hw(c), Em.Hi(U32.add(1, U32.from_nat(c)), 0), U32.is_ge(Wo.Low(c, x), 0)), U32.sub(Wo.Low(c, x), 0), 2192, Wo.Low(c, x), Pu.down(Rl.Hw(c), Em.Hi(U32.add(1, U32.from_nat(c)), 0), 2192, Wo.Low(c, x), Pu.u32.down(c, Skinds.size(Pc.Pl.n(p), c, x, ox))), H.u32.sub.zero(Wo.Low(c, x)), Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{c}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{Em.Hi(U32.add(1, U32.from_nat(c)), 0), 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}], Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x)}, st}, h, l, Con{Fg.El.w{H.minus(Rl.Hw(c), Em.Hi(U32.add(1, U32.from_nat(c)), 0), U32.is_ge(Wo.Low(c, x), 0)), U32.sub(Wo.Low(c, x), 0)}, st}, h, l, r, {==}, {==}))))
    case Nt.Prim.word_nat{+m} Nt.Bits{+c, +x} _: +ox => number.if(Nat.is_eq(m, c), Nt.Number.nat{Word.to_nat(c, x)}, p, ps, Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x)}, st}, st, h, l, Nt.Op.prim{Nt.Prim.word_nat{m}}, e => +f =>
      %Equal.sym(Nat, m, c, K.eq.nat(m, c, e)) : Go.Good(p, Fin(Nt.Prim.word_nat{_}, p, ps), Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x)}, st}, h, l, ps, Nt.Number.wd(Nt.Number.nat{Word.to_nat(c, x)}), st)
      nat.fine(N.to(c, x), p, Fin(Nt.Prim.word_nat{c}, p, ps), Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x)}, st}, h, l, ps, st, Lm.fits.back(N.to(c, x), Wo.fits(c, x, Skinds.size(Pc.Pl.n(p), c, x, ox))),
        (%Wo.low(c, x, Skinds.size(Pc.Pl.n(p), c, x, ox)) : Op.Gives(p, Fin(Nt.Prim.word_nat{c}, p, ps), Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x)}, st}, h, l, ps, 2064, _, st); Op.as(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x)}, st}, h, l, ps, st, H.minus(Rl.Hw(c), Em.Hi(U32.add(2, U32.from_nat(c)), 0), U32.is_ge(Wo.Low(c, x), 0)), U32.sub(Wo.Low(c, x), 0), 2064, Wo.Low(c, x), Pu.down(Rl.Hw(c), Em.Hi(U32.add(2, U32.from_nat(c)), 0), 2064, Wo.Low(c, x), Pu.nat.down(c, Skinds.size(Pc.Pl.n(p), c, x, ox))), H.u32.sub.zero(Wo.Low(c, x)), Pc.frag(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{c}}, Pc.Pl.t(p), ps), ps, [Fg.Fr.as{C.As.i64{Em.Hi(U32.add(2, U32.from_nat(c)), 0), 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}], Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x)}, st}, h, l, Con{Fg.El.w{H.minus(Rl.Hw(c), Em.Hi(U32.add(2, U32.from_nat(c)), 0), U32.is_ge(Wo.Low(c, x), 0)), U32.sub(Wo.Low(c, x), 0)}, st}, h, l, r, {==}, {==})))))
    case Nt.Prim.word_tail{_} Nt.Bits{0n, _} _: _ => _ => Unit{}
    case Nt.Prim.word_tail{+m} Nt.Bits{1n+(+c), WCon{+d, +x}} _: ox => number.if(Nat.is_eq(m, c), Nt.Number.word{c, x}, p, ps, Con{Fg.El.w{Rl.Hw(1n+c), Wo.Low(1n+c, WCon{d, x})}, st}, st, h, l, Nt.Op.prim{Nt.Prim.word_tail{m}}, e => +f =>
      %Equal.sym(Nat, m, c, K.eq.nat(m, c, e)) : Go.Good(p, Fin(Nt.Prim.word_tail{_}, p, ps), Con{Fg.El.w{Rl.Hw(1n+c), Wo.Low(1n+c, WCon{d, x})}, st}, h, l, ps, Nt.Number.wd(Nt.Number.word{c, x}), st)
      ((f, Unit{}), (%Pu.tail.low(d, c, x, K.le.lt(c, 32n, Skinds.size(Pc.Pl.n(p), 1n+c, WCon{d, x}, ox))) : Op.Gives(p, Fin(Nt.Prim.word_tail{c}, p, ps), Con{Fg.El.w{Rl.Hw(1n+c), Wo.Low(1n+c, WCon{d, x})}, st}, h, l, ps, Rl.Hw(c), _, st); Pu.word_tail(p, ps, Rl.Hw(1n+c), Wo.Low(1n+c, WCon{d, x}), c, st, h, l, r))))
    case Nt.Prim.f32{+o} +a b: flo(F32.Flo.is_two(o), o, a, b, {==}, hx, lx, hy, ly, p, ps, st, h, l, r)

# the bit that x is
def Bit(x: Nt.Wd) -> Bool:
  Maybe.default(&2, Bool, Nt.Wd.bit(x), False{})

# what the first part of the code of o (Em.Op.mid) leaves of the word x
def Mid(o: Nt.Op, x: Nt.Wd, hx: U32, lx: U32) -> Fg.El:
  match o:
    case Nt.Op.prim{q}:
      Prim.Mid(q, hx, lx)
    case Nt.Op.cons{}:
      Fg.El.w{0, Bool.to_u32(Bit(x))}
    case Nt.Op.snoc{}:
      Fg.El.w{0, Bool.to_u32(Bit(x))}
    case Nt.Op.build{}:
      Fg.El.w{U32.shln(lx, 7n), 0}
    case Nt.Op.move{}:
      Fg.El.w{hx, 0}
    case Nt.Op.size{}:
      Fg.El.w{0, U32.shrn(hx, 13n)}
    case _:
      Fg.El.w{hx, lx}

# what o does for the operands a and b
def Arm(+o: Nt.Op, +a: Nt.Arg.Of(Nt.Op.first(o)), +b: Nt.Arg.Of(Nt.Op.second(o)), +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +hx: U32, +lx: U32, +hy: U32, +ly: U32, -st: Pc.Els(), -h: U32, -l: U32) -> Type:
  Known(Nt.Op.first(o), a, Pc.Pl.n(p), hx, lx, hx => lx => Known(Nt.Op.second(o), b, Pc.Pl.n(p), hy, ly, hy => ly => Done(p, ps, Se.Opnds(Nt.Op.is_two(o), hy, ly, Mid(o, Nt.Arg.wd(Nt.Op.first(o), a, x), hx, lx), st), st, h, l, o, Nt.Op.value(o, a, b))))

# The code of o leaves the word that Native gives for x and y, when it does so for the operands of its shapes
def op(+o: Nt.Op, +x: Nt.Wd, +y: Nt.Wd, +w: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, -st: Pc.Els(), -h: U32, -l: U32,
  rx: Re.Is(Pc.Pl.n(p), x, hx, lx), ry: Se.Second(Nt.Op.is_two(o), Pc.Pl.n(p), y, hy, ly), e: {Nt.Op.calc(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>},
  k: @+a: Nt.Arg.Of(Nt.Op.first(o)) -> @+b: Nt.Arg.Of(Nt.Op.second(o)) -> Arm(o, a, b, p, ps, x, hx, lx, hy, ly, st, h, l)) ->
  Go.Good(p, Em.Op.fin(o, Pc.Pl.t(p), ps), Se.Opnds(Nt.Op.is_two(o), hy, ly, Mid(o, x, hx, lx), st), h, l, ps, w, st):
  -t2 = Nt.Op.is_two(o)
  Nc.calc(o, x, y, w, u => v => Re.Is(Pc.Pl.n(p), u, hx, lx) -> Se.Second(t2, Pc.Pl.n(p), v, hy, ly) -> Go.Good(p, Em.Op.fin(o, Pc.Pl.t(p), ps), Se.Opnds(t2, hy, ly, Mid(o, u, hx, lx), st), h, l, ps, w, st), e,
    +a => +b => ev => ra => rb =>
      (-t1 = Nt.Arg.wd(Nt.Op.first(o), a, x); -t3 = Se.Opnds(t2, hy, ly, Mid(o, t1, hx, lx), st); {(%ev : Done(p, ps, t3, st, h, l, o, _); known(Nt.Op.second(o), b, y, Pc.Pl.n(p), hy, ly, hy2 => ly2 => Done(p, ps, Se.Opnds(t2, hy2, ly2, Mid(o, t1, hx, lx), st), st, h, l, o, Nt.Op.value(o, a, b)), rb, known(Nt.Op.first(o), a, x, Pc.Pl.n(p), hx, lx, hx2 => lx2 => Known(Nt.Op.second(o), b, Pc.Pl.n(p), hy, ly, hy2 => ly2 => Done(p, ps, Se.Opnds(t2, hy2, ly2, Mid(o, t1, hx2, lx2), st), st, h, l, o, Nt.Op.value(o, a, b))), By.bool(Nt.Arg.is_word(Nt.Op.first(o)), b2 => Se.Second(b2, Pc.Pl.n(p), t1, hx, lx), ra, Unit{}), k(a, b)))) : Done(p, ps, t3, st, h, l, o, Some{w})}(f)))(rx)(ry)
