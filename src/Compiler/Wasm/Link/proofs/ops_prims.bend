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
      (((%Equal.sym(Bool, Nt.Nat.fits(M), True{}, eb) : {Nt.Op.fit(_, Nt.Wd.nat{M}) == Some{Nt.Wd.nat{M}} : Maybe<&2, Nt.Wd>}; {==} : {Nt.Wd.fit(Nt.Wd.nat{M}) == Some{Nt.Wd.nat{M}} : Maybe<&2, Nt.Wd>}), Unit{}), g)
    case False{}:
      (({==}, Unit{}), g)

def nat.ok(+M: Nat, h: {Nt.Nat.fits(M) == True{} : Bool}) -> {Nt.Wd.fit(Nt.Wd.nat{M}) == Some{Nt.Wd.nat{M}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nt.Nat.fits(M), True{}, h) : {Nt.Op.fit(_, Nt.Wd.nat{M}) == Some{Nt.Wd.nat{M}} : Maybe<&2, Nt.Wd>}
  {==}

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

def nat.fine(+M: Nat, +p: Pc.Pl, -xs: Pc.Is(), -su: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(), -st: Pc.Els(), +e: {Nt.Nat.fits(M) == True{} : Bool}, g: Op.Gives(p, xs, su, h, l, ps, 2064, U32.from_nat(M), st)) -> Go.Good(p, xs, su, h, l, ps, Nt.Wd.nat.if(Nt.Nat.fits(M), M), st):
  %Equal.sym(Bool, Nt.Nat.fits(M), True{}, e) : Go.Good(p, xs, su, h, l, ps, Nt.Wd.nat.if(_, M), st)
  nat.res(True{}, M, p, xs, su, h, l, ps, st, e, g)

def u32.res(x: U32, +p: Pc.Pl, -xs: Pc.Is(), -su: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(), -st: Pc.Els(), g: Op.Gives(p, xs, su, h, l, ps, 2192, x, st)) -> Go.Good(p, xs, su, h, l, ps, Nt.Number.wd(Nt.Number.u32{x}), st):
  match x:
    case U32{_}:
      (({==}, Unit{}), g)

# a word that fits has few bits
def few(+c: Nat, +x: Word(c), -n: Nu.Nums, o: Re.Ok(n, Nt.Wd.word{c, x})) -> {Nat.is_le(c, 32n) == True{} : Bool}:
  (e, _) = o
  Lk.word.fits(c, x, Nt.Wd.word{c, x}, e)

def same(n: Nat, w: Word(n)) -> {Sd.Word.resize(n, n, w) == w : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n++p WCon{+b, +t}: Equal.cong(Word(p), Word(1n+p), x => WCon{b, x}, Sd.Word.resize(p, p, t), t, same(p, t))

def same32(+w: Word(32n)) -> {U32{w} == U32{Sd.Word.resize(32n, 32n, w)} : U32}:
  Equal.cong(Word(32n), U32, x => U32{x}, w, Sd.Word.resize(32n, 32n, w), Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, w), w, same(32n, w)))

# a number that there is when b, for the same c and j
def number.if(b: Bool, -x: Nt.Number, +p: Pc.Pl, +ps: Pc.Is(), -su: Pc.Els(), -st: Pc.Els(), -h: U32, -l: U32, +o: Nt.Op, k: @+e: {b == True{} : Bool} -> Done(p, ps, su, st, h, l, o, Some{Nt.Number.wd(x)})) ->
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

def sub.fits.if(b: Bool, +a: Nat, +c: Nat, +e: {Nat.is_le(c, a) == b : Bool}, h: {N.fits(32n, a) == True{} : Bool}) -> {N.fits(32n, Nat.sub(a, c)) == True{} : Bool}:
  match b:
    case True{}:
      N.fits.part(c, 32n, Nat.sub(a, c), (%Equal.sym(Nat, Nat.add(c, Nat.sub(a, c)), a, K.le.sub(c, a, e)) : {N.fits(32n, _) == True{} : Bool}; h : {N.fits(32n, Nat.add(c, Nat.sub(a, c))) == True{} : Bool}))
    case False{}:
      %Equal.sym(Nat, Nat.sub(a, c), 0n, Pn.sub.none(a, c, e)) : {N.fits(32n, _) == True{} : Bool}
      {==}

def sub.fits(+a: Nat, +c: Nat, h: {N.fits(32n, a) == True{} : Bool}) -> {Nt.Nat.fits(Nat.sub(a, c)) == True{} : Bool}:
  Lm.fits.back(Nat.sub(a, c), sub.fits.if(Nat.is_le(c, a), a, c, {==}, h))

# floats: of words of 32 bits
def flo.hi(+n: Nat, e: {Nat.is_eq(n, 32n) == True{} : Bool}) -> {Rl.Hw(n) == 6416 : U32}:
  %Equal.sym(Nat, n, 32n, K.eq.nat(n, 32n, e)) : {Rl.Hw(_) == 6416 : U32}
  {==}

def Flo.Fin(+o: F32.Flo, +p: Pc.Pl, +ps: Pc.Is()) -> Pc.Is():
  Em.Op.fin(Nt.Op.prim{Nt.Prim.f32{o}}, Pc.Pl.t(p), ps)

def Flo.Frs(o: F32.Flo) -> List<&2, Fg.Fr>:
  [Fg.Fr.flo{o}, Fg.Fr.as{C.As.i64{6416, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}]

def flo.ends(two: Bool, +o: F32.Flo, +c: Word(32n), su: Pc.Els(), -st: Pc.Els(), h: {F32.Flo.is_two(o) == two : Bool}, e: {Fg.Flo.exec(two, o, su) == Some{Fg.Mc{Con{Fg.El.w{0, U32{c}}, st}, 0, U32{c}}} : Maybe<&2, Fg.Mc>}, -h1: U32, -l1: U32) ->
  {Fg.Fr.exec(Flo.Frs(o), su, h1, l1) == Some{Fg.Mc{Con{Fg.El.w{U32.or(0, 6416), U32.or(U32{c}, 0)}, st}, 0, U32{c}}} : Maybe<&2, Fg.Mc>}:
  %Equal.sym(Bool, F32.Flo.is_two(o), two, h) : {Fg.Then.mc(Fg.Flo.exec(_, o, su), st1 => h2 => l2 => Fg.Fr.exec([Fg.Fr.as{C.As.i64{6416, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], st1, h2, l2)) == Some{Fg.Mc{Con{Fg.El.w{U32.or(0, 6416), U32.or(U32{c}, 0)}, st}, 0, U32{c}}} : Maybe<&2, Fg.Mc>}
  %Equal.sym(Maybe<&2, Fg.Mc>, Fg.Flo.exec(two, o, su), Some{Fg.Mc{Con{Fg.El.w{0, U32{c}}, st}, 0, U32{c}}}, e) : {Fg.Then.mc(_, st1 => h2 => l2 => Fg.Fr.exec([Fg.Fr.as{C.As.i64{6416, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], st1, h2, l2)) == Some{Fg.Mc{Con{Fg.El.w{U32.or(0, 6416), U32.or(U32{c}, 0)}, st}, 0, U32{c}}} : Maybe<&2, Fg.Mc>}
  {==}

def flo.gives(two: Bool, +o: F32.Flo, +c: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +su: Pc.Els(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), k: {F32.Flo.is_two(o) == two : Bool}, e: {Fg.Flo.exec(two, o, su) == Some{Fg.Mc{Con{Fg.El.w{0, U32{c}}, st}, 0, U32{c}}} : Maybe<&2, Fg.Mc>}) ->
  Go.Good(p, Flo.Fin(o, p, ps), su, h, l, ps, Nt.Wd.word{32n, c}, st):
  Go.with(p, Flo.Fin(o, p, ps), su, h, l, ps, st, Nt.Wd.word{32n, c}, 6416, U32{c}, ({==}, Unit{}), {==}, Equal.cong(Word(32n), U32, x => U32{x}, c, Sd.Word.resize(32n, 32n, c), Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, c), c, same(32n, c))),
    Op.as(p, Flo.Fin(o, p, ps), su, h, l, ps, st, U32.or(0, 6416), U32.or(U32{c}, 0), 6416, U32{c}, {==}, H.u32.or.zero(U32{c}),
      Pc.frag(p, Flo.Fin(o, p, ps), ps, Flo.Frs(o), su, h, l, Con{Fg.El.w{U32.or(0, 6416), U32.or(U32{c}, 0)}, st}, 0, U32{c}, r, {==}, flo.ends(two, o, c, su, st, k, e, h, l))))

def flo.two(b: Bool, c: Bool, +o: F32.Flo, +n: Nat, +x: Word(n), +m: Nat, +y: Word(m), +eb: {Nat.is_eq(n, 32n) == b : Bool}, +ec: {Nat.is_eq(m, 32n) == c : Bool}, +k: {F32.Flo.is_two(o) == True{} : Bool}, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) ->
  Done(p, ps, Con{Fg.El.w{Rl.Hw(m), Wo.Low(m, y)}, Con{Fg.El.w{Rl.Hw(n), Wo.Low(n, x)}, st}}, st, h, l, Nt.Op.prim{Nt.Prim.f32{o}}, Nt.Number.some(Nt.Flo.number(True{}, o, Nt.Float.if(b, Sd.Word.resize(n, 32n, x)), Nt.Float.if(c, Sd.Word.resize(m, 32n, y))))):
  match b c:
    case True{} True{}: _ =>
      %Equal.sym(U32, Rl.Hw(n), 6416, flo.hi(n, eb)) : Go.Good(p, Fin(Nt.Prim.f32{o}, p, ps), Con{Fg.El.w{Rl.Hw(m), Wo.Low(m, y)}, Con{Fg.El.w{_, Wo.Low(n, x)}, st}}, h, l, ps, Nt.Wd.word{32n, F32.Flo.run(o, Sd.Word.resize(n, 32n, x), Sd.Word.resize(m, 32n, y))}, st)
      %Equal.sym(U32, Rl.Hw(m), 6416, flo.hi(m, ec)) : Go.Good(p, Fin(Nt.Prim.f32{o}, p, ps), Con{Fg.El.w{_, Wo.Low(m, y)}, Con{Fg.El.w{6416, Wo.Low(n, x)}, st}}, h, l, ps, Nt.Wd.word{32n, F32.Flo.run(o, Sd.Word.resize(n, 32n, x), Sd.Word.resize(m, 32n, y))}, st)
      flo.gives(True{}, o, F32.Flo.run(o, Sd.Word.resize(n, 32n, x), Sd.Word.resize(m, 32n, y)), p, ps, Con{Fg.El.w{6416, Wo.Low(m, y)}, Con{Fg.El.w{6416, Wo.Low(n, x)}, st}}, st, h, l, r, k, {==})
    case True{} False{}: _ => Unit{}
    case False{} True{}: _ => Unit{}
    case False{} False{}: _ => Unit{}

def flo.one(b: Bool, +o: F32.Flo, +n: Nat, +x: Word(n), +eb: {Nat.is_eq(n, 32n) == b : Bool}, +k: {F32.Flo.is_two(o) == False{} : Bool}, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) ->
  Done(p, ps, Con{Fg.El.w{Rl.Hw(n), Wo.Low(n, x)}, st}, st, h, l, Nt.Op.prim{Nt.Prim.f32{o}}, Nt.Number.some(Nt.Flo.number(False{}, o, Nt.Float.if(b, Sd.Word.resize(n, 32n, x)), None{}))):
  match b:
    case True{}: _ =>
      %Equal.sym(U32, Rl.Hw(n), 6416, flo.hi(n, eb)) : Go.Good(p, Fin(Nt.Prim.f32{o}, p, ps), Con{Fg.El.w{_, Wo.Low(n, x)}, st}, h, l, ps, Nt.Wd.word{32n, F32.Flo.run(o, Sd.Word.resize(n, 32n, x), Sd.Word.resize(n, 32n, x))}, st)
      flo.gives(False{}, o, F32.Flo.run(o, Sd.Word.resize(n, 32n, x), Sd.Word.resize(n, 32n, x)), p, ps, Con{Fg.El.w{6416, Wo.Low(n, x)}, st}, st, h, l, r, k, {==})
    case False{}: _ => Unit{}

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
    case True{} Nt.Number.word{+n, +x} Nt.Number.word{+m, +y}: _ => _ => flo.two(Nat.is_eq(n, 32n), Nat.is_eq(m, 32n), o, n, x, m, y, {==}, {==}, k, p, ps, st, h, l, r)
    case True{} Nt.Number.word{+n, +x} Nt.Number.nat{+m}: _ => _ => flo.no(Nt.Number.some(Nt.Flo.number(True{}, o, Nt.Float.if(Nat.is_eq(n, 32n), Sd.Word.resize(n, 32n, x)), None{})), no.y(Nt.Float.if(Nat.is_eq(n, 32n), Sd.Word.resize(n, 32n, x)), o), o, Nt.Wd.word{n, x}, Nt.Wd.nat{m}, p, ps, st, h, l)
    case True{} Nt.Number.word{+n, +x} Nt.Number.u32{U32{+m}}: _ => _ => flo.no(Nt.Number.some(Nt.Flo.number(True{}, o, Nt.Float.if(Nat.is_eq(n, 32n), Sd.Word.resize(n, 32n, x)), None{})), no.y(Nt.Float.if(Nat.is_eq(n, 32n), Sd.Word.resize(n, 32n, x)), o), o, Nt.Wd.word{n, x}, Nt.Wd.u32{m}, p, ps, st, h, l)
    case True{} Nt.Number.nat{+n} Nt.Number.word{+m, +y}: _ => _ => flo.no(Nt.Number.some(Nt.Flo.number(True{}, o, None{}, Nt.Float.if(Nat.is_eq(m, 32n), Sd.Word.resize(m, 32n, y)))), no.x(Nt.Float.if(Nat.is_eq(m, 32n), Sd.Word.resize(m, 32n, y)), o), o, Nt.Wd.nat{n}, Nt.Wd.word{m, y}, p, ps, st, h, l)
    case True{} Nt.Number.u32{U32{+n}} Nt.Number.word{+m, +y}: _ => _ => flo.no(Nt.Number.some(Nt.Flo.number(True{}, o, None{}, Nt.Float.if(Nat.is_eq(m, 32n), Sd.Word.resize(m, 32n, y)))), no.x(Nt.Float.if(Nat.is_eq(m, 32n), Sd.Word.resize(m, 32n, y)), o), o, Nt.Wd.u32{n}, Nt.Wd.word{m, y}, p, ps, st, h, l)
    case True{} Nt.Number.nat{_} Nt.Number.nat{_}: _ => _ => _ => Unit{}
    case True{} Nt.Number.nat{_} Nt.Number.u32{_}: _ => _ => _ => Unit{}
    case True{} Nt.Number.u32{_} Nt.Number.nat{_}: _ => _ => _ => Unit{}
    case True{} Nt.Number.u32{_} Nt.Number.u32{_}: _ => _ => _ => Unit{}
    case False{} Nt.Number.word{+n, +x} _: _ => flo.one(Nat.is_eq(n, 32n), o, n, x, {==}, k, p, ps, st, h, l, r)
    case False{} Nt.Number.nat{_} _: _ => _ => Unit{}
    case False{} Nt.Number.u32{_} _: _ => _ => Unit{}

# what a number operation does for numbers of its shapes
def prim(q: Nt.Prim, a: Nt.Arg.Of(Nt.Prim.first(q)), b: Nt.Arg.Of(Nt.Prim.second(q)), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) ->
  Known(Nt.Prim.first(q), a, Pc.Pl.n(p), hx, lx, hx => lx => Known(Nt.Prim.second(q), b, Pc.Pl.n(p), hy, ly, hy => ly =>
    Done(p, ps, Se.Opnds(Nt.Prim.is_two(q), hy, ly, Prim.Mid(q, hx, lx), st), st, h, l, Nt.Op.prim{q}, Nt.Number.some(Nt.Prim.value(q, a, b))))):
  match q a b:
    case Nt.Prim.nat_add{} +a +b: +ox => +oy => _ => nat.res(Nt.Nat.fits(Nat.add(a, b)), Nat.add(a, b), p, Fin(Nt.Prim.nat_add{}, p, ps), Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{2064, U32.from_nat(a)}, st}}, h, l, ps, st, {==}, Pn.nat_add(p, ps, a, b, Cm.nat.fits(a, Pc.Pl.n(p), ox), Cm.nat.fits(b, Pc.Pl.n(p), oy), st, h, l, r))
    case Nt.Prim.nat_mul{} +a +b: +ox => +oy => _ => nat.res(Nt.Nat.fits(Nat.mul(a, b)), Nat.mul(a, b), p, Fin(Nt.Prim.nat_mul{}, p, ps), Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, st, {==}, Pn.nat_mul(p, ps, a, b, Cm.nat.fits(a, Pc.Pl.n(p), ox), Cm.nat.fits(b, Pc.Pl.n(p), oy), st, h, l, r))
    case Nt.Prim.nat_sub{} +a +b: +ox => +oy => _ => nat.fine(Nat.sub(a, b), p, Fin(Nt.Prim.nat_sub{}, p, ps), Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{2064, U32.from_nat(a)}, st}}, h, l, ps, st, sub.fits(a, b, Cm.nat.fits(a, Pc.Pl.n(p), ox)), Pn.nat_sub(p, ps, a, b, Cm.nat.fits(a, Pc.Pl.n(p), ox), Cm.nat.fits(b, Pc.Pl.n(p), oy), st, h, l, r))
    case Nt.Prim.nat_div{} +a +b: +ox => +oy => _ => nat.fine(Nat.div(a, b), p, Fin(Nt.Prim.nat_div{}, p, ps), Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, st, Lm.fits.back(Nat.div(a, b), Dv.div.fits(32n, a, b, Cm.nat.fits(a, Pc.Pl.n(p), ox))), Sv.div.of(p, ps, Em.Kind.nat(), 2064, a, b, Cm.nat.fits(a, Pc.Pl.n(p), ox), Cm.nat.fits(b, Pc.Pl.n(p), oy), st, h, l, r))
    case Nt.Prim.nat_mod{} +a +b: +ox => +oy => _ => nat.fine(Nat.mod(a, b), p, Fin(Nt.Prim.nat_mod{}, p, ps), Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, st, Lm.fits.back(Nat.mod(a, b), Dv.mod.fits(32n, a, b, Cm.nat.fits(a, Pc.Pl.n(p), ox))), Sv.rem.of(p, ps, Em.Kind.nat(), 2064, a, b, Cm.nat.fits(a, Pc.Pl.n(p), ox), Cm.nat.fits(b, Pc.Pl.n(p), oy), st, h, l, r))
    case Nt.Prim.nat_double{} +a _: +ox => _ => nat.res(Nt.Nat.fits(Nat.double(a)), Nat.double(a), p, Fin(Nt.Prim.nat_double{}, p, ps), Con{Fg.El.w{2064, U32.from_nat(a)}, st}, h, l, ps, st, {==}, Pn.nat_double(p, ps, a, Cm.nat.fits(a, Pc.Pl.n(p), ox), st, h, l, r))
    case Nt.Prim.nat_pred{} 0n _: _ => _ => Unit{}
    case Nt.Prim.nat_pred{} 1n+(+a) _: +ox => _ => nat.fine(a, p, Fin(Nt.Prim.nat_pred{}, p, ps), Con{Fg.El.w{2064, U32.from_nat(1n+a)}, st}, h, l, ps, st, Lm.fits.back(a, N.fits.pred(32n, a, Cm.nat.fits(1n+a, Pc.Pl.n(p), ox))), Pn.nat_pred(p, ps, a, Cm.nat.fits(1n+a, Pc.Pl.n(p), ox), st, h, l, r))
    case Nt.Prim.u32_add{} U32{+a} U32{+b}: _ => _ => _ => u32.res(U32.add(U32{a}, U32{b}), p, Fin(Nt.Prim.u32_add{}, p, ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.u{U32{a}}, st}}, h, l, ps, st, Pu.u32_add(p, ps, U32{a}, U32{b}, st, h, l, r))
    case Nt.Prim.u32_sub{} U32{+a} U32{+b}: _ => _ => _ => u32.res(U32.sub(U32{a}, U32{b}), p, Fin(Nt.Prim.u32_sub{}, p, ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.u{U32{a}}, st}}, h, l, ps, st, Pu.u32_sub(p, ps, U32{a}, U32{b}, st, h, l, r))
    case Nt.Prim.u32_mul{} U32{+a} U32{+b}: _ => _ => _ => u32.res(U32.mul(U32{a}, U32{b}), p, Fin(Nt.Prim.u32_mul{}, p, ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.u{U32{a}}, st}}, h, l, ps, st, Pu.u32_mul(p, ps, U32{a}, U32{b}, st, h, l, r))
    case Nt.Prim.u32_and{} U32{+a} U32{+b}: _ => _ => _ => u32.res(U32.and(U32{a}, U32{b}), p, Fin(Nt.Prim.u32_and{}, p, ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.w{2192, U32{a}}, st}}, h, l, ps, st, Pu.u32_and(p, ps, U32{a}, U32{b}, st, h, l, r))
    case Nt.Prim.u32_or{} U32{+a} U32{+b}: _ => _ => _ => u32.res(U32.or(U32{a}, U32{b}), p, Fin(Nt.Prim.u32_or{}, p, ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.w{2192, U32{a}}, st}}, h, l, ps, st, Pu.u32_or(p, ps, U32{a}, U32{b}, st, h, l, r))
    case Nt.Prim.u32_xor{} U32{+a} U32{+b}: _ => _ => _ => u32.res(U32.xor(U32{a}, U32{b}), p, Fin(Nt.Prim.u32_xor{}, p, ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.w{2192, U32{a}}, st}}, h, l, ps, st, Pu.u32_xor(p, ps, U32{a}, U32{b}, st, h, l, r))
    case Nt.Prim.u32_div{} U32{+a} U32{+b}: _ => _ => _ => u32.res(U32.div(U32{a}, U32{b}), p, Fin(Nt.Prim.u32_div{}, p, ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.w{0, U32{a}}, st}}, h, l, ps, st, Sv.u32_div(p, ps, U32{a}, U32{b}, st, h, l, r))
    case Nt.Prim.u32_mod{} U32{+a} U32{+b}: _ => _ => _ => u32.res(U32.mod(U32{a}, U32{b}), p, Fin(Nt.Prim.u32_mod{}, p, ps), Con{Fg.El.w{2192, U32{b}}, Con{Fg.El.w{0, U32{a}}, st}}, h, l, ps, st, Sv.u32_mod(p, ps, U32{a}, U32{b}, st, h, l, r))
    case Nt.Prim.u32_not{} U32{+a} _: _ => _ => u32.res(U32.not(U32{a}), p, Fin(Nt.Prim.u32_not{}, p, ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, st, Pu.u32_not(p, ps, U32{a}, st, h, l, r))
    case Nt.Prim.u32_inc{} U32{+a} _: _ => _ => u32.res(U32.inc(U32{a}), p, Fin(Nt.Prim.u32_inc{}, p, ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, st, Pu.u32_inc(p, ps, U32{a}, st, h, l, r))
    case Nt.Prim.u32_shl{} U32{+a} _: _ => _ => u32.res(U32.shl(U32{a}), p, Fin(Nt.Prim.u32_shl{}, p, ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, st, Pu.u32_shl(p, ps, U32{a}, st, h, l, r))
    case Nt.Prim.u32_shr{} U32{+a} _: _ => _ => u32.res(U32.shr(U32{a}), p, Fin(Nt.Prim.u32_shr{}, p, ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, st, Pu.u32_shr(p, ps, U32{a}, st, h, l, r))
    case Nt.Prim.u32_shln{} U32{+a} +b: _ => +oy => _ => u32.res(U32.shln(U32{a}, b), p, Fin(Nt.Prim.u32_shln{}, p, ps), Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{0, U32{a}}, st}}, h, l, ps, st, Pu.u32_shln(p, ps, U32{a}, b, Cm.nat.fits(b, Pc.Pl.n(p), oy), st, h, l, r))
    case Nt.Prim.u32_shrn{} U32{+a} +b: _ => +oy => _ => u32.res(U32.shrn(U32{a}, b), p, Fin(Nt.Prim.u32_shrn{}, p, ps), Con{Fg.El.w{2064, U32.from_nat(b)}, Con{Fg.El.w{0, U32{a}}, st}}, h, l, ps, st, Pu.u32_shrn(p, ps, U32{a}, b, Cm.nat.fits(b, Pc.Pl.n(p), oy), st, h, l, r))
    case Nt.Prim.u32_from_nat{} +a _: _ => _ => u32.res(U32.from_nat(a), p, Fin(Nt.Prim.u32_from_nat{}, p, ps), Con{Fg.El.w{2064, U32.from_nat(a)}, st}, h, l, ps, st, Pu.u32_from_nat(p, ps, U32.from_nat(a), st, h, l, r))
    case Nt.Prim.u32_to_nat{} U32{+a} _: _ => _ => nat.fine(U32.to_nat(U32{a}), p, Fin(Nt.Prim.u32_to_nat{}, p, ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, st, Lm.fits.u32(U32{a}),
      (%Equal.sym(U32, U32.from_nat(U32.to_nat(U32{a})), U32{a}, U321.back(U32{a})) : Op.Gives(p, Fin(Nt.Prim.u32_to_nat{}, p, ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, 2064, _, st); Pu.u32_to_nat(p, ps, U32{a}, st, h, l, r)))
    case Nt.Prim.u32_count{+c} U32{+a} _: _ => _ => nat.fine(Nt.Count.get(c, U32{a}), p, Fin(Nt.Prim.u32_count{c}, p, ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, st, Ct.fits(c, U32{a}), Pu.u32_count(c, p, ps, U32{a}, st, h, l, r))
    case Nt.Prim.u32_fit{+m} U32{+a} _: _ => number.if(Nat.is_le(m, 32n), Nt.Number.word{m, Sd.Word.resize(32n, m, a)}, p, ps, Con{Fg.El.w{2192, U32{a}}, st}, st, h, l, Nt.Op.prim{Nt.Prim.u32_fit{m}}, _ => +f => ((f, Unit{}), Pu.u32_fit(p, ps, a, m, st, h, l, r)))
    case Nt.Prim.u32_word{} U32{+a} _: _ => +f => ((f, Unit{}), (%same32(a) : Op.Gives(p, Fin(Nt.Prim.u32_word{}, p, ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, 6416, _, st); Pu.u32_word(p, ps, U32{a}, st, h, l, r)))
    case Nt.Prim.word_u32{+m} Nt.Bits{+c, +x} _: +ox => number.if(Nat.is_eq(m, c), Nt.Number.u32{U32{Sd.Word.resize(c, 32n, x)}}, p, ps, Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x)}, st}, st, h, l, Nt.Op.prim{Nt.Prim.word_u32{m}}, +e => +f =>
      %Equal.sym(Nat, m, c, K.eq.nat(m, c, e)) : Go.Good(p, Fin(Nt.Prim.word_u32{_}, p, ps), Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x)}, st}, h, l, ps, Nt.Number.wd(Nt.Number.u32{U32{Sd.Word.resize(c, 32n, x)}}), st)
      (({==}, Unit{}), Pu.word_u32(p, ps, Wo.Low(c, x), c, few(c, x, Pc.Pl.n(p), ox), st, h, l, r)))
    case Nt.Prim.word_nat{+m} Nt.Bits{+c, +x} _: +ox => number.if(Nat.is_eq(m, c), Nt.Number.nat{Word.to_nat(c, x)}, p, ps, Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x)}, st}, st, h, l, Nt.Op.prim{Nt.Prim.word_nat{m}}, +e => +f =>
      %Equal.sym(Nat, m, c, K.eq.nat(m, c, e)) : Go.Good(p, Fin(Nt.Prim.word_nat{_}, p, ps), Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x)}, st}, h, l, ps, Nt.Number.wd(Nt.Number.nat{Word.to_nat(c, x)}), st)
      nat.fine(N.to(c, x), p, Fin(Nt.Prim.word_nat{c}, p, ps), Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x)}, st}, h, l, ps, st, Lm.fits.back(N.to(c, x), Wo.fits(c, x, few(c, x, Pc.Pl.n(p), ox))),
        (%Wo.low(c, x, few(c, x, Pc.Pl.n(p), ox)) : Op.Gives(p, Fin(Nt.Prim.word_nat{c}, p, ps), Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x)}, st}, h, l, ps, 2064, _, st); Pu.word_nat(p, ps, Wo.Low(c, x), c, few(c, x, Pc.Pl.n(p), ox), st, h, l, r))))
    case Nt.Prim.word_tail{_} Nt.Bits{0n, _} _: _ => _ => Unit{}
    case Nt.Prim.word_tail{+m} Nt.Bits{1n+(+c), WCon{+d, +x}} _: +ox => number.if(Nat.is_eq(m, c), Nt.Number.word{c, x}, p, ps, Con{Fg.El.w{Rl.Hw(1n+c), Wo.Low(1n+c, WCon{d, x})}, st}, st, h, l, Nt.Op.prim{Nt.Prim.word_tail{m}}, +e => +f =>
      %Equal.sym(Nat, m, c, K.eq.nat(m, c, e)) : Go.Good(p, Fin(Nt.Prim.word_tail{_}, p, ps), Con{Fg.El.w{Rl.Hw(1n+c), Wo.Low(1n+c, WCon{d, x})}, st}, h, l, ps, Nt.Number.wd(Nt.Number.word{c, x}), st)
      ((f, Unit{}), (%Pu.tail.low(d, c, x, K.le.lt(c, 32n, few(1n+c, WCon{d, x}, Pc.Pl.n(p), ox))) : Op.Gives(p, Fin(Nt.Prim.word_tail{c}, p, ps), Con{Fg.El.w{Rl.Hw(1n+c), Wo.Low(1n+c, WCon{d, x})}, st}, h, l, ps, Rl.Hw(c), _, st); Pu.word_tail(p, ps, Rl.Hw(1n+c), Wo.Low(1n+c, WCon{d, x}), c, st, h, l, r))))
    case Nt.Prim.f32{+o} +a b: flo(F32.Flo.is_two(o), o, a, b, {==}, hx, lx, hy, ly, p, ps, st, h, l, r)

# Any operation
# -------------

def operand(b: Bool, -n: Nu.Nums, -w: Nt.Wd, -hx: U32, -lx: U32, r: Re.Is(n, w, hx, lx)) -> Se.Second(b, n, w, hx, lx):
  match b:
    case True{}: r
    case False{}: Unit{}

def done.of(-m: Maybe<&2, Nt.Wd>, -m2: Maybe<&2, Nt.Wd>, +p: Pc.Pl, +ps: Pc.Is(), -su: Pc.Els(), -st: Pc.Els(), -h: U32, -l: U32, +o: Nt.Op, e: {m == m2 : Maybe<&2, Nt.Wd>}, d: Done(p, ps, su, st, h, l, o, m)) -> Done(p, ps, su, st, h, l, o, m2):
  %e : Done(p, ps, su, st, h, l, o, _)
  d

def done(-m: Maybe<&2, Nt.Wd>, -w: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), -su: Pc.Els(), -st: Pc.Els(), -h: U32, -l: U32, +o: Nt.Op, e: {m == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, d: Done(p, ps, su, st, h, l, o, m)) -> Go.Good(p, Em.Op.fin(o, Pc.Pl.t(p), ps), su, h, l, ps, w, st):
  done.of(m, Some{w}, p, ps, su, st, h, l, o, e, d)(f)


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

def arm(+o: Nt.Op, +a: Nt.Arg.Of(Nt.Op.first(o)), +b: Nt.Arg.Of(Nt.Op.second(o)), +x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, -st: Pc.Els(), -h: U32, -l: U32,
  rx: Re.Is(Pc.Pl.n(p), Nt.Arg.wd(Nt.Op.first(o), a, x), hx, lx), ry: Se.Second(Nt.Op.is_two(o), Pc.Pl.n(p), Nt.Arg.wd(Nt.Op.second(o), b, y), hy, ly), k: Arm(o, a, b, p, ps, x, hx, lx, hy, ly, st, h, l)) ->
  Done(p, ps, Se.Opnds(Nt.Op.is_two(o), hy, ly, Mid(o, Nt.Arg.wd(Nt.Op.first(o), a, x), hx, lx), st), st, h, l, o, Nt.Op.value(o, a, b)):
  known(Nt.Op.second(o), b, y, Pc.Pl.n(p), hy, ly, hy => ly => Done(p, ps, Se.Opnds(Nt.Op.is_two(o), hy, ly, Mid(o, Nt.Arg.wd(Nt.Op.first(o), a, x), hx, lx), st), st, h, l, o, Nt.Op.value(o, a, b)), ry,
    known(Nt.Op.first(o), a, x, Pc.Pl.n(p), hx, lx, hx => lx => Known(Nt.Op.second(o), b, Pc.Pl.n(p), hy, ly, hy => ly => Done(p, ps, Se.Opnds(Nt.Op.is_two(o), hy, ly, Mid(o, Nt.Arg.wd(Nt.Op.first(o), a, x), hx, lx), st), st, h, l, o, Nt.Op.value(o, a, b))), operand(Nt.Arg.is_word(Nt.Op.first(o)), Pc.Pl.n(p), Nt.Arg.wd(Nt.Op.first(o), a, x), hx, lx, rx), k))

# The code of o leaves the word that Native gives for x and y, when it does so for the operands of its shapes
def op(+o: Nt.Op, +x: Nt.Wd, +y: Nt.Wd, +w: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, -st: Pc.Els(), -h: U32, -l: U32,
  rx: Re.Is(Pc.Pl.n(p), x, hx, lx), ry: Se.Second(Nt.Op.is_two(o), Pc.Pl.n(p), y, hy, ly), e: {Nt.Op.calc(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>},
  k: @+a: Nt.Arg.Of(Nt.Op.first(o)) -> @+b: Nt.Arg.Of(Nt.Op.second(o)) -> Arm(o, a, b, p, ps, x, hx, lx, hy, ly, st, h, l)) ->
  Go.Good(p, Em.Op.fin(o, Pc.Pl.t(p), ps), Se.Opnds(Nt.Op.is_two(o), hy, ly, Mid(o, x, hx, lx), st), h, l, ps, w, st):
  Nc.calc(o, x, y, w, u => v => Re.Is(Pc.Pl.n(p), u, hx, lx) -> Se.Second(Nt.Op.is_two(o), Pc.Pl.n(p), v, hy, ly) -> Go.Good(p, Em.Op.fin(o, Pc.Pl.t(p), ps), Se.Opnds(Nt.Op.is_two(o), hy, ly, Mid(o, u, hx, lx), st), h, l, ps, w, st), e,
    +a => +b => +ev => ra => rb =>
      done(Nt.Op.value(o, a, b), w, p, ps, Se.Opnds(Nt.Op.is_two(o), hy, ly, Mid(o, Nt.Arg.wd(Nt.Op.first(o), a, x), hx, lx), st), st, h, l, o, ev, f, arm(o, a, b, x, y, p, ps, hx, lx, hy, ly, st, h, l, ra, rb, k(a, b))))(rx)(ry)
