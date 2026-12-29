# Link: operations on floats
# ==========================
#
# When Native gives a result, the code leaves its word (Go.Good).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/f32.bend as F32
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../Model/shared/shared/syntax.bend as Sx
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./rels.bend as Rl
import ./sim_op.bend as Op
import ./sim_op3.bend as Wo
import ./sim_tests.bend as Se
import ./good.bend as Go
import ./ops_u32.bend as Ou

# The words
# ---------

def Float(w: Nt.Wd) -> Maybe<&2, Word(32n)>:
  Maybe.bind(&2, Nt.Number, Word(32n), Nt.Wd.number(w), x => Nt.Number.float(x))

def float.if(b: Bool, +n: Nat, +w: Word(n), +a: Word(32n), h: {Nat.is_eq(n, 32n) == b : Bool}, e: {Nt.Float.if(b, Sd.Word.resize(n, 32n, w)) == Some{a} : Maybe<&2, Word(32n)>}) -> {Nt.Wd.word{n, w} == Nt.Wd.word{32n, a} : Nt.Wd}:
  match b:
    case True{}:
      %K.some.inj(Word(32n), Sd.Word.resize(n, 32n, w), a, e) : {Nt.Wd.word{n, w} == Nt.Wd.word{32n, _} : Nt.Wd}
      %K.eq.nat(n, 32n, h) : {Nt.Wd.word{n, w} == Nt.Wd.word{_, Sd.Word.resize(n, _, w)} : Nt.Wd}
      %Equal.sym(Word(n), Sd.Word.resize(n, n, w), w, Ou.whole(n, w)) : {Nt.Wd.word{n, w} == Nt.Wd.word{n, _} : Nt.Wd}
      {==}
    case False{}:
      K.none.some(Word(32n), {Nt.Wd.word{n, w} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)

def float(w: Nt.Wd, +a: Word(32n), e: {Float(w) == Some{a} : Maybe<&2, Word(32n)>}) -> {w == Nt.Wd.word{32n, a} : Nt.Wd}:
  match w:
    case Nt.Wd.word{+n, +x}:
      float.if(Nat.is_eq(n, 32n), n, x, a, {==}, e)
    case Nt.Wd.ptr{+p, +q, +r, +uw1121}:
      K.none.some(Word(32n), {Nt.Wd.ptr{p, q, r, uw1121} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)
    case Nt.Wd.ctor{+p}:
      K.none.some(Word(32n), {Nt.Wd.ctor{p} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)
    case Nt.Wd.odd{+p}:
      K.none.some(Word(32n), {Nt.Wd.odd{p} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)
    case Nt.Wd.lab{+p}:
      K.none.some(Word(32n), {Nt.Wd.lab{p} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)
    case Nt.Wd.rfl{}:
      K.none.some(Word(32n), {Nt.Wd.rfl{} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)
    case Nt.Wd.opq{}:
      K.none.some(Word(32n), {Nt.Wd.opq{} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)
    case Nt.Wd.nil{}:
      K.none.some(Word(32n), {Nt.Wd.nil{} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)
    case Nt.Wd.nat{+p}:
      K.none.some(Word(32n), {Nt.Wd.nat{p} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)
    case Nt.Wd.u32{+p}:
      K.none.some(Word(32n), {Nt.Wd.u32{p} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)
    case Nt.Wd.fun{+p}:
      K.none.some(Word(32n), {Nt.Wd.fun{p} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)
    case Nt.Wd.exp{+p}:
      K.none.some(Word(32n), {Nt.Wd.exp{p} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)
    case Nt.Wd.none{}:
      K.none.some(Word(32n), {Nt.Wd.none{} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)
    case Nt.Wd.hdr{+p, +q}:
      K.none.some(Word(32n), {Nt.Wd.hdr{p, q} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)
    case Nt.Wd.fwd{+p}:
      K.none.some(Word(32n), {Nt.Wd.fwd{p} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)
    case Nt.Wd.adr{+p}:
      K.none.some(Word(32n), {Nt.Wd.adr{p} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)
    case Nt.Wd.num{+p}:
      K.none.some(Word(32n), {Nt.Wd.num{p} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)
    case Nt.Wd.arr{+p, +q, +r, +uw1122}:
      K.none.some(Word(32n), {Nt.Wd.arr{p, q, r, uw1122} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)
    case Nt.Wd.flat{+p, +q}:
      K.none.some(Word(32n), {Nt.Wd.flat{p, q} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)
    case Nt.Wd.slot{+p, +q}:
      K.none.some(Word(32n), {Nt.Wd.slot{p, q} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)
    case Nt.Wd.raw{+p}:
      K.none.some(Word(32n), {Nt.Wd.raw{p} == Nt.Wd.word{32n, a} : Nt.Wd}, a, e)

# what the operation takes and gives
def Reads(two: Bool, -o: F32.Flo, -x: Nt.Wd, -y: Nt.Wd, -w: Nt.Wd) -> Data:
  match two:
    case True{}:
      Sigma<&2, &2, Word(32n), a => Sigma<&2, &2, Word(32n), b => K.P2({x == Nt.Wd.word{32n, a} : Nt.Wd}, K.P2({y == Nt.Wd.word{32n, b} : Nt.Wd}, {Some{Nt.Wd.word{32n, F32.Flo.run(o, a, b)}} == Some{w} : Maybe<&2, Nt.Wd>}))>>
    case False{}:
      Sigma<&2, &2, Word(32n), a => K.P2({x == Nt.Wd.word{32n, a} : Nt.Wd}, {Some{Nt.Wd.word{32n, F32.Flo.run(o, a, a)}} == Some{w} : Maybe<&2, Nt.Wd>})>

def As(m: Maybe<&2, Nt.Number>) -> Maybe<&2, Nt.Wd>:
  Maybe.map(&2, Nt.Number, Nt.Wd, r => Nt.Number.wd(r), m)

def reads.two(fx: Maybe<&2, Word(32n)>, fy: Maybe<&2, Word(32n)>, +o: F32.Flo, +x: Nt.Wd, +y: Nt.Wd, +w: Nt.Wd, hx: {Float(x) == fx : Maybe<&2, Word(32n)>}, hy: {Float(y) == fy : Maybe<&2, Word(32n)>}, e: {As(Nt.Flo.number(True{}, o, fx, fy)) == Some{w} : Maybe<&2, Nt.Wd>}) -> Reads(True{}, o, x, y, w):
  match fx fy:
    case Some{+a} Some{+b}:
      (a, (b, (float(x, a, hx), (float(y, b, hy), e))))
    case Some{+a} None{}:
      K.none.some(Nt.Wd, Reads(True{}, o, x, y, w), w, e)
    case None{} Some{+b}:
      K.none.some(Nt.Wd, Reads(True{}, o, x, y, w), w, e)
    case None{} None{}:
      K.none.some(Nt.Wd, Reads(True{}, o, x, y, w), w, e)

def reads.one(fx: Maybe<&2, Word(32n)>, +o: F32.Flo, +x: Nt.Wd, +y: Nt.Wd, +w: Nt.Wd, hx: {Float(x) == fx : Maybe<&2, Word(32n)>}, e: {As(Nt.Flo.number(False{}, o, fx, fx)) == Some{w} : Maybe<&2, Nt.Wd>}) -> Reads(False{}, o, x, y, w):
  match fx:
    case Some{+a}:
      (a, (float(x, a, hx), e))
    case None{}:
      K.none.some(Nt.Wd, Reads(False{}, o, x, y, w), w, e)

def reads.num(two: Bool, nx: Maybe<&2, Nt.Number>, ny: Maybe<&2, Nt.Number>, +o: F32.Flo, +x: Nt.Wd, +y: Nt.Wd, +w: Nt.Wd, hx: {Nt.Wd.number(x) == nx : Maybe<&2, Nt.Number>}, hy: {Nt.Wd.number(y) == ny : Maybe<&2, Nt.Number>},
  e: {Maybe.bind(&2, Nt.Number, Nt.Wd, nx, +a => Maybe.bind(&2, Nt.Number, Nt.Wd, Nt.Number.second(two, a, ny), b => As(Nt.Flo.number(two, o, Nt.Number.float(a), Nt.Number.float(b))))) == Some{w} : Maybe<&2, Nt.Wd>}) -> Reads(two, o, x, y, w):
  match two nx ny:
    case True{} Some{+a} Some{+b}:
      reads.two(Nt.Number.float(a), Nt.Number.float(b), o, x, y, w, Equal.cong(Maybe<&2, Nt.Number>, Maybe<&2, Word(32n)>, m => Maybe.bind(&2, Nt.Number, Word(32n), m, r => Nt.Number.float(r)), Nt.Wd.number(x), Some{a}, hx),
        Equal.cong(Maybe<&2, Nt.Number>, Maybe<&2, Word(32n)>, m => Maybe.bind(&2, Nt.Number, Word(32n), m, r => Nt.Number.float(r)), Nt.Wd.number(y), Some{b}, hy), e)
    case True{} Some{+a} None{}:
      K.none.some(Nt.Wd, Reads(True{}, o, x, y, w), w, e)
    case True{} None{} _:
      K.none.some(Nt.Wd, Reads(True{}, o, x, y, w), w, e)
    case False{} Some{+a} +q:
      reads.one(Nt.Number.float(a), o, x, y, w, Equal.cong(Maybe<&2, Nt.Number>, Maybe<&2, Word(32n)>, m => Maybe.bind(&2, Nt.Number, Word(32n), m, r => Nt.Number.float(r)), Nt.Wd.number(x), Some{a}, hx), e)
    case False{} None{} _:
      K.none.some(Nt.Wd, Reads(False{}, o, x, y, w), w, e)

def reads(+o: F32.Flo, +x: Nt.Wd, +y: Nt.Wd, +w: Nt.Wd, e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.f32{o}}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> Reads(F32.Flo.is_two(o), o, x, y, w):
  reads.num(F32.Flo.is_two(o), Nt.Wd.number(x), Nt.Wd.number(y), o, x, y, w, {==}, {==}, e)

# The code
# --------

def Fin(+o: F32.Flo, +p: Pc.Pl, +ps: Pc.Is()) -> Pc.Is():
  Em.Op.fin(Nt.Op.prim{Nt.Prim.f32{o}}, Pc.Pl.t(p), ps)

def Frs(o: F32.Flo) -> List<&2, Fg.Fr>:
  [Fg.Fr.flo{o}, Fg.Fr.as{C.As.i64{6416, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}]

# the word of a result
def ends(two: Bool, +o: F32.Flo, +c: Word(32n), su: Pc.Els(), -st: Pc.Els(), h: {F32.Flo.is_two(o) == two : Bool}, e: {Fg.Flo.exec(two, o, su) == Some{Fg.Mc{Con{Fg.El.w{0, U32{c}}, st}, 0, U32{c}}} : Maybe<&2, Fg.Mc>}, -h1: U32, -l1: U32) ->
  {Fg.Fr.exec(Frs(o), su, h1, l1) == Some{Fg.Mc{Con{Fg.El.w{U32.or(0, 6416), U32.or(U32{c}, 0)}, st}, 0, U32{c}}} : Maybe<&2, Fg.Mc>}:
  %Equal.sym(Bool, F32.Flo.is_two(o), two, h) : {Fg.Then.mc(Fg.Flo.exec(_, o, su), st1 => h2 => l2 => Fg.Fr.exec([Fg.Fr.as{C.As.i64{6416, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], st1, h2, l2)) == Some{Fg.Mc{Con{Fg.El.w{U32.or(0, 6416), U32.or(U32{c}, 0)}, st}, 0, U32{c}}} : Maybe<&2, Fg.Mc>}
  %Equal.sym(Maybe<&2, Fg.Mc>, Fg.Flo.exec(two, o, su), Some{Fg.Mc{Con{Fg.El.w{0, U32{c}}, st}, 0, U32{c}}}, e) : {Fg.Then.mc(_, st1 => h2 => l2 => Fg.Fr.exec([Fg.Fr.as{C.As.i64{6416, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], st1, h2, l2)) == Some{Fg.Mc{Con{Fg.El.w{U32.or(0, 6416), U32.or(U32{c}, 0)}, st}, 0, U32{c}}} : Maybe<&2, Fg.Mc>}
  {==}

def gives(two: Bool, +o: F32.Flo, +c: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +su: Pc.Els(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), k: {F32.Flo.is_two(o) == two : Bool}, e: {Fg.Flo.exec(two, o, su) == Some{Fg.Mc{Con{Fg.El.w{0, U32{c}}, st}, 0, U32{c}}} : Maybe<&2, Fg.Mc>}) ->
  Go.Good(p, Fin(o, p, ps), su, h, l, ps, Nt.Wd.word{32n, c}, st):
  Go.with(p, Fin(o, p, ps), su, h, l, ps, st, Nt.Wd.word{32n, c}, 6416, U32{c}, ({==}, Unit{}), {==}, Equal.cong(Word(32n), U32, x => U32{x}, c, Sd.Word.resize(32n, 32n, c), Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, c), c, Ou.whole(32n, c))),
    Op.as(p, Fin(o, p, ps), su, h, l, ps, st, U32.or(0, 6416), U32.or(U32{c}, 0), 6416, U32{c}, {==}, H.u32.or.zero(U32{c}),
      Pc.frag(p, Fin(o, p, ps), ps, Frs(o), su, h, l, Con{Fg.El.w{U32.or(0, 6416), U32.or(U32{c}, 0)}, st}, 0, U32{c}, r, {==}, ends(two, o, c, su, st, k, e, h, l))))

# the halves of a float
def halves.of(-n: Nu.Nums, +a: Word(32n), -hx: U32, -lx: U32, r: Re.Is(n, Nt.Wd.word{32n, a}, hx, lx)) -> K.P2({hx == 6416 : U32}, {lx == U32{a} : U32}):
  (_, q) = r
  (q1, q2) = q
  (q1, Equal.trans(U32, lx, U32{Sd.Word.resize(32n, 32n, a)}, U32{a}, q2, Equal.cong(Word(32n), U32, x => U32{x}, Sd.Word.resize(32n, 32n, a), a, Ou.whole(32n, a))))

def halves(-n: Nu.Nums, -x: Nt.Wd, +a: Word(32n), -hx: U32, -lx: U32, e: {x == Nt.Wd.word{32n, a} : Nt.Wd}, r: Re.Is(n, x, hx, lx)) -> K.P2({hx == 6416 : U32}, {lx == U32{a} : U32}):
  halves.of(n, a, hx, lx, (%e : Re.Is(n, _, hx, lx); r : Re.Is(n, Nt.Wd.word{32n, a}, hx, lx)))

def fin(two: Bool, +o: F32.Flo, +x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), k: {F32.Flo.is_two(o) == two : Bool},
  ry: Se.Second(two, Pc.Pl.n(p), y, hy, ly), d: Reads(two, o, x, y, w)) -> Go.Good(p, Fin(o, p, ps), Se.Opnds(two, hy, ly, Fg.El.w{hx, lx}, st), h, l, ps, w, st):
  match two:
    case True{}:
      (+a, d1) = d
      (+b, d2) = d1
      (ex, d3) = d2
      (ey, e) = d3
      +c = F32.Flo.run(o, a, b)
      Go.of(p, Fin(o, p, ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, Nt.Wd.word{32n, c}, w, e,
        Go.one(u => v => Go.Good(p, Fin(o, p, ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{u, v}, st}}, h, l, ps, Nt.Wd.word{32n, c}, st), hx, lx, 6416, U32{a}, halves(Pc.Pl.n(p), x, a, hx, lx, ex, rx),
          Go.one(u => v => Go.Good(p, Fin(o, p, ps), Con{Fg.El.w{u, v}, Con{Fg.El.w{6416, U32{a}}, st}}, h, l, ps, Nt.Wd.word{32n, c}, st), hy, ly, 6416, U32{b}, halves(Pc.Pl.n(p), y, b, hy, ly, ey, ry),
            gives(True{}, o, c, p, ps, Con{Fg.El.w{6416, U32{b}}, Con{Fg.El.w{6416, U32{a}}, st}}, st, h, l, r, k, {==}))))
    case False{}:
      (+a, d1) = d
      (ex, e) = d1
      +c = F32.Flo.run(o, a, a)
      Go.of(p, Fin(o, p, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.word{32n, c}, w, e,
        Go.one(u => v => Go.Good(p, Fin(o, p, ps), Con{Fg.El.w{u, v}, st}, h, l, ps, Nt.Wd.word{32n, c}, st), hx, lx, 6416, U32{a}, halves(Pc.Pl.n(p), x, a, hx, lx, ex, rx),
          gives(False{}, o, c, p, ps, Con{Fg.El.w{6416, U32{a}}, st}, st, h, l, r, k, {==})))
