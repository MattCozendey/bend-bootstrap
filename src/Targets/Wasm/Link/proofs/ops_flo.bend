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
import ./ops_view.bend as Vw
import ../../../../Shared/proofs/nums.bend as Nms

# The words
# ---------

def Float(w: Nt.Wd) -> Maybe<&2, Word(Nms.n32())>:
  Maybe.bind(&2, Nt.Number, Word(Nms.n32()), Nt.Wd.number(w), x => Nt.Number.float(x))

def float.if(b: Bool, +n: Nat, +w: Word(n), +a: Word(Nms.n32()), h: {Nat.is_eq(n, Nms.n32()) == b : Bool}, e: {Nt.Float.if(b, Sd.Word.resize(n, Nms.n32(), w)) == Some{a} : Maybe<&2, Word(Nms.n32())>}) -> {Nt.Wd.word{n, w} == Nt.Wd.word{Nms.n32(), a} : Nt.Wd}:
  match b:
    case True{}:
      %K.some.inj(Word(Nms.n32()), Sd.Word.resize(n, Nms.n32(), w), a, e) : {Nt.Wd.word{n, w} == Nt.Wd.word{Nms.n32(), _} : Nt.Wd}
      %K.eq.nat(n, Nms.n32(), h) : {Nt.Wd.word{n, w} == Nt.Wd.word{_, Sd.Word.resize(n, _, w)} : Nt.Wd}
      %Equal.sym(Word(n), Sd.Word.resize(n, n, w), w, Ou.whole(n, w)) : {Nt.Wd.word{n, w} == Nt.Wd.word{n, _} : Nt.Wd}
      {==}
    case False{}:
      K.none.some(Word(Nms.n32()), {Nt.Wd.word{n, w} == Nt.Wd.word{Nms.n32(), a} : Nt.Wd}, a, e)

def float(w: Nt.Wd, +a: Word(Nms.n32()), e: {Float(w) == Some{a} : Maybe<&2, Word(Nms.n32())>}) -> {w == Nt.Wd.word{Nms.n32(), a} : Nt.Wd}:
  Vw.at(8n, Word(Nms.n32()), w, v => Float(v), a, v => {v == Nt.Wd.word{Nms.n32(), a} : Nt.Wd}, e, {==}, +n => +x => +e0 => float.if(Nat.is_eq(n, Nms.n32()), n, x, a, {==}, e0))

# what the operation takes and gives
def Reads(two: Bool, -o: F32.Flo, -x: Nt.Wd, -y: Nt.Wd, -w: Nt.Wd) -> Data:
  match two:
    case True{}:
      Sigma<&2, &2, Word(Nms.n32()), a => Sigma<&2, &2, Word(Nms.n32()), b => K.P2({x == Nt.Wd.word{Nms.n32(), a} : Nt.Wd}, K.P2({y == Nt.Wd.word{Nms.n32(), b} : Nt.Wd}, {Some{Nt.Wd.word{Nms.n32(), F32.Flo.run(o, a, b)}} == Some{w} : Maybe<&2, Nt.Wd>}))>>
    case False{}:
      Sigma<&2, &2, Word(Nms.n32()), a => K.P2({x == Nt.Wd.word{Nms.n32(), a} : Nt.Wd}, {Some{Nt.Wd.word{Nms.n32(), F32.Flo.run(o, a, a)}} == Some{w} : Maybe<&2, Nt.Wd>})>

def As(m: Maybe<&2, Nt.Number>) -> Maybe<&2, Nt.Wd>:
  Maybe.map(&2, Nt.Number, Nt.Wd, r => Nt.Number.wd(r), m)

def reads.two(fx: Maybe<&2, Word(Nms.n32())>, fy: Maybe<&2, Word(Nms.n32())>, +o: F32.Flo, +x: Nt.Wd, +y: Nt.Wd, +w: Nt.Wd, hx: {Float(x) == fx : Maybe<&2, Word(Nms.n32())>}, hy: {Float(y) == fy : Maybe<&2, Word(Nms.n32())>}, e: {As(Nt.Flo.number(True{}, o, fx, fy)) == Some{w} : Maybe<&2, Nt.Wd>}) -> Reads(True{}, o, x, y, w):
  match fx fy:
    case Some{+a} Some{+b}:
      (a, (b, (float(x, a, hx), (float(y, b, hy), e))))
    case Some{+a} None{}:
      K.none.some(Nt.Wd, Reads(True{}, o, x, y, w), w, e)
    case None{} Some{+b}:
      K.none.some(Nt.Wd, Reads(True{}, o, x, y, w), w, e)
    case None{} None{}:
      K.none.some(Nt.Wd, Reads(True{}, o, x, y, w), w, e)

def reads.one(fx: Maybe<&2, Word(Nms.n32())>, +o: F32.Flo, +x: Nt.Wd, +y: Nt.Wd, +w: Nt.Wd, hx: {Float(x) == fx : Maybe<&2, Word(Nms.n32())>}, e: {As(Nt.Flo.number(False{}, o, fx, fx)) == Some{w} : Maybe<&2, Nt.Wd>}) -> Reads(False{}, o, x, y, w):
  match fx:
    case Some{+a}:
      (a, (float(x, a, hx), e))
    case None{}:
      K.none.some(Nt.Wd, Reads(False{}, o, x, y, w), w, e)

def reads.num(two: Bool, nx: Maybe<&2, Nt.Number>, ny: Maybe<&2, Nt.Number>, +o: F32.Flo, +x: Nt.Wd, +y: Nt.Wd, +w: Nt.Wd, hx: {Nt.Wd.number(x) == nx : Maybe<&2, Nt.Number>}, hy: {Nt.Wd.number(y) == ny : Maybe<&2, Nt.Number>},
  e: {Maybe.bind(&2, Nt.Number, Nt.Wd, nx, +a => Maybe.bind(&2, Nt.Number, Nt.Wd, Nt.Number.second(two, a, ny), b => As(Nt.Flo.number(two, o, Nt.Number.float(a), Nt.Number.float(b))))) == Some{w} : Maybe<&2, Nt.Wd>}) -> Reads(two, o, x, y, w):
  match two nx ny:
    case True{} Some{+a} Some{+b}:
      reads.two(Nt.Number.float(a), Nt.Number.float(b), o, x, y, w, Equal.cong(Maybe<&2, Nt.Number>, Maybe<&2, Word(Nms.n32())>, m => Maybe.bind(&2, Nt.Number, Word(Nms.n32()), m, r => Nt.Number.float(r)), Nt.Wd.number(x), Some{a}, hx),
        Equal.cong(Maybe<&2, Nt.Number>, Maybe<&2, Word(Nms.n32())>, m => Maybe.bind(&2, Nt.Number, Word(Nms.n32()), m, r => Nt.Number.float(r)), Nt.Wd.number(y), Some{b}, hy), e)
    case True{} Some{+a} None{}:
      K.none.some(Nt.Wd, Reads(True{}, o, x, y, w), w, e)
    case True{} None{} _:
      K.none.some(Nt.Wd, Reads(True{}, o, x, y, w), w, e)
    case False{} Some{+a} +q:
      reads.one(Nt.Number.float(a), o, x, y, w, Equal.cong(Maybe<&2, Nt.Number>, Maybe<&2, Word(Nms.n32())>, m => Maybe.bind(&2, Nt.Number, Word(Nms.n32()), m, r => Nt.Number.float(r)), Nt.Wd.number(x), Some{a}, hx), e)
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
def ends(two: Bool, +o: F32.Flo, +c: Word(Nms.n32()), su: Pc.Els(), -st: Pc.Els(), h: {F32.Flo.is_two(o) == two : Bool}, e: {Fg.Flo.exec(two, o, su) == Some{Fg.Mc{Con{Fg.El.w{0, U32{c}}, st}, 0, U32{c}}} : Maybe<&2, Fg.Mc>}, -h1: U32, -l1: U32) ->
  {Fg.Fr.exec(Frs(o), su, h1, l1) == Some{Fg.Mc{Con{Fg.El.w{U32.or(0, 6416), U32.or(U32{c}, 0)}, st}, 0, U32{c}}} : Maybe<&2, Fg.Mc>}:
  %Equal.sym(Bool, F32.Flo.is_two(o), two, h) : {Fg.Then.mc(Fg.Flo.exec(_, o, su), st1 => h2 => l2 => Fg.Fr.exec([Fg.Fr.as{C.As.i64{6416, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], st1, h2, l2)) == Some{Fg.Mc{Con{Fg.El.w{U32.or(0, 6416), U32.or(U32{c}, 0)}, st}, 0, U32{c}}} : Maybe<&2, Fg.Mc>}
  %Equal.sym(Maybe<&2, Fg.Mc>, Fg.Flo.exec(two, o, su), Some{Fg.Mc{Con{Fg.El.w{0, U32{c}}, st}, 0, U32{c}}}, e) : {Fg.Then.mc(_, st1 => h2 => l2 => Fg.Fr.exec([Fg.Fr.as{C.As.i64{6416, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], st1, h2, l2)) == Some{Fg.Mc{Con{Fg.El.w{U32.or(0, 6416), U32.or(U32{c}, 0)}, st}, 0, U32{c}}} : Maybe<&2, Fg.Mc>}
  {==}

def gives(two: Bool, +o: F32.Flo, +c: Word(Nms.n32()), +p: Pc.Pl, +ps: Pc.Is(), +su: Pc.Els(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), k: {F32.Flo.is_two(o) == two : Bool}, e: {Fg.Flo.exec(two, o, su) == Some{Fg.Mc{Con{Fg.El.w{0, U32{c}}, st}, 0, U32{c}}} : Maybe<&2, Fg.Mc>}) ->
  Go.Good(p, Fin(o, p, ps), su, h, l, ps, Nt.Wd.word{Nms.n32(), c}, st):
  Go.with(p, Fin(o, p, ps), su, h, l, ps, st, Nt.Wd.word{Nms.n32(), c}, 6416, U32{c}, ({==}, Unit{}), {==}, Equal.cong(Word(Nms.n32()), U32, x => U32{x}, c, Sd.Word.resize(Nms.n32(), Nms.n32(), c), Equal.sym(Word(Nms.n32()), Sd.Word.resize(Nms.n32(), Nms.n32(), c), c, Ou.whole(Nms.n32(), c))),
    Op.as(p, Fin(o, p, ps), su, h, l, ps, st, U32.or(0, 6416), U32.or(U32{c}, 0), 6416, U32{c}, {==}, H.u32.or.zero(U32{c}),
      Pc.frag(p, Fin(o, p, ps), ps, Frs(o), su, h, l, Con{Fg.El.w{U32.or(0, 6416), U32.or(U32{c}, 0)}, st}, 0, U32{c}, r, {==}, ends(two, o, c, su, st, k, e, h, l))))

# the halves of a float
def halves.of(-n: Nu.Nums, +a: Word(Nms.n32()), -hx: U32, -lx: U32, r: Re.Is(n, Nt.Wd.word{Nms.n32(), a}, hx, lx)) -> K.P2({hx == 6416 : U32}, {lx == U32{a} : U32}):
  (_, q) = r
  (q1, q2) = q
  (q1, Equal.trans(U32, lx, U32{Sd.Word.resize(Nms.n32(), Nms.n32(), a)}, U32{a}, q2, Equal.cong(Word(Nms.n32()), U32, x => U32{x}, Sd.Word.resize(Nms.n32(), Nms.n32(), a), a, Ou.whole(Nms.n32(), a))))

def halves(-n: Nu.Nums, -x: Nt.Wd, +a: Word(Nms.n32()), -hx: U32, -lx: U32, e: {x == Nt.Wd.word{Nms.n32(), a} : Nt.Wd}, r: Re.Is(n, x, hx, lx)) -> K.P2({hx == 6416 : U32}, {lx == U32{a} : U32}):
  halves.of(n, a, hx, lx, (%e : Re.Is(n, _, hx, lx); r : Re.Is(n, Nt.Wd.word{Nms.n32(), a}, hx, lx)))

def fin(two: Bool, +o: F32.Flo, +x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), k: {F32.Flo.is_two(o) == two : Bool},
  ry: Se.Second(two, Pc.Pl.n(p), y, hy, ly), d: Reads(two, o, x, y, w)) -> Go.Good(p, Fin(o, p, ps), Se.Opnds(two, hy, ly, Fg.El.w{hx, lx}, st), h, l, ps, w, st):
  match two:
    case True{}:
      (+a, d1) = d
      (+b, d2) = d1
      (ex, d3) = d2
      (ey, e) = d3
      +c = F32.Flo.run(o, a, b)
      Go.of(p, Fin(o, p, ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, Nt.Wd.word{Nms.n32(), c}, w, e,
        Go.one(u => v => Go.Good(p, Fin(o, p, ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{u, v}, st}}, h, l, ps, Nt.Wd.word{Nms.n32(), c}, st), hx, lx, 6416, U32{a}, halves(Pc.Pl.n(p), x, a, hx, lx, ex, rx),
          Go.one(u => v => Go.Good(p, Fin(o, p, ps), Con{Fg.El.w{u, v}, Con{Fg.El.w{6416, U32{a}}, st}}, h, l, ps, Nt.Wd.word{Nms.n32(), c}, st), hy, ly, 6416, U32{b}, halves(Pc.Pl.n(p), y, b, hy, ly, ey, ry),
            gives(True{}, o, c, p, ps, Con{Fg.El.w{6416, U32{b}}, Con{Fg.El.w{6416, U32{a}}, st}}, st, h, l, r, k, {==}))))
    case False{}:
      (+a, d1) = d
      (ex, e) = d1
      +c = F32.Flo.run(o, a, a)
      Go.of(p, Fin(o, p, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.word{Nms.n32(), c}, w, e,
        Go.one(u => v => Go.Good(p, Fin(o, p, ps), Con{Fg.El.w{u, v}, st}, h, l, ps, Nt.Wd.word{Nms.n32(), c}, st), hx, lx, 6416, U32{a}, halves(Pc.Pl.n(p), x, a, hx, lx, ex, rx),
          gives(False{}, o, c, p, ps, Con{Fg.El.w{6416, U32{a}}, st}, st, h, l, r, k, {==})))
