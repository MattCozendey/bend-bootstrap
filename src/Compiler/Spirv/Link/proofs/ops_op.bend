import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../Names/impl.bend as Nm
import ../../../Native/impl.bend as Nt
import ../../../Native/proofs/calc.bend as Nc
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./ops_base.bend as Ob
import ./ops_prim.bend as Op
import ./ops_arr.bend as Oa
import ./ops_tag.bend as Ot
import ../../../../Shared/proofs/split.bend as Spl
import ../../../../Shared/proofs/limits.bend as Lim
import ../../../../Shared/proofs/sums.bend as Sum
import ../../../../Shared/proofs/half.bend as Hal
import ../../../../Shared/proofs/num.bend as Num
import ../../../../Shared/proofs/numop.bend as Num2
import ../../../../Shared/proofs/eight.bend as Eig
import ../../../../Shared/proofs/double.bend as Dou
import ../../Machine/proofs/operand.bend as Ope
import ../../Shader/proofs/meaning.bend as Mea
import ../../Machine/impl.bend as Imp
import ../../Machine/proofs/values.bend as Val
import ../../../../Shared/proofs/arith.bend as Ari
import ../../../../Shared/proofs/word.bend as Wor
import ../../Machine/proofs/results.bend as Res
import ../../../../Shared/shared.bend as Sha
import ./turn.bend as Tur
import ../../shared/word.bend as Wor2
import ./ops_count.bend as Ops
import ../../../../Shared/proofs/bits.bend as Bit
import ../../../../Shared/proofs/u32.bend as U322
import ../../../../Shared/proofs/logic.bend as Log
import ../../../../Book/impl.bend as Imp2
import ../../Machine/proofs/words.bend as Wor3
import ./tests.bend as Tes
import ../impl.bend as Imp3
import ../../../../Shared/proofs/lin.bend as Lin
import ../../Machine/proofs/run.bend as Run
import ../../Shader/impl.bend as Imp4

# Pure word-level soundness for Nt.Op.run (all 35 ops) and Cd.Special.field (all 4 cases)
# =======================================================================================

# One word of Native's
# -------------------

# the code c leaves the word that Native gives, if it gives one that fits
def Turn(+c: Cd.Calc, +n: Re.Nums, +x: Cd.Ref, +y: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32, m: Maybe<&2, Nt.Wd>) -> Type:
  match m:
    case Some{+w}: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>} -> Ob.CalcOk(c, n, x, y, xl, xh, yl, yh, w)
    case None{}: Unit

def turn.by(m: Maybe<&2, Nt.Wd>, -c: Cd.Calc, -n: Re.Nums, -x: Cd.Ref, -y: Cd.Ref, -xl: U32, -xh: U32, -yl: U32, -yh: U32,
  k: @+r: Nt.Wd -> @+e: {m == Some{r} : Maybe<&2, Nt.Wd>} -> @+f: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>} -> Ob.CalcOk(c, n, x, y, xl, xh, yl, yh, r)) ->
  Turn(c, n, x, y, xl, xh, yl, yh, m):
  match m:
    case Some{+w}: f => k(w)({==})(f)
    case None{}: Unit{}

# Each operation
# --------------

def op.value(o: Nt.Op, a: Nt.Arg.Of(Nt.Op.first(o)), b: Nt.Arg.Of(Nt.Op.second(o)), +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +x: Nt.Wd, +y: Nt.Wd, +hb: Ob.BoolLabels(Re.Nums{ps, ls}),
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Arg.wd(Nt.Op.first(o), a, x), xl, xh), +iry: Re.Is(Re.Nums{ps, ls}, Nt.Arg.wd(Nt.Op.second(o), b, y), yl, yh)) ->
  Turn(Cd.Op.calc(o, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Op.value(o, a, b)):
  match o a b:
    case Nt.Op.prim{+p} +a0 +b0: turn.by(Nt.Op.value(Nt.Op.prim{p}, a0, b0), Cd.Prim.calc(p, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +_ => Op.calc.get(Nt.Number.some(Nt.Prim.value(p, a0, b0)), r, Cd.Prim.calc(p, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, e, Op.prim(p, a0, b0, ps, ls, rx, ry, xl, xh, yl, yh, x, y, irx, iry)))
    case Nt.Op.q1{} Nt.Ptr{t, +d, +a0, +u} _: {\{Nt.Cell.pair: +q => irx2 => (f2 => Ot.o.q1(ps, ls, rx, ry, xl, xh, yl, yh, q, d, a0, u, irx2, f2)); \{Nt.Cell.ctor: _ => _ => irx2 => Unit{}; \{Nt.Cell.con: irx2 => Unit{}; \{Nt.Cell.fun: irx2 => Unit{}; \{Nt.Cell.exp: irx2 => Unit{}; \{Nt.Cell.frame: irx2 => Unit{}; \{}}}}}}} : @t2: Nt.Cell -> @irx2: Re.Is(Re.Nums{ps, ls}, Nt.Wd.ptr{t2, d, a0, u}, xl, xh) -> Turn(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Cell.q1(t2, d, a0))}(t, irx)
    case Nt.Op.succ{} +a0 _: f => Ot.o.succ(ps, ls, rx, ry, xl, xh, yl, yh, a0, irx, f)
    case Nt.Op.cons{} +w Nt.Bits{+c, +w0}: turn.by(Nt.Op.value(Nt.Op.cons{}, w, Nt.Bits{c, w0}), Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +f => Ot.o.cons(ps, ls, rx, ry, xl, xh, yl, yh, w, c, w0, r, hb, irx, iry, e, f))
    case Nt.Op.snoc{} +w Nt.Bits{+c, +w0}: turn.by(Nt.Op.value(Nt.Op.snoc{}, w, Nt.Bits{c, w0}), Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +f => Ot.o.snoc(ps, ls, rx, ry, xl, xh, yl, yh, w, c, w0, r, hb, irx, iry, e, f))
    case Nt.Op.to_u32{} Nt.Bits{+c, +w0} +b0: turn.by(Nt.Op.value(Nt.Op.to_u32{}, Nt.Bits{c, w0}, b0), Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +f => Ot.o.to_u32(ps, ls, rx, ry, xl, xh, yl, yh, c, w0, r, irx, e))
    case Nt.Op.label{} w _: {\{Nt.Wd.ptr: \{Nt.Cell.ctor: +k2 => +m2 => +d2 => +a2 => +u2 => irx3 => (_ => Ot.o.label.ptr(ps, ls, rx, ry, xl, xh, yl, yh, k2, m2, d2, a2, u2, irx3)); \{Nt.Cell.pair: _ => _ => _ => _ => irx3 => Unit{}; \{Nt.Cell.con: _ => _ => _ => irx3 => Unit{}; \{Nt.Cell.fun: _ => _ => _ => irx3 => Unit{}; \{Nt.Cell.exp: _ => _ => _ => irx3 => Unit{}; \{Nt.Cell.frame: _ => _ => _ => irx3 => Unit{}; \{}}}}}}}; \{Nt.Wd.ctor: +k2 => irx3 => (_ => Ot.o.label.ctor(ps, ls, rx, ry, xl, xh, yl, yh, k2, irx3)); \{Nt.Wd.odd: _ => irx3 => Unit{}; \{Nt.Wd.lab: _ => irx3 => Unit{}; \{Nt.Wd.rfl: irx3 => Unit{}; \{Nt.Wd.opq: irx3 => Unit{}; \{Nt.Wd.nil: irx3 => Unit{}; \{Nt.Wd.nat: _ => irx3 => Unit{}; \{Nt.Wd.word: _ => _ => irx3 => Unit{}; \{Nt.Wd.u32: _ => irx3 => Unit{}; \{Nt.Wd.fun: _ => irx3 => Unit{}; \{Nt.Wd.exp: _ => irx3 => Unit{}; \{Nt.Wd.none: irx3 => Unit{}; \{Nt.Wd.hdr: _ => _ => irx3 => Unit{}; \{Nt.Wd.fwd: _ => irx3 => Unit{}; \{Nt.Wd.adr: _ => irx3 => Unit{}; \{Nt.Wd.num: _ => irx3 => Unit{}; \{Nt.Wd.arr: _ => _ => _ => _ => irx3 => Unit{}; \{Nt.Wd.flat: _ => _ => irx3 => Unit{}; \{Nt.Wd.slot: _ => _ => irx3 => Unit{}; \{Nt.Wd.raw: _ => irx3 => Unit{}; \{}}}}}}}}}}}}}}}}}}}}}} : @w2: Nt.Wd -> @irx3: Re.Is(Re.Nums{ps, ls}, w2, xl, xh) -> Turn(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Maybe.map(&2, List<&2, Word(8n)>, Nt.Wd, k3 => Nt.Wd.lab{k3}, Nt.Wd.name(w2)))}(w, irx)
    case Nt.Op.build{} +k +m: turn.by(Nt.Op.value(Nt.Op.build{}, k, m), Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +f => Ot.o.build(ps, ls, rx, ry, xl, xh, yl, yh, k, m, r, irx, iry, e))
    case Nt.Op.odd{} +k _: _ => Ot.o.odd(ps, ls, rx, ry, xl, xh, yl, yh, k, irx)
    case Nt.Op.data{} Nt.Ptr{+t, +d, +a0, +u} _: f => Ot.o.data(ps, ls, rx, ry, xl, xh, yl, yh, t, d, a0, u, irx, f)
    case Nt.Op.move{} w +a0: {\{Nt.Wd.ptr: +t3 => +d3 => +b2 => +u3 => irx4 => (f3 => Ot.o.move.ptr(ps, ls, rx, ry, xl, xh, yl, yh, t3, d3, b2, u3, a0, irx4, iry, f3)); \{Nt.Wd.ctor: _ => irx4 => Unit{}; \{Nt.Wd.odd: _ => irx4 => Unit{}; \{Nt.Wd.lab: _ => irx4 => Unit{}; \{Nt.Wd.rfl: irx4 => Unit{}; \{Nt.Wd.opq: irx4 => Unit{}; \{Nt.Wd.nil: irx4 => Unit{}; \{Nt.Wd.nat: _ => irx4 => Unit{}; \{Nt.Wd.word: _ => _ => irx4 => Unit{}; \{Nt.Wd.u32: _ => irx4 => Unit{}; \{Nt.Wd.fun: _ => irx4 => Unit{}; \{Nt.Wd.exp: _ => irx4 => Unit{}; \{Nt.Wd.none: irx4 => Unit{}; \{Nt.Wd.hdr: _ => _ => irx4 => Unit{}; \{Nt.Wd.fwd: _ => irx4 => Unit{}; \{Nt.Wd.adr: _ => irx4 => Unit{}; \{Nt.Wd.num: _ => irx4 => Unit{}; \{Nt.Wd.arr: +b2 => +s2 => +k4 => +u3 => irx4 => (f3 => Ot.o.move.arr(ps, ls, rx, ry, xl, xh, yl, yh, b2, s2, k4, u3, a0, irx4, iry, f3)); \{Nt.Wd.flat: _ => _ => irx4 => Unit{}; \{Nt.Wd.slot: _ => _ => irx4 => Unit{}; \{Nt.Wd.raw: _ => irx4 => Unit{}; \{}}}}}}}}}}}}}}}}}}}}}} : @w3: Nt.Wd -> @irx4: Re.Is(Re.Nums{ps, ls}, w3, xl, xh) -> Turn(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.move(w3, a0))}(w, irx)
    case Nt.Op.adr{} w _: {\{Nt.Wd.ptr: +t4 => +d4 => +a3 => +u4 => irx5 => (f4 => Ot.o.adr.ptr(ps, ls, rx, ry, xl, xh, yl, yh, t4, d4, a3, u4, irx5, f4)); \{Nt.Wd.ctor: _ => irx5 => Unit{}; \{Nt.Wd.odd: _ => irx5 => Unit{}; \{Nt.Wd.lab: _ => irx5 => Unit{}; \{Nt.Wd.rfl: irx5 => Unit{}; \{Nt.Wd.opq: irx5 => Unit{}; \{Nt.Wd.nil: irx5 => Unit{}; \{Nt.Wd.nat: _ => irx5 => Unit{}; \{Nt.Wd.word: _ => _ => irx5 => Unit{}; \{Nt.Wd.u32: _ => irx5 => Unit{}; \{Nt.Wd.fun: _ => irx5 => Unit{}; \{Nt.Wd.exp: _ => irx5 => Unit{}; \{Nt.Wd.none: irx5 => Unit{}; \{Nt.Wd.hdr: _ => _ => irx5 => Unit{}; \{Nt.Wd.fwd: +a3 => irx5 => (f4 => Ot.o.adr.fwd(ps, ls, rx, ry, xl, xh, yl, yh, a3, irx5, f4)); \{Nt.Wd.adr: _ => irx5 => Unit{}; \{Nt.Wd.num: _ => irx5 => Unit{}; \{Nt.Wd.arr: +a3 => +s3 => +k5 => +u4 => irx5 => (f4 => Ot.o.adr.arr(ps, ls, rx, ry, xl, xh, yl, yh, a3, s3, k5, u4, irx5, f4)); \{Nt.Wd.flat: _ => _ => irx5 => Unit{}; \{Nt.Wd.slot: _ => _ => irx5 => Unit{}; \{Nt.Wd.raw: _ => irx5 => Unit{}; \{}}}}}}}}}}}}}}}}}}}}}} : @w4: Nt.Wd -> @irx5: Re.Is(Re.Nums{ps, ls}, w4, xl, xh) -> Turn(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Maybe.map(&2, Nat, Nt.Wd, a4 => Nt.Wd.adr{a4}, Nt.Wd.at(w4)))}(w, irx)
    case Nt.Op.fwd{} +a0 _: f => Ot.o.fwd(ps, ls, rx, ry, xl, xh, yl, yh, a0, irx, f)
    case Nt.Op.size{} +w Nt.Ptr{+t, +d, +a0, +u}: turn.by(Nt.Op.value(Nt.Op.size{}, w, Nt.Ptr{t, d, a0, u}), Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +f => Ot.o.size(ps, ls, rx, ry, xl, xh, yl, yh, t, w, d, a0, u, r, irx, iry, e, f))
    case Nt.Op.plus{} +a0 +m: f => Oa.o.plus(ps, ls, rx, ry, xl, xh, yl, yh, a0, m, irx, iry, f)
    case Nt.Op.minus{} +a0 +m: turn.by(Nt.Op.value(Nt.Op.minus{}, a0, m), Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +f => Oa.o.minus(ps, ls, rx, ry, xl, xh, yl, yh, a0, m, r, irx, iry, e, f))
    case Nt.Op.at{} +a0 +m: turn.by(Nt.Op.value(Nt.Op.at{}, a0, m), Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +f => Oa.o.at(ps, ls, rx, ry, xl, xh, yl, yh, a0, m, r, irx, iry, K.some.inj(Nt.Wd, Nt.Place.adr(Nt.Place.of(m, a0)), r, e), f))
    case Nt.Op.span{} +a0 +m: turn.by(Nt.Op.value(Nt.Op.span{}, a0, m), Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +f => Oa.o.span(ps, ls, rx, ry, xl, xh, yl, yh, a0, m, r, irx, iry, e, f))
    case Nt.Op.add{} +a0 +m: f => Ot.o.add(ps, ls, rx, ry, xl, xh, yl, yh, a0, m, irx, iry, f)
    case Nt.Op.sub{} +a0 +m: turn.by(Nt.Op.value(Nt.Op.sub{}, a0, m), Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +f => Ot.o.sub(ps, ls, rx, ry, xl, xh, yl, yh, a0, m, r, irx, iry, e, f))
    case Nt.Op.mul{} +a0 +m: f => Ot.o.mul(ps, ls, rx, ry, xl, xh, yl, yh, a0, m, irx, iry, f)
    case Nt.Op.half{} +a0 _: f => Ot.o.half(ps, ls, rx, ry, xl, xh, yl, yh, a0, irx, f)
    case Nt.Op.words{} +a0 _: f => Oa.o.words(ps, ls, rx, ry, xl, xh, yl, yh, a0, irx, f)
    case Nt.Op.slot{} +a0 +m: f => Ot.o.slot(ps, ls, rx, ry, xl, xh, yl, yh, a0, m, irx, iry, f)
    case Nt.Op.left{} Nt.Arr{_, _, 0n, _} _: Unit{}
    case Nt.Op.left{} Nt.Arr{+a0, +s, 1n+(+k), +u} _: f => Oa.o.left(ps, ls, rx, ry, xl, xh, yl, yh, a0, s, k, u, irx, f)
    case Nt.Op.right{} Nt.Arr{_, _, 0n, _} _: Unit{}
    case Nt.Op.right{} Nt.Arr{+a0, +s, 1n+(+k), +u} _: f => Oa.o.right(ps, ls, rx, ry, xl, xh, yl, yh, a0, s, k, u, irx, f)
    case Nt.Op.from{} Nt.Arr{+a0, +s, +k, +u} _: f => Oa.o.from(ps, ls, rx, ry, xl, xh, yl, yh, a0, s, k, u, irx, f)
    case Nt.Op.count{} Nt.Arr{+a0, +s, +k, +u} _: _ => Oa.o.count(ps, ls, rx, ry, xl, xh, yl, yh, a0, s, k, u, irx)
    case Nt.Op.arr{} +a0 +m: turn.by(Nt.Op.value(Nt.Op.arr{}, a0, m), Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +f => Oa.o.arr(ps, ls, rx, ry, xl, xh, yl, yh, a0, m, r, irx, iry, e, f))
    case Nt.Op.num{} U32{+w} _: f => Ot.o.num(ps, ls, rx, ry, xl, xh, yl, yh, w, irx, f)
    case Nt.Op.u32_of_num{} +m +b0: turn.by(Nt.Op.value(Nt.Op.u32_of_num{}, m, b0), Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +f => Ot.o.u32_of_num(ps, ls, rx, ry, xl, xh, yl, yh, m, r, irx, e))
    case Nt.Op.share{} +w +b0: turn.by(Nt.Op.value(Nt.Op.share{}, w, b0), Cd.Op.calc(Nt.Op.share{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +f => Ot.o.share(ps, ls, rx, ry, xl, xh, yl, yh, w, r, irx, e))
    case Nt.Op.keep{} +w +v: turn.by(Nt.Op.value(Nt.Op.keep{}, w, v), Cd.Op.calc(Nt.Op.keep{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +f => Ot.o.keep(ps, ls, rx, ry, xl, xh, yl, yh, w, v, r, irx, iry, e))
    case Nt.Op.own{} +w +v: turn.by(Nt.Op.value(Nt.Op.own{}, w, v), Cd.Op.calc(Nt.Op.own{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +f => Ot.o.own(ps, ls, rx, ry, xl, xh, yl, yh, w, v, r, irx, iry, e))
    case Nt.Op.fresh{} +w +b0: turn.by(Nt.Op.value(Nt.Op.fresh{}, w, b0), Cd.Op.calc(Nt.Op.fresh{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +f => Ot.o.fresh(ps, ls, rx, ry, xl, xh, yl, yh, w, r, irx, e))

def op(+o: Nt.Op, n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  +hb: Ob.BoolLabels(n),
  irx: Re.Is(n, x, xl, xh),
  iry: Re.Is(n, y, yl, yh),
  +erun: {Nt.Op.run(o, x, y) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(o, rx, ry), n, rx, ry, xl, xh, yl, yh, r):
  match n:
    case Re.Nums{+ps, +ls}:
      +t1 = Nt.Op.calc(o, x, y)
      -t2 = K.P2({t1 == Some{r} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>})
      +p = {{\{Tuple: w2 => \{Tuple: ec => +ef => (+ew = Ob.fit.eq(w2, r, ef); ((%ew : {t1 == Some{_} : Maybe<&2, Nt.Wd>}; ec), (%ew : {Nt.Wd.fit(_) == Some{r} : Maybe<&2, Nt.Wd>}; ef))); \{}}; \{}} : @s2: Sigma<&2, &2, Nt.Wd, w3 => K.P2({t1 == Some{w3} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w3) == Some{r} : Maybe<&2, Nt.Wd>})> -> t2}(Spl.maybe(Nt.Wd, t1, m => @e2: {Maybe.bind(&2, Nt.Wd, Nt.Wd, m, w => Nt.Wd.fit(w)) == Some{r} : Maybe<&2, Nt.Wd>} -> Sigma<&2, &2, Nt.Wd, w => K.P2({m == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{r} : Maybe<&2, Nt.Wd>})>, e2 => K.none.some(Nt.Wd, Sigma<&2, &2, Nt.Wd, w => K.P2({None{} == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{r} : Maybe<&2, Nt.Wd>})>, r, e2), w => e2 => (w, ({==}, e2)))(erun)) : t2}
      +ec = K.p2.fst({t1 == Some{r} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}, p)
      +ef = K.p2.snd({t1 == Some{r} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}, p)
      Nc.calc(o, x, y, r, u => v => Re.Is(Re.Nums{ps, ls}, u, xl, xh) -> Re.Is(Re.Nums{ps, ls}, v, yl, yh) -> {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>} -> Ob.CalcOk(Cd.Op.calc(o, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), ec, a => b => ev => ia => ib => (%ev : Turn(Cd.Op.calc(o, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _); op.value(o, a, b, ps, ls, rx, ry, xl, xh, yl, yh, x, y, hb, ia, ib)))(irx)(iry)(ef)

# Cd.Special.field soundness (all 4 cases: succ, wcon field 0, wcon field 1, u32)
# -------------------------------------------------------------------------------
