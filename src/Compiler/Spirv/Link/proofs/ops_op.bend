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

def turn.get(-m: Maybe<&2, Nt.Wd>, -r: Nt.Wd, -c: Cd.Calc, -n: Re.Nums, -x: Cd.Ref, -y: Cd.Ref, -xl: U32, -xh: U32, -yl: U32, -yh: U32,
  e: {m == Some{r} : Maybe<&2, Nt.Wd>}, h: Turn(c, n, x, y, xl, xh, yl, yh, m)) -> {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>} -> Ob.CalcOk(c, n, x, y, xl, xh, yl, yh, r):
  %e : Turn(c, n, x, y, xl, xh, yl, yh, _)
  h

def turn.q1(t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32, irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.ptr{t, d, a, u}, xl, xh)) ->
  Turn(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Cell.q1(t, d, a)):
  match t:
    case Nt.Cell.pair{+q}: f => Ot.o.q1(ps, ls, rx, ry, xl, xh, yl, yh, q, d, a, u, irx, f)
    case Nt.Cell.ctor{_, _}: Unit{}
    case Nt.Cell.con{}: Unit{}
    case Nt.Cell.fun{}: Unit{}
    case Nt.Cell.exp{}: Unit{}
    case Nt.Cell.frame{}: Unit{}

def turn.label(w: Nt.Wd, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32, irx: Re.Is(Re.Nums{ps, ls}, w, xl, xh)) ->
  Turn(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Maybe.map(&2, List<&2, Word(8n)>, Nt.Wd, k => Nt.Wd.lab{k}, Nt.Wd.name(w))):
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +m}, +d, +a, +u}: _ => Ot.o.label.ptr(ps, ls, rx, ry, xl, xh, yl, yh, k, m, d, a, u, irx)
    case Nt.Wd.ptr{Nt.Cell.pair{_}, _, _, _}: Unit{}
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}: Unit{}
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}: Unit{}
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}: Unit{}
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}: Unit{}
    case Nt.Wd.ctor{+k}: _ => Ot.o.label.ctor(ps, ls, rx, ry, xl, xh, yl, yh, k, irx)
    case Nt.Wd.odd{_}: Unit{}
    case Nt.Wd.lab{_}: Unit{}
    case Nt.Wd.rfl{}: Unit{}
    case Nt.Wd.opq{}: Unit{}
    case Nt.Wd.nil{}: Unit{}
    case Nt.Wd.nat{_}: Unit{}
    case Nt.Wd.word{_, _}: Unit{}
    case Nt.Wd.u32{_}: Unit{}
    case Nt.Wd.fun{_}: Unit{}
    case Nt.Wd.exp{_}: Unit{}
    case Nt.Wd.none{}: Unit{}
    case Nt.Wd.hdr{_, _}: Unit{}
    case Nt.Wd.fwd{_}: Unit{}
    case Nt.Wd.adr{_}: Unit{}
    case Nt.Wd.num{_}: Unit{}
    case Nt.Wd.arr{_, _, _, _}: Unit{}
    case Nt.Wd.flat{_, _}: Unit{}
    case Nt.Wd.slot{_, _}: Unit{}
    case Nt.Wd.raw{_}: Unit{}

def turn.move(w: Nt.Wd, +a: Nat, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32, irx: Re.Is(Re.Nums{ps, ls}, w, xl, xh), iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{a}, yl, yh)) ->
  Turn(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.move(w, a)):
  match w:
    case Nt.Wd.ptr{+t, +d, +b, +u}: f => Ot.o.move.ptr(ps, ls, rx, ry, xl, xh, yl, yh, t, d, b, u, a, irx, iry, f)
    case Nt.Wd.ctor{_}: Unit{}
    case Nt.Wd.odd{_}: Unit{}
    case Nt.Wd.lab{_}: Unit{}
    case Nt.Wd.rfl{}: Unit{}
    case Nt.Wd.opq{}: Unit{}
    case Nt.Wd.nil{}: Unit{}
    case Nt.Wd.nat{_}: Unit{}
    case Nt.Wd.word{_, _}: Unit{}
    case Nt.Wd.u32{_}: Unit{}
    case Nt.Wd.fun{_}: Unit{}
    case Nt.Wd.exp{_}: Unit{}
    case Nt.Wd.none{}: Unit{}
    case Nt.Wd.hdr{_, _}: Unit{}
    case Nt.Wd.fwd{_}: Unit{}
    case Nt.Wd.adr{_}: Unit{}
    case Nt.Wd.num{_}: Unit{}
    case Nt.Wd.arr{+b, +s, +k, +u}: f => Ot.o.move.arr(ps, ls, rx, ry, xl, xh, yl, yh, b, s, k, u, a, irx, iry, f)
    case Nt.Wd.flat{_, _}: Unit{}
    case Nt.Wd.slot{_, _}: Unit{}
    case Nt.Wd.raw{_}: Unit{}

def turn.adr(w: Nt.Wd, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32, irx: Re.Is(Re.Nums{ps, ls}, w, xl, xh)) ->
  Turn(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Maybe.map(&2, Nat, Nt.Wd, a => Nt.Wd.adr{a}, Nt.Wd.at(w))):
  match w:
    case Nt.Wd.ptr{+t, +d, +a, +u}: f => Ot.o.adr.ptr(ps, ls, rx, ry, xl, xh, yl, yh, t, d, a, u, irx, f)
    case Nt.Wd.ctor{_}: Unit{}
    case Nt.Wd.odd{_}: Unit{}
    case Nt.Wd.lab{_}: Unit{}
    case Nt.Wd.rfl{}: Unit{}
    case Nt.Wd.opq{}: Unit{}
    case Nt.Wd.nil{}: Unit{}
    case Nt.Wd.nat{_}: Unit{}
    case Nt.Wd.word{_, _}: Unit{}
    case Nt.Wd.u32{_}: Unit{}
    case Nt.Wd.fun{_}: Unit{}
    case Nt.Wd.exp{_}: Unit{}
    case Nt.Wd.none{}: Unit{}
    case Nt.Wd.hdr{_, _}: Unit{}
    case Nt.Wd.fwd{+a}: f => Ot.o.adr.fwd(ps, ls, rx, ry, xl, xh, yl, yh, a, irx, f)
    case Nt.Wd.adr{_}: Unit{}
    case Nt.Wd.num{_}: Unit{}
    case Nt.Wd.arr{+a, +s, +k, +u}: f => Ot.o.adr.arr(ps, ls, rx, ry, xl, xh, yl, yh, a, s, k, u, irx, f)
    case Nt.Wd.flat{_, _}: Unit{}
    case Nt.Wd.slot{_, _}: Unit{}
    case Nt.Wd.raw{_}: Unit{}

# Each operation
# --------------

def op.value(o: Nt.Op, a: Nt.Arg.Of(Nt.Op.first(o)), b: Nt.Arg.Of(Nt.Op.second(o)), +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +x: Nt.Wd, +y: Nt.Wd, +hb: Ob.BoolLabels(Re.Nums{ps, ls}),
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Arg.wd(Nt.Op.first(o), a, x), xl, xh), +iry: Re.Is(Re.Nums{ps, ls}, Nt.Arg.wd(Nt.Op.second(o), b, y), yl, yh)) ->
  Turn(Cd.Op.calc(o, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Op.value(o, a, b)):
  match o a b:
    case Nt.Op.prim{+p} +a0 +b0: turn.by(Nt.Op.value(Nt.Op.prim{p}, a0, b0), Cd.Prim.calc(p, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +_ => Op.calc.get(Nt.Number.some(Nt.Prim.value(p, a0, b0)), r, Cd.Prim.calc(p, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, e, Op.prim(p, a0, b0, ps, ls, rx, ry, xl, xh, yl, yh, x, y, irx, iry)))
    case Nt.Op.q1{} Nt.Ptr{t, +d, +a0, +u} _: turn.q1(t, d, a0, u, ps, ls, rx, ry, xl, xh, yl, yh, irx)
    case Nt.Op.succ{} +a0 _: f => Ot.o.succ(ps, ls, rx, ry, xl, xh, yl, yh, a0, irx, f)
    case Nt.Op.cons{} +w Nt.Bits{+c, +w0}: turn.by(Nt.Op.value(Nt.Op.cons{}, w, Nt.Bits{c, w0}), Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +f => Ot.o.cons(ps, ls, rx, ry, xl, xh, yl, yh, w, c, w0, r, hb, irx, iry, e, f))
    case Nt.Op.snoc{} +w Nt.Bits{+c, +w0}: turn.by(Nt.Op.value(Nt.Op.snoc{}, w, Nt.Bits{c, w0}), Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +f => Ot.o.snoc(ps, ls, rx, ry, xl, xh, yl, yh, w, c, w0, r, hb, irx, iry, e, f))
    case Nt.Op.to_u32{} Nt.Bits{+c, +w0} +b0: turn.by(Nt.Op.value(Nt.Op.to_u32{}, Nt.Bits{c, w0}, b0), Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +f => Ot.o.to_u32(ps, ls, rx, ry, xl, xh, yl, yh, c, w0, r, irx, e))
    case Nt.Op.label{} w _: turn.label(w, ps, ls, rx, ry, xl, xh, yl, yh, irx)
    case Nt.Op.build{} +k +m: turn.by(Nt.Op.value(Nt.Op.build{}, k, m), Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, +r => +e => +f => Ot.o.build(ps, ls, rx, ry, xl, xh, yl, yh, k, m, r, irx, iry, e))
    case Nt.Op.odd{} +k _: _ => Ot.o.odd(ps, ls, rx, ry, xl, xh, yl, yh, k, irx)
    case Nt.Op.data{} Nt.Ptr{+t, +d, +a0, +u} _: f => Ot.o.data(ps, ls, rx, ry, xl, xh, yl, yh, t, d, a0, u, irx, f)
    case Nt.Op.move{} w +a0: turn.move(w, a0, ps, ls, rx, ry, xl, xh, yl, yh, irx, iry)
    case Nt.Op.adr{} w _: turn.adr(w, ps, ls, rx, ry, xl, xh, yl, yh, irx)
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

def op.calc(+o: Nt.Op, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd, +hb: Ob.BoolLabels(Re.Nums{ps, ls}), irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh), iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  ec: {Nt.Op.calc(o, x, y) == Some{r} : Maybe<&2, Nt.Wd>}, ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(o, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  Nc.calc(o, x, y, r, u => v => Re.Is(Re.Nums{ps, ls}, u, xl, xh) -> Re.Is(Re.Nums{ps, ls}, v, yl, yh) -> {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>} -> Ob.CalcOk(Cd.Op.calc(o, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), ec,
    +a => +b => +ev => +ia => +ib => turn.get(Nt.Op.value(o, a, b), r, Cd.Op.calc(o, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, ev, op.value(o, a, b, ps, ls, rx, ry, xl, xh, yl, yh, x, y, hb, ia, ib)))(irx)(iry)(ef)

def op(+o: Nt.Op, n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  +hb: Ob.BoolLabels(n),
  irx: Re.Is(n, x, xl, xh),
  iry: Re.Is(n, y, yl, yh),
  +erun: {Nt.Op.run(o, x, y) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(o, rx, ry), n, rx, ry, xl, xh, yl, yh, r):
  match n:
    case Re.Nums{+ps, +ls}:
      +p = Ob.run.of(o, x, y, r, erun)
      +ec = K.p2.fst({Nt.Op.calc(o, x, y) == Some{r} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}, p)
      +ef = K.p2.snd({Nt.Op.calc(o, x, y) == Some{r} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}, p)
      op.calc(o, ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, hb, irx, iry, ec, ef)

# Cd.Special.field soundness (all 4 cases: succ, wcon field 0, wcon field 1, u32)
# -------------------------------------------------------------------------------
