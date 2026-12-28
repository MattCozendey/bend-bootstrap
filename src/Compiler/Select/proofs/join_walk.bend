# selection: a walk and its instruction
# =====================================
#
# When the instruction finds the element, the walk of the old code gets to a return of the
# same values, or it goes wrong.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../../Shared/shared.bend as Sd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ./walk_val.bend as W
import ./walk_flow.bend as Wf
import ./walk_wrong.bend as Wr
import ./join_env.bend as E
import ../../../Shared/proofs/u32.bend as U321

def E1(+a: Fl.Val, rest: Fl.Val) -> Fl.Val:
  Fl.Val.con{a, rest}

# the walk goes wrong, or it gets to a return of v
def Comes(+bs: List<&2, Fl.Block>, +t: Fl.Step, +v: Fl.Val, +fs: List<&2, Fl.Frame>) -> Data:
  Gc.Alt(Wr.Wrong(bs, t), Wf.Reach(bs, t, v, fs))

def comes.run(+j: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, +u: Fl.Step, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +e: {Fl.State.run(j, bs, t) == u : Fl.Step}, r: Comes(bs, u, v, fs)) -> Comes(bs, t, v, fs):
  match r:
    case Inl{w}:
      Inl{Wr.wrong.run(j, bs, t, u, e, w)}
    case Inr{q}:
      Inr{Wf.reach.run(j, bs, t, u, v, fs, e, q)}

def comes.back(+bs: List<&2, Fl.Block>, +t: Fl.Step, +v: Fl.Val, +w: Fl.Val, +f: Fl.Frame, +fs: List<&2, Fl.Frame>, r: Comes(bs, t, v, Con{f, fs}),
  back: @+e: Fl.Val -> @+a: Fl.Atom -> @+at: {Fl.Atom.val(e, a) == Some{v} : Maybe<&2, Fl.Val>} -> Comes(bs, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, Con{f, fs}}}, w, fs)) -> Comes(bs, t, w, fs):
  match r:
    case Inl{q}:
      Inl{q}
    case Inr{Tuple{+m, Tuple{+x, Tuple{+a, Tuple{+g, +at}}}}}:
      comes.run(m, bs, t, Fl.Step.next{Fl.State{Fl.Code.ret{a}, x, Con{f, fs}}}, w, fs, g, back(x, a, at))

# Wrong states
# ------------

def no.step(+bs: List<&2, Fl.Block>, +s: Fl.State, +m: Nat, h: {Fl.State.is_fine(s) == False{} : Bool}) -> {Fl.State.run(1n+m, bs, Fl.Step.next{s}) == Fl.Step.wrong{} : Fl.Step}:
  %Equal.sym(Bool, Fl.State.is_fine(s), False{}, h) : {Fl.State.run(m, bs, Fl.State.step.if(_, bs, s)) == Fl.Step.wrong{} : Fl.Step}
  Equal.sym(Fl.Step, Fl.Step.wrong{}, Fl.State.run(m, bs, Fl.Step.wrong{}), Wf.end.wrong(m, bs))

def no.at(+bs: List<&2, Fl.Block>, +s: Fl.State, h: {Fl.State.is_fine(s) == False{} : Bool}) -> Wr.Wrong(bs, Fl.Step.next{s}):
  (1n, no.step(bs, s, 0n, h))

def no.fst(+a: Bool, +b: Bool, h: {a == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, h) : {Bool.and(_, b) == False{} : Bool}
  {==}

def no.snd(+a: Bool, +b: Bool, h: {b == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  %Equal.sym(Bool, b, False{}, h) : {Bool.and(a, _) == False{} : Bool}
  K.and.f(a)

def Yes(+v: Fl.Val) -> Data:
  W.T(Fl.Val.is_term(v))

# whether v is the value of a term
def term.if(b: Bool, +v: Fl.Val, -G: Type, e: {Fl.Val.is_term(v) == b : Bool}, y: @+h: Yes(v) -> G, n: @+h: Wr.No(v) -> G) -> G:
  match b:
    case True{}:
      y(e)
    case False{}:
      n(e)

def term.or(+v: Fl.Val, -G: Type, y: @+h: Yes(v) -> G, n: @+h: Wr.No(v) -> G) -> G:
  term.if(Fl.Val.is_term(v), v, G, {==}, y, n)

# Back up
# -------

def Env6(+x: Fl.Val, +y: Fl.Val, +el: Fl.Val, +ty: Fl.Val) -> Fl.Val:
  E1(W.Both(x, el), E1(y, E1(ty, E1(W.Both(x, el), E1(x, E1(el, Fl.Val.nil{}))))))

def Back.op(+lo: Bool, +x: Fl.Val, +y: Fl.Val, +el: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), Sl.Loc.halves(lo, 4n, 1n)}, Sl.Code.both(6n, Sl.Loc(5n), 7n)}, Env6(x, y, el, ty), fs}

def back.x(lo: Bool, +x: Fl.Val, +y: Fl.Val, +el: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, h: Wr.No(x)) -> {Fl.State.is_fine(Back.op(lo, x, y, el, ty, fs)) == False{} : Bool}:
  match lo:
    case True{}:
      no.fst(Fl.Val.is_term(x), Bool.and(Fl.Val.is_term(y), True{}), h)
    case False{}:
      no.snd(Fl.Val.is_term(y), Bool.and(Fl.Val.is_term(x), True{}), no.fst(Fl.Val.is_term(x), True{}, h))

def back.y(lo: Bool, +x: Fl.Val, +y: Fl.Val, +el: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, h: Wr.No(y)) -> {Fl.State.is_fine(Back.op(lo, x, y, el, ty, fs)) == False{} : Bool}:
  match lo:
    case True{}:
      no.snd(Fl.Val.is_term(x), Bool.and(Fl.Val.is_term(y), True{}), no.fst(Fl.Val.is_term(y), True{}, h))
    case False{}:
      no.fst(Fl.Val.is_term(y), Bool.and(Fl.Val.is_term(x), True{}), h)

def Back.both(+lo: Bool, +x: Fl.Val, +y: Fl.Val, +el: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Sl.Code.both(6n, Sl.Loc(5n), 7n), Fl.Val.snoc(Env6(x, y, el, ty), Wf.Halves(lo, x, y)), fs}

def back.op(lo: Bool, +bs: List<&2, Fl.Block>, +x: Fl.Val, +y: Fl.Val, +el: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +tx: Yes(x), +ty2: Yes(y)) -> {Fl.State.run(1n, bs, Fl.Step.next{Back.op(lo, x, y, el, ty, fs)}) == Fl.Step.next{Back.both(lo, x, y, el, ty, fs)} : Fl.Step}:
  match lo:
    case True{}:
      Wf.step.of(bs, Back.op(True{}, x, y, el, ty, fs), 0n, Wf.C2(x, y, tx, ty2))
    case False{}:
      Wf.step.of(bs, Back.op(False{}, x, y, el, ty, fs), 0n, Wf.C2(y, x, ty2, tx))

def back.el(lo: Bool, +x: Fl.Val, +y: Fl.Val, +el: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, h: Wr.No(el)) -> {Fl.State.is_fine(Back.both(lo, x, y, el, ty, fs)) == False{} : Bool}:
  match lo:
    case True{}:
      no.fst(Fl.Val.is_term(el), True{}, h)
    case False{}:
      no.fst(Fl.Val.is_term(el), True{}, h)

def Back.at(+lo: Bool, +x: Fl.Val, +y: Fl.Val, +el: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Sl.Code.back(lo), E1(W.Both(x, el), E1(y, E1(ty, Fl.Val.nil{}))), fs}

def back.done(lo: Bool, +bs: List<&2, Fl.Block>, +x: Fl.Val, +y: Fl.Val, +el: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +tx: Yes(x), +ty2: Yes(y), +te: Yes(el)) -> Wf.Reach(bs, Fl.Step.next{Back.at(lo, x, y, el, ty, fs)}, W.Both(Wf.Halves(lo, x, y), el), fs):
  match lo:
    case True{}:
      (4n, (E1(W.Both(x, el), E1(y, E1(ty, E1(W.Both(x, el), E1(x, E1(el, E1(Wf.Halves(True{}, x, y), E1(W.Both(Wf.Halves(True{}, x, y), el), Fl.Val.nil{})))))))), (Sl.Loc(7n), (Wf.back.runs(True{}, bs, x, y, el, ty, fs, tx, ty2, te), {==}))))
    case False{}:
      (4n, (E1(W.Both(x, el), E1(y, E1(ty, E1(W.Both(x, el), E1(x, E1(el, E1(Wf.Halves(False{}, x, y), E1(W.Both(Wf.Halves(False{}, x, y), el), Fl.Val.nil{})))))))), (Sl.Loc(7n), (Wf.back.runs(False{}, bs, x, y, el, ty, fs, tx, ty2, te), {==}))))

# the frame of a half makes the array again, or it goes wrong
def back.comes(+lo: Bool, +bs: List<&2, Fl.Block>, +x: Fl.Val, +y: Fl.Val, +el: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>) -> Comes(bs, Fl.Step.next{Back.at(lo, x, y, el, ty, fs)}, W.Both(Wf.Halves(lo, x, y), el), fs):
  term.or(x, Comes(bs, Fl.Step.next{Back.at(lo, x, y, el, ty, fs)}, W.Both(Wf.Halves(lo, x, y), el), fs),
    +hx => term.or(y, Comes(bs, Fl.Step.next{Back.at(lo, x, y, el, ty, fs)}, W.Both(Wf.Halves(lo, x, y), el), fs),
      +hy => term.or(el, Comes(bs, Fl.Step.next{Back.at(lo, x, y, el, ty, fs)}, W.Both(Wf.Halves(lo, x, y), el), fs),
        +he => Inr{back.done(lo, bs, x, y, el, ty, fs, hx, hy, he)},
        +ne => Inl{Wr.wrong.run(2n, bs, Fl.Step.next{Back.at(lo, x, y, el, ty, fs)}, Fl.Step.next{Back.op(lo, x, y, el, ty, fs)}, {==},
          Wr.wrong.run(1n, bs, Fl.Step.next{Back.op(lo, x, y, el, ty, fs)}, Fl.Step.next{Back.both(lo, x, y, el, ty, fs)}, back.op(lo, bs, x, y, el, ty, fs, hx, hy), no.at(bs, Back.both(lo, x, y, el, ty, fs), back.el(lo, x, y, el, ty, fs, ne))))}),
      +ny => Inl{Wr.wrong.run(2n, bs, Fl.Step.next{Back.at(lo, x, y, el, ty, fs)}, Fl.Step.next{Back.op(lo, x, y, el, ty, fs)}, {==}, no.at(bs, Back.op(lo, x, y, el, ty, fs), back.y(lo, x, y, el, ty, fs, ny)))}),
    +nx => Inl{Wr.wrong.run(2n, bs, Fl.Step.next{Back.at(lo, x, y, el, ty, fs)}, Fl.Step.next{Back.op(lo, x, y, el, ty, fs)}, {==}, no.at(bs, Back.op(lo, x, y, el, ty, fs), back.x(lo, x, y, el, ty, fs, nx)))})

# a return of a half to its frame
def half.back(+lo: Bool, +bs: List<&2, Fl.Block>, +l: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +el: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +find: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(lo)), +t: Fl.Step,
  r: Comes(bs, t, W.Both(x, el), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs})) -> Comes(bs, t, W.Both(Wf.Halves(lo, x, y), el), fs):
  comes.back(bs, t, W.Both(x, el), W.Both(Wf.Halves(lo, x, y), el), Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs, r, +e => +a => +at =>
    comes.run(1n, bs, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}}}, Fl.Step.next{Back.at(lo, x, y, el, ty, fs)}, W.Both(Wf.Halves(lo, x, y), el), fs,
      Wf.ret.enter(bs, e, a, W.Both(x, el), l, E1(y, E1(ty, Fl.Val.nil{})), fs, Fl.Block{l, Fl.Way.frame{}, 3n, Sl.Code.back(lo)}, at, find), back.comes(lo, bs, x, y, el, ty, fs)))

# Down
# ----

def Hf(+n: Nat) -> Nat:
  Nt.Nat.half(n)

def hf.eq(n: Nat) -> {Q.half(n) == Hf(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+m):
      Equal.cong(Nat, Nat, x => 1n+x, Q.half(m), Hf(m), hf.eq(m))

def shr.hf(+n: Nat, +f: W.Fits(n)) -> {U32.shr(U.U(n)) == U.U(Hf(n)) : U32}:
  %hf.eq(n) : {U32.shr(U.U(n)) == U.U(_) : U32}
  U321.shr.half(n, f)

def fits.hf(+n: Nat, +f: W.Fits(n)) -> W.Fits(Hf(n)):
  %hf.eq(n) : W.Fits(_)
  N.fits.le(32n, Q.half(n), n, Q.half.le(n), f)

def sub.le(+i: Nat, +h: Nat, +l: W.T(Nat.is_le(h, i))) -> W.T(Nat.is_le(Nat.sub(i, h), i)):
  +j = Nat.sub(i, h)
  (%{K.le.sub(h, i, l) : {Nat.add(h, j) == i : Nat}} : W.T(Nat.is_le(j, _)); L.le.up(h, j))

def fits.sub(+i: Nat, +h: Nat, +l: W.T(Nat.is_le(h, i)), +f: W.Fits(i)) -> W.Fits(Nat.sub(i, h)):
  N.fits.le(32n, Nat.sub(i, h), i, sub.le(i, h, l), f)

# whether i is in the first half of n
def Low(+n: Nat, +i: Nat) -> Bool:
  U32.is_lt(U.U(i), U32.shr(U.U(n)))

def low.is(+n: Nat, +i: Nat, +f: W.Fits(n), +g: W.Fits(i)) -> {Low(n, i) == Nat.is_lt(i, Hf(n)) : Bool}:
  %Equal.sym(U32, U32.shr(U.U(n)), U.U(Hf(n)), shr.hf(n, f)) : {U32.is_lt(U.U(i), _) == Nat.is_lt(i, Hf(n)) : Bool}
  U321.lt.nat(i, Hf(n), g, fits.hf(n, f))

# Inversions
# ----------

def when.yes(b: Bool, +m: Maybe<&2, Fl.Val>, +x: Fl.Val, h: {Fl.Val.when(b, m) == Some{x} : E.Mv()}) -> K.P2(W.T(b), {m == Some{x} : E.Mv()}):
  match b:
    case True{}:
      ({==}, h)
    case False{}:
      E.none.at(K.P2(W.T(False{}), {m == Some{x} : E.Mv()}), x, h)

def name.is(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: W.T(Sd.Name.is_eq(j, k))) -> {j == k : List<&2, Word(8n)>}:
  Np.same.eq(j, k, (%Equal.sym(Bool, Nm.Name.same(j, k), Sd.Name.is_eq(j, k), Np.same.is(j, k)) : {_ == True{} : Bool}; h))

def map.l(m: Maybe<&2, Fl.Val>, +o: Fl.Val, +x: Fl.Val, h: {Maybe.map(&2, Fl.Val, Fl.Val, a1 => Fl.Node.val(a1, o), m) == Some{x} : E.Mv()}) -> Hp.Ex(Fl.Val, +y => K.P2({m == Some{y} : E.Mv()}, {W.Node(y, o) == x : Fl.Val})):
  match m:
    case Some{+y}:
      (y, ({==}, K.some.inj(Fl.Val, W.Node(y, o), x, h)))
    case None{}:
      E.none.at(Hp.Ex(Fl.Val, +y => K.P2({None{} == Some{y} : E.Mv()}, {W.Node(y, o) == x : Fl.Val})), x, h)

def map.r(m: Maybe<&2, Fl.Val>, +o: Fl.Val, +x: Fl.Val, h: {Maybe.map(&2, Fl.Val, Fl.Val, b1 => Fl.Node.val(o, b1), m) == Some{x} : E.Mv()}) -> Hp.Ex(Fl.Val, +y => K.P2({m == Some{y} : E.Mv()}, {W.Node(o, y) == x : Fl.Val})):
  match m:
    case Some{+y}:
      (y, ({==}, K.some.inj(Fl.Val, W.Node(o, y), x, h)))
    case None{}:
      E.none.at(Hp.Ex(Fl.Val, +y => K.P2({None{} == Some{y} : E.Mv()}, {W.Node(o, y) == x : Fl.Val})), x, h)

def gt.st(+h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +v: Fl.Val, +n: Nat, +i: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.Step:
  Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(v, E1(W.Num(n), E1(W.Num(i), E1(Fl.Val.bool(Low(n, i)), Fl.Val.nil{}))))), fs}}

def gt.low(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +a: Fl.Val, +b: Fl.Val, +n: Nat, +i: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 5n, Sl.Code.get(h, l, r)), +f: W.Fits(n), +z: {Low(n, i) == True{} : Bool}) ->
  {Fl.State.run(10n, bs, gt.st(h, l, r, W.Node(a, b), n, i, ty, fs)) == gt.st(h, l, r, a, Hf(n), i, ty, Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs}) : Fl.Step}:
  %shr.hf(n, f) : {Fl.State.run(10n, bs, gt.st(h, l, r, W.Node(a, b), n, i, ty, fs)) == Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(a, E1(Fl.Val.u32{_}, E1(W.Num(i), E1(Fl.Val.bool(U32.is_lt(U.U(i), U32.shr(_))), Fl.Val.nil{}))))), Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  %Equal.sym(Bool, Low(n, i), True{}, z) : {Fl.State.run(10n, bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(a, b), E1(W.Num(n), E1(W.Num(i), E1(Fl.Val.bool(_), Fl.Val.nil{}))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(a, E1(Fl.Val.u32{U32.shr(U.U(n))}, E1(W.Num(i), E1(Fl.Val.bool(U32.is_lt(U.U(i), U32.shr(U32.shr(U.U(n))))), Fl.Val.nil{}))))), Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  Wf.get.low(bs, h, l, r, a, b, ty, U.U(n), U.U(i), fs, find)

def gt.high(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +a: Fl.Val, +b: Fl.Val, +n: Nat, +i: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 5n, Sl.Code.get(h, l, r)), +f: W.Fits(n), +z: {Low(n, i) == False{} : Bool}, +le: W.T(Nat.is_le(Hf(n), i))) ->
  {Fl.State.run(12n, bs, gt.st(h, l, r, W.Node(a, b), n, i, ty, fs)) == gt.st(h, l, r, b, Hf(n), Nat.sub(i, Hf(n)), ty, Con{Fl.Frame{r, E1(a, E1(ty, Fl.Val.nil{}))}, fs}) : Fl.Step}:
  %U.sub(i, Hf(n), le) : {Fl.State.run(12n, bs, gt.st(h, l, r, W.Node(a, b), n, i, ty, fs)) == Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(b, E1(W.Num(Hf(n)), E1(Fl.Val.u32{_}, E1(Fl.Val.bool(U32.is_lt(_, U32.shr(U.U(Hf(n))))), Fl.Val.nil{}))))), Con{Fl.Frame{r, E1(a, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  %shr.hf(n, f) : {Fl.State.run(12n, bs, gt.st(h, l, r, W.Node(a, b), n, i, ty, fs)) == Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(b, E1(Fl.Val.u32{_}, E1(Fl.Val.u32{U32.sub(U.U(i), _)}, E1(Fl.Val.bool(U32.is_lt(U32.sub(U.U(i), _), U32.shr(_))), Fl.Val.nil{}))))), Con{Fl.Frame{r, E1(a, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  %Equal.sym(Bool, Low(n, i), False{}, z) : {Fl.State.run(12n, bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(a, b), E1(W.Num(n), E1(W.Num(i), E1(Fl.Val.bool(_), Fl.Val.nil{}))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(b, E1(Fl.Val.u32{U32.shr(U.U(n))}, E1(Fl.Val.u32{U32.sub(U.U(i), U32.shr(U.U(n)))}, E1(Fl.Val.bool(U32.is_lt(U32.sub(U.U(i), U32.shr(U.U(n))), U32.shr(U32.shr(U.U(n))))), Fl.Val.nil{}))))), Con{Fl.Frame{r, E1(a, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  Wf.get.high(bs, h, l, r, a, b, ty, U.U(n), U.U(i), fs, find)

def pt.st(+h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +v: Fl.Val, +n: Nat, +i: Nat, +w: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.Step:
  Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(v, E1(W.Num(n), E1(W.Num(i), E1(w, E1(Fl.Val.bool(Low(n, i)), Fl.Val.nil{})))))), fs}}

def pt.low(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +a: Fl.Val, +b: Fl.Val, +n: Nat, +i: Nat, +w: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +f: W.Fits(n), +z: {Low(n, i) == True{} : Bool}) ->
  {Fl.State.run(10n, bs, pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs)) == pt.st(h, l, r, a, Hf(n), i, w, ty, Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs}) : Fl.Step}:
  %shr.hf(n, f) : {Fl.State.run(10n, bs, pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs)) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(a, E1(Fl.Val.u32{_}, E1(W.Num(i), E1(w, E1(Fl.Val.bool(U32.is_lt(U.U(i), U32.shr(_))), Fl.Val.nil{})))))), Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  %Equal.sym(Bool, Low(n, i), True{}, z) : {Fl.State.run(10n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(a, b), E1(W.Num(n), E1(W.Num(i), E1(w, E1(Fl.Val.bool(_), Fl.Val.nil{})))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(a, E1(Fl.Val.u32{U32.shr(U.U(n))}, E1(W.Num(i), E1(w, E1(Fl.Val.bool(U32.is_lt(U.U(i), U32.shr(U32.shr(U.U(n))))), Fl.Val.nil{})))))), Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  Wf.set.low(bs, h, l, r, a, b, ty, U.U(n), U.U(i), w, fs, find)

def pt.high(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +a: Fl.Val, +b: Fl.Val, +n: Nat, +i: Nat, +w: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +f: W.Fits(n), +z: {Low(n, i) == False{} : Bool}, +le: W.T(Nat.is_le(Hf(n), i))) ->
  {Fl.State.run(12n, bs, pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs)) == pt.st(h, l, r, b, Hf(n), Nat.sub(i, Hf(n)), w, ty, Con{Fl.Frame{r, E1(a, E1(ty, Fl.Val.nil{}))}, fs}) : Fl.Step}:
  %U.sub(i, Hf(n), le) : {Fl.State.run(12n, bs, pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs)) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(b, E1(W.Num(Hf(n)), E1(Fl.Val.u32{_}, E1(w, E1(Fl.Val.bool(U32.is_lt(_, U32.shr(U.U(Hf(n))))), Fl.Val.nil{})))))), Con{Fl.Frame{r, E1(a, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  %shr.hf(n, f) : {Fl.State.run(12n, bs, pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs)) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(b, E1(Fl.Val.u32{_}, E1(Fl.Val.u32{U32.sub(U.U(i), _)}, E1(w, E1(Fl.Val.bool(U32.is_lt(U32.sub(U.U(i), _), U32.shr(_))), Fl.Val.nil{})))))), Con{Fl.Frame{r, E1(a, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  %Equal.sym(Bool, Low(n, i), False{}, z) : {Fl.State.run(12n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(a, b), E1(W.Num(n), E1(W.Num(i), E1(w, E1(Fl.Val.bool(_), Fl.Val.nil{})))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(b, E1(Fl.Val.u32{U32.shr(U.U(n))}, E1(Fl.Val.u32{U32.sub(U.U(i), U32.shr(U.U(n)))}, E1(w, E1(Fl.Val.bool(U32.is_lt(U32.sub(U.U(i), U32.shr(U.U(n))), U32.shr(U32.shr(U.U(n))))), Fl.Val.nil{})))))), Con{Fl.Frame{r, E1(a, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  Wf.set.high(bs, h, l, r, a, b, ty, U.U(n), U.U(i), w, fs, find)

# At the element
# --------------

def three(-A: Data, -B: Data, -C: Data, -G: Type, +p: K.P2(A, K.P2(B, C)), k: @+a: A -> @+b: B -> @+c: C -> G) -> G:
  k(K.p2.fst(A, K.P2(B, C), p), K.p2.fst(B, C, K.p2.snd(A, K.P2(B, C), p)), K.p2.snd(B, C, K.p2.snd(A, K.P2(B, C), p)))

# what a leaf says
def leaf.is(+k: List<&2, Word(8n)>, +e: Fl.Val, +n: Nat, +i: Nat, +x: Fl.Val, h: {Fl.Val.look(Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}, n, i) == Some{x} : E.Mv()}) -> K.P2({k == Sl.Name.leaf() : List<&2, Word(8n)>}, K.P2(W.T(Fl.Val.is_data(e)), {e == x : Fl.Val})):
  +A = Sd.Name.is_eq(k, Fl.Name.leaf())
  +B = Nat.is_eq(n, 1n)
  +C = Nat.is_eq(i, 0n)
  +D = Fl.Val.is_data(e)
  +X = ((A && B) && C) && D
  +p = {when.yes(X, Some{e}, x, h) : K.P2(W.T(X), {Some{e} == Some{x} : E.Mv()})}
  +q = {K.p2.fst(W.T(X), {Some{e} == Some{x} : E.Mv()}, p) : W.T(X)}
  (name.is(k, Sl.Name.leaf(), K.and.l(A, B, K.and.l(A && B, C, K.and.l((A && B) && C, D, q)))), (K.and.r((A && B) && C, D, q), K.some.inj(Fl.Val, e, x, K.p2.snd(W.T(X), {Some{e} == Some{x} : E.Mv()}, p))))

def Got.leaf(+e: Fl.Val, +ty: Fl.Val, +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Fl.Code.data{Sl.Loc(6n), Sl.Code.both(5n, Sl.Loc(6n), 7n)}, E1(ty, E1(W.Leaf(e), E1(n, E1(i, E1(z, E1(W.Leaf(e), E1(e, Fl.Val.nil{}))))))), fs}

def gt.leaf(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +e: Fl.Val, +n: Nat, +i: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +de: W.T(Fl.Val.is_data(e))) -> Comes(bs, gt.st(h, l, r, W.Leaf(e), n, i, ty, fs), W.Both(W.Leaf(e), e), fs):
  term.or(e, Comes(bs, gt.st(h, l, r, W.Leaf(e), n, i, ty, fs), W.Both(W.Leaf(e), e), fs),
    +te => Inr{Wf.get.leaf(bs, h, l, r, e, ty, W.Num(n), W.Num(i), Fl.Val.bool(Low(n, i)), fs, te, de)},
    +ne => Inl{Wr.wrong.run(2n, bs, gt.st(h, l, r, W.Leaf(e), n, i, ty, fs), Fl.Step.next{Got.leaf(e, ty, W.Num(n), W.Num(i), Fl.Val.bool(Low(n, i)), fs)}, {==}, no.at(bs, Got.leaf(e, ty, W.Num(n), W.Num(i), Fl.Val.bool(Low(n, i)), fs), ne))})

def Put.leaf(+e: Fl.Val, +ty: Fl.Val, +n: Fl.Val, +i: Fl.Val, +w: Fl.Val, +z: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.leaf(), [Sl.Loc(4n)]}, Sl.Code.both(8n, Sl.Loc(7n), 9n)}, E1(ty, E1(W.Leaf(e), E1(n, E1(i, E1(w, E1(z, E1(W.Leaf(e), E1(e, Fl.Val.nil{})))))))), fs}

def Put.last(+e: Fl.Val, +ty: Fl.Val, +n: Fl.Val, +i: Fl.Val, +w: Fl.Val, +z: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Sl.Code.both(8n, Sl.Loc(7n), 9n), E1(ty, E1(W.Leaf(e), E1(n, E1(i, E1(w, E1(z, E1(W.Leaf(e), E1(e, E1(W.Leaf(w), Fl.Val.nil{}))))))))), fs}

def pt.leaf(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +e: Fl.Val, +n: Nat, +i: Nat, +w: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>) -> Comes(bs, pt.st(h, l, r, W.Leaf(e), n, i, w, ty, fs), W.Both(W.Leaf(w), e), fs):
  term.or(w, Comes(bs, pt.st(h, l, r, W.Leaf(e), n, i, w, ty, fs), W.Both(W.Leaf(w), e), fs),
    +tw => term.or(e, Comes(bs, pt.st(h, l, r, W.Leaf(e), n, i, w, ty, fs), W.Both(W.Leaf(w), e), fs),
      +te => Inr{Wf.set.leaf(bs, h, l, r, e, ty, W.Num(n), W.Num(i), w, Fl.Val.bool(Low(n, i)), fs, te, tw)},
      +ne => Inl{Wr.wrong.run(2n, bs, pt.st(h, l, r, W.Leaf(e), n, i, w, ty, fs), Fl.Step.next{Put.leaf(e, ty, W.Num(n), W.Num(i), w, Fl.Val.bool(Low(n, i)), fs)}, {==},
        Wr.wrong.run(1n, bs, Fl.Step.next{Put.leaf(e, ty, W.Num(n), W.Num(i), w, Fl.Val.bool(Low(n, i)), fs)}, Fl.Step.next{Put.last(e, ty, W.Num(n), W.Num(i), w, Fl.Val.bool(Low(n, i)), fs)}, Wf.step.of(bs, Put.leaf(e, ty, W.Num(n), W.Num(i), w, Fl.Val.bool(Low(n, i)), fs), 0n, Wf.C1(w, tw)),
          no.at(bs, Put.last(e, ty, W.Num(n), W.Num(i), w, Fl.Val.bool(Low(n, i)), fs), no.fst(Fl.Val.is_term(e), True{}, ne))))}),
    +nw => Inl{(3n, Wf.set.leaf.wrong(bs, h, l, r, e, ty, W.Num(n), W.Num(i), w, Fl.Val.bool(Low(n, i)), fs, nw))})

# what a node says
def node.is(+k: List<&2, Word(8n)>, +m: Maybe<&2, Fl.Val>, +n: Nat, +x: Fl.Val, h: {Fl.Val.when(Sd.Name.is_eq(k, Fl.Name.node()) && Fl.Half.is(n, Hf(n)), m) == Some{x} : E.Mv()}) -> K.P2({k == Sl.Name.node() : List<&2, Word(8n)>}, {m == Some{x} : E.Mv()}):
  +A = Sd.Name.is_eq(k, Fl.Name.node())
  +B = Fl.Half.is(n, Hf(n))
  +p = {when.yes(A && B, m, x, h) : K.P2(W.T(A && B), {m == Some{x} : E.Mv()})}
  (name.is(k, Sl.Name.node(), K.and.l(A, B, K.p2.fst(W.T(A && B), {m == Some{x} : E.Mv()}, p))), K.p2.snd(W.T(A && B), {m == Some{x} : E.Mv()}, p))

# The whole walk
# --------------

def low.eq(+b: Bool, +n: Nat, +i: Nat, +f: W.Fits(n), +g: W.Fits(i), +e: {Nat.is_lt(i, Hf(n)) == b : Bool}) -> {Low(n, i) == b : Bool}:
  Equal.trans(Bool, Low(n, i), Nat.is_lt(i, Hf(n)), b, low.is(n, i, f, g), e)

def gt.go(+c: Bool, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +a: Fl.Val, +b: Fl.Val, +n: Nat, +i: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 5n, Sl.Code.get(h, l, r)), +fl: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fr: Wf.Is.at(bs, r, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +f: W.Fits(n), +g: W.Fits(i), +e: {Nat.is_lt(i, Hf(n)) == c : Bool},
  +q: {Fl.Pick.val(c, Fl.Val.look(a, Hf(n), i), Fl.Val.look(b, Hf(n), Nat.sub(i, Hf(n)))) == Some{x} : E.Mv()},
  low: @p: {Fl.Val.look(a, Hf(n), i) == Some{x} : E.Mv()} -> Comes(bs, gt.st(h, l, r, a, Hf(n), i, ty, Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs}), W.Both(a, x), Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs}),
  high: @p: {Fl.Val.look(b, Hf(n), Nat.sub(i, Hf(n))) == Some{x} : E.Mv()} -> @+j: W.Fits(Nat.sub(i, Hf(n))) -> Comes(bs, gt.st(h, l, r, b, Hf(n), Nat.sub(i, Hf(n)), ty, Con{Fl.Frame{r, E1(a, E1(ty, Fl.Val.nil{}))}, fs}), W.Both(b, x), Con{Fl.Frame{r, E1(a, E1(ty, Fl.Val.nil{}))}, fs})) -> Comes(bs, gt.st(h, l, r, W.Node(a, b), n, i, ty, fs), W.Both(W.Node(a, b), x), fs):
  match c:
    case True{}:
      comes.run(10n, bs, gt.st(h, l, r, W.Node(a, b), n, i, ty, fs), gt.st(h, l, r, a, Hf(n), i, ty, Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs}), W.Both(W.Node(a, b), x), fs, gt.low(bs, h, l, r, a, b, n, i, ty, fs, find, f, low.eq(True{}, n, i, f, g, e)),
        half.back(True{}, bs, l, a, b, x, ty, fs, fl, gt.st(h, l, r, a, Hf(n), i, ty, Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs}), low(q)))
    case False{}:
      +le = {K.lt.not(i, Hf(n), e) : W.T(Nat.is_le(Hf(n), i))}
      comes.run(12n, bs, gt.st(h, l, r, W.Node(a, b), n, i, ty, fs), gt.st(h, l, r, b, Hf(n), Nat.sub(i, Hf(n)), ty, Con{Fl.Frame{r, E1(a, E1(ty, Fl.Val.nil{}))}, fs}), W.Both(W.Node(a, b), x), fs, gt.high(bs, h, l, r, a, b, n, i, ty, fs, find, f, low.eq(False{}, n, i, f, g, e), le),
        half.back(False{}, bs, r, b, a, x, ty, fs, fr, gt.st(h, l, r, b, Hf(n), Nat.sub(i, Hf(n)), ty, Con{Fl.Frame{r, E1(a, E1(ty, Fl.Val.nil{}))}, fs}), high(q, fits.sub(i, Hf(n), le, g))))

def gt.one(+k: List<&2, Word(8n)>, +e: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +n: Nat, +i: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +ek: {k == Sl.Name.leaf() : List<&2, Word(8n)>}, +de: W.T(Fl.Val.is_data(e)), +ex: {e == x : Fl.Val}) -> Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}, x), fs):
  %ex : Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}, _), fs)
  %Equal.sym(List<&2, Word(8n)>, k, Sl.Name.leaf(), ek) : Comes(bs, gt.st(h, l, r, Fl.Val.ctor{_, E1(e, Fl.Val.nil{})}, n, i, ty, fs), W.Both(Fl.Val.ctor{_, E1(e, Fl.Val.nil{})}, e), fs)
  gt.leaf(bs, h, l, r, e, n, i, ty, fs, de)

def gt.two(+k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +n: Nat, +i: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, w: K.P2({k == Sl.Name.node() : List<&2, Word(8n)>}, {Fl.Pick.val(Nat.is_lt(i, Hf(n)), Fl.Val.look(a, Hf(n), i), Fl.Val.look(b, Hf(n), Nat.sub(i, Hf(n)))) == Some{x} : E.Mv()}),
  go: @+q: {Fl.Pick.val(Nat.is_lt(i, Hf(n)), Fl.Val.look(a, Hf(n), i), Fl.Val.look(b, Hf(n), Nat.sub(i, Hf(n)))) == Some{x} : E.Mv()} -> Comes(bs, gt.st(h, l, r, W.Node(a, b), n, i, ty, fs), W.Both(W.Node(a, b), x), fs)) -> Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, E1(a, E1(b, Fl.Val.nil{}))}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, E1(a, E1(b, Fl.Val.nil{}))}, x), fs):
  (+ek, +q) = w
  %Equal.sym(List<&2, Word(8n)>, k, Sl.Name.node(), ek) : Comes(bs, gt.st(h, l, r, Fl.Val.ctor{_, E1(a, E1(b, Fl.Val.nil{}))}, n, i, ty, fs), W.Both(Fl.Val.ctor{_, E1(a, E1(b, Fl.Val.nil{}))}, x), fs)
  go(q)

# LAW: the element that Val.look finds
def gt(v: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +n: Nat, +i: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 5n, Sl.Code.get(h, l, r)), +fl: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fr: Wf.Is.at(bs, r, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +f: W.Fits(n), +g: W.Fits(i), +q: {Fl.Val.look(v, n, i) == Some{x} : E.Mv()}) -> Comes(bs, gt.st(h, l, r, v, n, i, ty, fs), W.Both(v, x), fs):
  match v:
    case Fl.Val.ctor{+k, Fl.Val.con{+e, Fl.Val.nil{}}}:
      three({k == Sl.Name.leaf() : List<&2, Word(8n)>}, W.T(Fl.Val.is_data(e)), {e == x : Fl.Val}, Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}, x), fs), leaf.is(k, e, n, i, x, q), +ek => +de => +ex => gt.one(k, e, bs, h, l, r, n, i, ty, fs, x, ek, de, ex))
    case Fl.Val.ctor{+k, Fl.Val.con{+a, Fl.Val.con{+b, Fl.Val.nil{}}}}:
      gt.two(k, a, b, bs, h, l, r, n, i, ty, fs, x, node.is(k, Fl.Pick.val(Nat.is_lt(i, Hf(n)), Fl.Val.look(a, Hf(n), i), Fl.Val.look(b, Hf(n), Nat.sub(i, Hf(n)))), n, x, q),
        +q1 => gt.go(Nat.is_lt(i, Hf(n)), bs, h, l, r, a, b, n, i, ty, fs, x, find, fl, fr, f, g, {==}, q1,
          p => gt(a, bs, h, l, r, Hf(n), i, ty, Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs}, x, find, fl, fr, fits.hf(n, f), g, p),
          p => +j => gt(b, bs, h, l, r, Hf(n), Nat.sub(i, Hf(n)), ty, Con{Fl.Frame{r, E1(a, E1(ty, Fl.Val.nil{}))}, fs}, x, find, fl, fr, fits.hf(n, f), j, p)))
    case Fl.Val.lab{+a1}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.lab{a1}, n, i, ty, fs), W.Both(Fl.Val.lab{a1}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.lab{+a1}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.lab{a1}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.lab{a1}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.lab{+a1}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.lab{a1}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.lab{a1}}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.lab{+a1}}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.lab{a1}}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.lab{a1}}}}, x), fs), x, q)
    case Fl.Val.rfl{}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.rfl{}, n, i, ty, fs), W.Both(Fl.Val.rfl{}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.rfl{}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.rfl{}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.rfl{}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.rfl{}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.rfl{}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.rfl{}}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.rfl{}}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.rfl{}}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.rfl{}}}}, x), fs), x, q)
    case Fl.Val.opq{}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.opq{}, n, i, ty, fs), W.Both(Fl.Val.opq{}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.opq{}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.opq{}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.opq{}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.opq{}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.opq{}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.opq{}}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.opq{}}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.opq{}}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.opq{}}}}, x), fs), x, q)
    case Fl.Val.tup{+a1, +a2, +a3}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.tup{a1, a2, a3}, n, i, ty, fs), W.Both(Fl.Val.tup{a1, a2, a3}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.tup{+a1, +a2, +a3}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.tup{a1, a2, a3}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.tup{a1, a2, a3}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.tup{+a1, +a2, +a3}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.tup{a1, a2, a3}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.tup{a1, a2, a3}}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.tup{+a1, +a2, +a3}}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.tup{a1, a2, a3}}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.tup{a1, a2, a3}}}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.ctor{+a1, +a2}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.ctor{a1, a2}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.ctor{a1, a2}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.ctor{+a1, +a2}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.ctor{a1, a2}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.ctor{a1, a2}}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.ctor{+a1, +a2}}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.ctor{a1, a2}}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.ctor{a1, a2}}}}, x), fs), x, q)
    case Fl.Val.nat{+a1}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.nat{a1}, n, i, ty, fs), W.Both(Fl.Val.nat{a1}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.nat{+a1}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.nat{a1}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.nat{a1}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.nat{+a1}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.nat{a1}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.nat{a1}}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.nat{+a1}}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.nat{a1}}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.nat{a1}}}}, x), fs), x, q)
    case Fl.Val.u32{+a1}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.u32{a1}, n, i, ty, fs), W.Both(Fl.Val.u32{a1}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.u32{+a1}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.u32{a1}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.u32{a1}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.u32{+a1}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.u32{a1}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.u32{a1}}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.u32{+a1}}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.u32{a1}}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.u32{a1}}}}, x), fs), x, q)
    case Fl.Val.word{+a1, +a2}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.word{a1, a2}, n, i, ty, fs), W.Both(Fl.Val.word{a1, a2}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.word{+a1, +a2}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.word{a1, a2}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.word{a1, a2}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.word{+a1, +a2}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.word{a1, a2}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.word{a1, a2}}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.word{+a1, +a2}}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.word{a1, a2}}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.word{a1, a2}}}}, x), fs), x, q)
    case Fl.Val.odd{+a1}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.odd{a1}, n, i, ty, fs), W.Both(Fl.Val.odd{a1}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.odd{+a1}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.odd{a1}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.odd{a1}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.odd{+a1}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.odd{a1}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.odd{a1}}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.odd{+a1}}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.odd{a1}}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.odd{a1}}}}, x), fs), x, q)
    case Fl.Val.fun{+a1, +a2}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.fun{a1, a2}, n, i, ty, fs), W.Both(Fl.Val.fun{a1, a2}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.fun{+a1, +a2}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.fun{a1, a2}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.fun{a1, a2}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.fun{+a1, +a2}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.fun{a1, a2}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.fun{a1, a2}}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.fun{+a1, +a2}}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.fun{a1, a2}}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.fun{a1, a2}}}}, x), fs), x, q)
    case Fl.Val.exp{+a1, +a2}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.exp{a1, a2}, n, i, ty, fs), W.Both(Fl.Val.exp{a1, a2}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.exp{+a1, +a2}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.exp{a1, a2}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.exp{a1, a2}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.exp{+a1, +a2}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.exp{a1, a2}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.exp{a1, a2}}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.exp{+a1, +a2}}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.exp{a1, a2}}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.exp{a1, a2}}}}, x), fs), x, q)
    case Fl.Val.nil{}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.nil{}, n, i, ty, fs), W.Both(Fl.Val.nil{}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.nil{}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.nil{}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.nil{}}, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.con{+b3, +b4}}}}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.con{b3, b4}}}}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.con{b3, b4}}}}, x), fs), x, q)
    case Fl.Val.con{+b1, +b2}:
      E.none.at(Comes(bs, gt.st(h, l, r, Fl.Val.con{b1, b2}, n, i, ty, fs), W.Both(Fl.Val.con{b1, b2}, x), fs), x, q)

def pt.at(+lo: Bool, +bs: List<&2, Fl.Block>, +l: Nt.Fn, +a: Fl.Val, +b: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +u: Fl.Val, +m: Maybe<&2, Fl.Val>, +find: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(lo)), +t: Fl.Step,
  e: Hp.Ex(Fl.Val, +y => K.P2({m == Some{y} : E.Mv()}, {Wf.Halves(lo, y, b) == u : Fl.Val})), go: @+y: Fl.Val -> @+p: {m == Some{y} : E.Mv()} -> Comes(bs, t, W.Both(y, x), Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs})) -> Comes(bs, t, W.Both(u, x), fs):
  match e:
    case Tuple{+y, Tuple{+p, +j}}:
      %j : Comes(bs, t, W.Both(_, x), fs)
      half.back(lo, bs, l, y, b, x, ty, fs, find, t, go(y, p))

def pt.go(+c: Bool, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +a: Fl.Val, +b: Fl.Val, +n: Nat, +i: Nat, +w: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +u: Fl.Val, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +fl: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fr: Wf.Is.at(bs, r, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +f: W.Fits(n), +g: W.Fits(i), +e: {Nat.is_lt(i, Hf(n)) == c : Bool},
  +q: {Fl.Pick.val(c, Fl.Val.look(a, Hf(n), i), Fl.Val.look(b, Hf(n), Nat.sub(i, Hf(n)))) == Some{x} : E.Mv()}, +k: {Fl.Pick.val(c, Maybe.map(&2, Fl.Val, Fl.Val, a1 => Fl.Node.val(a1, b), Fl.Val.write(a, Hf(n), i, w)), Maybe.map(&2, Fl.Val, Fl.Val, b1 => Fl.Node.val(a, b1), Fl.Val.write(b, Hf(n), Nat.sub(i, Hf(n)), w))) == Some{u} : E.Mv()},
  low: @p: {Fl.Val.look(a, Hf(n), i) == Some{x} : E.Mv()} -> @+y: Fl.Val -> @+k1: {Fl.Val.write(a, Hf(n), i, w) == Some{y} : E.Mv()} -> Comes(bs, pt.st(h, l, r, a, Hf(n), i, w, ty, Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs}), W.Both(y, x), Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs}),
  high: @p: {Fl.Val.look(b, Hf(n), Nat.sub(i, Hf(n))) == Some{x} : E.Mv()} -> @+j: W.Fits(Nat.sub(i, Hf(n))) -> @+y: Fl.Val -> @+k1: {Fl.Val.write(b, Hf(n), Nat.sub(i, Hf(n)), w) == Some{y} : E.Mv()} -> Comes(bs, pt.st(h, l, r, b, Hf(n), Nat.sub(i, Hf(n)), w, ty, Con{Fl.Frame{r, E1(a, E1(ty, Fl.Val.nil{}))}, fs}), W.Both(y, x), Con{Fl.Frame{r, E1(a, E1(ty, Fl.Val.nil{}))}, fs})) -> Comes(bs, pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs), W.Both(u, x), fs):
  match c:
    case True{}:
      comes.run(10n, bs, pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs), pt.st(h, l, r, a, Hf(n), i, w, ty, Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs}), W.Both(u, x), fs, pt.low(bs, h, l, r, a, b, n, i, w, ty, fs, find, f, low.eq(True{}, n, i, f, g, e)),
        pt.at(True{}, bs, l, a, b, ty, fs, x, u, Fl.Val.write(a, Hf(n), i, w), fl, pt.st(h, l, r, a, Hf(n), i, w, ty, Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs}), map.l(Fl.Val.write(a, Hf(n), i, w), b, u, k), +y => +k1 => low(q, y, k1)))
    case False{}:
      +le = {K.lt.not(i, Hf(n), e) : W.T(Nat.is_le(Hf(n), i))}
      comes.run(12n, bs, pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs), pt.st(h, l, r, b, Hf(n), Nat.sub(i, Hf(n)), w, ty, Con{Fl.Frame{r, E1(a, E1(ty, Fl.Val.nil{}))}, fs}), W.Both(u, x), fs, pt.high(bs, h, l, r, a, b, n, i, w, ty, fs, find, f, low.eq(False{}, n, i, f, g, e), le),
        pt.at(False{}, bs, r, b, a, ty, fs, x, u, Fl.Val.write(b, Hf(n), Nat.sub(i, Hf(n)), w), fr, pt.st(h, l, r, b, Hf(n), Nat.sub(i, Hf(n)), w, ty, Con{Fl.Frame{r, E1(a, E1(ty, Fl.Val.nil{}))}, fs}), map.r(Fl.Val.write(b, Hf(n), Nat.sub(i, Hf(n)), w), a, u, k), +y => +k1 => high(q, fits.sub(i, Hf(n), le, g), y, k1)))

def pt.one(+k: List<&2, Word(8n)>, +e: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +n: Nat, +i: Nat, +w: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +u: Fl.Val, +ek: {k == Sl.Name.leaf() : List<&2, Word(8n)>}, +ex: {e == x : Fl.Val}, +j: {W.Leaf(w) == u : Fl.Val}) -> Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}, n, i, w, ty, fs), W.Both(u, x), fs):
  %j : Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}, n, i, w, ty, fs), W.Both(_, x), fs)
  %ex : Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}, n, i, w, ty, fs), W.Both(W.Leaf(w), _), fs)
  %Equal.sym(List<&2, Word(8n)>, k, Sl.Name.leaf(), ek) : Comes(bs, pt.st(h, l, r, Fl.Val.ctor{_, E1(e, Fl.Val.nil{})}, n, i, w, ty, fs), W.Both(W.Leaf(w), e), fs)
  pt.leaf(bs, h, l, r, e, n, i, w, ty, fs)

def leaf.put(+k: List<&2, Word(8n)>, +e: Fl.Val, +n: Nat, +i: Nat, +w: Fl.Val, +u: Fl.Val, h: {Fl.Val.write(Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}, n, i, w) == Some{u} : E.Mv()}) -> {W.Leaf(w) == u : Fl.Val}:
  +X = (Sd.Name.is_eq(k, Fl.Name.leaf()) && Nat.is_eq(n, 1n)) && Nat.is_eq(i, 0n)
  K.some.inj(Fl.Val, W.Leaf(w), u, K.p2.snd(W.T(X), {Some{W.Leaf(w)} == Some{u} : E.Mv()}, when.yes(X, Some{W.Leaf(w)}, u, h)))

def pt.two(+k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +n: Nat, +i: Nat, +w: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +u: Fl.Val, o: K.P2({k == Sl.Name.node() : List<&2, Word(8n)>}, {Fl.Pick.val(Nat.is_lt(i, Hf(n)), Fl.Val.look(a, Hf(n), i), Fl.Val.look(b, Hf(n), Nat.sub(i, Hf(n)))) == Some{x} : E.Mv()}), o2: K.P2({k == Sl.Name.node() : List<&2, Word(8n)>}, {Fl.Pick.val(Nat.is_lt(i, Hf(n)), Maybe.map(&2, Fl.Val, Fl.Val, a1 => Fl.Node.val(a1, b), Fl.Val.write(a, Hf(n), i, w)), Maybe.map(&2, Fl.Val, Fl.Val, b1 => Fl.Node.val(a, b1), Fl.Val.write(b, Hf(n), Nat.sub(i, Hf(n)), w))) == Some{u} : E.Mv()}),
  go: @+q: {Fl.Pick.val(Nat.is_lt(i, Hf(n)), Fl.Val.look(a, Hf(n), i), Fl.Val.look(b, Hf(n), Nat.sub(i, Hf(n)))) == Some{x} : E.Mv()} -> @+q2: {Fl.Pick.val(Nat.is_lt(i, Hf(n)), Maybe.map(&2, Fl.Val, Fl.Val, a1 => Fl.Node.val(a1, b), Fl.Val.write(a, Hf(n), i, w)), Maybe.map(&2, Fl.Val, Fl.Val, b1 => Fl.Node.val(a, b1), Fl.Val.write(b, Hf(n), Nat.sub(i, Hf(n)), w))) == Some{u} : E.Mv()} -> Comes(bs, pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs), W.Both(u, x), fs)) -> Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, E1(a, E1(b, Fl.Val.nil{}))}, n, i, w, ty, fs), W.Both(u, x), fs):
  (+ek, +q) = o
  (_, +q2) = o2
  %Equal.sym(List<&2, Word(8n)>, k, Sl.Name.node(), ek) : Comes(bs, pt.st(h, l, r, Fl.Val.ctor{_, E1(a, E1(b, Fl.Val.nil{}))}, n, i, w, ty, fs), W.Both(u, x), fs)
  go(q, q2)

# LAW: the array that Val.write makes, and the element that Val.look finds
def pt(v: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +n: Nat, +i: Nat, +w: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +u: Fl.Val, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +fl: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fr: Wf.Is.at(bs, r, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +f: W.Fits(n), +g: W.Fits(i), +q: {Fl.Val.look(v, n, i) == Some{x} : E.Mv()}, +k0: {Fl.Val.write(v, n, i, w) == Some{u} : E.Mv()}) -> Comes(bs, pt.st(h, l, r, v, n, i, w, ty, fs), W.Both(u, x), fs):
  match v:
    case Fl.Val.ctor{+k, Fl.Val.con{+e, Fl.Val.nil{}}}:
      three({k == Sl.Name.leaf() : List<&2, Word(8n)>}, W.T(Fl.Val.is_data(e)), {e == x : Fl.Val}, Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}, n, i, w, ty, fs), W.Both(u, x), fs), leaf.is(k, e, n, i, x, q), +ek => +de => +ex => pt.one(k, e, bs, h, l, r, n, i, w, ty, fs, x, u, ek, ex, leaf.put(k, e, n, i, w, u, k0)))
    case Fl.Val.ctor{+k, Fl.Val.con{+a, Fl.Val.con{+b, Fl.Val.nil{}}}}:
      pt.two(k, a, b, bs, h, l, r, n, i, w, ty, fs, x, u, node.is(k, Fl.Pick.val(Nat.is_lt(i, Hf(n)), Fl.Val.look(a, Hf(n), i), Fl.Val.look(b, Hf(n), Nat.sub(i, Hf(n)))), n, x, q), node.is(k, Fl.Pick.val(Nat.is_lt(i, Hf(n)), Maybe.map(&2, Fl.Val, Fl.Val, a1 => Fl.Node.val(a1, b), Fl.Val.write(a, Hf(n), i, w)), Maybe.map(&2, Fl.Val, Fl.Val, b1 => Fl.Node.val(a, b1), Fl.Val.write(b, Hf(n), Nat.sub(i, Hf(n)), w))), n, u, k0),
        +q1 => +k1 => pt.go(Nat.is_lt(i, Hf(n)), bs, h, l, r, a, b, n, i, w, ty, fs, x, u, find, fl, fr, f, g, {==}, q1, k1,
          p => +y => +k2 => pt(a, bs, h, l, r, Hf(n), i, w, ty, Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs}, x, y, find, fl, fr, fits.hf(n, f), g, p, k2),
          p => +j => +y => +k2 => pt(b, bs, h, l, r, Hf(n), Nat.sub(i, Hf(n)), w, ty, Con{Fl.Frame{r, E1(a, E1(ty, Fl.Val.nil{}))}, fs}, x, y, find, fl, fr, fits.hf(n, f), j, p, k2)))
    case Fl.Val.lab{+a1}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.lab{a1}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.lab{+a1}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.lab{a1}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.lab{+a1}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.lab{a1}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.lab{+a1}}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.lab{a1}}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.rfl{}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.rfl{}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.rfl{}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.rfl{}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.rfl{}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.rfl{}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.rfl{}}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.rfl{}}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.opq{}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.opq{}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.opq{}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.opq{}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.opq{}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.opq{}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.opq{}}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.opq{}}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.tup{+a1, +a2, +a3}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.tup{a1, a2, a3}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.tup{+a1, +a2, +a3}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.tup{a1, a2, a3}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.tup{+a1, +a2, +a3}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.tup{a1, a2, a3}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.tup{+a1, +a2, +a3}}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.tup{a1, a2, a3}}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.ctor{+a1, +a2}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.ctor{a1, a2}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.ctor{+a1, +a2}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.ctor{a1, a2}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.ctor{+a1, +a2}}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.ctor{a1, a2}}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.nat{+a1}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.nat{a1}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.nat{+a1}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.nat{a1}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.nat{+a1}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.nat{a1}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.nat{+a1}}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.nat{a1}}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.u32{+a1}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.u32{a1}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.u32{+a1}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.u32{a1}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.u32{+a1}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.u32{a1}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.u32{+a1}}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.u32{a1}}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.word{+a1, +a2}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.word{a1, a2}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.word{+a1, +a2}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.word{a1, a2}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.word{+a1, +a2}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.word{a1, a2}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.word{+a1, +a2}}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.word{a1, a2}}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.odd{+a1}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.odd{a1}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.odd{+a1}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.odd{a1}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.odd{+a1}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.odd{a1}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.odd{+a1}}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.odd{a1}}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.fun{+a1, +a2}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.fun{a1, a2}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.fun{+a1, +a2}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.fun{a1, a2}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.fun{+a1, +a2}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.fun{a1, a2}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.fun{+a1, +a2}}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.fun{a1, a2}}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.exp{+a1, +a2}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.exp{a1, a2}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.exp{+a1, +a2}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.exp{a1, a2}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.exp{+a1, +a2}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.exp{a1, a2}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.exp{+a1, +a2}}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.exp{a1, a2}}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.nil{}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.nil{}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.nil{}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.nil{}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.con{+b3, +b4}}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.con{b3, b4}}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.con{+b1, +b2}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.con{b1, b2}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)

# How many
# --------

def sz.st(+h: Nt.Fn, +l: Nt.Fn, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.Step:
  Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(v, Fl.Val.nil{})), fs}}

def Sized.at(+g: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +m: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Sl.Code.sized(g), E1(W.Both(x, W.Num(m)), E1(y, E1(ty, Fl.Val.nil{}))), fs}

def Sized.op(+x: Fl.Val, +y: Fl.Val, +m: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(4n), Sl.Loc(1n)]}, Sl.Code.prim(Nt.Prim.u32_shl{}, 5n, Sl.Loc(5n), Sl.Code.both(6n, Sl.Loc(7n), 8n))}, E1(W.Both(x, W.Num(m)), E1(y, E1(ty, E1(W.Both(x, W.Num(m)), E1(x, E1(W.Num(m), Fl.Val.nil{})))))), fs}

def sized.comes(+bs: List<&2, Fl.Block>, +g: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +m: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>) -> Comes(bs, Fl.Step.next{Sized.at(g, x, y, m, ty, fs)}, W.Both(W.Node(x, y), W.Num(Nat.double(m))), fs):
  term.or(x, Comes(bs, Fl.Step.next{Sized.at(g, x, y, m, ty, fs)}, W.Both(W.Node(x, y), W.Num(Nat.double(m))), fs),
    +hx => term.or(y, Comes(bs, Fl.Step.next{Sized.at(g, x, y, m, ty, fs)}, W.Both(W.Node(x, y), W.Num(Nat.double(m))), fs),
      +hy => Inr{(6n, (E1(W.Both(x, W.Num(m)), E1(y, E1(ty, E1(W.Both(x, W.Num(m)), E1(x, E1(W.Num(m), E1(W.Node(x, y), E1(W.Num(Nat.double(m)), E1(W.Both(W.Node(x, y), W.Num(Nat.double(m))), Fl.Val.nil{}))))))))), (Sl.Loc(8n), (Wf.sized.runs(bs, g, x, y, m, ty, fs, hx, hy), {==}))))},
      +ny => Inl{Wr.wrong.run(3n, bs, Fl.Step.next{Sized.at(g, x, y, m, ty, fs)}, Fl.Step.next{Sized.op(x, y, m, ty, fs)}, {==}, no.at(bs, Sized.op(x, y, m, ty, fs), no.snd(Fl.Val.is_term(x), Bool.and(Fl.Val.is_term(y), True{}), no.fst(Fl.Val.is_term(y), True{}, ny))))}),
    +nx => Inl{Wr.wrong.run(3n, bs, Fl.Step.next{Sized.at(g, x, y, m, ty, fs)}, Fl.Step.next{Sized.op(x, y, m, ty, fs)}, {==}, no.at(bs, Sized.op(x, y, m, ty, fs), no.fst(Fl.Val.is_term(x), Bool.and(Fl.Val.is_term(y), True{}), nx)))})

def sized.back(+bs: List<&2, Fl.Block>, +l: Nt.Fn, +g: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +m: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +find: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.sized(g)), +t: Fl.Step,
  c: Comes(bs, t, W.Both(x, W.Num(m)), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs})) -> Comes(bs, t, W.Both(W.Node(x, y), W.Num(Nat.double(m))), fs):
  comes.back(bs, t, W.Both(x, W.Num(m)), W.Both(W.Node(x, y), W.Num(Nat.double(m))), Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs, c, +e => +a => +at =>
    comes.run(1n, bs, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}}}, Fl.Step.next{Sized.at(g, x, y, m, ty, fs)}, W.Both(W.Node(x, y), W.Num(Nat.double(m))), fs,
      Wf.ret.enter(bs, e, a, W.Both(x, W.Num(m)), l, E1(y, E1(ty, Fl.Val.nil{})), fs, Fl.Block{l, Fl.Way.frame{}, 3n, Sl.Code.sized(g)}, at, find), sized.comes(bs, g, x, y, m, ty, fs)))

def Dm() -> Data:
  Maybe<&2, Nat>

def none.nat(-G: Type, -d: Nat, h: {None{} == Some{d} : Dm()}) -> G:
  K.none.some(Nat, G, d, h)

def depth.leaf(b: Bool, +d: Nat, h: {Fl.Depth.leaf(b) == Some{d} : Dm()}) -> K.P2(W.T(b), {0n == d : Nat}):
  match b:
    case True{}:
      ({==}, K.some.inj(Nat, 0n, d, h))
    case False{}:
      none.nat(K.P2(W.T(False{}), {0n == d : Nat}), d, h)

def depth.node(b: Bool, m: Dm(), +d: Nat, h: {Fl.Depth.node(b, m) == Some{d} : Dm()}) -> K.P2(W.T(b), Hp.Ex(Nat, +p => K.P2({m == Some{p} : Dm()}, {1n+p == d : Nat}))):
  match b m:
    case True{} Some{+p}:
      ({==}, (p, ({==}, K.some.inj(Nat, 1n+p, d, h))))
    case True{} None{}:
      none.nat(K.P2(W.T(True{}), Hp.Ex(Nat, +p => K.P2({None{} == Some{p} : Dm()}, {1n+p == d : Nat}))), d, h)
    case False{} +m0:
      none.nat(K.P2(W.T(False{}), Hp.Ex(Nat, +p => K.P2({m0 == Some{p} : Dm()}, {1n+p == d : Nat}))), d, h)

def sz.leaf(+k: List<&2, Word(8n)>, +e: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +d: Nat, o: K.P2(W.T(Sd.Name.is_eq(k, Fl.Name.leaf())), {0n == d : Nat})) -> Comes(bs, sz.st(h, l, Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}, ty, fs), W.Both(Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}, W.Num(W.Size(d))), fs):
  (hk, z) = o
  %z : Comes(bs, sz.st(h, l, Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}, ty, fs), W.Both(Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}, W.Num(W.Size(_))), fs)
  %Equal.sym(List<&2, Word(8n)>, k, Sl.Name.leaf(), name.is(k, Sl.Name.leaf(), hk)) : Comes(bs, sz.st(h, l, Fl.Val.ctor{_, E1(e, Fl.Val.nil{})}, ty, fs), W.Both(Fl.Val.ctor{_, E1(e, Fl.Val.nil{})}, W.Num(W.Size(0n))), fs)
  Inr{Wf.size.leaf(bs, h, l, e, ty, fs)}

def sz.node(+k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +g: Nt.Fn, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +d: Nat, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 2n, Sl.Code.size(h, l)), +fl: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.sized(g)),
  o: K.P2(W.T(Sd.Name.is_eq(k, Fl.Name.node())), Hp.Ex(Nat, +p => K.P2({Fl.Val.depth(a) == Some{p} : Dm()}, {1n+p == d : Nat}))),
  go: @+p: Nat -> @q: {Fl.Val.depth(a) == Some{p} : Dm()} -> Comes(bs, sz.st(h, l, a, ty, Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs}), W.Both(a, W.Num(W.Size(p))), Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs})) -> Comes(bs, sz.st(h, l, Fl.Val.ctor{k, E1(a, E1(b, Fl.Val.nil{}))}, ty, fs), W.Both(Fl.Val.ctor{k, E1(a, E1(b, Fl.Val.nil{}))}, W.Num(W.Size(d))), fs):
  match o:
    case Tuple{hk, Tuple{+p, Tuple{q, z}}}:
      %z : Comes(bs, sz.st(h, l, Fl.Val.ctor{k, E1(a, E1(b, Fl.Val.nil{}))}, ty, fs), W.Both(Fl.Val.ctor{k, E1(a, E1(b, Fl.Val.nil{}))}, W.Num(W.Size(_))), fs)
      %Equal.sym(List<&2, Word(8n)>, k, Sl.Name.node(), name.is(k, Sl.Name.node(), hk)) : Comes(bs, sz.st(h, l, Fl.Val.ctor{_, E1(a, E1(b, Fl.Val.nil{}))}, ty, fs), W.Both(Fl.Val.ctor{_, E1(a, E1(b, Fl.Val.nil{}))}, W.Num(W.Size(1n+p))), fs)
      comes.run(5n, bs, sz.st(h, l, W.Node(a, b), ty, fs), sz.st(h, l, a, ty, Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs}), W.Both(W.Node(a, b), W.Num(W.Size(1n+p))), fs, Wf.size.node(bs, h, l, a, b, ty, fs, find),
        sized.back(bs, l, g, a, b, W.Size(p), ty, fs, fl, sz.st(h, l, a, ty, Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs}), go(p, q)))

# LAW: the number of elements that Val.depth finds
def sz(v: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +g: Nt.Fn, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +d: Nat, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 2n, Sl.Code.size(h, l)), +fl: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.sized(g)), +q: {Fl.Val.depth(v) == Some{d} : Dm()}) -> Comes(bs, sz.st(h, l, v, ty, fs), W.Both(v, W.Num(W.Size(d))), fs):
  match v:
    case Fl.Val.ctor{+k, Fl.Val.con{+e, Fl.Val.nil{}}}:
      sz.leaf(k, e, bs, h, l, ty, fs, d, depth.leaf(Sd.Name.is_eq(k, Fl.Name.leaf()), d, q))
    case Fl.Val.ctor{+k, Fl.Val.con{+a, Fl.Val.con{+b, Fl.Val.nil{}}}}:
      sz.node(k, a, b, bs, h, l, g, ty, fs, d, find, fl, depth.node(Sd.Name.is_eq(k, Fl.Name.node()), Fl.Val.depth(a), d, q),
        +p => q1 => sz(a, bs, h, l, g, ty, Con{Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}, fs}, p, find, fl, q1))
    case Fl.Val.lab{+a1}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.lab{a1}, ty, fs), W.Both(Fl.Val.lab{a1}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.lab{+a1}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.lab{a1}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.lab{a1}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.lab{+a1}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.lab{a1}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.lab{a1}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.lab{+a1}}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.lab{a1}}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.lab{a1}}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.rfl{}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.rfl{}, ty, fs), W.Both(Fl.Val.rfl{}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.rfl{}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.rfl{}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.rfl{}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.rfl{}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.rfl{}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.rfl{}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.rfl{}}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.rfl{}}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.rfl{}}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.opq{}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.opq{}, ty, fs), W.Both(Fl.Val.opq{}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.opq{}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.opq{}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.opq{}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.opq{}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.opq{}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.opq{}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.opq{}}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.opq{}}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.opq{}}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.tup{+a1, +a2, +a3}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.tup{a1, a2, a3}, ty, fs), W.Both(Fl.Val.tup{a1, a2, a3}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.tup{+a1, +a2, +a3}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.tup{a1, a2, a3}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.tup{a1, a2, a3}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.tup{+a1, +a2, +a3}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.tup{a1, a2, a3}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.tup{a1, a2, a3}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.tup{+a1, +a2, +a3}}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.tup{a1, a2, a3}}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.tup{a1, a2, a3}}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.ctor{+a1, +a2}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.ctor{a1, a2}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.ctor{a1, a2}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.ctor{+a1, +a2}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.ctor{a1, a2}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.ctor{a1, a2}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.ctor{+a1, +a2}}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.ctor{a1, a2}}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.ctor{a1, a2}}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.nat{+a1}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.nat{a1}, ty, fs), W.Both(Fl.Val.nat{a1}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.nat{+a1}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.nat{a1}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.nat{a1}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.nat{+a1}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.nat{a1}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.nat{a1}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.nat{+a1}}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.nat{a1}}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.nat{a1}}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.u32{+a1}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.u32{a1}, ty, fs), W.Both(Fl.Val.u32{a1}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.u32{+a1}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.u32{a1}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.u32{a1}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.u32{+a1}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.u32{a1}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.u32{a1}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.u32{+a1}}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.u32{a1}}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.u32{a1}}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.word{+a1, +a2}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.word{a1, a2}, ty, fs), W.Both(Fl.Val.word{a1, a2}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.word{+a1, +a2}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.word{a1, a2}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.word{a1, a2}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.word{+a1, +a2}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.word{a1, a2}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.word{a1, a2}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.word{+a1, +a2}}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.word{a1, a2}}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.word{a1, a2}}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.odd{+a1}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.odd{a1}, ty, fs), W.Both(Fl.Val.odd{a1}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.odd{+a1}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.odd{a1}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.odd{a1}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.odd{+a1}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.odd{a1}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.odd{a1}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.odd{+a1}}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.odd{a1}}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.odd{a1}}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.fun{+a1, +a2}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.fun{a1, a2}, ty, fs), W.Both(Fl.Val.fun{a1, a2}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.fun{+a1, +a2}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.fun{a1, a2}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.fun{a1, a2}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.fun{+a1, +a2}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.fun{a1, a2}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.fun{a1, a2}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.fun{+a1, +a2}}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.fun{a1, a2}}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.fun{a1, a2}}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.exp{+a1, +a2}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.exp{a1, a2}, ty, fs), W.Both(Fl.Val.exp{a1, a2}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.exp{+a1, +a2}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.exp{a1, a2}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.exp{a1, a2}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.exp{+a1, +a2}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.exp{a1, a2}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.exp{a1, a2}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.exp{+a1, +a2}}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.exp{a1, a2}}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.exp{a1, a2}}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.nil{}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.nil{}, ty, fs), W.Both(Fl.Val.nil{}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.nil{}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.nil{}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.nil{}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.con{+b3, +b4}}}}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.con{b3, b4}}}}, ty, fs), W.Both(Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.con{b3, b4}}}}, W.Num(W.Size(d))), fs), d, q)
    case Fl.Val.con{+b1, +b2}:
      none.nat(Comes(bs, sz.st(h, l, Fl.Val.con{b1, b2}, ty, fs), W.Both(Fl.Val.con{b1, b2}, W.Num(W.Size(d))), fs), d, q)

def size.of(m: Dm(), +x: Fl.Val, h: {Fl.Size.of(m) == Some{x} : E.Mv()}) -> Hp.Ex(Nat, +d => K.P2({m == Some{d} : Dm()}, {W.Num(W.Size(d)) == x : Fl.Val})):
  match m:
    case Some{+d}:
      (d, ({==}, K.some.inj(Fl.Val, W.Num(W.Size(d)), x, K.p2.snd(W.T(Nat.is_lt(d, 32n)), {Some{W.Num(W.Size(d))} == Some{x} : E.Mv()}, when.yes(Nat.is_lt(d, 32n), Some{W.Num(W.Size(d))}, x, h)))))
    case None{}:
      E.none.at(Hp.Ex(Nat, +d => K.P2({None{} == Some{d} : Dm()}, {W.Num(W.Size(d)) == x : Fl.Val})), x, h)

def size.at(+v: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +g: Nt.Fn, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 2n, Sl.Code.size(h, l)), +fl: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.sized(g)), o: Hp.Ex(Nat, +d => K.P2({Fl.Val.depth(v) == Some{d} : Dm()}, {W.Num(W.Size(d)) == x : Fl.Val}))) -> Comes(bs, sz.st(h, l, v, ty, fs), W.Both(v, x), fs):
  match o:
    case Tuple{+d, Tuple{+q, +e}}:
      %e : Comes(bs, sz.st(h, l, v, ty, fs), W.Both(v, _), fs)
      sz(v, bs, h, l, g, ty, fs, d, find, fl, q)

# LAW: the size that Val.size gives
def size(+v: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +g: Nt.Fn, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 2n, Sl.Code.size(h, l)), +fl: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.sized(g)), +q: {Fl.Val.size(v) == Some{x} : E.Mv()}) -> Comes(bs, sz.st(h, l, v, ty, fs), W.Both(v, x), fs):
  size.at(v, bs, h, l, g, ty, fs, x, find, fl, size.of(Fl.Val.depth(v), x, q))
