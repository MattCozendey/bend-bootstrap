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
import ../../../Shared/proofs/lin.bend as L
import ./walk_val.bend as W
import ./walk_flow.bend as Wf
import ./walk_wrong.bend as Wr
import ./join_env.bend as E
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

def is_lt.U(i: Nat, +n: Nat) -> Bool:
  U32.is_lt(U32.sub(U.U(i), U32.shr(U.U(n))), U32.shr(U32.shr(U.U(n))))

def op.ctor() -> Fl.Code:
  Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(4n), Sl.Loc(1n)]}, Sl.Code.prim(Nt.Prim.u32_shl{}, 5n, Sl.Loc(5n), Sl.Code.both(6n, Sl.Loc(7n), 8n))}

def E1(+a: Fl.Val, rest: Fl.Val) -> Fl.Val:
  Fl.Val.con{a, rest}

def Frame.E1(l: Nt.Fn, y: Fl.Val, ty: Fl.Val) -> Fl.Frame:
  Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}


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
    case Inl{_}:
      r
    case Inr{Tuple{+m, Tuple{+x, Tuple{+a, Tuple{+g, +at}}}}}:
      comes.run(m, bs, t, Fl.Step.next{Fl.State{Fl.Code.ret{a}, x, Con{f, fs}}}, w, fs, g, back(x, a, at))

def no.at(+bs: List<&2, Fl.Block>, +s: Fl.State, h: K.No(Fl.State.is_fine(s))) -> Wr.Wrong(bs, Fl.Step.next{s}):
  (1n, (%Equal.sym(Bool, Fl.State.is_fine(s), False{}, h) : {Fl.State.run(0n, bs, Fl.State.step.if(_, bs, s)) == Fl.Step.wrong{} : Fl.Step}; Equal.sym(Fl.Step, Fl.Step.wrong{}, Fl.State.run(0n, bs, Fl.Step.wrong{}), Wf.end.wrong(0n, bs))))

def Yes(+v: Fl.Val) -> Data:
  K.Yes(Fl.Val.is_term(v))

def term.or(+v: Fl.Val, -G: Type, y: @+h: Yes(v) -> G, n: @+h: Wr.No(v) -> G) -> G:
  By.bool.of(Fl.Val.is_term(v), b => G, e => y(e), e => n(e))

# Back up
# -------

def Env6(+x: Fl.Val, +y: Fl.Val, +el: Fl.Val, +ty: Fl.Val) -> Fl.Val:
  E1(W.Both(x, el), E1(y, E1(ty, E1(W.Both(x, el), E1(x, E1(el, Fl.Val.nil{}))))))

def Back.op(+lo: Bool, +x: Fl.Val, +y: Fl.Val, +el: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Te.op.node(lo), Env6(x, y, el, ty), fs}

def Back.both(+lo: Bool, +x: Fl.Val, +y: Fl.Val, +el: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Sl.Code.both(6n, Sl.Loc(5n), 7n), Fl.Val.snoc(Env6(x, y, el, ty), Wf.Halves(lo, x, y)), fs}

def Back.at(+lo: Bool, +x: Fl.Val, +y: Fl.Val, +el: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Sl.Code.back(lo), E1(W.Both(x, el), E1(y, E1(ty, Fl.Val.nil{}))), fs}

# a return of a half to its frame
def half.back(+lo: Bool, +bs: List<&2, Fl.Block>, +l: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +el: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +find: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(lo)), +t: Fl.Step,
  r: Comes(bs, t, W.Both(x, el), Con{Frame.E1(l, y, ty), fs})) -> Comes(bs, t, W.Both(Wf.Halves(lo, x, y), el), fs):
  +t5 = Fl.Val.is_term(y)
  +t4 = Fl.Val.is_term(x)
  +t3 = W.Both(Wf.Halves(lo, x, y), el)
  +t2 = Back.op(lo, x, y, el, ty, fs)
  +t1: Fl.Step = Fl.Step.next{Back.at(lo, x, y, el, ty, fs)}
  -t7 = Comes(bs, t1, t3, fs)
  comes.back(bs, t, W.Both(x, el), t3, Frame.E1(l, y, ty), fs, r, +e => +a => +at =>
    comes.run(1n, bs, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, Con{Frame.E1(l, y, ty), fs}}}, t1, t3, fs,
      Wf.ret.enter(bs, e, a, W.Both(x, el), l, E1(y, E1(ty, Fl.Val.nil{})), fs, Fl.Block{l, Fl.Way.frame{}, 3n, Sl.Code.back(lo)}, at, find), term.or(x, t7, +hx => term.or(y, t7, +hy => term.or(el, t7, +he => Inr{By.bool(lo, lo6 => Wf.Reach(bs, Fl.Step.next{Back.at(lo6, x, y, el, ty, fs)}, W.Both(Wf.Halves(lo6, x, y), el), fs), (4n, (E1(W.Both(x, el), E1(y, E1(ty, E1(W.Both(x, el), E1(x, E1(el, E1(Wf.Halves(True{}, x, y), E1(W.Both(Wf.Halves(True{}, x, y), el), Fl.Val.nil{})))))))), (Sl.Loc(7n), (Wf.back.runs(True{}, bs, x, y, el, ty, fs, hx, hy, he), {==})))), (4n, (E1(W.Both(x, el), E1(y, E1(ty, E1(W.Both(x, el), E1(x, E1(el, E1(Wf.Halves(False{}, x, y), E1(W.Both(Wf.Halves(False{}, x, y), el), Fl.Val.nil{})))))))), (Sl.Loc(7n), (Wf.back.runs(False{}, bs, x, y, el, ty, fs, hx, hy, he), {==})))))}, +ne => (+t6 = Bo.and.fl(Fl.Val.is_term(el), True{}, ne); Inl{Wr.wrong.run(2n, bs, t1, Fl.Step.next{t2}, {==}, Wr.wrong.run(1n, bs, Fl.Step.next{t2}, Fl.Step.next{Back.both(lo, x, y, el, ty, fs)}, By.bool(lo, lo4 => {Fl.State.run(1n, bs, Fl.Step.next{Back.op(lo4, x, y, el, ty, fs)}) == Fl.Step.next{Back.both(lo4, x, y, el, ty, fs)} : Fl.Step}, Wf.step.of(bs, Back.op(True{}, x, y, el, ty, fs), 0n, Wf.C2(x, y, hx, hy)), Wf.step.of(bs, Back.op(False{}, x, y, el, ty, fs), 0n, Wf.C2(y, x, hy, hx))), no.at(bs, Back.both(lo, x, y, el, ty, fs), By.bool(lo, lo5 => K.No(Fl.State.is_fine(Back.both(lo5, x, y, el, ty, fs))), t6, t6))))})), +ny => Inl{Wr.wrong.run(2n, bs, t1, Fl.Step.next{t2}, {==}, no.at(bs, t2, By.bool(lo, lo3 => K.No(Fl.State.is_fine(Back.op(lo3, x, y, el, ty, fs))), Bo.and.fr(t4, Bool.and(t5, True{}), Bo.and.fl(t5, True{}, ny)), Bo.and.fl(t5, Bool.and(t4, True{}), ny))))}), +nx => Inl{Wr.wrong.run(2n, bs, t1, Fl.Step.next{t2}, {==}, no.at(bs, t2, By.bool(lo, lo2 => K.No(Fl.State.is_fine(Back.op(lo2, x, y, el, ty, fs))), Bo.and.fl(t4, Bool.and(t5, True{}), nx), Bo.and.fr(t5, Bool.and(t4, True{}), Bo.and.fl(t4, True{}, nx)))))})))

# Down
# ----

def Hf(+n: Nat) -> Nat:
  Nt.Nat.half(n)

def val.Hf(+i: Nat, +n: Nat, a: Fl.Val, b: Fl.Val) -> Maybe<&2, Fl.Val>:
  Fl.Pick.val(Nat.is_lt(i, Hf(n)), Fl.Val.look(a, Hf(n), i), Fl.Val.look(b, Hf(n), Nat.sub(i, Hf(n))))


def hf.eq(n: Nat) -> {Q.half(n) == Hf(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+m):
      %hf.eq(m) : {1n+Q.half(m) == 1n+_ : Nat}
      {==}

def shr.hf(+n: Nat, +f: W.Fits(n)) -> {U32.shr(U.U(n)) == U.U(Hf(n)) : U32}:
  %hf.eq(n) : {U32.shr(U.U(n)) == U.U(_) : U32}
  U321.shr.half(n, f)

def fits.hf(+n: Nat, +f: W.Fits(n)) -> W.Fits(Hf(n)):
  %hf.eq(n) : W.Fits(_)
  N.fits.le(32n, Q.half(n), n, Q.half.le(n), f)

def fits.sub(+i: Nat, +h: Nat, +l: K.Yes(Nat.is_le(h, i)), +f: W.Fits(i)) -> W.Fits(Nat.sub(i, h)):
  N.fits.le(32n, Nat.sub(i, h), i, (+j = Nat.sub(i, h); (%{K.le.sub(h, i, l) : {Nat.add(h, j) == i : Nat}} : K.Yes(Nat.is_le(j, _)); L.le.up(h, j))), f)

# whether i is in the first half of n
def Low(+n: Nat, +i: Nat) -> Bool:
  U32.is_lt(U.U(i), U32.shr(U.U(n)))

# Inversions
# ----------

def when.yes(b: Bool, +m: Maybe<&2, Fl.Val>, +x: Fl.Val, h: {Fl.Val.when(b, m) == Some{x} : E.Mv()}) -> K.P2(K.Yes(b), {m == Some{x} : E.Mv()}):
  match b:
    case True{}:
      ({==}, h)
    case False{}:
      E.none.at(K.P2(K.Yes(b), {m == Some{x} : E.Mv()}), x, h)

def name.is(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: K.Yes(Sd.Name.is_eq(j, k))) -> {j == k : List<&2, Word(8n)>}:
  Np.same.eq(j, k, (%Equal.sym(Bool, Nm.Name.same(j, k), Sd.Name.is_eq(j, k), Np.same.is(j, k)) : K.Yes(_); h))

def gt.st(+h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +v: Fl.Val, +n: Nat, +i: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.Step:
  Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(v, E1(W.Num(n), E1(W.Num(i), E1(Fl.Val.bool(Low(n, i)), Fl.Val.nil{}))))), fs}}

def at.Comes(-bs: List<&2, Fl.Block>, -h: Nt.Fn, -l: Nt.Fn, -r: Nt.Fn, -v: Fl.Val, -n: Nat, -i: Nat, -ty: Fl.Val, -fs: List<&2, Fl.Frame>, -x: Fl.Val, q: {None{} == Some{x} : E.Mv()}) -> Comes(bs, gt.st(h, l, r, v, n, i, ty, fs), W.Both(v, x), fs):
  E.none.at(Comes(bs, gt.st(h, l, r, v, n, i, ty, fs), W.Both(v, x), fs), x, q)


def pt.st(+h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +v: Fl.Val, +n: Nat, +i: Nat, +w: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.Step:
  Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(v, E1(W.Num(n), E1(W.Num(i), E1(w, E1(Fl.Val.bool(Low(n, i)), Fl.Val.nil{})))))), fs}}

def pt.low(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +a: Fl.Val, +b: Fl.Val, +n: Nat, +i: Nat, +w: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +f: W.Fits(n), +z: K.Yes(Low(n, i))) ->
  {Fl.State.run(10n, bs, pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs)) == pt.st(h, l, r, a, Hf(n), i, w, ty, Con{Frame.E1(l, b, ty), fs}) : Fl.Step}:
  %shr.hf(n, f) : {Fl.State.run(10n, bs, pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs)) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(a, E1(Fl.Val.u32{_}, E1(W.Num(i), E1(w, E1(Fl.Val.bool(U32.is_lt(U.U(i), U32.shr(_))), Fl.Val.nil{})))))), Con{Frame.E1(l, b, ty), fs}}} : Fl.Step}
  %Equal.sym(Bool, Low(n, i), True{}, z) : {Fl.State.run(10n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(a, b), E1(W.Num(n), E1(W.Num(i), E1(w, E1(Fl.Val.bool(_), Fl.Val.nil{})))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(a, E1(Fl.Val.u32{U32.shr(U.U(n))}, E1(W.Num(i), E1(w, E1(Fl.Val.bool(U32.is_lt(U.U(i), U32.shr(U32.shr(U.U(n))))), Fl.Val.nil{})))))), Con{Frame.E1(l, b, ty), fs}}} : Fl.Step}
  Wf.set.low(bs, h, l, r, a, b, ty, U.U(n), U.U(i), w, fs, find)

def pt.high(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +a: Fl.Val, +b: Fl.Val, +n: Nat, +i: Nat, +w: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +f: W.Fits(n), +z: K.No(Low(n, i)), +le: K.Yes(Nat.is_le(Hf(n), i))) ->
  {Fl.State.run(12n, bs, pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs)) == pt.st(h, l, r, b, Hf(n), Nat.sub(i, Hf(n)), w, ty, Con{Frame.E1(r, a, ty), fs}) : Fl.Step}:
  -t2 = Sl.Code.set(h, l, r)
  -t1 = Fl.State.run(12n, bs, pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs))
  %U.sub(i, Hf(n), le) : {t1 == Fl.Step.next{Fl.State{t2, E1(ty, E1(b, E1(W.Num(Hf(n)), E1(Fl.Val.u32{_}, E1(w, E1(Fl.Val.bool(U32.is_lt(_, U32.shr(U.U(Hf(n))))), Fl.Val.nil{})))))), Con{Frame.E1(r, a, ty), fs}}} : Fl.Step}
  %shr.hf(n, f) : {t1 == Fl.Step.next{Fl.State{t2, E1(ty, E1(b, E1(Fl.Val.u32{_}, E1(Fl.Val.u32{U32.sub(U.U(i), _)}, E1(w, E1(Fl.Val.bool(U32.is_lt(U32.sub(U.U(i), _), U32.shr(_))), Fl.Val.nil{})))))), Con{Frame.E1(r, a, ty), fs}}} : Fl.Step}
  %Equal.sym(Bool, Low(n, i), False{}, z) : {Fl.State.run(12n, bs, Fl.Step.next{Fl.State{t2, E1(ty, E1(W.Node(a, b), E1(W.Num(n), E1(W.Num(i), E1(w, E1(Fl.Val.bool(_), Fl.Val.nil{})))))), fs}}) == Fl.Step.next{Fl.State{t2, E1(ty, E1(b, E1(Fl.Val.u32{U32.shr(U.U(n))}, E1(Fl.Val.u32{U32.sub(U.U(i), U32.shr(U.U(n)))}, E1(w, E1(Fl.Val.bool(is_lt.U(i, n)), Fl.Val.nil{})))))), Con{Frame.E1(r, a, ty), fs}}} : Fl.Step}
  Wf.set.high(bs, h, l, r, a, b, ty, U.U(n), U.U(i), w, fs, find)

# At the element
# --------------

def three(-A: Data, -B: Data, -C: Data, -G: Type, +p: K.P2(A, K.P2(B, C)), k: @+a: A -> @+b: B -> @+c: C -> G) -> G:
  k(K.p2.fst(A, K.P2(B, C), p), K.p2.fst(B, C, K.p2.snd(A, K.P2(B, C), p)), K.p2.snd(B, C, K.p2.snd(A, K.P2(B, C), p)))

# what a leaf says
def leaf.is(+k: List<&2, Word(8n)>, +e: Fl.Val, +n: Nat, +i: Nat, +x: Fl.Val, h: {Fl.Val.look(Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}, n, i) == Some{x} : E.Mv()}) -> K.P2({k == Sl.Name.leaf() : List<&2, Word(8n)>}, K.P2(K.Yes(Fl.Val.is_data(e)), {e == x : Fl.Val})):
  +A = Sd.Name.is_eq(k, Fl.Name.leaf())
  +B = Nat.is_eq(n, 1n)
  +C = Nat.is_eq(i, 0n)
  +D = Fl.Val.is_data(e)
  +X = ((A && B) && C) && D
  +p = {when.yes(X, Some{e}, x, h) : K.P2(K.Yes(X), {Some{e} == Some{x} : E.Mv()})}
  +q = {K.p2.fst(K.Yes(X), {Some{e} == Some{x} : E.Mv()}, p) : K.Yes(X)}
  (name.is(k, Sl.Name.leaf(), K.and.l(A, B, K.and.l(A && B, C, K.and.l((A && B) && C, D, q)))), (K.and.r((A && B) && C, D, q), K.some.inj(Fl.Val, e, x, K.p2.snd(K.Yes(X), {Some{e} == Some{x} : E.Mv()}, p))))

# what a node says
def node.is(+k: List<&2, Word(8n)>, +m: Maybe<&2, Fl.Val>, +n: Nat, +x: Fl.Val, h: {Fl.Val.when(Sd.Name.is_eq(k, Fl.Name.node()) && Fl.Half.is(n, Hf(n)), m) == Some{x} : E.Mv()}) -> K.P2({k == Sl.Name.node() : List<&2, Word(8n)>}, {m == Some{x} : E.Mv()}):
  +A = Sd.Name.is_eq(k, Fl.Name.node())
  +B = Fl.Half.is(n, Hf(n))
  +p = {when.yes(A && B, m, x, h) : K.P2(K.Yes(A && B), {m == Some{x} : E.Mv()})}
  (name.is(k, Sl.Name.node(), K.and.l(A, B, K.p2.fst(K.Yes(A && B), {m == Some{x} : E.Mv()}, p))), K.p2.snd(K.Yes(A && B), {m == Some{x} : E.Mv()}, p))

# The whole walk
# --------------

def low.eq(+b: Bool, +n: Nat, +i: Nat, +f: W.Fits(n), +g: W.Fits(i), +e: {Nat.is_lt(i, Hf(n)) == b : Bool}) -> {Low(n, i) == b : Bool}:
  %e : {Low(n, i) == _ : Bool}
  (%Equal.sym(U32, U32.shr(U.U(n)), U.U(Hf(n)), shr.hf(n, f)) : {U32.is_lt(U.U(i), _) == Nat.is_lt(i, Hf(n)) : Bool}; U321.lt.nat(i, Hf(n), g, fits.hf(n, f)))

# LAW: the element that Val.look finds
def gt(v: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +n: Nat, +i: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 5n, Sl.Code.get(h, l, r)), +fl: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fr: Wf.Is.at(bs, r, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +f: W.Fits(n), +g: W.Fits(i), +q: {Fl.Val.look(v, n, i) == Some{x} : E.Mv()}) -> Comes(bs, gt.st(h, l, r, v, n, i, ty, fs), W.Both(v, x), fs):
  match v:
    case Fl.Val.ctor{+k, Fl.Val.con{+e, Fl.Val.nil{}}}:
      +t2 = {Fl.State{Fl.Code.data{Sl.Loc(6n), Sl.Code.both(5n, Sl.Loc(6n), 7n)}, E1(ty, E1(W.Leaf(e), E1(W.Num(n), E1(W.Num(i), E1(Fl.Val.bool(Low(n, i)), E1(W.Leaf(e), E1(e, Fl.Val.nil{}))))))), fs} : Fl.State}
      -t1: Fl.Val = Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}
      three({k == Sl.Name.leaf() : List<&2, Word(8n)>}, K.Yes(Fl.Val.is_data(e)), {e == x : Fl.Val}, Comes(bs, gt.st(h, l, r, t1, n, i, ty, fs), W.Both(t1, x), fs), leaf.is(k, e, n, i, x, q), ek => de => ex => (%ex : Comes(bs, gt.st(h, l, r, t1, n, i, ty, fs), W.Both(t1, _), fs); %Equal.sym(List<&2, Word(8n)>, k, Sl.Name.leaf(), ek) : Comes(bs, gt.st(h, l, r, Fl.Val.ctor{_, E1(e, Fl.Val.nil{})}, n, i, ty, fs), W.Both(Fl.Val.ctor{_, E1(e, Fl.Val.nil{})}, e), fs); term.or(e, Comes(bs, gt.st(h, l, r, W.Leaf(e), n, i, ty, fs), W.Both(W.Leaf(e), e), fs), te => Inr{(+t3 = Sl.Code.both(5n, Sl.Loc(6n), 7n); +t2 = Wf.E1(ty, Wf.E1(W.Leaf(e), Wf.E1(W.Num(n), Wf.E1(W.Num(i), Wf.E1(Fl.Val.bool(Low(n, i)), Wf.E1(W.Leaf(e), Wf.E1(e, Wf.E1(W.Both(W.Leaf(e), e), Fl.Val.nil{})))))))); +t1 = Wf.E1(ty, Wf.E1(W.Leaf(e), Wf.E1(W.Num(n), Wf.E1(W.Num(i), Wf.E1(Fl.Val.bool(Low(n, i)), Wf.E1(W.Leaf(e), Wf.E1(e, Fl.Val.nil{}))))))); +t4: Fl.State = Fl.State{t3, t1, fs}; (4n, (t2, (Sl.Loc(7n), (Equal.trans(Fl.Step, Fl.State.run(2n, bs, Fl.Step.next{Fl.State{Fl.Code.data{Sl.Loc(6n), t3}, t1, fs}}), Fl.State.run(1n, bs, Fl.Step.next{t4}), Fl.Step.next{Fl.State{Fl.Code.ret{Sl.Loc(7n)}, t2, fs}}, Wf.chain(bs, Fl.State{Fl.Code.data{Sl.Loc(6n), t3}, t1, fs}, t4, 1n, te, Wf.data.step(bs, e, t4, de)), Wf.chain(bs, t4, Fl.State{Fl.Code.ret{Sl.Loc(7n)}, t2, fs}, 0n, Wf.C1(e, te), {==})), {==})))))}, ne => Inl{Wr.wrong.run(2n, bs, gt.st(h, l, r, W.Leaf(e), n, i, ty, fs), Fl.Step.next{t2}, {==}, no.at(bs, t2, ne))})))
    case Fl.Val.ctor{+k, Fl.Val.con{+a, Fl.Val.con{+b, Fl.Val.nil{}}}}:
      +t19 = W.Both(W.Node(a, b), x)
      -t17 = Fl.Val.bool(is_lt.U(i, n))
      +t14 = Wf.E1(Fl.Val.u32{U32.shr(U32.shr(U.U(n)))}, Fl.Val.nil{})
      +t12 = Frame.E1(l, b, ty)
      +t18 = gt.st(h, l, r, a, Hf(n), i, ty, Con{t12, fs})
      -t11 = E1(a, E1(b, Fl.Val.nil{}))
      +t10: Fl.Val = Fl.Val.u32{U32.sub(U.U(i), U32.shr(U.U(n)))}
      +t9 = Frame.E1(r, a, ty)
      +t13 = gt.st(h, l, r, b, Hf(n), Nat.sub(i, Hf(n)), ty, Con{t9, fs})
      -t8 = Fl.Val.bool(U32.is_lt(U.U(i), U32.shr(U32.shr(U.U(n)))))
      +t7: Fl.Val = Fl.Val.u32{U32.shr(U.U(n))}
      +t6 = gt.st(h, l, r, W.Node(a, b), n, i, ty, fs)
      -t5 = Sl.Code.get(h, l, r)
      -t4 = Wf.E1(ty, Wf.E1(b, Wf.E1(t7, Wf.E1(t10, Wf.E1(t17, Fl.Val.nil{})))))
      -t16: Fl.Step = Fl.Step.next{Fl.State{t5, t4, Con{Wf.Frame.E1(r, a, ty), fs}}}
      -t3 = Wf.E1(ty, Wf.E1(a, Wf.E1(t7, Wf.E1(Fl.Val.u32{U.U(i)}, Wf.E1(t8, Fl.Val.nil{})))))
      -t15: Fl.Step = Fl.Step.next{Fl.State{t5, t3, Con{Wf.Frame.E1(l, b, ty), fs}}}
      {\{Tuple: ek2 => q3 => (%Equal.sym(List<&2, Word(8n)>, k, Sl.Name.node(), ek2) : Comes(bs, gt.st(h, l, r, Fl.Val.ctor{_, t11}, n, i, ty, fs), W.Both(Fl.Val.ctor{_, t11}, x), fs); By.bool.of(Nat.is_lt(i, Hf(n)), c => @+q2: {Fl.Pick.val(c, Fl.Val.look(a, Hf(n), i), Fl.Val.look(b, Hf(n), Nat.sub(i, Hf(n)))) == Some{x} : E.Mv()} -> Comes(bs, t6, t19, fs), +e2 => +q2 => comes.run(10n, bs, t6, t18, t19, fs, (%shr.hf(n, f) : {Fl.State.run(10n, bs, t6) == Fl.Step.next{Fl.State{t5, E1(ty, E1(a, E1(Fl.Val.u32{_}, E1(W.Num(i), E1(Fl.Val.bool(U32.is_lt(U.U(i), U32.shr(_))), Fl.Val.nil{}))))), Con{t12, fs}}} : Fl.Step}; %Equal.sym(Bool, Low(n, i), True{}, low.eq(True{}, n, i, f, g, e2)) : {Fl.State.run(10n, bs, Fl.Step.next{Fl.State{t5, E1(ty, E1(W.Node(a, b), E1(W.Num(n), E1(W.Num(i), E1(Fl.Val.bool(_), Fl.Val.nil{}))))), fs}}) == Fl.Step.next{Fl.State{t5, E1(ty, E1(a, E1(t7, E1(W.Num(i), E1(t8, Fl.Val.nil{}))))), Con{t12, fs}}} : Fl.Step}; (+e = Wf.E1(ty, Wf.E1(W.Node(a, b), Wf.E1(Fl.Val.u32{U.U(n)}, Wf.E1(Fl.Val.u32{U.U(i)}, Wf.E1(Fl.Val.bool(True{}), Wf.E1(W.Node(a, b), Wf.E1(a, Wf.E1(b, Wf.E1(Fl.Val.bool(True{}), Wf.E1(t7, t14)))))))))); %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, Fl.Pick.atom(U32.is_lt(U.U(i), U32.shr(U32.shr(U.U(n)))), Sl.Atom.bool(True{}), Sl.Atom.bool(False{}))), Some{t8}, Wf.pick.val(U32.is_lt(U.U(i), U32.shr(U32.shr(U.U(n)))), e)) : {Fl.State.run(2n, bs, Fl.Step.with(_, v => Fl.Step.next{Fl.State{Fl.Code.push{l, [Sl.Loc(7n), Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(0n), Sl.Loc(6n), Sl.Loc(9n), Sl.Loc(3n), Sl.Loc(11n)]}}, Fl.Val.snoc(e, v), fs}})) == t15 : Fl.Step}; %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, h), Some{Fl.Block{h, Fl.Way.run{}, 5n, t5}}, find) : {Fl.Step.enter(_, Fl.Way.run{}, t3, Con{Wf.Frame.E1(l, b, ty), fs}) == t15 : Fl.Step}; {==})), half.back(True{}, bs, l, a, b, x, ty, fs, fl, t18, gt(a, bs, h, l, r, Hf(n), i, ty, Con{t12, fs}, x, find, fl, fr, fits.hf(n, f), g, q2))), +e2 => q2 => (+le = {K.lt.not(i, Hf(n), e2) : K.Yes(Nat.is_le(Hf(n), i))}; comes.run(12n, bs, t6, t13, t19, fs, (%U.sub(i, Hf(n), le) : {Fl.State.run(12n, bs, t6) == Fl.Step.next{Fl.State{t5, E1(ty, E1(b, E1(W.Num(Hf(n)), E1(Fl.Val.u32{_}, E1(Fl.Val.bool(U32.is_lt(_, U32.shr(U.U(Hf(n))))), Fl.Val.nil{}))))), Con{t9, fs}}} : Fl.Step}; %shr.hf(n, f) : {Fl.State.run(12n, bs, t6) == Fl.Step.next{Fl.State{t5, E1(ty, E1(b, E1(Fl.Val.u32{_}, E1(Fl.Val.u32{U32.sub(U.U(i), _)}, E1(Fl.Val.bool(U32.is_lt(U32.sub(U.U(i), _), U32.shr(_))), Fl.Val.nil{}))))), Con{t9, fs}}} : Fl.Step}; %Equal.sym(Bool, Low(n, i), False{}, low.eq(False{}, n, i, f, g, e2)) : {Fl.State.run(12n, bs, Fl.Step.next{Fl.State{t5, E1(ty, E1(W.Node(a, b), E1(W.Num(n), E1(W.Num(i), E1(Fl.Val.bool(_), Fl.Val.nil{}))))), fs}}) == Fl.Step.next{Fl.State{t5, E1(ty, E1(b, E1(t7, E1(t10, E1(t17, Fl.Val.nil{}))))), Con{t9, fs}}} : Fl.Step}; (+e = Wf.E1(ty, Wf.E1(W.Node(a, b), Wf.E1(Fl.Val.u32{U.U(n)}, Wf.E1(Fl.Val.u32{U.U(i)}, Wf.E1(Fl.Val.bool(False{}), Wf.E1(W.Node(a, b), Wf.E1(a, Wf.E1(b, Wf.E1(Fl.Val.bool(False{}), Wf.E1(t7, Wf.E1(t10, t14))))))))))); %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, Fl.Pick.atom(is_lt.U(i, n), Sl.Atom.bool(True{}), Sl.Atom.bool(False{}))), Some{t17}, Wf.pick.val(is_lt.U(i, n), e)) : {Fl.State.run(2n, bs, Fl.Step.with(_, v => Fl.Step.next{Fl.State{Fl.Code.push{r, [Sl.Loc(6n), Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(0n), Sl.Loc(7n), Sl.Loc(9n), Sl.Loc(10n), Sl.Loc(12n)]}}, Fl.Val.snoc(e, v), fs}})) == t16 : Fl.Step}; %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, h), Some{Fl.Block{h, Fl.Way.run{}, 5n, t5}}, find) : {Fl.Step.enter(_, Fl.Way.run{}, t4, Con{Wf.Frame.E1(r, a, ty), fs}) == t16 : Fl.Step}; {==})), half.back(False{}, bs, r, b, a, x, ty, fs, fr, t13, gt(b, bs, h, l, r, Hf(n), Nat.sub(i, Hf(n)), ty, Con{t9, fs}, x, find, fl, fr, fits.hf(n, f), fits.sub(i, Hf(n), le, g), q2)))))(q3)); \{}} : @w2: K.P2({k == Sl.Name.node() : List<&2, Word(8n)>}, {val.Hf(i, n, a, b) == Some{x} : E.Mv()}) -> Comes(bs, gt.st(h, l, r, Fl.Val.ctor{k, t11}, n, i, ty, fs), W.Both(Fl.Val.ctor{k, t11}, x), fs)}(node.is(k, val.Hf(i, n, a, b), n, x, q))
    case Fl.Val.lab{+a1}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.lab{+a1}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.lab{+a1}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.lab{+a1}}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.rfl{}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.rfl{}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.rfl{}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.rfl{}}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.opq{}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.opq{}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.opq{}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.opq{}}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.tup{+a1, +a2, +a3}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.tup{+a1, +a2, +a3}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.tup{+a1, +a2, +a3}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.tup{+a1, +a2, +a3}}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.ctor{+a1, +a2}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.ctor{+a1, +a2}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.ctor{+a1, +a2}}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.nat{+a1}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.nat{+a1}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.nat{+a1}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.nat{+a1}}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.u32{+a1}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.u32{+a1}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.u32{+a1}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.u32{+a1}}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.word{+a1, +a2}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.word{+a1, +a2}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.word{+a1, +a2}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.word{+a1, +a2}}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.odd{+a1}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.odd{+a1}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.odd{+a1}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.odd{+a1}}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.fun{+a1, +a2}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.fun{+a1, +a2}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.fun{+a1, +a2}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.fun{+a1, +a2}}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.exp{+a1, +a2}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.exp{+a1, +a2}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.exp{+a1, +a2}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.exp{+a1, +a2}}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.nil{}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.nil{}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.con{+b3, +b4}}}}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)
    case Fl.Val.con{+b1, +b2}:
      at.Comes(bs, h, l, r, v, n, i, ty, fs, x, q)

def pt.at(+lo: Bool, +bs: List<&2, Fl.Block>, +l: Nt.Fn, +a: Fl.Val, +b: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +u: Fl.Val, +m: Maybe<&2, Fl.Val>, +find: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(lo)), +t: Fl.Step,
  e: Hp.Ex(Fl.Val, +y => K.P2({m == Some{y} : E.Mv()}, {Wf.Halves(lo, y, b) == u : Fl.Val})), go: @+y: Fl.Val -> @+p: {m == Some{y} : E.Mv()} -> Comes(bs, t, W.Both(y, x), Con{Frame.E1(l, b, ty), fs})) -> Comes(bs, t, W.Both(u, x), fs):
  match e:
    case Tuple{+y, Tuple{+p, +j}}:
      %j : Comes(bs, t, W.Both(_, x), fs)
      half.back(lo, bs, l, y, b, x, ty, fs, find, t, go(y, p))

def leaf.put(+k: List<&2, Word(8n)>, +e: Fl.Val, +n: Nat, +i: Nat, +w: Fl.Val, +u: Fl.Val, h: {Fl.Val.write(Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}, n, i, w) == Some{u} : E.Mv()}) -> {W.Leaf(w) == u : Fl.Val}:
  +X = (Sd.Name.is_eq(k, Fl.Name.leaf()) && Nat.is_eq(n, 1n)) && Nat.is_eq(i, 0n)
  K.some.inj(Fl.Val, W.Leaf(w), u, K.p2.snd(K.Yes(X), {Some{W.Leaf(w)} == Some{u} : E.Mv()}, when.yes(X, Some{W.Leaf(w)}, u, h)))

def Put.leaf(+e: Fl.Val, +ty: Fl.Val, +n: Fl.Val, +i: Fl.Val, +w: Fl.Val, +z: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.leaf(), [Sl.Loc(4n)]}, Sl.Code.both(8n, Sl.Loc(7n), 9n)}, E1(ty, E1(W.Leaf(e), E1(n, E1(i, E1(w, E1(z, E1(W.Leaf(e), E1(e, Fl.Val.nil{})))))))), fs}

def Put.last(+e: Fl.Val, +ty: Fl.Val, +n: Fl.Val, +i: Fl.Val, +w: Fl.Val, +z: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Sl.Code.both(8n, Sl.Loc(7n), 9n), E1(ty, E1(W.Leaf(e), E1(n, E1(i, E1(w, E1(z, E1(W.Leaf(e), E1(e, E1(W.Leaf(w), Fl.Val.nil{}))))))))), fs}

# LAW: the array that Val.write makes, and the element that Val.look finds
def pt(v: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +n: Nat, +i: Nat, +w: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +u: Fl.Val, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +fl: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fr: Wf.Is.at(bs, r, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +f: W.Fits(n), +g: W.Fits(i), +q: {Fl.Val.look(v, n, i) == Some{x} : E.Mv()}, +k0: {Fl.Val.write(v, n, i, w) == Some{u} : E.Mv()}) -> Comes(bs, pt.st(h, l, r, v, n, i, w, ty, fs), W.Both(u, x), fs):
  match v:
    case Fl.Val.ctor{+k, Fl.Val.con{+e, Fl.Val.nil{}}}:
      +t4 = pt.st(h, l, r, W.Leaf(e), n, i, w, ty, fs)
      +t3 = Fl.Val.bool(Low(n, i))
      +t5 = Put.last(e, ty, W.Num(n), W.Num(i), w, t3, fs)
      +t2 = Put.leaf(e, ty, W.Num(n), W.Num(i), w, t3, fs)
      -t1 = pt.st(h, l, r, Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}, n, i, w, ty, fs)
      three({k == Sl.Name.leaf() : List<&2, Word(8n)>}, K.Yes(Fl.Val.is_data(e)), {e == x : Fl.Val}, Comes(bs, t1, W.Both(u, x), fs), leaf.is(k, e, n, i, x, q), ek => de => ex => (%leaf.put(k, e, n, i, w, u, k0) : Comes(bs, t1, W.Both(_, x), fs); %ex : Comes(bs, t1, W.Both(W.Leaf(w), _), fs); %Equal.sym(List<&2, Word(8n)>, k, Sl.Name.leaf(), ek) : Comes(bs, pt.st(h, l, r, Fl.Val.ctor{_, E1(e, Fl.Val.nil{})}, n, i, w, ty, fs), W.Both(W.Leaf(w), e), fs); term.or(w, Comes(bs, t4, W.Both(W.Leaf(w), e), fs), +tw => term.or(e, Comes(bs, t4, W.Both(W.Leaf(w), e), fs), te => Inr{Wf.set.leaf(bs, h, l, r, e, ty, W.Num(n), W.Num(i), w, t3, fs, te, tw)}, ne => Inl{Wr.wrong.run(2n, bs, t4, Fl.Step.next{t2}, {==}, Wr.wrong.run(1n, bs, Fl.Step.next{t2}, Fl.Step.next{t5}, Wf.step.of(bs, t2, 0n, Wf.C1(w, tw)), no.at(bs, t5, Bo.and.fl(Fl.Val.is_term(e), True{}, ne))))}), nw => Inl{(3n, Wf.set.leaf.wrong(bs, h, l, r, e, ty, W.Num(n), W.Num(i), w, t3, fs, nw))})))
    case Fl.Val.ctor{+k, Fl.Val.con{+a, Fl.Val.con{+b, Fl.Val.nil{}}}}:
      +t10 = pt.st(h, l, r, a, Hf(n), i, w, ty, Con{Frame.E1(l, b, ty), fs})
      +t9 = pt.st(h, l, r, b, Hf(n), Nat.sub(i, Hf(n)), w, ty, Con{Frame.E1(r, a, ty), fs})
      +t8 = pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs)
      +t7 = Fl.Val.write(a, Hf(n), i, w)
      +t6 = Fl.Val.write(b, Hf(n), Nat.sub(i, Hf(n)), w)
      {\{Tuple: ek2 => q3 => \{Tuple: _ => q22 => (%Equal.sym(List<&2, Word(8n)>, k, Sl.Name.node(), ek2) : Comes(bs, pt.st(h, l, r, Fl.Val.ctor{_, E1(a, E1(b, Fl.Val.nil{}))}, n, i, w, ty, fs), W.Both(u, x), fs); By.bool.of(Nat.is_lt(i, Hf(n)), c => @+q2: {Fl.Pick.val(c, Fl.Val.look(a, Hf(n), i), Fl.Val.look(b, Hf(n), Nat.sub(i, Hf(n)))) == Some{x} : E.Mv()} -> @+k3: {Fl.Pick.val(c, Maybe.map(&2, Fl.Val, Fl.Val, a12 => Fl.Node.val(a12, b), t7), Maybe.map(&2, Fl.Val, Fl.Val, b12 => Fl.Node.val(a, b12), t6)) == Some{u} : E.Mv()} -> Comes(bs, t8, W.Both(u, x), fs), +e2 => +q2 => +k3 => comes.run(10n, bs, t8, t10, W.Both(u, x), fs, pt.low(bs, h, l, r, a, b, n, i, w, ty, fs, find, f, low.eq(True{}, n, i, f, g, e2)), pt.at(True{}, bs, l, a, b, ty, fs, x, u, t7, fl, t10, By.maybe(Fl.Val, t7, m => @h2: {Maybe.map(&2, Fl.Val, Fl.Val, a12 => Fl.Node.val(a12, b), m) == Some{u} : E.Mv()} -> Hp.Ex(Fl.Val, +y2 => K.P2({m == Some{y2} : E.Mv()}, {W.Node(y2, b) == u : Fl.Val})), h2 => E.none.at(Hp.Ex(Fl.Val, +y2 => K.P2({None{} == Some{y2} : E.Mv()}, {W.Node(y2, b) == u : Fl.Val})), u, h2), +y2 => h2 => (y2, ({==}, K.some.inj(Fl.Val, W.Node(y2, b), u, h2))))(k3), y4 => k12 => pt(a, bs, h, l, r, Hf(n), i, w, ty, Con{Frame.E1(l, b, ty), fs}, x, y4, find, fl, fr, fits.hf(n, f), g, q2, k12))), +e2 => q2 => k3 => (+le = {K.lt.not(i, Hf(n), e2) : K.Yes(Nat.is_le(Hf(n), i))}; comes.run(12n, bs, t8, t9, W.Both(u, x), fs, pt.high(bs, h, l, r, a, b, n, i, w, ty, fs, find, f, low.eq(False{}, n, i, f, g, e2), le), pt.at(False{}, bs, r, b, a, ty, fs, x, u, t6, fr, t9, By.maybe(Fl.Val, t6, m2 => @h3: {Maybe.map(&2, Fl.Val, Fl.Val, b12 => Fl.Node.val(a, b12), m2) == Some{u} : E.Mv()} -> Hp.Ex(Fl.Val, +y3 => K.P2({m2 == Some{y3} : E.Mv()}, {W.Node(a, y3) == u : Fl.Val})), h3 => E.none.at(Hp.Ex(Fl.Val, +y3 => K.P2({None{} == Some{y3} : E.Mv()}, {W.Node(a, y3) == u : Fl.Val})), u, h3), +y3 => h3 => (y3, ({==}, K.some.inj(Fl.Val, W.Node(a, y3), u, h3))))(k3), y4 => k12 => pt(b, bs, h, l, r, Hf(n), Nat.sub(i, Hf(n)), w, ty, Con{Frame.E1(r, a, ty), fs}, x, y4, find, fl, fr, fits.hf(n, f), fits.sub(i, Hf(n), le, g), q2, k12)))))(q3)(q22)); \{}}; \{}} : @o3: K.P2({k == Sl.Name.node() : List<&2, Word(8n)>}, {val.Hf(i, n, a, b) == Some{x} : E.Mv()}) -> @o22: K.P2({k == Sl.Name.node() : List<&2, Word(8n)>}, {Fl.Pick.val(Nat.is_lt(i, Hf(n)), Maybe.map(&2, Fl.Val, Fl.Val, a13 => Fl.Node.val(a13, b), t7), Maybe.map(&2, Fl.Val, Fl.Val, b13 => Fl.Node.val(a, b13), t6)) == Some{u} : E.Mv()}) -> Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, E1(a, E1(b, Fl.Val.nil{}))}, n, i, w, ty, fs), W.Both(u, x), fs)}(node.is(k, val.Hf(i, n, a, b), n, x, q), node.is(k, Fl.Pick.val(Nat.is_lt(i, Hf(n)), Maybe.map(&2, Fl.Val, Fl.Val, a1 => Fl.Node.val(a1, b), t7), Maybe.map(&2, Fl.Val, Fl.Val, b1 => Fl.Node.val(a, b1), t6)), n, u, k0))
    case Fl.Val.lab{+a1}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.lab{a1}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.lab{+a1}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.lab{a1}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.lab{+a1}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.lab{a1}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.lab{+a1}}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.lab{a1}}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.rfl{}:
      E.none.at(Comes(bs, pt.st(h, l, r, v, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.rfl{}}:
      E.none.at(Comes(bs, pt.st(h, l, r, v, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.rfl{}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.rfl{}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.rfl{}}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.rfl{}}}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.opq{}:
      E.none.at(Comes(bs, pt.st(h, l, r, v, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.opq{}}:
      E.none.at(Comes(bs, pt.st(h, l, r, v, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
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
      E.none.at(Comes(bs, pt.st(h, l, r, v, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.nil{}}:
      E.none.at(Comes(bs, pt.st(h, l, r, v, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.con{+b3, +b4}}}}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Te.con.con2(b2, b3, b4)}}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)
    case Fl.Val.con{+b1, +b2}:
      E.none.at(Comes(bs, pt.st(h, l, r, Fl.Val.con{b1, b2}, n, i, w, ty, fs), W.Both(u, x), fs), x, q)

# How many
# --------

def sz.st(+h: Nt.Fn, +l: Nt.Fn, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.Step:
  Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(v, Fl.Val.nil{})), fs}}

def Dm() -> Data:
  Maybe<&2, Nat>

def none.nat(-G: Type, -d: Nat, h: {None{} == Some{d} : Dm()}) -> G:
  K.none.some(Nat, G, d, h)

def nat.Comes(-bs: List<&2, Fl.Block>, -h: Nt.Fn, -l: Nt.Fn, -v: Fl.Val, -ty: Fl.Val, -fs: List<&2, Fl.Frame>, -d: Nat, q: {None{} == Some{d} : Dm()}) -> Comes(bs, sz.st(h, l, v, ty, fs), W.Both(v, W.Num(W.Size(d))), fs):
  none.nat(Comes(bs, sz.st(h, l, v, ty, fs), W.Both(v, W.Num(W.Size(d))), fs), d, q)


# LAW: the number of elements that Val.depth finds
def sz(v: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +g: Nt.Fn, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +d: Nat, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 2n, Sl.Code.size(h, l)), +fl: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.sized(g)), +q: {Fl.Val.depth(v) == Some{d} : Dm()}) -> Comes(bs, sz.st(h, l, v, ty, fs), W.Both(v, W.Num(W.Size(d))), fs):
  match v:
    case Fl.Val.ctor{+k, Fl.Val.con{+e, Fl.Val.nil{}}}:
      -t1: Fl.Val = Fl.Val.ctor{k, E1(e, Fl.Val.nil{})}
      {\{Tuple: hk => z => (%z : Comes(bs, sz.st(h, l, t1, ty, fs), W.Both(t1, W.Num(W.Size(_))), fs); %Equal.sym(List<&2, Word(8n)>, k, Sl.Name.leaf(), name.is(k, Sl.Name.leaf(), hk)) : Comes(bs, sz.st(h, l, Fl.Val.ctor{_, E1(e, Fl.Val.nil{})}, ty, fs), W.Both(Fl.Val.ctor{_, E1(e, Fl.Val.nil{})}, W.Num(W.Size(0n))), fs); Inr{(3n, (Wf.E1(ty, Wf.E1(W.Leaf(e), Wf.E1(W.Leaf(e), Wf.E1(e, Wf.E1(W.Both(W.Leaf(e), W.Num(1n)), Fl.Val.nil{}))))), (Sl.Loc(4n), ({==}, {==}))))}); \{}} : @o2: K.P2(K.Yes(Sd.Name.is_eq(k, Fl.Name.leaf())), {0n == d : Nat}) -> Comes(bs, sz.st(h, l, t1, ty, fs), W.Both(t1, W.Num(W.Size(d))), fs)}(By.bool(Sd.Name.is_eq(k, Fl.Name.leaf()), b5 => @h2: {Fl.Depth.leaf(b5) == Some{d} : Dm()} -> K.P2(K.Yes(b5), {0n == d : Nat}), h2 => ({==}, K.some.inj(Nat, 0n, d, h2)), h2 => none.nat(K.P2(K.Yes(False{}), {0n == d : Nat}), d, h2))(q))
    case Fl.Val.ctor{+k, Fl.Val.con{+a, Fl.Val.con{+b, Fl.Val.nil{}}}}:
      +t9 = Frame.E1(l, b, ty)
      -t6 = E1(a, E1(b, Fl.Val.nil{}))
      {\{Tuple: hk2 => \{Tuple: +p4 => (-t12 = N.from(32n, W.Size(p4)); (-t11 = U32.shl(U.U(W.Size(p4))); (-t10 = U.U(Nat.double(W.Size(p4))); (+t8 = W.Num(W.Size(p4)); (+t7 = {Fl.State{op.ctor(), E1(W.Both(a, W.Num(W.Size(p4))), E1(b, E1(ty, E1(W.Both(a, W.Num(W.Size(p4))), E1(a, E1(W.Num(W.Size(p4)), Fl.Val.nil{})))))), fs} : Fl.State}; (+t5: Fl.Step = Fl.Step.next{Fl.State{Sl.Code.sized(g), E1(W.Both(a, W.Num(W.Size(p4))), E1(b, E1(ty, Fl.Val.nil{}))), fs}}; (+t4 = W.Both(W.Node(a, b), W.Num(Nat.double(W.Size(p4)))); (+t2 = W.Both(a, t8); +t3: Fl.State = Fl.State{op.ctor(), Wf.E1(t2, Wf.E1(b, Wf.E1(ty, Wf.E1(t2, Wf.E1(a, Wf.E1(t8, Fl.Val.nil{})))))), fs}; \{Tuple: q2 => z2 => (%z2 : Comes(bs, sz.st(h, l, Fl.Val.ctor{k, t6}, ty, fs), W.Both(Fl.Val.ctor{k, t6}, W.Num(W.Size(_))), fs); %Equal.sym(List<&2, Word(8n)>, k, Sl.Name.node(), name.is(k, Sl.Name.node(), hk2)) : Comes(bs, sz.st(h, l, Fl.Val.ctor{_, t6}, ty, fs), W.Both(Fl.Val.ctor{_, t6}, W.Num(W.Size(1n+p4))), fs); comes.run(5n, bs, sz.st(h, l, W.Node(a, b), ty, fs), sz.st(h, l, a, ty, Con{t9, fs}), W.Both(W.Node(a, b), W.Num(W.Size(1n+p4))), fs, (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, h), Some{Fl.Block{h, Fl.Way.run{}, 2n, Sl.Code.size(h, l)}}, find) : {Fl.Step.enter(_, Fl.Way.run{}, Wf.E1(ty, Wf.E1(a, Fl.Val.nil{})), Con{Wf.Frame.E1(l, b, ty), fs}) == Fl.Step.next{Fl.State{Sl.Code.size(h, l), Wf.E1(ty, Wf.E1(a, Fl.Val.nil{})), Con{Wf.Frame.E1(l, b, ty), fs}}} : Fl.Step}; {==}), comes.back(bs, sz.st(h, l, a, ty, Con{t9, fs}), t2, t4, t9, fs, sz(a, bs, h, l, g, ty, Con{t9, fs}, p4, find, fl, q2), +e2 => +a22 => at => comes.run(1n, bs, Fl.Step.next{Fl.State{Fl.Code.ret{a22}, e2, Con{t9, fs}}}, t5, t4, fs, Wf.ret.enter(bs, e2, a22, t2, l, E1(b, E1(ty, Fl.Val.nil{})), fs, Fl.Block{l, Fl.Way.frame{}, 3n, Sl.Code.sized(g)}, at, fl), term.or(a, Comes(bs, t5, t4, fs), hx => term.or(b, Comes(bs, t5, t4, fs), hy => Inr{(6n, (E1(t2, E1(b, E1(ty, E1(t2, E1(a, E1(t8, E1(W.Node(a, b), E1(W.Num(Nat.double(W.Size(p4))), E1(t4, Fl.Val.nil{}))))))))), (Sl.Loc(8n), ((%{(%Equal.sym(U32, U.U(W.Size(p4)), U32{t12}, N.u32.from(W.Size(p4))) : {U32.shl(_) == t10 : U32}; %Equal.sym(U32, t10, U32{N.from(32n, Nat.double(W.Size(p4)))}, N.u32.from(Nat.double(W.Size(p4)))) : {U32.shl(U32{t12}) == _ : U32}; (%Q.shl.one(32n, W.Size(p4)) : {U32{Word.shl(32n, t12)} == U32{_} : U32}; {==})) : {t11 == t10 : U32}} : {Fl.State.run(6n, bs, Fl.Step.next{Fl.State{Sl.Code.sized(g), Wf.E1(t2, Wf.E1(b, Wf.E1(ty, Fl.Val.nil{}))), fs}}) == Fl.Step.next{Fl.State{Fl.Code.ret{Sl.Loc(8n)}, Wf.E1(t2, Wf.E1(b, Wf.E1(ty, Wf.E1(t2, Wf.E1(a, Wf.E1(t8, Wf.E1(W.Node(a, b), Wf.E1(Fl.Val.u32{_}, Wf.E1(W.Both(W.Node(a, b), Fl.Val.u32{_}), Fl.Val.nil{}))))))))), fs}} : Fl.Step}; %Equal.sym(Fl.Step, Fl.State.run(3n, bs, Fl.Step.next{t3}), Fl.State.run(2n, bs, Fl.State.step.of(bs, t3)), Wf.step.of(bs, t3, 2n, Wf.C2(a, b, hx, hy))) : {_ == Fl.Step.next{Fl.State{Fl.Code.ret{Sl.Loc(8n)}, Wf.E1(t2, Wf.E1(b, Wf.E1(ty, Wf.E1(t2, Wf.E1(a, Wf.E1(t8, Wf.E1(W.Node(a, b), Wf.E1(Fl.Val.u32{t11}, Wf.E1(W.Both(W.Node(a, b), Fl.Val.u32{t11}), Fl.Val.nil{}))))))))), fs}} : Fl.Step}; {==}), {==}))))}, ny => Inl{Wr.wrong.run(3n, bs, t5, Fl.Step.next{t7}, {==}, no.at(bs, t7, Bo.and.fr(Fl.Val.is_term(a), Bool.and(Fl.Val.is_term(b), True{}), Bo.and.fl(Fl.Val.is_term(b), True{}, ny))))}), nx => Inl{Wr.wrong.run(3n, bs, t5, Fl.Step.next{t7}, {==}, no.at(bs, t7, Bo.and.fl(Fl.Val.is_term(a), Bool.and(Fl.Val.is_term(b), True{}), nx)))}))))); \{}})))))))); \{}}; \{}} : @o3: K.P2(K.Yes(Sd.Name.is_eq(k, Fl.Name.node())), Hp.Ex(Nat, +p5 => K.P2({Fl.Val.depth(a) == Some{p5} : Dm()}, {1n+p5 == d : Nat}))) -> Comes(bs, sz.st(h, l, Fl.Val.ctor{k, t6}, ty, fs), W.Both(Fl.Val.ctor{k, t6}, W.Num(W.Size(d))), fs)}({\{True: \{Some: +p2 => h3 => ({==}, (p2, ({==}, K.some.inj(Nat, 1n+p2, d, h3)))); \{None: h3 => none.nat(K.P2(K.Yes(True{}), Hp.Ex(Nat, +p2 => K.P2({None{} == Some{p2} : Dm()}, {1n+p2 == d : Nat}))), d, h3); \{}}}; \{False: m0 => h3 => none.nat(K.P2(K.Yes(False{}), Hp.Ex(Nat, +p2 => K.P2({m0 == Some{p2} : Dm()}, {1n+p2 == d : Nat}))), d, h3); \{}}} : @b6: Bool -> @m2: Dm() -> @h3: {Fl.Depth.node(b6, m2) == Some{d} : Dm()} -> K.P2(K.Yes(b6), Hp.Ex(Nat, +p3 => K.P2({m2 == Some{p3} : Dm()}, {1n+p3 == d : Nat})))}(Sd.Name.is_eq(k, Fl.Name.node()), Fl.Val.depth(a), q))
    case Fl.Val.lab{+a1}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.lab{+a1}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.lab{+a1}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.lab{+a1}}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.rfl{}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.rfl{}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.rfl{}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.rfl{}}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.opq{}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.opq{}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.opq{}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.opq{}}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.tup{+a1, +a2, +a3}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.tup{+a1, +a2, +a3}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.tup{+a1, +a2, +a3}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.tup{+a1, +a2, +a3}}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.ctor{+a1, +a2}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.ctor{+a1, +a2}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.ctor{+a1, +a2}}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.nat{+a1}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.nat{+a1}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.nat{+a1}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.nat{+a1}}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.u32{+a1}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.u32{+a1}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.u32{+a1}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.u32{+a1}}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.word{+a1, +a2}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.word{+a1, +a2}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.word{+a1, +a2}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.word{+a1, +a2}}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.odd{+a1}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.odd{+a1}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.odd{+a1}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.odd{+a1}}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.fun{+a1, +a2}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.fun{+a1, +a2}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.fun{+a1, +a2}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.fun{+a1, +a2}}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.exp{+a1, +a2}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.exp{+a1, +a2}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.exp{+a1, +a2}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.exp{+a1, +a2}}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.nil{}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.nil{}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.con{+b3, +b4}}}}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)
    case Fl.Val.con{+b1, +b2}:
      nat.Comes(bs, h, l, v, ty, fs, d, q)

def size.of(m: Dm(), +x: Fl.Val, h: {Fl.Size.of(m) == Some{x} : E.Mv()}) -> Hp.Ex(Nat, +d => K.P2({m == Some{d} : Dm()}, {W.Num(W.Size(d)) == x : Fl.Val})):
  match m:
    case Some{+d}:
      (d, ({==}, K.some.inj(Fl.Val, W.Num(W.Size(d)), x, K.p2.snd(K.Yes(Nat.is_lt(d, 32n)), {Some{W.Num(W.Size(d))} == Some{x} : E.Mv()}, when.yes(Nat.is_lt(d, 32n), Some{W.Num(W.Size(d))}, x, h)))))
    case None{}:
      E.none.at(Hp.Ex(Nat, +d => K.P2({m == Some{d} : Dm()}, {W.Num(W.Size(d)) == x : Fl.Val})), x, h)

# LAW: the size that Val.size gives
def size(+v: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +g: Nt.Fn, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 2n, Sl.Code.size(h, l)), +fl: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.sized(g)), +q: {Fl.Val.size(v) == Some{x} : E.Mv()}) -> Comes(bs, sz.st(h, l, v, ty, fs), W.Both(v, x), fs):
  {\{Tuple: d => \{Tuple: q2 => e => (%e : Comes(bs, sz.st(h, l, v, ty, fs), W.Both(v, _), fs); sz(v, bs, h, l, g, ty, fs, d, find, fl, q2)); \{}}; \{}} : @o2: Hp.Ex(Nat, +d2 => K.P2({Fl.Val.depth(v) == Some{d2} : Dm()}, {W.Num(W.Size(d2)) == x : Fl.Val})) -> Comes(bs, sz.st(h, l, v, ty, fs), W.Both(v, x), fs)}(size.of(Fl.Val.depth(v), x, q))
