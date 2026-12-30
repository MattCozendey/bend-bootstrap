# selection: a write of a value that is no term
# =============================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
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

import ./join_walk.bend as Wk
import ../../Flow/proofs/view.bend as Fv

def go(+c: Bool, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +a: Fl.Val, +b: Fl.Val, +n: Nat, +i: Nat, +w: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +f: W.Fits(n), +g: W.Fits(i), +nw: Wr.No(w), +e: {Nat.is_lt(i, Wk.Hf(n)) == c : Bool}, +q: {Fl.Pick.val(c, Fl.Val.look(a, Wk.Hf(n), i), Fl.Val.look(b, Wk.Hf(n), Nat.sub(i, Wk.Hf(n)))) == Some{x} : E.Mv()},
  low: @p: {Fl.Val.look(a, Wk.Hf(n), i) == Some{x} : E.Mv()} -> Wr.Wrong(bs, Wk.pt.st(h, l, r, a, Wk.Hf(n), i, w, ty, Con{Fl.Frame{l, Wk.E1(b, Wk.E1(ty, Fl.Val.nil{}))}, fs})), high: @p: {Fl.Val.look(b, Wk.Hf(n), Nat.sub(i, Wk.Hf(n))) == Some{x} : E.Mv()} -> @+j: W.Fits(Nat.sub(i, Wk.Hf(n))) -> Wr.Wrong(bs, Wk.pt.st(h, l, r, b, Wk.Hf(n), Nat.sub(i, Wk.Hf(n)), w, ty, Con{Fl.Frame{r, Wk.E1(a, Wk.E1(ty, Fl.Val.nil{}))}, fs}))) -> Wr.Wrong(bs, Wk.pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs)):
  match c:
    case True{}:
      Wr.wrong.run(10n, bs, Wk.pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs), Wk.pt.st(h, l, r, a, Wk.Hf(n), i, w, ty, Con{Fl.Frame{l, Wk.E1(b, Wk.E1(ty, Fl.Val.nil{}))}, fs}), Wk.pt.low(bs, h, l, r, a, b, n, i, w, ty, fs, find, f, Wk.low.eq(True{}, n, i, f, g, e)), low(q))
    case False{}:
      +le = {K.lt.not(i, Wk.Hf(n), e) : W.T(Nat.is_le(Wk.Hf(n), i))}
      Wr.wrong.run(12n, bs, Wk.pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs), Wk.pt.st(h, l, r, b, Wk.Hf(n), Nat.sub(i, Wk.Hf(n)), w, ty, Con{Fl.Frame{r, Wk.E1(a, Wk.E1(ty, Fl.Val.nil{}))}, fs}), Wk.pt.high(bs, h, l, r, a, b, n, i, w, ty, fs, find, f, Wk.low.eq(False{}, n, i, f, g, e), le), high(q, Wk.fits.sub(i, Wk.Hf(n), le, g)))

def one(+k: List<&2, Word(8n)>, +e: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +n: Nat, +i: Nat, +w: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +ek: {k == Sl.Name.leaf() : List<&2, Word(8n)>}, +nw: Wr.No(w)) -> Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Wk.E1(e, Fl.Val.nil{})}, n, i, w, ty, fs)):
  %Equal.sym(List<&2, Word(8n)>, k, Sl.Name.leaf(), ek) : Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{_, Wk.E1(e, Fl.Val.nil{})}, n, i, w, ty, fs))
  (3n, Wf.set.leaf.wrong(bs, h, l, r, e, ty, W.Num(n), W.Num(i), w, Fl.Val.bool(Wk.Low(n, i)), fs, nw))

def two(+k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +n: Nat, +i: Nat, +w: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, o: K.P2({k == Sl.Name.node() : List<&2, Word(8n)>}, {Fl.Pick.val(Nat.is_lt(i, Wk.Hf(n)), Fl.Val.look(a, Wk.Hf(n), i), Fl.Val.look(b, Wk.Hf(n), Nat.sub(i, Wk.Hf(n)))) == Some{x} : E.Mv()}),
  go: @+q: {Fl.Pick.val(Nat.is_lt(i, Wk.Hf(n)), Fl.Val.look(a, Wk.Hf(n), i), Fl.Val.look(b, Wk.Hf(n), Nat.sub(i, Wk.Hf(n)))) == Some{x} : E.Mv()} -> Wr.Wrong(bs, Wk.pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs))) -> Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Wk.E1(a, Wk.E1(b, Fl.Val.nil{}))}, n, i, w, ty, fs)):
  (+ek, +q) = o
  %Equal.sym(List<&2, Word(8n)>, k, Sl.Name.node(), ek) : Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{_, Wk.E1(a, Wk.E1(b, Fl.Val.nil{}))}, n, i, w, ty, fs))
  go(q)

def PutNoGoal(v: Fl.Val) -> Type:
  @+bs: List<&2, Fl.Block> -> @+h: Nt.Fn -> @+l: Nt.Fn -> @+r: Nt.Fn -> @+n: Nat -> @+i: Nat -> @+w: Fl.Val -> @+ty: Fl.Val -> @+fs: List<&2, Fl.Frame> -> @+x: Fl.Val -> @+find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)) -> @+f: W.Fits(n) -> @+g: W.Fits(i) -> @+nw: Wr.No(w) -> @+q: {Fl.Val.look(v, n, i) == Some{x} : E.Mv()} -> Wr.Wrong(bs, Wk.pt.st(h, l, r, v, n, i, w, ty, fs))

def put.no.step(+u: Fl.Val, sub: Fv.Sub(~PutNoGoal, u)) -> PutNoGoal(u):
  +bs0 => +h0 => +l0 => +r0 => +n0 => +i0 => +w0 => +ty0 => +fs0 => +x0 => +find0 => +f0 => +g0 => +nw0 => +q0 =>
    Fv.look.elim(u, n0, i0, z => res => Fv.Sub(~PutNoGoal, z) -> @+e0: {res == Some{x0} : E.Mv()} -> Wr.Wrong(bs0, Wk.pt.st(h0, l0, r0, z, n0, i0, w0, ty0, fs0)),
      k => e => _ => e0 => Wk.three({k == Sl.Name.leaf() : List<&2, Word(8n)>}, W.T(Fl.Val.is_data(e)), {e == x0 : Fl.Val}, Wr.Wrong(bs0, Wk.pt.st(h0, l0, r0, Fl.Val.ctor{k, Wk.E1(e, Fl.Val.nil{})}, n0, i0, w0, ty0, fs0)), Wk.leaf.is(k, e, n0, i0, x0, e0), ek => de => ex => one(k, e, bs0, h0, l0, r0, n0, i0, w0, ty0, fs0, ek, nw0)),
      k => a => b => s0 => e0 => Fv.sub.node(~PutNoGoal, k, a, b, Wr.Wrong(bs0, Wk.pt.st(h0, l0, r0, Fl.Val.ctor{k, Wk.E1(a, Wk.E1(b, Fl.Val.nil{}))}, n0, i0, w0, ty0, fs0)), s0, ga => gb =>
        two(k, a, b, bs0, h0, l0, r0, n0, i0, w0, ty0, fs0, x0, Wk.node.is(k, Fl.Pick.val(Nat.is_lt(i0, Wk.Hf(n0)), Fl.Val.look(a, Wk.Hf(n0), i0), Fl.Val.look(b, Wk.Hf(n0), Nat.sub(i0, Wk.Hf(n0)))), n0, x0, e0),
          q1 => go(Nat.is_lt(i0, Wk.Hf(n0)), bs0, h0, l0, r0, a, b, n0, i0, w0, ty0, fs0, x0, find0, f0, g0, nw0, {==}, q1,
            p => ga(bs0, h0, l0, r0, Wk.Hf(n0), i0, w0, ty0, Con{Fl.Frame{l0, Wk.E1(b, Wk.E1(ty0, Fl.Val.nil{}))}, fs0}, x0, find0, Wk.fits.hf(n0, f0), g0, nw0, p),
            p => j => gb(bs0, h0, l0, r0, Wk.Hf(n0), Nat.sub(i0, Wk.Hf(n0)), w0, ty0, Con{Fl.Frame{r0, Wk.E1(a, Wk.E1(ty0, Fl.Val.nil{}))}, fs0}, x0, find0, Wk.fits.hf(n0, f0), j, nw0, p)))),
      z => _ => e0 => E.none.at(Wr.Wrong(bs0, Wk.pt.st(h0, l0, r0, z, n0, i0, w0, ty0, fs0)), x0, e0))(sub, q0)

# LAW: such a write goes wrong
def put.no(v: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +n: Nat, +i: Nat, +w: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +f: W.Fits(n), +g: W.Fits(i), +nw: Wr.No(w), +q: {Fl.Val.look(v, n, i) == Some{x} : E.Mv()}) -> Wr.Wrong(bs, Wk.pt.st(h, l, r, v, n, i, w, ty, fs)):
  Fv.val.ind(~PutNoGoal, ~put.no.step, v)(bs, h, l, r, n, i, w, ty, fs, x, find, f, g, nw, q)
