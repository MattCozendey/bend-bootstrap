# selection: a write of a value that is no term
# =============================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/sums.bend as U
import ../../shared/wasm/host.bend as Ho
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

import ./join_walk.bend as Wk

def go(+c: Bool, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +a: Fl.Val, +b: Fl.Val, +n: Nat, +i: Nat, +w: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +f: W.Fits(n), +g: W.Fits(i), +nw: Wr.No(w), +e: {Nat.is_lt(i, Wk.Hf(n)) == c : Bool}, +q: {Fl.Pick.val(c, Fl.Val.look(a, Wk.Hf(n), i), Fl.Val.look(b, Wk.Hf(n), Nat.sub(i, Wk.Hf(n)))) == Some{x} : E.Mv()},
  low: @p: {Fl.Val.look(a, Wk.Hf(n), i) == Some{x} : E.Mv()} -> Wr.Wrong(bs, Wk.pt.st(h, l, r, a, Wk.Hf(n), i, w, ty, Con{Fl.Frame{l, Wk.E1(b, Wk.E1(ty, Fl.Val.nil{}))}, fs})), high: @p: {Fl.Val.look(b, Wk.Hf(n), Nat.sub(i, Wk.Hf(n))) == Some{x} : E.Mv()} -> @+j: W.Fits(Nat.sub(i, Wk.Hf(n))) -> Wr.Wrong(bs, Wk.pt.st(h, l, r, b, Wk.Hf(n), Nat.sub(i, Wk.Hf(n)), w, ty, Con{Fl.Frame{r, Wk.E1(a, Wk.E1(ty, Fl.Val.nil{}))}, fs}))) -> Wr.Wrong(bs, Wk.pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs)):
  match c:
    case True{}:
      Wr.wrong.run(10n, bs, Wk.pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs), Wk.pt.st(h, l, r, a, Wk.Hf(n), i, w, ty, Con{Fl.Frame{l, Wk.E1(b, Wk.E1(ty, Fl.Val.nil{}))}, fs}), Wk.pt.low(bs, h, l, r, a, b, n, i, w, ty, fs, find, f, Wk.low.eq(True{}, n, i, f, g, e)), low(q))
    case False{}:
      +le = {K.lt.not(i, Wk.Hf(n), e) : W.T(Nat.is_le(Wk.Hf(n), i))}
      Wr.wrong.run(12n, bs, Wk.pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs), Wk.pt.st(h, l, r, b, Wk.Hf(n), Nat.sub(i, Wk.Hf(n)), w, ty, Con{Fl.Frame{r, Wk.E1(a, Wk.E1(ty, Fl.Val.nil{}))}, fs}), Wk.pt.high(bs, h, l, r, a, b, n, i, w, ty, fs, find, f, Wk.low.eq(False{}, n, i, f, g, e), le), high(q, Wk.fits.sub(i, Wk.Hf(n), le, g)))

def one(+k: List<&2, Word(8n)>, +e: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +n: Nat, +i: Nat, +w: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +ek: {k == Sl.Name.leaf() : List<&2, Word(8n)>}, +nw: Wr.No(w)) -> Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Wk.E1(e, Fl.Val.nil{})}, n, i, w, ty, fs)):
  %Equal.sym(List<&2, Word(8n)>, k, Sl.Name.leaf(), ek) : Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{_, Wk.E1(e, Fl.Val.nil{})}, n, i, w, ty, fs))
  (3n, Wf.set.leaf.wrong(bs, h, l, r, e, ty, W.Num(n), W.Num(i), w, Fl.Val.bool(Wk.Low(n, i)), fs, nw))

def two(+k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +n: Nat, +i: Nat, +w: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, o: K.P2({k == Sl.Name.node() : List<&2, Word(8n)>}, {Fl.Pick.val(Nat.is_lt(i, Wk.Hf(n)), Fl.Val.look(a, Wk.Hf(n), i), Fl.Val.look(b, Wk.Hf(n), Nat.sub(i, Wk.Hf(n)))) == Some{x} : E.Mv()}),
  go: @+q: {Fl.Pick.val(Nat.is_lt(i, Wk.Hf(n)), Fl.Val.look(a, Wk.Hf(n), i), Fl.Val.look(b, Wk.Hf(n), Nat.sub(i, Wk.Hf(n)))) == Some{x} : E.Mv()} -> Wr.Wrong(bs, Wk.pt.st(h, l, r, W.Node(a, b), n, i, w, ty, fs))) -> Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Wk.E1(a, Wk.E1(b, Fl.Val.nil{}))}, n, i, w, ty, fs)):
  (+ek, +q) = o
  %Equal.sym(List<&2, Word(8n)>, k, Sl.Name.node(), ek) : Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{_, Wk.E1(a, Wk.E1(b, Fl.Val.nil{}))}, n, i, w, ty, fs))
  go(q)

# LAW: such a write goes wrong
def put.no(v: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +n: Nat, +i: Nat, +w: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +f: W.Fits(n), +g: W.Fits(i), +nw: Wr.No(w), +q: {Fl.Val.look(v, n, i) == Some{x} : E.Mv()}) -> Wr.Wrong(bs, Wk.pt.st(h, l, r, v, n, i, w, ty, fs)):
  match v:
    case Fl.Val.ctor{+k, Fl.Val.con{+e, Fl.Val.nil{}}}:
      Wk.three({k == Sl.Name.leaf() : List<&2, Word(8n)>}, W.T(Fl.Val.is_data(e)), {e == x : Fl.Val}, Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Wk.E1(e, Fl.Val.nil{})}, n, i, w, ty, fs)), Wk.leaf.is(k, e, n, i, x, q), ek => de => ex => one(k, e, bs, h, l, r, n, i, w, ty, fs, x, ek, nw))
    case Fl.Val.ctor{+k, Fl.Val.con{+a, Fl.Val.con{+b, Fl.Val.nil{}}}}:
      two(k, a, b, bs, h, l, r, n, i, w, ty, fs, x, Wk.node.is(k, Fl.Pick.val(Nat.is_lt(i, Wk.Hf(n)), Fl.Val.look(a, Wk.Hf(n), i), Fl.Val.look(b, Wk.Hf(n), Nat.sub(i, Wk.Hf(n)))), n, x, q),
        q1 => go(Nat.is_lt(i, Wk.Hf(n)), bs, h, l, r, a, b, n, i, w, ty, fs, x, find, f, g, nw, {==}, q1,
          p => put.no(a, bs, h, l, r, Wk.Hf(n), i, w, ty, Con{Fl.Frame{l, Wk.E1(b, Wk.E1(ty, Fl.Val.nil{}))}, fs}, x, find, Wk.fits.hf(n, f), g, nw, p),
          p => j => put.no(b, bs, h, l, r, Wk.Hf(n), Nat.sub(i, Wk.Hf(n)), w, ty, Con{Fl.Frame{r, Wk.E1(a, Wk.E1(ty, Fl.Val.nil{}))}, fs}, x, find, Wk.fits.hf(n, f), j, nw, p)))
    case Fl.Val.lab{+a1}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.lab{a1}, n, i, w, ty, fs)), x, q)
    case Fl.Val.rfl{}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.rfl{}, n, i, w, ty, fs)), x, q)
    case Fl.Val.opq{}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.opq{}, n, i, w, ty, fs)), x, q)
    case Fl.Val.tup{+a1, +a2, +a3}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.tup{a1, a2, a3}, n, i, w, ty, fs)), x, q)
    case Fl.Val.nat{+a1}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.nat{a1}, n, i, w, ty, fs)), x, q)
    case Fl.Val.u32{+a1}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.u32{a1}, n, i, w, ty, fs)), x, q)
    case Fl.Val.word{+a1, +a2}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.word{a1, a2}, n, i, w, ty, fs)), x, q)
    case Fl.Val.odd{+a1}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.odd{a1}, n, i, w, ty, fs)), x, q)
    case Fl.Val.fun{+a1, +a2}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.fun{a1, a2}, n, i, w, ty, fs)), x, q)
    case Fl.Val.exp{+a1, +a2}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.exp{a1, a2}, n, i, w, ty, fs)), x, q)
    case Fl.Val.nil{}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.nil{}, n, i, w, ty, fs)), x, q)
    case Fl.Val.con{+a1, +a2}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.con{a1, a2}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.lab{+a1}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.lab{a1}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.rfl{}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.rfl{}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.opq{}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.opq{}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.tup{+a1, +a2, +a3}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.tup{a1, a2, a3}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.ctor{+a1, +a2}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.ctor{a1, a2}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.nat{+a1}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.nat{a1}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.u32{+a1}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.u32{a1}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.word{+a1, +a2}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.word{a1, a2}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.odd{+a1}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.odd{a1}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.fun{+a1, +a2}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.fun{a1, a2}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.exp{+a1, +a2}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.exp{a1, a2}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.nil{}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.nil{}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.lab{+a1}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.lab{a1}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.rfl{}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.rfl{}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.opq{}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.opq{}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.tup{+a1, +a2, +a3}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.tup{a1, a2, a3}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.ctor{+a1, +a2}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.ctor{a1, a2}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.nat{+a1}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.nat{a1}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.u32{+a1}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.u32{a1}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.word{+a1, +a2}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.word{a1, a2}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.odd{+a1}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.odd{a1}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.fun{+a1, +a2}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.fun{a1, a2}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.exp{+a1, +a2}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.exp{a1, a2}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.lab{+a1}}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.lab{a1}}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.rfl{}}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.rfl{}}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.opq{}}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.opq{}}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.tup{+a1, +a2, +a3}}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.tup{a1, a2, a3}}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.ctor{+a1, +a2}}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.ctor{a1, a2}}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.nat{+a1}}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.nat{a1}}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.u32{+a1}}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.u32{a1}}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.word{+a1, +a2}}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.word{a1, a2}}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.odd{+a1}}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.odd{a1}}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.fun{+a1, +a2}}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.fun{a1, a2}}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.exp{+a1, +a2}}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.exp{a1, a2}}}}, n, i, w, ty, fs)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.con{+a1, +a2}}}}:
      E.none.at(Wr.Wrong(bs, Wk.pt.st(h, l, r, Fl.Val.ctor{k, Fl.Val.con{b1, Fl.Val.con{b2, Fl.Val.con{a1, a2}}}}, n, i, w, ty, fs)), x, q)
