# selection: a function of arrays that the test sends the short way
# =================================================================
#
# The words of the numbers fit the array. So Flow gets to the element, or it finds a value of no
# term.

import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as U
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_val.bend as Sv
import ./walk_val.bend as W
import ./walk_flow.bend as Wf
import ./walk_wrong.bend as Wr
import ./walk_test.bend as Wx
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/u32.bend as U321

# Numbers
# -------

# a U32 is that of a Nat
def Place(+j: U32) -> Data:
  Hp.Ex(Nat, i => K.P2(W.Fits(i), K.P2({j == U.U(i) : U32}, {U32.to_nat(j) == i : Nat})))

def place(+j: U32) -> Place(j):
  (U32.to_nat(j), (Dou.fits.u32(j), (Equal.sym(U32, U.U(U32.to_nat(j)), j, U321.back(j)), {==})))

def lt.of(+i: Nat, +n: Nat, +fi: W.Fits(i), +fnn: W.Fits(n), h: {U32.is_lt(U.U(i), U.U(n)) == True{} : Bool}) -> Wf.Lt(i, n):
  K.lt.le(i, n, (%U321.lt.nat(i, n, fi, fnn) : {_ == True{} : Bool}; h))

# Flow finds a value of no term, or it gets to the end with v
def Goes(+bs: List<&2, Fl.Block>, +t: Fl.Step, +v: Fl.Val, +fs: List<&2, Fl.Frame>) -> Data:
  Gc.Alt(Wr.Wrong(bs, t), Wf.Reach(bs, t, v, fs))

# Get
# ---

def get.place(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +p: Nat, +x: Lf.Leaf<Fl.Val>, +y: Lf.Leaf<Fl.Val>, +j: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +ist: W.T(W.Tr.is(1n+p, Lf.Leaf.two{x, y})), +lt: Wf.Lt(j, W.Size(1n+p)), +f: W.Fits(W.Size(1n+p)), +find: Wf.Is.at(bs, h, Fl.Way.run{}, 5n, Sl.Code.get(h, l, r)), +fl: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fr: Wf.Is.at(bs, r, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +i: Fl.Val, q: Wx.Known(i, U.U(j))) -> Goes(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(Fl.Val.u32{U.U(W.Size(1n+p))}, Wf.E1(i, Wf.E1(Fl.Val.bool(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p))))), Fl.Val.nil{}))))), fs}}, W.Both(W.Tr.val(Lf.Leaf.two{x, y}), W.Tr.at(1n+p, Lf.Leaf.two{x, y}, j)), fs):
  match q:
    case Inl{e}:
      %Equal.sym(Fl.Val, i, Fl.Val.u32{U.U(j)}, e) : Goes(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(Fl.Val.u32{U.U(W.Size(1n+p))}, Wf.E1(_, Wf.E1(Fl.Val.bool(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p))))), Fl.Val.nil{}))))), fs}}, W.Both(W.Tr.val(Lf.Leaf.two{x, y}), W.Tr.at(1n+p, Lf.Leaf.two{x, y}, j)), fs)
      %Equal.sym(Bool, U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p)))), Wf.is.low(j, 1n+p), Wf.low.lt(j, 1n+p, Wf.fits.lt(j, W.Size(1n+p), lt, f), f)) : Goes(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(Fl.Val.u32{U.U(W.Size(1n+p))}, Wf.E1(Fl.Val.u32{U.U(j)}, Wf.E1(Fl.Val.bool(_), Fl.Val.nil{}))))), fs}}, W.Both(W.Tr.val(Lf.Leaf.two{x, y}), W.Tr.at(1n+p, Lf.Leaf.two{x, y}, j)), fs)
      Inr{Wf.get(1n+p, Lf.Leaf.two{x, y}, bs, h, l, r, j, ty, fs, ist, lt, f, find, fl, fr)}
    case Inr{no}:
      Inl{Wr.get.place(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p)))), i, bs, h, l, r, W.Tr.val(x), W.Tr.val(y), ty, U.U(W.Size(1n+p)), fs, no)}

def get.count(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +p: Nat, +x: Lf.Leaf<Fl.Val>, +y: Lf.Leaf<Fl.Val>, +j: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +ist: W.T(W.Tr.is(1n+p, Lf.Leaf.two{x, y})), +lt: Wf.Lt(j, W.Size(1n+p)), +f: W.Fits(W.Size(1n+p)), +find: Wf.Is.at(bs, h, Fl.Way.run{}, 5n, Sl.Code.get(h, l, r)), +fl: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fr: Wf.Is.at(bs, r, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +n: Fl.Val, +i: Fl.Val, q: Wx.Known(n, U.U(W.Size(1n+p))), +qi: Wx.Known(i, U.U(j))) -> Goes(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(n, Wf.E1(i, Wf.E1(Fl.Val.bool(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p))))), Fl.Val.nil{}))))), fs}}, W.Both(W.Tr.val(Lf.Leaf.two{x, y}), W.Tr.at(1n+p, Lf.Leaf.two{x, y}, j)), fs):
  match q:
    case Inl{e}:
      %Equal.sym(Fl.Val, n, Fl.Val.u32{U.U(W.Size(1n+p))}, e) : Goes(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(_, Wf.E1(i, Wf.E1(Fl.Val.bool(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p))))), Fl.Val.nil{}))))), fs}}, W.Both(W.Tr.val(Lf.Leaf.two{x, y}), W.Tr.at(1n+p, Lf.Leaf.two{x, y}, j)), fs)
      get.place(bs, h, l, r, p, x, y, j, ty, fs, ist, lt, f, find, fl, fr, i, qi)
    case Inr{no}:
      Inl{Wr.get.count(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p)))), n, bs, h, l, r, W.Tr.val(x), W.Tr.val(y), ty, i, fs, no)}

def get.flag(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +p: Nat, +x: Lf.Leaf<Fl.Val>, +y: Lf.Leaf<Fl.Val>, +j: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +ist: W.T(W.Tr.is(1n+p, Lf.Leaf.two{x, y})), +lt: Wf.Lt(j, W.Size(1n+p)), +f: W.Fits(W.Size(1n+p)), +find: Wf.Is.at(bs, h, Fl.Way.run{}, 5n, Sl.Code.get(h, l, r)), +fl: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fr: Wf.Is.at(bs, r, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +qn: Wx.Known(n, U.U(W.Size(1n+p))), +qi: Wx.Known(i, U.U(j)), q: Wx.Flag(z, U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p)))))) -> Goes(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(n, Wf.E1(i, Wf.E1(z, Fl.Val.nil{}))))), fs}}, W.Both(W.Tr.val(Lf.Leaf.two{x, y}), W.Tr.at(1n+p, Lf.Leaf.two{x, y}, j)), fs):
  match q:
    case Inl{e}:
      %Equal.sym(Fl.Val, z, Fl.Val.bool(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p))))), e) : Goes(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(n, Wf.E1(i, Wf.E1(_, Fl.Val.nil{}))))), fs}}, W.Both(W.Tr.val(Lf.Leaf.two{x, y}), W.Tr.at(1n+p, Lf.Leaf.two{x, y}, j)), fs)
      get.count(bs, h, l, r, p, x, y, j, ty, fs, ist, lt, f, find, fl, fr, n, i, qn, qi)
    case Inr{no}:
      Inl{Wr.get.flag(z, bs, h, l, r, W.Tr.val(x), W.Tr.val(y), ty, n, i, fs, no)}

# LAW: what Flow does in an array of 2^k elements, for numbers that fit it
def get(k: Nat, t: Lf.Leaf<Fl.Val>, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +j: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +ist: W.T(W.Tr.is(k, t)), +lt: Wf.Lt(j, W.Size(k)), +f: W.Fits(W.Size(k)), +find: Wf.Is.at(bs, h, Fl.Way.run{}, 5n, Sl.Code.get(h, l, r)), +fl: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fr: Wf.Is.at(bs, r, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +qn: Wx.Known(n, U.U(W.Size(k))), +qi: Wx.Known(i, U.U(j)), +qz: Wx.Flag(z, U32.is_lt(U.U(j), U32.shr(U.U(W.Size(k)))))) -> Goes(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(t), Wf.E1(n, Wf.E1(i, Wf.E1(z, Fl.Val.nil{}))))), fs}}, W.Both(W.Tr.val(t), W.Tr.at(k, t, j)), fs):
  match k t:
    case 0n Lf.Leaf.one{+e}:
      Inr{Wf.get.leaf(bs, h, l, r, e, ty, n, i, z, fs, K.and.l(Fl.Val.is_term(e), Fl.Val.is_data(e), ist), K.and.r(Fl.Val.is_term(e), Fl.Val.is_data(e), ist))}
    case 1n+(+p) Lf.Leaf.two{+x, +y}:
      get.flag(bs, h, l, r, p, x, y, j, ty, fs, ist, lt, f, find, fl, fr, n, i, z, qn, qi, qz)
    case 0n Lf.Leaf.two{+x, +y}:
      K.ff(Goes(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(n, Wf.E1(i, Wf.E1(z, Fl.Val.nil{}))))), fs}}, W.Both(W.Tr.val(Lf.Leaf.two{x, y}), W.Tr.at(0n, Lf.Leaf.two{x, y}, j)), fs), ist)
    case 1n+(+p) Lf.Leaf.one{+e}:
      K.ff(Goes(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.one{e}), Wf.E1(n, Wf.E1(i, Wf.E1(z, Fl.Val.nil{}))))), fs}}, W.Both(W.Tr.val(Lf.Leaf.one{e}), W.Tr.at(1n+p, Lf.Leaf.one{e}, j)), fs), ist)

# Set
# ---

def set.place(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +p: Nat, +x: Lf.Leaf<Fl.Val>, +y: Lf.Leaf<Fl.Val>, +j: Nat, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +ist: W.T(W.Tr.is(1n+p, Lf.Leaf.two{x, y})), +lt: Wf.Lt(j, W.Size(1n+p)), +f: W.Fits(W.Size(1n+p)), +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +fl: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fr: Wf.Is.at(bs, r, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +tv: W.T(Fl.Val.is_term(v)), +i: Fl.Val, q: Wx.Known(i, U.U(j))) -> Goes(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(Fl.Val.u32{U.U(W.Size(1n+p))}, Wf.E1(i, Wf.E1(v, Wf.E1(Fl.Val.bool(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p))))), Fl.Val.nil{})))))), fs}}, W.Both(W.Tr.val(W.Tr.put(1n+p, Lf.Leaf.two{x, y}, j, v)), W.Tr.at(1n+p, Lf.Leaf.two{x, y}, j)), fs):
  match q:
    case Inl{e}:
      %Equal.sym(Fl.Val, i, Fl.Val.u32{U.U(j)}, e) : Goes(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(Fl.Val.u32{U.U(W.Size(1n+p))}, Wf.E1(_, Wf.E1(v, Wf.E1(Fl.Val.bool(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p))))), Fl.Val.nil{})))))), fs}}, W.Both(W.Tr.val(W.Tr.put(1n+p, Lf.Leaf.two{x, y}, j, v)), W.Tr.at(1n+p, Lf.Leaf.two{x, y}, j)), fs)
      %Equal.sym(Bool, U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p)))), Wf.is.low(j, 1n+p), Wf.low.lt(j, 1n+p, Wf.fits.lt(j, W.Size(1n+p), lt, f), f)) : Goes(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(Fl.Val.u32{U.U(W.Size(1n+p))}, Wf.E1(Fl.Val.u32{U.U(j)}, Wf.E1(v, Wf.E1(Fl.Val.bool(_), Fl.Val.nil{})))))), fs}}, W.Both(W.Tr.val(W.Tr.put(1n+p, Lf.Leaf.two{x, y}, j, v)), W.Tr.at(1n+p, Lf.Leaf.two{x, y}, j)), fs)
      Inr{Wf.set(1n+p, Lf.Leaf.two{x, y}, bs, h, l, r, j, v, ty, fs, ist, lt, f, find, fl, fr, tv)}
    case Inr{no}:
      Inl{Wr.set.place(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p)))), i, bs, h, l, r, W.Tr.val(x), W.Tr.val(y), ty, U.U(W.Size(1n+p)), v, fs, no)}

def set.count(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +p: Nat, +x: Lf.Leaf<Fl.Val>, +y: Lf.Leaf<Fl.Val>, +j: Nat, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +ist: W.T(W.Tr.is(1n+p, Lf.Leaf.two{x, y})), +lt: Wf.Lt(j, W.Size(1n+p)), +f: W.Fits(W.Size(1n+p)), +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +fl: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fr: Wf.Is.at(bs, r, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +tv: W.T(Fl.Val.is_term(v)), +n: Fl.Val, +i: Fl.Val, q: Wx.Known(n, U.U(W.Size(1n+p))), +qi: Wx.Known(i, U.U(j))) -> Goes(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(n, Wf.E1(i, Wf.E1(v, Wf.E1(Fl.Val.bool(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p))))), Fl.Val.nil{})))))), fs}}, W.Both(W.Tr.val(W.Tr.put(1n+p, Lf.Leaf.two{x, y}, j, v)), W.Tr.at(1n+p, Lf.Leaf.two{x, y}, j)), fs):
  match q:
    case Inl{e}:
      %Equal.sym(Fl.Val, n, Fl.Val.u32{U.U(W.Size(1n+p))}, e) : Goes(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(_, Wf.E1(i, Wf.E1(v, Wf.E1(Fl.Val.bool(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p))))), Fl.Val.nil{})))))), fs}}, W.Both(W.Tr.val(W.Tr.put(1n+p, Lf.Leaf.two{x, y}, j, v)), W.Tr.at(1n+p, Lf.Leaf.two{x, y}, j)), fs)
      set.place(bs, h, l, r, p, x, y, j, v, ty, fs, ist, lt, f, find, fl, fr, tv, i, qi)
    case Inr{no}:
      Inl{Wr.set.count(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p)))), n, bs, h, l, r, W.Tr.val(x), W.Tr.val(y), ty, i, v, fs, no)}

def set.flag(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +p: Nat, +x: Lf.Leaf<Fl.Val>, +y: Lf.Leaf<Fl.Val>, +j: Nat, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +ist: W.T(W.Tr.is(1n+p, Lf.Leaf.two{x, y})), +lt: Wf.Lt(j, W.Size(1n+p)), +f: W.Fits(W.Size(1n+p)), +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +fl: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fr: Wf.Is.at(bs, r, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +tv: W.T(Fl.Val.is_term(v)), +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +qn: Wx.Known(n, U.U(W.Size(1n+p))), +qi: Wx.Known(i, U.U(j)), q: Wx.Flag(z, U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p)))))) -> Goes(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(n, Wf.E1(i, Wf.E1(v, Wf.E1(z, Fl.Val.nil{})))))), fs}}, W.Both(W.Tr.val(W.Tr.put(1n+p, Lf.Leaf.two{x, y}, j, v)), W.Tr.at(1n+p, Lf.Leaf.two{x, y}, j)), fs):
  match q:
    case Inl{e}:
      %Equal.sym(Fl.Val, z, Fl.Val.bool(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p))))), e) : Goes(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(n, Wf.E1(i, Wf.E1(v, Wf.E1(_, Fl.Val.nil{})))))), fs}}, W.Both(W.Tr.val(W.Tr.put(1n+p, Lf.Leaf.two{x, y}, j, v)), W.Tr.at(1n+p, Lf.Leaf.two{x, y}, j)), fs)
      set.count(bs, h, l, r, p, x, y, j, v, ty, fs, ist, lt, f, find, fl, fr, tv, n, i, qn, qi)
    case Inr{no}:
      Inl{Wr.set.flag(z, bs, h, l, r, W.Tr.val(x), W.Tr.val(y), ty, n, i, v, fs, no)}

# LAW: what Flow does in an array of 2^k elements, for numbers that fit it
def set(k: Nat, t: Lf.Leaf<Fl.Val>, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +j: Nat, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +ist: W.T(W.Tr.is(k, t)), +lt: Wf.Lt(j, W.Size(k)), +f: W.Fits(W.Size(k)), +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +fl: Wf.Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fr: Wf.Is.at(bs, r, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +tv: W.T(Fl.Val.is_term(v)), +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +qn: Wx.Known(n, U.U(W.Size(k))), +qi: Wx.Known(i, U.U(j)), +qz: Wx.Flag(z, U32.is_lt(U.U(j), U32.shr(U.U(W.Size(k)))))) -> Goes(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(t), Wf.E1(n, Wf.E1(i, Wf.E1(v, Wf.E1(z, Fl.Val.nil{})))))), fs}}, W.Both(W.Tr.val(W.Tr.put(k, t, j, v)), W.Tr.at(k, t, j)), fs):
  match k t:
    case 0n Lf.Leaf.one{+e}:
      Inr{Wf.set.leaf(bs, h, l, r, e, ty, n, i, v, z, fs, K.and.l(Fl.Val.is_term(e), Fl.Val.is_data(e), ist), tv)}
    case 1n+(+p) Lf.Leaf.two{+x, +y}:
      set.flag(bs, h, l, r, p, x, y, j, v, ty, fs, ist, lt, f, find, fl, fr, tv, n, i, z, qn, qi, qz)
    case 0n Lf.Leaf.two{+x, +y}:
      K.ff(Goes(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(n, Wf.E1(i, Wf.E1(v, Wf.E1(z, Fl.Val.nil{})))))), fs}}, W.Both(W.Tr.val(W.Tr.put(0n, Lf.Leaf.two{x, y}, j, v)), W.Tr.at(0n, Lf.Leaf.two{x, y}, j)), fs), ist)
    case 1n+(+p) Lf.Leaf.one{+e}:
      K.ff(Goes(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.one{e}), Wf.E1(n, Wf.E1(i, Wf.E1(v, Wf.E1(z, Fl.Val.nil{})))))), fs}}, W.Both(W.Tr.val(W.Tr.put(1n+p, Lf.Leaf.one{e}, j, v)), W.Tr.at(1n+p, Lf.Leaf.one{e}, j)), fs), ist)

# Set, with a value of no term
# ----------------------------

def put.place(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +p: Nat, +x: Lf.Leaf<Fl.Val>, +y: Lf.Leaf<Fl.Val>, +j: Nat, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +ist: W.T(W.Tr.is(1n+p, Lf.Leaf.two{x, y})), +lt: Wf.Lt(j, W.Size(1n+p)), +f: W.Fits(W.Size(1n+p)), +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +nv: Wr.No(v), +i: Fl.Val, q: Wx.Known(i, U.U(j))) -> Wr.Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(Fl.Val.u32{U.U(W.Size(1n+p))}, Wf.E1(i, Wf.E1(v, Wf.E1(Fl.Val.bool(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p))))), Fl.Val.nil{})))))), fs}}):
  match q:
    case Inl{e}:
      %Equal.sym(Fl.Val, i, Fl.Val.u32{U.U(j)}, e) : Wr.Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(Fl.Val.u32{U.U(W.Size(1n+p))}, Wf.E1(_, Wf.E1(v, Wf.E1(Fl.Val.bool(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p))))), Fl.Val.nil{})))))), fs}})
      %Equal.sym(Bool, U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p)))), Wf.is.low(j, 1n+p), Wf.low.lt(j, 1n+p, Wf.fits.lt(j, W.Size(1n+p), lt, f), f)) : Wr.Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(Fl.Val.u32{U.U(W.Size(1n+p))}, Wf.E1(Fl.Val.u32{U.U(j)}, Wf.E1(v, Wf.E1(Fl.Val.bool(_), Fl.Val.nil{})))))), fs}})
      Wr.put(1n+p, Lf.Leaf.two{x, y}, bs, h, l, r, j, v, ty, fs, ist, lt, f, find, nv)
    case Inr{no}:
      Wr.set.place(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p)))), i, bs, h, l, r, W.Tr.val(x), W.Tr.val(y), ty, U.U(W.Size(1n+p)), v, fs, no)

def put.count(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +p: Nat, +x: Lf.Leaf<Fl.Val>, +y: Lf.Leaf<Fl.Val>, +j: Nat, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +ist: W.T(W.Tr.is(1n+p, Lf.Leaf.two{x, y})), +lt: Wf.Lt(j, W.Size(1n+p)), +f: W.Fits(W.Size(1n+p)), +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +nv: Wr.No(v), +n: Fl.Val, +i: Fl.Val, q: Wx.Known(n, U.U(W.Size(1n+p))), +qi: Wx.Known(i, U.U(j))) -> Wr.Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(n, Wf.E1(i, Wf.E1(v, Wf.E1(Fl.Val.bool(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p))))), Fl.Val.nil{})))))), fs}}):
  match q:
    case Inl{e}:
      %Equal.sym(Fl.Val, n, Fl.Val.u32{U.U(W.Size(1n+p))}, e) : Wr.Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(_, Wf.E1(i, Wf.E1(v, Wf.E1(Fl.Val.bool(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p))))), Fl.Val.nil{})))))), fs}})
      put.place(bs, h, l, r, p, x, y, j, v, ty, fs, ist, lt, f, find, nv, i, qi)
    case Inr{no}:
      Wr.set.count(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p)))), n, bs, h, l, r, W.Tr.val(x), W.Tr.val(y), ty, i, v, fs, no)

def put.flag(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +p: Nat, +x: Lf.Leaf<Fl.Val>, +y: Lf.Leaf<Fl.Val>, +j: Nat, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +ist: W.T(W.Tr.is(1n+p, Lf.Leaf.two{x, y})), +lt: Wf.Lt(j, W.Size(1n+p)), +f: W.Fits(W.Size(1n+p)), +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +nv: Wr.No(v), +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +qn: Wx.Known(n, U.U(W.Size(1n+p))), +qi: Wx.Known(i, U.U(j)), q: Wx.Flag(z, U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p)))))) -> Wr.Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(n, Wf.E1(i, Wf.E1(v, Wf.E1(z, Fl.Val.nil{})))))), fs}}):
  match q:
    case Inl{e}:
      %Equal.sym(Fl.Val, z, Fl.Val.bool(U32.is_lt(U.U(j), U32.shr(U.U(W.Size(1n+p))))), e) : Wr.Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(n, Wf.E1(i, Wf.E1(v, Wf.E1(_, Fl.Val.nil{})))))), fs}})
      put.count(bs, h, l, r, p, x, y, j, v, ty, fs, ist, lt, f, find, nv, n, i, qn, qi)
    case Inr{no}:
      Wr.set.flag(z, bs, h, l, r, W.Tr.val(x), W.Tr.val(y), ty, n, i, v, fs, no)

def put(k: Nat, t: Lf.Leaf<Fl.Val>, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +j: Nat, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +ist: W.T(W.Tr.is(k, t)), +lt: Wf.Lt(j, W.Size(k)), +f: W.Fits(W.Size(k)), +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +nv: Wr.No(v), +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +qn: Wx.Known(n, U.U(W.Size(k))), +qi: Wx.Known(i, U.U(j)), +qz: Wx.Flag(z, U32.is_lt(U.U(j), U32.shr(U.U(W.Size(k)))))) -> Wr.Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(t), Wf.E1(n, Wf.E1(i, Wf.E1(v, Wf.E1(z, Fl.Val.nil{})))))), fs}}):
  match k t:
    case 0n Lf.Leaf.one{+e}:
      (3n, Wf.set.leaf.wrong(bs, h, l, r, e, ty, n, i, v, z, fs, nv))
    case 1n+(+p) Lf.Leaf.two{+x, +y}:
      put.flag(bs, h, l, r, p, x, y, j, v, ty, fs, ist, lt, f, find, nv, n, i, z, qn, qi, qz)
    case 0n Lf.Leaf.two{+x, +y}:
      K.ff(Wr.Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.two{x, y}), Wf.E1(n, Wf.E1(i, Wf.E1(v, Wf.E1(z, Fl.Val.nil{})))))), fs}}), ist)
    case 1n+(+p) Lf.Leaf.one{+e}:
      K.ff(Wr.Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), Wf.E1(ty, Wf.E1(W.Tr.val(Lf.Leaf.one{e}), Wf.E1(n, Wf.E1(i, Wf.E1(v, Wf.E1(z, Fl.Val.nil{})))))), fs}}), ist)
