# selection: the size of an array, and a new array
# ================================================
#
# The two functions of arrays that ask no element: the short way does what Flow does.

import Base
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/sums.bend as U
import ../../shared/wasm/limits.bend as Li
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_tree.bend as At
import ../../Runtime/proofs/arr_num.bend as An2
import ../../Runtime/proofs/arr_made.bend as Am
import ../../Runtime/proofs/arr_els.bend as Ae
import ../../Runtime/proofs/arr_set.bend as As2
import ../../Runtime/proofs/arr_copy.bend as Ac
import ../../Runtime/proofs/arr_node.bend as An
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_pt.bend as Sp
import ./sim_val.bend as Sv
import ./sim_end.bend as Sn
import ./sim_run.bend as Sr
import ./sim_test.bend as St
import ./sim_call.bend as Sc
import ./sim_array.bend as Ar
import ./sim_flat.bend as Sf
import ./sim_node.bend as Nd
import ./sim_make.bend as Mk
import ./walk_val.bend as W
import ./walk_flow.bend as Wf
import ./walk_end.bend as We
import ./walk_tree.bend as Wt
import ./walk_runs.bend as Rn
import ./walk_test.bend as Wx
import ./walk_wrong.bend as Wr
import ./walk_go.bend as Go
import ./walk_fast.bend as Fa

# Size
# ----

def Size.at(+fh: Nt.Fn, +fl: Nt.Fn, +ty: Fl.Val, +a: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.Step:
  Fl.Step.next{Fl.State{Sl.Code.size(fh, fl), Wf.E1(ty, Wf.E1(a, Fl.Val.nil{})), fs}}

def count.fit(u: U32) -> {Wx.Count(u) == Some{Wx.Wu(u)} : Maybe<&2, Nt.Wd>}:
  match u:
    case U32{_}:
      {==}

def count.exp(h: Ss.Here, +l: Nat, +ls: List<&2, Nt.Wd>, +p: Nat, +s: Nat, +k: Nat, g: {Nt.Wds.get(ls, l) == Some{Nt.Wd.arr{p, s, k}} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Sl.Exp.count(Nt.Exp.loc{l}), ls) == Some{Wx.Wu(U.U(W.Size(k)))} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, l), Some{Nt.Wd.arr{p, s, k}}, g) : {Nt.Exp.op.run(Nt.Op.count{}, _, Wx.None1()) == Some{Wx.Wu(U.U(W.Size(k)))} : Maybe<&2, Nt.Wd>}
      count.fit(U.U(W.Size(k)))

def num.elem(+h: Ss.Here, u: U32) -> Fa.Elem(h, Fl.Val.u32{u}, Wx.Wu(u)):
  match u:
    case U32{+w}:
      ({==}, ({==}, Sp.leaf.here(h, Wx.Wu(U32{w}), {==})))

def size.reach(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 2n, Sl.Code.size(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.sized(fr)), +ty: Fl.Val, +a: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, a, w1), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +ds: List<&2, A.Blk>, +p: Nat, +s: Nat, +k: Nat, +es: List<&2, A.El>, +tr: W.Tr, o: Fa.Opened(a, ds, p, s, k, es, tr)) -> Wf.Reach(Ss.Fix.bs(x), Size.at(fh, fl, ty, a, fs), W.Both(a, W.Num(W.Size(k))), fs):
  match o:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ea, Tuple{+ist, _}}}}}}:
      %Equal.sym(Fl.Val, a, W.Tr.val(tr), ea) : Wf.Reach(Ss.Fix.bs(x), Size.at(fh, fl, ty, _, fs), W.Both(_, W.Num(W.Size(k))), fs)
      Wf.size(k, tr, Ss.Fix.bs(x), fh, fl, fr, ty, fs, ist, find, f1)

def size.tr(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 2n, Sl.Code.size(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.sized(fr)), +ty: Fl.Val, +a: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, a, w1), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +n0: Nat, +ds: List<&2, A.Blk>, +ta: Ss.T(Fl.Val.is_term(a)), +p: Nat, +s: Nat, +k: Nat, +ew: {w1 == Nt.Wd.arr{p, s, k} : Nt.Wd}, +es: List<&2, A.El>, +tr: W.Tr, +o: Fa.Opened(a, ds, p, s, k, es, tr)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Size.at(fh, fl, ty, a, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.size{}, c, c), [w0, w1, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  Fa.on(x, n0, Size.at(fh, fl, ty, a, fs), Nt.Exp.loc{1n}, Sl.Ins.both(Nt.Exp.loc{1n}, Sl.Exp.count(Nt.Exp.loc{1n}), 3n, Nt.Exp.loc{2n}), c, [w0, w1, wk], h, p, s, k, Ar.loc.exp(h, 1n, [w0, w1, wk], Nt.Wd.arr{p, s, k}, Fa.some.eq(w1, Nt.Wd.arr{p, s, k}, ew)),
    Fa.pair.end(x, fine, n0, Size.at(fh, fl, ty, a, fs), a, W.Num(W.Size(k)), Nt.Exp.loc{1n}, Sl.Exp.count(Nt.Exp.loc{1n}), 3n, 2n, [w0, w1, wk], h, live, room, w1, Wx.Wu(U.U(W.Size(k))), wk, Ar.loc.exp(h, 1n, [w0, w1, wk], w1, {==}), count.exp(h, 1n, [w0, w1, wk], p, s, k, Fa.some.eq(w1, Nt.Wd.arr{p, s, k}, ew)),
      +y => {==}, +y => {==}, (ta, (Fa.has.good(h, a, w1, v1), Fa.has.holds(h, a, w1, v1))), num.elem(h, U.U(W.Size(k))), fs, gf, hk, size.reach(x, fine, h, live, room, fh, fl, fr, find, f1, ty, a, w0, w1, wk, v1, fs, gf, hk, ds, p, s, k, es, tr, o)))

def size.es(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 2n, Sl.Code.size(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.sized(fr)), +ty: Fl.Val, +a: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, a, w1), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +n0: Nat, +ds: List<&2, A.Blk>, +ta: Ss.T(Fl.Val.is_term(a)), +p: Nat, +s: Nat, +k: Nat, +ew: {w1 == Nt.Wd.arr{p, s, k} : Nt.Wd}, +es: List<&2, A.El>, o: Hp.Ex(W.Tr, t => Fa.Opened(a, ds, p, s, k, es, t))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Size.at(fh, fl, ty, a, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.size{}, c, c), [w0, w1, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match o:
    case Tuple{+tr, t}:
      size.tr(x, fine, h, live, room, fh, fl, fr, find, f1, ty, a, w0, w1, wk, v1, fs, gf, hk, c, n0, ds, ta, p, s, k, ew, es, tr, t)

def size.arr(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 2n, Sl.Code.size(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.sized(fr)), +ty: Fl.Val, +a: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, a, w1), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +n0: Nat, +ds: List<&2, A.Blk>, +ta: Ss.T(Fl.Val.is_term(a)), +p: Nat, +s: Nat, +k: Nat, +ew: {w1 == Nt.Wd.arr{p, s, k} : Nt.Wd}, o: Hp.Ex(List<&2, A.El>, es => Hp.Ex(W.Tr, t => Fa.Opened(a, ds, p, s, k, es, t)))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Size.at(fh, fl, ty, a, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.size{}, c, c), [w0, w1, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match o:
    case Tuple{+es, t}:
      size.es(x, fine, h, live, room, fh, fl, fr, find, f1, ty, a, w0, w1, wk, v1, fs, gf, hk, c, n0, ds, ta, p, s, k, ew, es, t)

def test.no(+x: Ss.Fix, +n: Nat, -t: Fl.Step, +e: Nt.Exp, +i: Nt.Ins, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, no: {Nt.Exp.test.run(Nt.Test.arr{}, Some{w}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, c, ls, Ss.Here.state(h), Ss.Fix.fs(x)))) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Sl.If(Nt.Test.arr{}, e, i, c), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  St.ends.same(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Sl.If(Nt.Test.arr{}, e, i, c), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, c, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, False{}, Nt.Test.arr{}, e, i, c, ls, h, Ss.Fix.fs(x), w, g, no), slow)

def size.shape(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 2n, Sl.Code.size(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.sized(fr)), +ty: Fl.Val, +a: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, a, w1), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +n0: Nat, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Size.at(fh, fl, ty, a, fs), Nt.Ins.run(n0, c, [w0, w1, wk], Ss.Here.state(h), Ss.Fix.fs(x))), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +ta: Ss.T(Fl.Val.is_term(a)), q: An.Shape(ds, w1, Re.Tree.of(a))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Size.at(fh, fl, ty, a, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.size{}, c, c), [w0, w1, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match q:
    case Inl{no}:
      test.no(x, n0, Size.at(fh, fl, ty, a, fs), Nt.Exp.loc{1n}, Sl.Ins.both(Nt.Exp.loc{1n}, Sl.Exp.count(Nt.Exp.loc{1n}), 3n, Nt.Exp.loc{2n}), c, [w0, w1, wk], h, w1, Ar.loc.exp(h, 1n, [w0, w1, wk], w1, {==}), no, slow)
    case Inr{Tuple{+p, Tuple{+s, Tuple{+k, Tuple{ew, arr}}}}}:
      size.arr(x, fine, h, live, room, fh, fl, fr, find, f1, ty, a, w0, w1, wk, v1, fs, gf, hk, c, n0, ds, ta, p, s, k, ew, Fa.open(x, h, ds, f, a, ta, Fa.has.good(h, a, w1, v1), p, s, k, arr))

def size.ds(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 2n, Sl.Code.size(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.sized(fr)), +ty: Fl.Val, +a: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, a, w1), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +n0: Nat, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Size.at(fh, fl, ty, a, fs), Nt.Ins.run(n0, c, [w0, w1, wk], Ss.Here.state(h), Ss.Fix.fs(x))), +ta: Ss.T(Fl.Val.is_term(a)), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Size.at(fh, fl, ty, a, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.size{}, c, c), [w0, w1, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  size.shape(x, fine, h, live, room, fh, fl, fr, find, f1, ty, a, w0, w1, wk, v1, fs, gf, hk, c, n0, slow, ds, f, ta, Nd.shape.here(h, Re.Tree.of(a), w1, ds, Ss.Fix.max(x), Nd.flats.is(x, h, ds, f), Mk.tree.whole(a), Fa.has.holds(h, a, w1, v1)))

def size.term(b: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 2n, Sl.Code.size(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.sized(fr)), +ty: Fl.Val, +a: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, a, w1), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +n0: Nat, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Size.at(fh, fl, ty, a, fs), Nt.Ins.run(n0, c, [w0, w1, wk], Ss.Here.state(h), Ss.Fix.fs(x))), fl0: Hp.Ex(List<&2, A.Blk>, ds => Nd.Flats(x, h, ds)), +tb: {Fl.Val.is_term(a) == b : Bool}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Size.at(fh, fl, ty, a, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.size{}, c, c), [w0, w1, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match b fl0:
    case False{} _:
      Inl{Wr.size.array(a, Ss.Fix.bs(x), fh, fl, fr, ty, fs, tb)}
    case True{} Tuple{+ds, f}:
      size.ds(x, fine, h, live, room, fh, fl, fr, find, f1, ty, a, w0, w1, wk, v1, fs, gf, hk, c, n0, slow, tb, ds, f)

# LAW: size does what Flow does, by the array in one step or by the code c of its block
def size(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 2n, Sl.Code.size(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.sized(fr)), +ty: Fl.Val, +a: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, a, w1), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +n0: Nat, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Size.at(fh, fl, ty, a, fs), Nt.Ins.run(n0, c, [w0, w1, wk], Ss.Here.state(h), Ss.Fix.fs(x)))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Size.at(fh, fl, ty, a, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.size{}, c, c), [w0, w1, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  size.term(Fl.Val.is_term(a), x, fine, h, live, room, fh, fl, fr, find, f1, ty, a, w0, w1, wk, v1, fs, gf, hk, c, n0, slow, Nd.flats(x, h, live), {==})

# New
# ---

def New.at(+fh: Nt.Fn, +fl: Nt.Fn, +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.Step:
  Fl.Step.next{Fl.State{Sl.Code.new(fh, fl), Wf.E1(ty, Wf.E1(n, Wf.E1(v, Fl.Val.nil{}))), fs}}

def Rfl1() -> Maybe<&2, Nt.Wd>:
  Some{Nt.Wd.rfl{}}

def New.test() -> Nt.Exp:
  Sl.Exp.when(Nt.Test.num{Nt.Num.nat{}}, Nt.Exp.loc{1n}, Sl.Exp.any(), Sl.Exp.when(Sl.Test.less(), Nt.Exp.loc{1n}, Sl.Exp.nat(23n), Sl.Exp.kept(Nt.Exp.loc{2n}, Nt.Exp.imm{Nt.Wd.rfl{}})))

def New.word(+w1: Nt.Wd, +w2: Nt.Wd) -> Maybe<&2, Nt.Wd>:
  Wx.When(Wx.T1(Nt.Test.num{Nt.Num.nat{}}, w1), Wx.When(Wx.T2(Nt.Rel.lt{}, w1, Some{Nt.Wd.nat{23n}}), Wx.Keep(w2, Rfl1())))

def new.exp(h: Ss.Here, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd) -> {Nt.State.exp(Ss.Here.state(h), New.test(), [w0, w1, w2, wk]) == New.word(w1, w2) : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      +st = Ss.Here.state(Ss.Here{m, r, g, new, old})
      Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, y => Wx.When(Wx.T1(Nt.Test.num{Nt.Num.nat{}}, w1), Wx.When(Wx.T2(Nt.Rel.lt{}, w1, Some{Nt.Wd.nat{23n}}), y)), Nt.State.exp(st, Sl.Exp.kept(Nt.Exp.loc{2n}, Nt.Exp.imm{Nt.Wd.rfl{}}), [w0, w1, w2, wk]), Wx.Keep(w2, Rfl1()), Wx.kept.exp(Ss.Here{m, r, g, new, old}, Nt.Exp.loc{2n}, Nt.Exp.imm{Nt.Wd.rfl{}}, [w0, w1, w2, wk], w2, {==}))

# the size is a Nat that is small, and the value can be an element
def Newly(+n: Fl.Val, +v: Fl.Val, +w1: Nt.Wd, +w2: Nt.Wd) -> Data:
  Hp.Ex(Nat, j => K.P2({n == Fl.Val.nat{j} : Fl.Val}, K.P2({w1 == Nt.Wd.nat{j} : Nt.Wd}, K.P2(Ss.T(Nat.is_le(j, Nt.Flat.depth())), Wx.Kept(v, w2)))))

def says.map(+r: Maybe<&2, Nt.Wd>, +q: Maybe<&2, Nt.Wd>, -P: Data, -Q: Data, f: P -> Q, s: Wx.Says(r, q, P)) -> Wx.Says(r, q, Q):
  match s:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{p, e}}:
      Inr{(f(p), e)}

def new.lt(+j: Nat, +b: Bool, +e: {Nat.is_lt(j, 23n) == b : Bool}) -> {Wx.T2(Nt.Rel.lt{}, Nt.Wd.nat{j}, Some{Nt.Wd.nat{23n}}) == Some{b} : Maybe<&2, Bool>}:
  Equal.cong(Bool, Maybe<&2, Bool>, y => Some{y}, Nat.is_lt(j, 23n), b, e)

def nat.word(+n: Fl.Val, +j: Nat, +b: Sv.Ad, en: {n == Fl.Val.nat{j} : Fl.Val}) -> {Sv.Val.word(n, b) == Nt.Wd.nat{j} : Nt.Wd}:
  %Equal.sym(Fl.Val, n, Fl.Val.nat{j}, en) : {Sv.Val.word(_, b) == Nt.Wd.nat{j} : Nt.Wd}
  {==}

def new.nat(+h: Ss.Here, +n: Fl.Val, +v: Fl.Val, +w1: Nt.Wd, +w2: Nt.Wd, +v2: Fa.Has(h, v, w2), +tv: Ss.T(Fl.Val.is_term(v)), +b2: Sv.Ad, +e2: {w2 == Sv.Val.word(v, b2) : Nt.Wd}, +j: Nat, +en: {n == Fl.Val.nat{j} : Fl.Val}, +ew: {w1 == Nt.Wd.nat{j} : Nt.Wd}) ->
  Wx.Says(Wx.When(Wx.T2(Nt.Rel.lt{}, w1, Some{Nt.Wd.nat{23n}}), Wx.Keep(w2, Rfl1())), Rfl1(), Newly(n, v, w1, w2)):
  Wx.when(Nat.is_lt(j, 23n), Wx.T2(Nt.Rel.lt{}, w1, Some{Nt.Wd.nat{23n}}), Wx.Keep(w2, Rfl1()), Rfl1(), Newly(n, v, w1, w2), (%Equal.sym(Nt.Wd, w1, Nt.Wd.nat{j}, ew) : {Wx.T2(Nt.Rel.lt{}, _, Some{Nt.Wd.nat{23n}}) == Some{Nat.is_lt(j, 23n)} : Maybe<&2, Bool>}; new.lt(j, Nat.is_lt(j, 23n), {==})), +l =>
    says.map(Wx.Keep(w2, Rfl1()), Rfl1(), Wx.Kept(v, w2), Newly(n, v, w1, w2), +kp => (j, (en, (ew, (K.lt.le(j, 23n, l), kp)))), Wx.keep(v, w2, h, b2, e2, Fa.has.holds(h, v, w2, v2), tv, Fa.has.good(h, v, w2, v2), Rfl1())))

def new.nat.of(+h: Ss.Here, +n: Fl.Val, +v: Fl.Val, +w1: Nt.Wd, +w2: Nt.Wd, +v2: Fa.Has(h, v, w2), +tv: Ss.T(Fl.Val.is_term(v)), +b1: Sv.Ad, +e1: {w1 == Sv.Val.word(n, b1) : Nt.Wd}, +b2: Sv.Ad, +e2: {w2 == Sv.Val.word(v, b2) : Nt.Wd}, i: Wx.Is.nat(n)) ->
  Wx.Says(Wx.When(Wx.T2(Nt.Rel.lt{}, w1, Some{Nt.Wd.nat{23n}}), Wx.Keep(w2, Rfl1())), Rfl1(), Newly(n, v, w1, w2)):
  match i:
    case Tuple{+j, en}:
      +en2 = {en : {n == Fl.Val.nat{j} : Fl.Val}}
      new.nat(h, n, v, w1, w2, v2, tv, b2, e2, j, en2, Equal.trans(Nt.Wd, w1, Sv.Val.word(n, b1), Nt.Wd.nat{j}, e1, nat.word(n, j, b1, en2)))

def new.says.of(+h: Ss.Here, +n: Fl.Val, +v: Fl.Val, +w1: Nt.Wd, +w2: Nt.Wd, +v2: Fa.Has(h, v, w2), +tn: Ss.T(Fl.Val.is_term(n)), +tv: Ss.T(Fl.Val.is_term(v)), +b1: Sv.Ad, +e1: {w1 == Sv.Val.word(n, b1) : Nt.Wd}, +b2: Sv.Ad, +e2: {w2 == Sv.Val.word(v, b2) : Nt.Wd}) ->
  Wx.Says(New.word(w1, w2), Rfl1(), Newly(n, v, w1, w2)):
  Wx.when(Fl.Val.is_num(Nt.Num.nat{}, n), Wx.T1(Nt.Test.num{Nt.Num.nat{}}, w1), Wx.When(Wx.T2(Nt.Rel.lt{}, w1, Some{Nt.Wd.nat{23n}}), Wx.Keep(w2, Rfl1())), Rfl1(), Newly(n, v, w1, w2),
    (%Equal.sym(Nt.Wd, w1, Sv.Val.word(n, b1), e1) : {Wx.T1(Nt.Test.num{Nt.Num.nat{}}, _) == Some{Fl.Val.is_num(Nt.Num.nat{}, n)} : Maybe<&2, Bool>}; Sv.test.num(n, Nt.Num.nat{}, b1, Nt.Wd.none{}, tn)), +g => new.nat.of(h, n, v, w1, w2, v2, tv, b1, e1, b2, e2, Wx.nat.of(n, g)))

def new.says(+h: Ss.Here, +n: Fl.Val, +v: Fl.Val, +w1: Nt.Wd, +w2: Nt.Wd, +v2: Fa.Has(h, v, w2), +tn: Ss.T(Fl.Val.is_term(n)), +tv: Ss.T(Fl.Val.is_term(v)), i1: Hp.Ex(Sv.Ad, b => {w1 == Sv.Val.word(n, b) : Nt.Wd}), i2: Hp.Ex(Sv.Ad, b => {w2 == Sv.Val.word(v, b) : Nt.Wd})) ->
  Wx.Says(New.word(w1, w2), Rfl1(), Newly(n, v, w1, w2)):
  match i1 i2:
    case Tuple{+b1, e1} Tuple{+b2, e2}:
      new.says.of(h, n, v, w1, w2, v2, tn, tv, b1, e1, b2, e2)

def tight.of(-x: Ss.Fix, -h: Ss.Here, live: Ss.Here.live(x, h), room: Ss.Here.room(h, 0n)) -> Ss.Here.tight(x, h):
  (live, room)

# the call gives no array, then the slow code goes on, or it gives the new one
def new.array(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, n, w1), +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +d: Nt.Ins, +n0: Nat, +j: Nat, +tr: W.Tr, +z: Gc.Tree, +k: Ss.Here, +next: Rn.Next(x, h, k), +p: Nat, +i: Nat, +w: Nt.Wd, +ew: {w == Nt.Wd.arr{p, 0n, i} : Nt.Wd}, +holds: Ss.Here.holds(k, z, w), s: Wt.Has(j, tr, z), r: Wf.Reach(Ss.Fix.bs(x), New.at(fh, fl, ty, n, v, fs), W.Tr.val(tr), fs)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}), [w0, w1, w2, wk, w], Ss.Here.state(k), Ss.Fix.fs(x))):
  match next s r:
    case Tuple{+lk, after0} Tuple{_, Tuple{+good, et0}} Tuple{+m, Tuple{+e, Tuple{+c, Tuple{r1, at}}}}:
      +after = {after0 : Ss.Here.after(0n, h, k)}
      +et = {et0 : {Re.Tree.of(W.Tr.val(tr)) == z : Gc.Tree}}
      +res = Nt.Ins.run(n0, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}), [w0, w1, w2, wk, w], Ss.Here.state(k), Ss.Fix.fs(x))
      +hold = {(%Equal.sym(Gc.Tree, Re.Tree.of(W.Tr.val(tr)), z, et) : Ss.Here.holds(k, _, w); holds) : Ss.Here.holds(k, Re.Tree.of(W.Tr.val(tr)), w)}
      Fa.ends.back(m, x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Fl.Step.next{Fl.State{Fl.Code.ret{c}, e, fs}}, res, r1,
        We.give(x, fine, n0, Fl.State{Fl.Code.ret{c}, e, fs}, W.Tr.val(tr), Nt.Exp.loc{4n}, Nt.Exp.loc{3n}, [w0, w1, w2, wk, w], k, tight.of(x, k, lk, Sh.room.after(0n, h, k, after, 0n, room)), w, Ar.loc.exp(k, 4n, [w0, w1, w2, wk, w], w, {==}), hold, W.val.term(tr), good, fs, gf, wk, Ar.loc.exp(k, 3n, [w0, w1, w2, wk, w], wk, {==}), Sh.keep(0n, h, k, after, Re.Frames.tree(fs), wk, hk),
          We.returns(x, e, c, W.Tr.val(tr), fs, at, W.val.term(tr)), Sv.tree.word(Re.Tree.of(W.Tr.val(tr)), k, w, Sp.tree.value(W.Tr.val(tr)), hold)))

def new.array.at(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, n, w1), +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +d: Nt.Ins, +n0: Nat, +j: Nat, +tr: W.Tr, +z: Gc.Tree, +k: Ss.Here, +next: Rn.Next(x, h, k), +p: Nat, +i: Nat, +holds: Ss.Here.holds(k, z, Nt.Wd.arr{p, 0n, i}), s: Fa.Stands(j, tr, z), r: Wf.Reach(Ss.Fix.bs(x), New.at(fh, fl, ty, n, v, fs), W.Tr.val(tr), fs)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}), [w0, w1, w2, wk, Nt.Wd.arr{p, 0n, i}], Ss.Here.state(k), Ss.Fix.fs(x))):
  new.array(x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, n, v, w0, w1, w2, wk, v1, v2, fs, gf, hk, d, n0, j, tr, z, k, next, p, i, Nt.Wd.arr{p, 0n, i}, {==}, holds, Fa.stands.has(k, j, tr, z, p, i, s, holds), r)

def new.after(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, n, w1), +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +d: Nt.Ins, +q: Nat, +j: Nat, +tr: W.Tr, +z: Gc.Tree, +s: Fa.Stands(j, tr, z), +r: Wf.Reach(Ss.Fix.bs(x), New.at(fh, fl, ty, n, v, fs), W.Tr.val(tr), fs), slow: @+w: Nt.Wd -> @+k: Ss.Here -> Rn.Next(x, h, k) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+q, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(1n+q, d, [w0, w1, w2, wk, w], Ss.Here.state(k), Ss.Fix.fs(x))), +ex: {Nt.State.exps(Ss.Here.state(h), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], [w0, w1, w2, wk]) == Some{[w1, w2]} : Maybe<&2, List<&2, Nt.Wd>>},
  t: Rn.Tried(x, h, z, Ss.Helper.run(x, q, Sl.Rt.array.new(), [w1, w2], h))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+q, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(1n+q, Nt.Ins.call{Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}))}, [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match t:
    case Tuple{+k, Tuple{+next, Inl{e}}}:
      Sc.call.ret(x, Sn.Code.steps(x), 1n, q, New.at(fh, fl, ty, n, v, fs), Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n})), [w0, w1, w2, wk], h, Ss.Fix.fs(x), [w1, w2], Nt.Wd.none{}, k, ex, e,
        St.ends.same(x, Sn.Code.steps(x), 1n, 1n+q, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(1n+q, Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n})), [w0, w1, w2, wk, Nt.Wd.none{}], Ss.Here.state(k), Ss.Fix.fs(x)), Nt.Ins.run(1n+q, d, [w0, w1, w2, wk, Nt.Wd.none{}], Ss.Here.state(k), Ss.Fix.fs(x)),
          St.run.one(1n+q, True{}, Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}), [w0, w1, w2, wk, Nt.Wd.none{}], k, Ss.Fix.fs(x), Nt.Wd.none{}, Ar.loc.exp(k, 4n, [w0, w1, w2, wk, Nt.Wd.none{}], Nt.Wd.none{}, {==}), {==}), slow(Nt.Wd.none{}, k, next)))
    case Tuple{+k, Tuple{+next, Inr{Tuple{+p, Tuple{+i, Tuple{e, holds}}}}}}:
      Sc.call.ret(x, Sn.Code.steps(x), 1n, q, New.at(fh, fl, ty, n, v, fs), Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n})), [w0, w1, w2, wk], h, Ss.Fix.fs(x), [w1, w2], Nt.Wd.arr{p, 0n, i}, k, ex, e,
        St.ends.same(x, Sn.Code.steps(x), 1n, 1n+q, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(1n+q, Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n})), [w0, w1, w2, wk, Nt.Wd.arr{p, 0n, i}], Ss.Here.state(k), Ss.Fix.fs(x)), Nt.Ins.run(1n+q, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}), [w0, w1, w2, wk, Nt.Wd.arr{p, 0n, i}], Ss.Here.state(k), Ss.Fix.fs(x)),
          St.run.one(1n+q, False{}, Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}), [w0, w1, w2, wk, Nt.Wd.arr{p, 0n, i}], k, Ss.Fix.fs(x), Nt.Wd.arr{p, 0n, i}, Ar.loc.exp(k, 4n, [w0, w1, w2, wk, Nt.Wd.arr{p, 0n, i}], Nt.Wd.arr{p, 0n, i}, {==}), {==}),
          new.array.at(x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, n, v, w0, w1, w2, wk, v1, v2, fs, gf, hk, d, 1n+q, j, tr, z, k, next, p, i, holds, s, r)))

def new.tries(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, n, w1), +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +d: Nt.Ins, +q: Nat, +j: Nat, +tr: W.Tr, +z: Gc.Tree, +s: Fa.Stands(j, tr, z), +r: Wf.Reach(Ss.Fix.bs(x), New.at(fh, fl, ty, n, v, fs), W.Tr.val(tr), fs), slow: @+w: Nt.Wd -> @+k: Ss.Here -> Rn.Next(x, h, k) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+q, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(1n+q, d, [w0, w1, w2, wk, w], Ss.Here.state(k), Ss.Fix.fs(x))), +ex: {Nt.State.exps(Ss.Here.state(h), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], [w0, w1, w2, wk]) == Some{[w1, w2]} : Maybe<&2, List<&2, Nt.Wd>>},
  t: Rn.Tries(x, h, z, q, Ss.Helper.run(x, q, Sl.Rt.array.new(), [w1, w2], h))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+q, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(1n+q, Nt.Ins.call{Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}))}, [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match t:
    case Inl{more}:
      Fa.more.end(x, New.at(fh, fl, ty, n, v, fs), q, Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n})), [w0, w1, w2, wk], h, [w1, w2], ex, more)
    case Inr{g}:
      new.after(x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, n, v, w0, w1, w2, wk, v1, v2, fs, gf, hk, d, q, j, tr, z, s, r, slow, ex, g)

def new.exps(+h: Ss.Here, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd) -> {Nt.State.exps(Ss.Here.state(h), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], [w0, w1, w2, wk]) == Some{[w1, w2]} : Maybe<&2, List<&2, Nt.Wd>>}:
  Sc.exps.con(h, Nt.Exp.loc{1n}, [Nt.Exp.loc{2n}], [w0, w1, w2, wk], w1, [w2], Ar.loc.exp(h, 1n, [w0, w1, w2, wk], w1, {==}), Sc.exps.one(h, Nt.Exp.loc{2n}, [w0, w1, w2, wk], w2, Ar.loc.exp(h, 2n, [w0, w1, w2, wk], w2, {==})))

def new.kept.of(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +j: Nat, +v: Fl.Val, +w2: Nt.Wd, +q: Nat, +deep: Ss.T(Nat.is_le(j, Nt.Flat.depth())), +tv: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), kp: Wx.Kept(v, w2)) ->
  Hp.Ex(Gc.Tree, z => K.P2(Fa.Stands(j, W.Tr.all(j, v), z), Rn.Tries(x, h, z, q, Ss.Helper.run(x, q, Sl.Rt.array.new(), [Nt.Wd.nat{j}, w2], h)))):
  match kp:
    case Tuple{dv, Inl{Tuple{tree, sc}}}:
      (At.Tree.all(j, w2), (Inl{Wt.all.has(j, v, w2, Wt.leaf.has(v, w2, tv, dv, gv, tree))}, Rn.new(x, fine, h, live, ds, f, j, w2, deep, sc, q)))
    case Tuple{_, Inr{Tuple{+t, Tuple{+d, Tuple{+p, ew}}}}}:
      (Fa.No(), (Inr{{==}}, (%Equal.sym(Nt.Wd, w2, Nt.Wd.ptr{t, d, p}, ew) : Rn.Tries(x, h, Fa.No(), q, Ss.Helper.run(x, q, Sl.Rt.array.new(), [Nt.Wd.nat{j}, _], h)); Rn.new.ptr(x, h, live, Fa.No(), j, t, d, p, q))))

def new.reach(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, n, w1), +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +j: Nat, +en: {n == Fl.Val.nat{j} : Fl.Val}, +tv: Ss.T(Fl.Val.is_term(v)), +dv: Ss.T(Fl.Val.is_data(v))) -> Wf.Reach(Ss.Fix.bs(x), New.at(fh, fl, ty, n, v, fs), W.Tr.val(W.Tr.all(j, v)), fs):
  %Equal.sym(Fl.Val, n, Fl.Val.nat{j}, en) : Wf.Reach(Ss.Fix.bs(x), New.at(fh, fl, ty, _, v, fs), W.Tr.val(W.Tr.all(j, v)), fs)
  Wf.new(j, Ss.Fix.bs(x), fh, fl, fr, v, ty, fs, tv, dv, find, f1, f2)

def new.tree(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, n, w1), +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +d: Nt.Ins, +q: Nat, +j: Nat, +tr: W.Tr, +r: Wf.Reach(Ss.Fix.bs(x), New.at(fh, fl, ty, n, v, fs), W.Tr.val(tr), fs), slow: @+w: Nt.Wd -> @+k: Ss.Here -> Rn.Next(x, h, k) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+q, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(1n+q, d, [w0, w1, w2, wk, w], Ss.Here.state(k), Ss.Fix.fs(x))), t: Hp.Ex(Gc.Tree, z => K.P2(Fa.Stands(j, tr, z), Rn.Tries(x, h, z, q, Ss.Helper.run(x, q, Sl.Rt.array.new(), [w1, w2], h))))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+q, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(1n+q, Nt.Ins.call{Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}))}, [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match t:
    case Tuple{+z, Tuple{+s, t0}}:
      new.tries(x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, n, v, w0, w1, w2, wk, v1, v2, fs, gf, hk, d, q, j, tr, z, s, r, slow, new.exps(h, w0, w1, w2, wk), t0)

def new.hit.of(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, n, w1), +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +d: Nt.Ins, +q: Nat, +tv: Ss.T(Fl.Val.is_term(v)), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), slow: @+w: Nt.Wd -> @+k: Ss.Here -> Rn.Next(x, h, k) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+q, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(1n+q, d, [w0, w1, w2, wk, w], Ss.Here.state(k), Ss.Fix.fs(x))), +j: Nat, +en: {n == Fl.Val.nat{j} : Fl.Val}, +ew: {w1 == Nt.Wd.nat{j} : Nt.Wd}, +deep: Ss.T(Nat.is_le(j, Nt.Flat.depth())), +kp: Wx.Kept(v, w2)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+q, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(1n+q, Nt.Ins.call{Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}))}, [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  new.tree(x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, n, v, w0, w1, w2, wk, v1, v2, fs, gf, hk, d, q, j, W.Tr.all(j, v), new.reach(x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, n, v, w0, w1, w2, wk, v1, v2, fs, gf, hk, j, en, tv, Fa.kept.data(v, w2, kp)), slow, (%Equal.sym(Nt.Wd, w1, Nt.Wd.nat{j}, ew) : Hp.Ex(Gc.Tree, z => K.P2(Fa.Stands(j, W.Tr.all(j, v), z), Rn.Tries(x, h, z, q, Ss.Helper.run(x, q, Sl.Rt.array.new(), [_, w2], h)))); new.kept.of(x, fine, h, live, ds, f, j, v, w2, q, deep, tv, Fa.has.good(h, v, w2, v2), kp)))

def new.hit(n0: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, n, w1), +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +d: Nt.Ins, +tv: Ss.T(Fl.Val.is_term(v)), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), slow: @+w: Nt.Wd -> @+k: Ss.Here -> Rn.Next(x, h, k) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, d, [w0, w1, w2, wk, w], Ss.Here.state(k), Ss.Fix.fs(x))), m: Newly(n, v, w1, w2)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, Nt.Ins.call{Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}))}, [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match n0 m:
    case 0n _:
      Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(0n, Nt.Ins.call{Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}))}, [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x)), {==}, {==})
    case 1n+(+q) Tuple{+j, Tuple{+en, Tuple{+ew, Tuple{+deep, kp}}}}:
      new.hit.of(x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, n, v, w0, w1, w2, wk, v1, v2, fs, gf, hk, d, q, tv, ds, f, slow, j, en, ew, deep, kp)

def new.nil(+x: Ss.Fix, +n: Nat, -t: Fl.Step, +i: Nt.Ins, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, no: {Nt.State.exp(Ss.Here.state(h), New.test(), ls) == Wx.Nil1() : Maybe<&2, Nt.Wd>}, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, c, ls, Ss.Here.state(h), Ss.Fix.fs(x)))) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Sl.If(Nt.Test.nil{}, New.test(), c, i), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  St.ends.same(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Sl.If(Nt.Test.nil{}, New.test(), c, i), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, c, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, True{}, Nt.Test.nil{}, New.test(), c, i, ls, h, Ss.Fix.fs(x), Nt.Wd.nil{}, no, {==}), slow)

def new.yes(+x: Ss.Fix, +n: Nat, -t: Fl.Step, +i: Nt.Ins, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, yes: {Nt.State.exp(Ss.Here.state(h), New.test(), ls) == Rfl1() : Maybe<&2, Nt.Wd>}, fast: Ss.Ends(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, i, ls, Ss.Here.state(h), Ss.Fix.fs(x)))) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Sl.If(Nt.Test.nil{}, New.test(), c, i), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  St.ends.same(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Sl.If(Nt.Test.nil{}, New.test(), c, i), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, i, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, False{}, Nt.Test.nil{}, New.test(), c, i, ls, h, Ss.Fix.fs(x), Nt.Wd.rfl{}, yes, {==}), fast)

def new.by(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, n, w1), +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, c, [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))), slow2: @+w: Nt.Wd -> @+k: Ss.Here -> Rn.Next(x, h, k) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, d, [w0, w1, w2, wk, w], Ss.Here.state(k), Ss.Fix.fs(x))), +tv: Ss.T(Fl.Val.is_term(v)), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), q: Wx.Says(New.word(w1, w2), Rfl1(), Newly(n, v, w1, w2))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.new{}, c, d), [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match q:
    case Inl{e}:
      new.nil(x, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.call{Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}))}, c, [w0, w1, w2, wk], h, Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), New.test(), [w0, w1, w2, wk]), New.word(w1, w2), Wx.Nil1(), new.exp(h, w0, w1, w2, wk), e), slow)
    case Inr{Tuple{m, e}}:
      new.yes(x, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.call{Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}))}, c, [w0, w1, w2, wk], h, Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), New.test(), [w0, w1, w2, wk]), New.word(w1, w2), Rfl1(), new.exp(h, w0, w1, w2, wk), e), new.hit(n0, x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, n, v, w0, w1, w2, wk, v1, v2, fs, gf, hk, d, tv, ds, f, slow2, m))

def new.ds(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, n, w1), +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, c, [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))), slow2: @+w: Nt.Wd -> @+k: Ss.Here -> Rn.Next(x, h, k) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, d, [w0, w1, w2, wk, w], Ss.Here.state(k), Ss.Fix.fs(x))), +tn: Ss.T(Fl.Val.is_term(n)), +tv: Ss.T(Fl.Val.is_term(v)), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.new{}, c, d), [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  new.by(x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, n, v, w0, w1, w2, wk, v1, v2, fs, gf, hk, c, d, n0, slow, slow2, tv, ds, f, new.says(h, n, v, w1, w2, v2, tn, tv, Fa.has.word(h, n, w1, v1), Fa.has.word(h, v, w2, v2)))

def new.wrong(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, n, w1), +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, +nv: {Fl.Val.is_term(v) == False{} : Bool}, i: Wx.Is.nat(n)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.new{}, c, d), [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match i:
    case Tuple{+j, en}:
      %Equal.sym(Fl.Val, n, Fl.Val.nat{j}, en) : Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, _, v, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.new{}, c, d), [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x)))
      Inl{Wr.new.value(j, Ss.Fix.bs(x), fh, fl, fr, ty, v, fs, nv)}

# a value of no term is an error for any size, but Flow looks at the size first
def new.novalue(b: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, n, w1), +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, c, [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))), +nv: {Fl.Val.is_term(v) == False{} : Bool}, +tn: Ss.T(Fl.Val.is_term(n)), +eb: {Fl.Val.is_num(Nt.Num.nat{}, n) == b : Bool}, +b1: Sv.Ad, +e1: {w1 == Sv.Val.word(n, b1) : Nt.Wd}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.new{}, c, d), [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match b:
    case True{}:
      new.wrong(x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, n, v, w0, w1, w2, wk, v1, v2, fs, gf, hk, c, d, n0, nv, Wx.nat.of(n, eb))
    case False{}:
      new.nil(x, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.call{Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}))}, c, [w0, w1, w2, wk], h, Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), New.test(), [w0, w1, w2, wk]), New.word(w1, w2), Wx.Nil1(), new.exp(h, w0, w1, w2, wk), Wx.when.no(Wx.T1(Nt.Test.num{Nt.Num.nat{}}, w1), Wx.When(Wx.T2(Nt.Rel.lt{}, w1, Some{Nt.Wd.nat{23n}}), Wx.Keep(w2, Rfl1())),
        Equal.trans(Maybe<&2, Bool>, Wx.T1(Nt.Test.num{Nt.Num.nat{}}, w1), Some{Fl.Val.is_num(Nt.Num.nat{}, n)}, Some{False{}}, (%Equal.sym(Nt.Wd, w1, Sv.Val.word(n, b1), e1) : {Wx.T1(Nt.Test.num{Nt.Num.nat{}}, _) == Some{Fl.Val.is_num(Nt.Num.nat{}, n)} : Maybe<&2, Bool>}; Sv.test.num(n, Nt.Num.nat{}, b1, Nt.Wd.none{}, tn)), Equal.cong(Bool, Maybe<&2, Bool>, y => Some{y}, Fl.Val.is_num(Nt.Num.nat{}, n), False{}, eb)))), slow)

def new.novalue.at(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, n, w1), +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, c, [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))), +nv: {Fl.Val.is_term(v) == False{} : Bool}, +tn: Ss.T(Fl.Val.is_term(n)), i: Hp.Ex(Sv.Ad, b => {w1 == Sv.Val.word(n, b) : Nt.Wd})) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.new{}, c, d), [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match i:
    case Tuple{+b1, e1}:
      new.novalue(Fl.Val.is_num(Nt.Num.nat{}, n), x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, n, v, w0, w1, w2, wk, v1, v2, fs, gf, hk, c, d, n0, slow, nv, tn, {==}, b1, e1)

def new.term(b1: Bool, b2: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, n, w1), +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, c, [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))), slow2: @+w: Nt.Wd -> @+k: Ss.Here -> Rn.Next(x, h, k) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, d, [w0, w1, w2, wk, w], Ss.Here.state(k), Ss.Fix.fs(x))), fl0: Hp.Ex(List<&2, A.Blk>, ds => Nd.Flats(x, h, ds)), +t1: {Fl.Val.is_term(n) == b1 : Bool}, +t2: {Fl.Val.is_term(v) == b2 : Bool}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.new{}, c, d), [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match b1 b2 fl0:
    case False{} _ _:
      Inl{Wr.new.count(n, Ss.Fix.bs(x), fh, fl, fr, ty, v, fs, Wx.number.no(n, t1))}
    case True{} False{} _:
      new.novalue.at(x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, n, v, w0, w1, w2, wk, v1, v2, fs, gf, hk, c, d, n0, slow, t2, t1, Fa.has.word(h, n, w1, v1))
    case True{} True{} Tuple{+ds, f}:
      new.ds(x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, n, v, w0, w1, w2, wk, v1, v2, fs, gf, hk, c, d, n0, slow, slow2, t1, t2, ds, f)

# LAW: new does what Flow does: it makes a flat array, or it runs the code c of its block, or d
# when there is no more memory for arrays
def new(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, n, w1), +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, c, [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))), slow2: @+w: Nt.Wd -> @+k: Ss.Here -> Rn.Next(x, h, k) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, d, [w0, w1, w2, wk, w], Ss.Here.state(k), Ss.Fix.fs(x)))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.new{}, c, d), [w0, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  new.term(Fl.Val.is_term(n), Fl.Val.is_term(v), x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, n, v, w0, w1, w2, wk, v1, v2, fs, gf, hk, c, d, n0, slow, slow2, Nd.flats(x, h, live), {==}, {==})
