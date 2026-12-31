# walk_new.bend of Compiler/Select/proofs, for each list gs of functions that has those of fine.bend. Made by a script

import Base
import ../../../../../Shared/leaf.bend as Lf
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_tree.bend as At
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_test.bend as St
import ../../../../../Compiler/Select/proofs/sim_array.bend as Ar
import ../../../../../Compiler/Select/proofs/sim_node.bend as Nd
import ../../../../../Compiler/Select/proofs/walk_val.bend as W
import ../../../../../Compiler/Select/proofs/walk_flow.bend as Wf
import ../../../../../Compiler/Select/proofs/walk_end.bend as We
import ../../../../../Compiler/Select/proofs/walk_tree.bend as Wt
import ../../../../../Compiler/Select/proofs/walk_runs.bend as Rn
import ../../../../../Compiler/Select/proofs/walk_row.bend as Rw
import ../../../../../Compiler/Select/proofs/walk_test.bend as Wx
import ../../../../../Compiler/Select/proofs/walk_wrong.bend as Wr
import ../../../../../Compiler/Select/proofs/walk_fast.bend as Fa
import ../../../../../Shared/proofs/nums.bend as Nu
import ./walk_fast.bend as Fa9
import ./walk_runs.bend as Rn9
import ./sim_call.bend as Sc9
import ./sim_end.bend as Sn9
import ./sim_spec.bend as Ss9
import ./sim_test.bend as St9
import ./walk_end.bend as We9
import ../../../../../Compiler/Select/proofs/walk_new.bend as Own9
import ./since.bend as Nw
import ../closed.bend as Cl
import ./fine.bend as Hv

def new.exp(+gs: Cl.Funs(), +ag: Hv.Fine(gs), h: Ss.Here, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd) -> {Nt.State.exp(Ss.Here.state(h), Own9.New.test(), [w0, w1, w2, wk]) == Own9.New.word(w1, w2) : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      +st = Ss.Here.state(Ss.Here{m, r, g, new, old})
      Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, y => Wx.When(Wx.T1(Nt.Test.num{Nt.Num.nat{}}, w1), Wx.When(Wx.T2(Nt.Rel.lt{}, w1, Some{Nt.Wd.nat{Nu.n24()}}), y)), Nt.State.exp(st, Sl.Exp.kept(Nt.Exp.loc{2n}, Nt.Exp.imm{Nt.Wd.rfl{}}), [w0, w1, w2, wk]), Wx.Keep(w2, Own9.Rfl1()), Wx.kept.exp(Ss.Here{m, r, g, new, old}, Nt.Exp.loc{2n}, Nt.Exp.imm{Nt.Wd.rfl{}}, [w0, w1, w2, wk], w2, {==}))

def new.array(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +n0: Nat, +j: Nat, +tr: Lf.Leaf<Fl.Val>, +z: Gc.Tree, +k: Ss.Here, +next: Rn.Next(x, h, k), +w: Nt.Wd, +holds: Ss.Here.holds(k, z, w), s: Wt.Has(j, tr, z), r: Wf.Rise(Ss.Fix.bs(x), Own9.New.at(fh, fl, ty, n, v, fs), W.Tr.val(tr), fs)) -> Ss9.Ends(gs, k, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}), [w0, w1, w2, wk, w], Ss.Here.state(k), gs)):
  match next s r:
    case Tuple{+lk, after0} Tuple{_, Tuple{+good, et0}} Tuple{+m, Tuple{+e, Tuple{+c, Tuple{Tuple{r1, up}, at}}}}:
      +after = {after0 : Ss.Here.after(0n, h, k)}
      +et = {et0 : {Re.Tree.of(W.Tr.val(tr)) == z : Gc.Tree}}
      +res = Nt.Ins.run(n0, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}), [w0, w1, w2, wk, w], Ss.Here.state(k), gs)
      +hold = {(%Equal.sym(Gc.Tree, Re.Tree.of(W.Tr.val(tr)), z, et) : Ss.Here.holds(k, _, w); holds) : Ss.Here.holds(k, Re.Tree.of(W.Tr.val(tr)), w)}
      Fa9.ends.back(gs, k, m, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Fl.Code.ret{c}, e, fs, res, r1, up,
        We9.give(gs, x, fine, n0, Fl.State{Fl.Code.ret{c}, e, fs}, W.Tr.val(tr), Nt.Exp.loc{4n}, Nt.Exp.loc{3n}, [w0, w1, w2, wk, w], k, Own9.tight.of(x, k, lk, Sh.room.after(0n, h, k, after, 0n, room)), w, Ar.loc.exp(k, 4n, [w0, w1, w2, wk, w], w, {==}), hold, W.val.term(tr), good, fs, gf, wk, Ar.loc.exp(k, 3n, [w0, w1, w2, wk, w], wk, {==}), Sh.keep(0n, h, k, after, Re.Frames.tree(fs), wk, hk),
          We.returns(x, e, c, W.Tr.val(tr), fs, at, W.val.term(tr)), Sv.tree.word(Re.Tree.of(W.Tr.val(tr)), k, w, Sp.tree.value(W.Tr.val(tr)), hold)))

def new.array.at(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +n0: Nat, +j: Nat, +tr: Lf.Leaf<Fl.Val>, +z: Gc.Tree, +k: Ss.Here, +next: Rn.Next(x, h, k), +p: Nat, +i: Nat, +holds: Ss.Here.holds(k, z, Nt.Wd.arr{p, 0n, i, True{}}), s: Wt.Has(j, tr, z), r: Wf.Rise(Ss.Fix.bs(x), Own9.New.at(fh, fl, ty, n, v, fs), W.Tr.val(tr), fs)) -> Ss9.Ends(gs, k, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}), [w0, w1, w2, wk, Nt.Wd.arr{p, 0n, i, True{}}], Ss.Here.state(k), gs)):
  new.array(gs, x, fine, h, room, fh, fl, ty, n, v, w0, w1, w2, wk, fs, gf, hk, n0, j, tr, z, k, next, Nt.Wd.arr{p, 0n, i, True{}}, holds, s, r)

def new.after(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +here: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +d: Nt.Ins, +q: Nat, +j: Nat, +tr: Lf.Leaf<Fl.Val>, +z: Gc.Tree, +s: Wt.Has(j, tr, z), +r: Wf.Rise(Ss.Fix.bs(x), Own9.New.at(fh, fl, ty, n, v, fs), W.Tr.val(tr), fs), slow: @+w: Nt.Wd -> @+k: Ss.Here -> Rn.Next(x, h, k) -> Ss9.Ends(gs, k, x, Sn.Code.steps(x), 1n, 1n+q, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(1n+q, d, [w0, w1, w2, wk, w], Ss.Here.state(k), gs)), +ex: {Nt.State.exps(Ss.Here.state(h), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], [w0, w1, w2, wk]) == Some{[w1, w2]} : Maybe<&2, List<&2, Nt.Wd>>},
  t: Rn.Tried(x, h, z, Ss9.Helper.run(gs, x, q, Sl.Rt.array.new(), [w1, w2], h))) -> Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, 1n+q, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(1n+q, Nt.Ins.call{Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}))}, [w0, w1, w2, wk], Ss.Here.state(h), gs)):
  match t:
    case Tuple{+k, Tuple{+next, Inl{+e}}}:
      Sc9.call.ret(gs, x, Sn.Code.steps(x), 1n, q, Own9.New.at(fh, fl, ty, n, v, fs), Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n})), [w0, w1, w2, wk], h, gs, [w1, w2], Nt.Wd.none{}, k, ex, e, Nw.one(x, 0n, h, k, Nw.next(x, h, k, next), Nw.helper(gs, ag, x, fine, h, here, q, Sl.Rt.array.new(), {==}, [w1, w2], Nt.Wd.none{}, k, e)),
        St9.ends.same(gs, k, x, Sn.Code.steps(x), 1n, 1n+q, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(1n+q, Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n})), [w0, w1, w2, wk, Nt.Wd.none{}], Ss.Here.state(k), gs), Nt.Ins.run(1n+q, d, [w0, w1, w2, wk, Nt.Wd.none{}], Ss.Here.state(k), gs),
          St.run.one(1n+q, True{}, Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}), [w0, w1, w2, wk, Nt.Wd.none{}], k, gs, Nt.Wd.none{}, Ar.loc.exp(k, 4n, [w0, w1, w2, wk, Nt.Wd.none{}], Nt.Wd.none{}, {==}), {==}), slow(Nt.Wd.none{}, k, next)))
    case Tuple{+k, Tuple{+next, Inr{Tuple{+p, Tuple{+i, Tuple{+e, holds}}}}}}:
      Sc9.call.ret(gs, x, Sn.Code.steps(x), 1n, q, Own9.New.at(fh, fl, ty, n, v, fs), Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n})), [w0, w1, w2, wk], h, gs, [w1, w2], Nt.Wd.arr{p, 0n, i, True{}}, k, ex, e, Nw.one(x, 0n, h, k, Nw.next(x, h, k, next), Nw.helper(gs, ag, x, fine, h, here, q, Sl.Rt.array.new(), {==}, [w1, w2], Nt.Wd.arr{p, 0n, i, True{}}, k, e)),
        St9.ends.same(gs, k, x, Sn.Code.steps(x), 1n, 1n+q, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(1n+q, Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n})), [w0, w1, w2, wk, Nt.Wd.arr{p, 0n, i, True{}}], Ss.Here.state(k), gs), Nt.Ins.run(1n+q, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}), [w0, w1, w2, wk, Nt.Wd.arr{p, 0n, i, True{}}], Ss.Here.state(k), gs),
          St.run.one(1n+q, False{}, Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}), [w0, w1, w2, wk, Nt.Wd.arr{p, 0n, i, True{}}], k, gs, Nt.Wd.arr{p, 0n, i, True{}}, Ar.loc.exp(k, 4n, [w0, w1, w2, wk, Nt.Wd.arr{p, 0n, i, True{}}], Nt.Wd.arr{p, 0n, i, True{}}, {==}), {==}),
          new.array.at(gs, x, fine, h, room, fh, fl, ty, n, v, w0, w1, w2, wk, fs, gf, hk, 1n+q, j, tr, z, k, next, p, i, holds, s, r)))

def new.tries(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +d: Nt.Ins, +q: Nat, +j: Nat, +tr: Lf.Leaf<Fl.Val>, +z: Gc.Tree, +s: Wt.Has(j, tr, z), +r: Wf.Rise(Ss.Fix.bs(x), Own9.New.at(fh, fl, ty, n, v, fs), W.Tr.val(tr), fs), slow: @+w: Nt.Wd -> @+k: Ss.Here -> Rn.Next(x, h, k) -> Ss9.Ends(gs, k, x, Sn.Code.steps(x), 1n, 1n+q, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(1n+q, d, [w0, w1, w2, wk, w], Ss.Here.state(k), gs)), +ex: {Nt.State.exps(Ss.Here.state(h), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], [w0, w1, w2, wk]) == Some{[w1, w2]} : Maybe<&2, List<&2, Nt.Wd>>},
  t: Rn.Tries(x, h, z, q, Ss9.Helper.run(gs, x, q, Sl.Rt.array.new(), [w1, w2], h))) -> Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, 1n+q, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(1n+q, Nt.Ins.call{Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}))}, [w0, w1, w2, wk], Ss.Here.state(h), gs)):
  match t:
    case Inl{more}:
      Fa9.more.end(gs, x, Own9.New.at(fh, fl, ty, n, v, fs), q, Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n})), [w0, w1, w2, wk], h, [w1, w2], ex, more)
    case Inr{g}:
      new.after(gs, ag, x, fine, h, live, room, fh, fl, ty, n, v, w0, w1, w2, wk, fs, gf, hk, d, q, j, tr, z, s, r, slow, ex, g)

def new.kept.of(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +j: Nat, +v: Fl.Val, +w2: Nt.Wd, +q: Nat, +deep: Ss.T(Nat.is_le(j, Nt.Flat.depth())), +tv: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +holds: Ss.Here.holds(h, Re.Tree.of(v), w2), kp: Wx.Kept(v, w2)) ->
  Hp.Ex(Gc.Tree, z => K.P2(Wt.Has(j, W.Tr.all(j, v), z), Rn.Tries(x, h, z, q, Ss9.Helper.run(gs, x, q, Sl.Rt.array.new(), [Nt.Wd.nat{j}, w2], h)))):
  (dv, (+dw, k)) = kp
  (At.Tree.all(j, Re.Tree.of(v)), (Wt.all.has(j, v, Re.Tree.of(v), Wt.leaf.has(v, Re.Tree.of(v), tv, dv, gv, {==})), Rn9.new(gs, ag, x, fine, h, live, ds, f, j, v, w2, holds, Rw.known(x, fine, h, live, v, w2, dw, holds, k), deep, q)))

def new.tree(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +d: Nt.Ins, +q: Nat, +j: Nat, +tr: Lf.Leaf<Fl.Val>, +r: Wf.Rise(Ss.Fix.bs(x), Own9.New.at(fh, fl, ty, n, v, fs), W.Tr.val(tr), fs), slow: @+w: Nt.Wd -> @+k: Ss.Here -> Rn.Next(x, h, k) -> Ss9.Ends(gs, k, x, Sn.Code.steps(x), 1n, 1n+q, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(1n+q, d, [w0, w1, w2, wk, w], Ss.Here.state(k), gs)), t: Hp.Ex(Gc.Tree, z => K.P2(Wt.Has(j, tr, z), Rn.Tries(x, h, z, q, Ss9.Helper.run(gs, x, q, Sl.Rt.array.new(), [w1, w2], h))))) -> Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, 1n+q, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(1n+q, Nt.Ins.call{Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}))}, [w0, w1, w2, wk], Ss.Here.state(h), gs)):
  match t:
    case Tuple{+z, Tuple{+s, t0}}:
      new.tries(gs, ag, x, fine, h, live, room, fh, fl, ty, n, v, w0, w1, w2, wk, fs, gf, hk, d, q, j, tr, z, s, r, slow, Own9.new.exps(h, w0, w1, w2, wk), t0)

def new.hit.of(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +d: Nt.Ins, +q: Nat, +tv: Ss.T(Fl.Val.is_term(v)), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), slow: @+w: Nt.Wd -> @+k: Ss.Here -> Rn.Next(x, h, k) -> Ss9.Ends(gs, k, x, Sn.Code.steps(x), 1n, 1n+q, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(1n+q, d, [w0, w1, w2, wk, w], Ss.Here.state(k), gs)), +j: Nat, +en: {n == Fl.Val.nat{j} : Fl.Val}, +ew: {w1 == Nt.Wd.nat{j} : Nt.Wd}, +deep: Ss.T(Nat.is_le(j, Nt.Flat.depth())), +kp: Wx.Kept(v, w2)) -> Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, 1n+q, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(1n+q, Nt.Ins.call{Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}))}, [w0, w1, w2, wk], Ss.Here.state(h), gs)):
  new.tree(gs, ag, x, fine, h, live, room, fh, fl, ty, n, v, w0, w1, w2, wk, fs, gf, hk, d, q, j, W.Tr.all(j, v), Own9.new.reach(x, fh, fl, fr, find, f1, f2, ty, n, v, fs, j, en, tv, Fa.kept.data(v, w2, kp)), slow, (%Equal.sym(Nt.Wd, w1, Nt.Wd.nat{j}, ew) : Hp.Ex(Gc.Tree, z => K.P2(Wt.Has(j, W.Tr.all(j, v), z), Rn.Tries(x, h, z, q, Ss9.Helper.run(gs, x, q, Sl.Rt.array.new(), [_, w2], h)))); new.kept.of(gs, ag, x, fine, h, live, ds, f, j, v, w2, q, deep, tv, Fa.has.good(h, v, w2, v2), Fa.has.holds(h, v, w2, v2), kp)))

def new.hit(+gs: Cl.Funs(), +ag: Hv.Fine(gs), n0: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +d: Nt.Ins, +tv: Ss.T(Fl.Val.is_term(v)), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), slow: @+w: Nt.Wd -> @+k: Ss.Here -> Rn.Next(x, h, k) -> Ss9.Ends(gs, k, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, d, [w0, w1, w2, wk, w], Ss.Here.state(k), gs)), m: Own9.Newly(n, v, w1, w2)) -> Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, Nt.Ins.call{Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}))}, [w0, w1, w2, wk], Ss.Here.state(h), gs)):
  match n0 m:
    case 0n _:
      Sn9.ends.more(gs, h, x, Sn.Code.steps(x), 1n, 0n, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(0n, Nt.Ins.call{Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}))}, [w0, w1, w2, wk], Ss.Here.state(h), gs), {==}, {==})
    case 1n+(+q) Tuple{+j, Tuple{+en, Tuple{+ew, Tuple{+deep, kp}}}}:
      new.hit.of(gs, ag, x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, n, v, w0, w1, w2, wk, v2, fs, gf, hk, d, q, tv, ds, f, slow, j, en, ew, deep, kp)

def new.nil(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, -t: Fl.Step, +i: Nt.Ins, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, no: {Nt.State.exp(Ss.Here.state(h), Own9.New.test(), ls) == Wx.Nil1() : Maybe<&2, Nt.Wd>}, slow: Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, c, ls, Ss.Here.state(h), gs))) ->
  Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Sl.If(Nt.Test.nil{}, Own9.New.test(), c, i), ls, Ss.Here.state(h), gs)):
  St9.ends.same(gs, h, x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Sl.If(Nt.Test.nil{}, Own9.New.test(), c, i), ls, Ss.Here.state(h), gs), Nt.Ins.run(n, c, ls, Ss.Here.state(h), gs), St.run.one(n, True{}, Nt.Test.nil{}, Own9.New.test(), c, i, ls, h, gs, Nt.Wd.nil{}, no, {==}), slow)

def new.yes(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, -t: Fl.Step, +i: Nt.Ins, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, yes: {Nt.State.exp(Ss.Here.state(h), Own9.New.test(), ls) == Own9.Rfl1() : Maybe<&2, Nt.Wd>}, fast: Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, i, ls, Ss.Here.state(h), gs))) ->
  Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Sl.If(Nt.Test.nil{}, Own9.New.test(), c, i), ls, Ss.Here.state(h), gs)):
  St9.ends.same(gs, h, x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Sl.If(Nt.Test.nil{}, Own9.New.test(), c, i), ls, Ss.Here.state(h), gs), Nt.Ins.run(n, i, ls, Ss.Here.state(h), gs), St.run.one(n, False{}, Nt.Test.nil{}, Own9.New.test(), c, i, ls, h, gs, Nt.Wd.rfl{}, yes, {==}), fast)

def new.by(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, slow: Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, c, [w0, w1, w2, wk], Ss.Here.state(h), gs)), slow2: @+w: Nt.Wd -> @+k: Ss.Here -> Rn.Next(x, h, k) -> Ss9.Ends(gs, k, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, d, [w0, w1, w2, wk, w], Ss.Here.state(k), gs)), +tv: Ss.T(Fl.Val.is_term(v)), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), q: Wx.Says(Own9.New.word(w1, w2), Own9.Rfl1(), Own9.Newly(n, v, w1, w2))) -> Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, Sl.New.fast(c, d), [w0, w1, w2, wk], Ss.Here.state(h), gs)):
  match q:
    case Inl{e}:
      new.nil(gs, x, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.call{Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}))}, c, [w0, w1, w2, wk], h, Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Own9.New.test(), [w0, w1, w2, wk]), Own9.New.word(w1, w2), Wx.Nil1(), new.exp(gs, ag, h, w0, w1, w2, wk), e), slow)
    case Inr{Tuple{m, e}}:
      new.yes(gs, x, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.call{Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}))}, c, [w0, w1, w2, wk], h, Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Own9.New.test(), [w0, w1, w2, wk]), Own9.New.word(w1, w2), Own9.Rfl1(), new.exp(gs, ag, h, w0, w1, w2, wk), e), new.hit(gs, ag, n0, x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, n, v, w0, w1, w2, wk, v2, fs, gf, hk, d, tv, ds, f, slow2, m))

def new.ds(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, n, w1), +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, slow: Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, c, [w0, w1, w2, wk], Ss.Here.state(h), gs)), slow2: @+w: Nt.Wd -> @+k: Ss.Here -> Rn.Next(x, h, k) -> Ss9.Ends(gs, k, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, d, [w0, w1, w2, wk, w], Ss.Here.state(k), gs)), +tn: Ss.T(Fl.Val.is_term(n)), +tv: Ss.T(Fl.Val.is_term(v)), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds)) -> Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, Sl.New.fast(c, d), [w0, w1, w2, wk], Ss.Here.state(h), gs)):
  new.by(gs, ag, x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, n, v, w0, w1, w2, wk, v2, fs, gf, hk, c, d, n0, slow, slow2, tv, ds, f, Own9.new.says(h, n, v, w1, w2, v2, tn, tv, Fa.has.word(h, n, w1, v1), Fa.has.word(h, v, w2, v2)))

def new.wrong(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +fs: List<&2, Fl.Frame>, +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, +nv: {Fl.Val.is_term(v) == False{} : Bool}, i: Wx.Is.nat(n)) -> Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, Sl.New.fast(c, d), [w0, w1, w2, wk], Ss.Here.state(h), gs)):
  match i:
    case Tuple{+j, en}:
      %Equal.sym(Fl.Val, n, Fl.Val.nat{j}, en) : Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, _, v, fs), Nt.Ins.run(n0, Sl.New.fast(c, d), [w0, w1, w2, wk], Ss.Here.state(h), gs))
      Inl{Wr.new.value(j, Ss.Fix.bs(x), fh, fl, fr, ty, v, fs, nv)}

def new.novalue(+gs: Cl.Funs(), +ag: Hv.Fine(gs), b: Bool, +x: Ss.Fix, +h: Ss.Here, +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +fs: List<&2, Fl.Frame>, +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, slow: Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, c, [w0, w1, w2, wk], Ss.Here.state(h), gs)), +nv: {Fl.Val.is_term(v) == False{} : Bool}, +tn: Ss.T(Fl.Val.is_term(n)), +eb: {Fl.Val.is_num(Nt.Num.nat{}, n) == b : Bool}, +b1: Sv.Ad, +e1: {w1 == Sv.Val.word(n, b1) : Nt.Wd}) -> Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, Sl.New.fast(c, d), [w0, w1, w2, wk], Ss.Here.state(h), gs)):
  match b:
    case True{}:
      new.wrong(gs, x, h, fh, fl, fr, ty, n, v, w0, w1, w2, wk, fs, c, d, n0, nv, Wx.nat.of(n, eb))
    case False{}:
      new.nil(gs, x, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.call{Sl.Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], Sl.If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Sl.Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}))}, c, [w0, w1, w2, wk], h, Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Own9.New.test(), [w0, w1, w2, wk]), Own9.New.word(w1, w2), Wx.Nil1(), new.exp(gs, ag, h, w0, w1, w2, wk), Wx.when.no(Wx.T1(Nt.Test.num{Nt.Num.nat{}}, w1), Wx.When(Wx.T2(Nt.Rel.lt{}, w1, Some{Nt.Wd.nat{Nu.n24()}}), Wx.Keep(w2, Own9.Rfl1())),
        Equal.trans(Maybe<&2, Bool>, Wx.T1(Nt.Test.num{Nt.Num.nat{}}, w1), Some{Fl.Val.is_num(Nt.Num.nat{}, n)}, Some{False{}}, (%Equal.sym(Nt.Wd, w1, Sv.Val.word(n, b1), e1) : {Wx.T1(Nt.Test.num{Nt.Num.nat{}}, _) == Some{Fl.Val.is_num(Nt.Num.nat{}, n)} : Maybe<&2, Bool>}; Sv.test.num(n, Nt.Num.nat{}, b1, Nt.Wd.none{}, tn)), Equal.cong(Bool, Maybe<&2, Bool>, y => Some{y}, Fl.Val.is_num(Nt.Num.nat{}, n), False{}, eb)))), slow)

def new.novalue.at(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +h: Ss.Here, +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +fs: List<&2, Fl.Frame>, +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, slow: Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, c, [w0, w1, w2, wk], Ss.Here.state(h), gs)), +nv: {Fl.Val.is_term(v) == False{} : Bool}, +tn: Ss.T(Fl.Val.is_term(n)), i: Hp.Ex(Sv.Ad, b => {w1 == Sv.Val.word(n, b) : Nt.Wd})) -> Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, Sl.New.fast(c, d), [w0, w1, w2, wk], Ss.Here.state(h), gs)):
  match i:
    case Tuple{+b1, e1}:
      new.novalue(gs, ag, Fl.Val.is_num(Nt.Num.nat{}, n), x, h, fh, fl, fr, ty, n, v, w0, w1, w2, wk, fs, c, d, n0, slow, nv, tn, {==}, b1, e1)

def new.term(+gs: Cl.Funs(), +ag: Hv.Fine(gs), b1: Bool, b2: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, n, w1), +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, slow: Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, c, [w0, w1, w2, wk], Ss.Here.state(h), gs)), slow2: @+w: Nt.Wd -> @+k: Ss.Here -> Rn.Next(x, h, k) -> Ss9.Ends(gs, k, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, d, [w0, w1, w2, wk, w], Ss.Here.state(k), gs)), fl0: Hp.Ex(List<&2, A.Blk>, ds => Nd.Flats(x, h, ds)), +t1: {Fl.Val.is_term(n) == b1 : Bool}, +t2: {Fl.Val.is_term(v) == b2 : Bool}) -> Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, Sl.New.fast(c, d), [w0, w1, w2, wk], Ss.Here.state(h), gs)):
  match b1 b2 fl0:
    case False{} _ _:
      Inl{Wr.new.count(n, Ss.Fix.bs(x), fh, fl, fr, ty, v, fs, Wx.number.no(n, t1))}
    case True{} False{} _:
      new.novalue.at(gs, ag, x, h, fh, fl, fr, ty, n, v, w0, w1, w2, wk, fs, c, d, n0, slow, t2, t1, Fa.has.word(h, n, w1, v1))
    case True{} True{} Tuple{+ds, f}:
      new.ds(gs, ag, x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, n, v, w0, w1, w2, wk, v1, v2, fs, gf, hk, c, d, n0, slow, slow2, t1, t2, ds, f)

def new(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 0n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 3n, Sl.Code.new(fh, fl)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 4n, Fl.Code.push{fr, [Sl.Loc(0n)], Fl.Code.jump{fh, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +ty: Fl.Val, +n: Fl.Val, +v: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd, +v1: Fa.Has(h, n, w1), +v2: Fa.Has(h, v, w2), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, slow: Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, c, [w0, w1, w2, wk], Ss.Here.state(h), gs)), slow2: @+w: Nt.Wd -> @+k: Ss.Here -> Rn.Next(x, h, k) -> Ss9.Ends(gs, k, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, d, [w0, w1, w2, wk, w], Ss.Here.state(k), gs))) -> Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n0, Own9.New.at(fh, fl, ty, n, v, fs), Nt.Ins.run(n0, Sl.New.fast(c, d), [w0, w1, w2, wk], Ss.Here.state(h), gs)):
  new.term(gs, ag, Fl.Val.is_term(n), Fl.Val.is_term(v), x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, n, v, w0, w1, w2, wk, v1, v2, fs, gf, hk, c, d, n0, slow, slow2, Nd.flats(x, h, live), {==}, {==})
