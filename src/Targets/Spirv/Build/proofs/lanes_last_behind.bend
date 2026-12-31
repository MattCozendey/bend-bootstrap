# The last jump, up to the operation and behind it
# ================================================
#
# The turn of ./lanes_last_turn.bend in two parts, as ./lanes_lane_call.bend asks for it: up to the state behind the operation (steps), and from there to the end of the turn when nothing more comes in it (closed). Nothing is asked here
# of what may come between: that no lane is to stop and none is to show.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../../shared/word.bend as Wo
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_steps.bend as T
import ./lanes_last_jump.bend as Lj
import ./lanes_turn_marked.bend as Tm
import ./lanes_control.bend as Co
import ./lanes_joins.bend as Jo
import ./lanes_pops.bend as Po
import ./lanes_turn_end.bend as Te
import ./lanes_pops_given.bend as Gi
import ./lanes_bottom.bend as Bo
import ./lanes_goto.bend as Go
import ./lanes_last_run.bend as La
import ./lanes_pops_turn.bend as Pt
import ../../Machine/proofs/passes.bend as Pa
import ./lanes_last_turn.bend as Lt
import ./lanes_last_met.bend as Lm
import ./lanes_last_slice.bend as Ls
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_pass_behind.bend as Bh
import ./lanes_on_view.bend as V
import ./lanes_value_deed.bend as Vd

# From behind the operation to the end
# ------------------------------------

# ps, u: behind the operation; ws, w: the end of the turn, as Ended of ./lanes_last_turn.bend
def Closed(+vs: List<&2, U32>, +v: Mm.Buffers, +ps: List<&2, U32>, +u: Mm.Buffers, +xl: U32, +m: U32, +e: U32, +alt: U32, +fp: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, w => J.Runs(Lc.Quiet.code(), ps, u, ws, w) & Lt.Alone(ws, w, n, ms, two, cs, s) & J.Sets(vs, ws, Lt.All.vars()) & J.Writes(v, w, Lt.Written(two, alt, e), Nil{}) &
    Gc.And(Gc.And(S.Vars.has(ws, G.Mode(), Bo.Moved(m)), S.Link.is(w, two, G.At.mode(), Bo.Moved(m))), Gc.And(S.Vars.has(ws, Ma.Pc(), U32.add(xl, 1)), Gc.And(S.Vars.has(ws, Ma.Fp(), alt), S.Vars.has(ws, Ma.Alt(), fp))))>>

# zs: with Goes 0
def quiet.run(+ps: List<&2, U32>, +u: Mm.Buffers, +zs: List<&2, U32>, +z: Mm.Buffers, +ws: List<&2, U32>, +w: Mm.Buffers, +h0: S.Vars.has(Me.With(U32, ps, G.Goes(), 0, 0), G.Again(), 0), end: J.Runs(Ma.Tested(Ks.Turn.tail()), Me.With(U32, ps, G.Goes(), 0, 0), u, ws, w)) -> J.Runs(Lc.Quiet.code(), ps, u, ws, w):
  Lj.pair(Lc.Clear.code(), Lc.Tail.code(), ps, u, Me.With(U32, ps, G.Goes(), 0, 0), u, ws, w, {==},
    Lj.pair(G.Top.late(), Ma.Tested(Ks.Turn.tail()), Me.With(U32, ps, G.Goes(), 0, 0), u, Me.With(U32, ps, G.Goes(), 0, 0), u, ws, w, Lj.when.no(G.V(G.Again()), Ma.Let(G.Again(), G.K(0), G.Top()), Ma.End(), Me.With(U32, ps, G.Goes(), 0, 0), u, 0, Me.With(U32, ps, G.Goes(), 0, 0), u, h0, {==}, {==}), end))

def closed(+vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +xl: U32, +yh: U32, +p: U32, +m: U32, +e: U32, +alt: U32, +fp: U32, +k: U32, +g: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +w0: List<&2, U32>, +u: Mm.Buffers,
  +l: Pt.Long(vs), +jx: J.Sets(vs, xs, Pt.Head.vars()), +code: S.Vars.has(xs, Ma.Code(), J.Goto()), +hk: S.Vars.has(xs, Ma.Left(), k), +again: S.Vars.has(vs, G.Again(), 0), +sl: Pt.Slot(v, two, alt, e), +tr: Lt.Alone(vs, v, n, ms, two, cs, s),
  +jb: J.Sets(Lj.Start(Pt.On(xs, g)), w0, Bo.Bottom.vars()), +wr: J.Writes(v, u, [J.Link.word(two, G.At.mode())], Nil{}), +hm: S.Vars.has(w0, G.Mode(), Bo.Moved(m)), +lm: S.Link.is(u, two, G.At.mode(), Bo.Moved(m))) ->
  Closed(vs, v, Le.Puts(Go.Gs(xl, G.Bottom.bytes(), yh, e, alt, fp), w0), u, xl, m, e, alt, fp, n, ms, two, cs, s):
  match sl:
    case Tuple{+place, Tuple{+fz, Tuple{+i1, +i2}}}:
      +y0 = {Pt.On(xs, g) : List<&2, U32>}
      +y1 = {Lj.Start(y0) : List<&2, U32>}
      +gs = {Go.Gs(xl, G.Bottom.bytes(), yh, e, alt, fp) : Le.Sets()}
      +ps = {Le.Puts(gs, w0) : List<&2, U32>}
      +zs = {Me.With(U32, ps, G.Goes(), 0, 0) : List<&2, U32>}
      +rv = {T.room(vs, l) : Le.Room(vs)}
      +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx) : Pt.Long(xs)}
      +rx = {T.room(xs, lx) : Le.Room(xs)}
      +ly = {Jo.long.sets(xs, y0, [G.Goes()], lx, Pt.on(xs, g)) : Pt.Long(y0)}
      +ry = {T.room(y0, ly) : Le.Room(y0)}
      +l1 = {La.slen(y0, ly) : Pt.Long(y1)}
      +l0 = {Jo.long.sets(y1, w0, Bo.Bottom.vars(), l1, jb) : Pt.Long(w0)}
      +r0 = {T.room(w0, l0) : Le.Room(w0)}
      +jp = {(gs, ({==}, ({==}, {==}))) : J.Sets(w0, ps, Go.Goto.vars())}
      +lp = {Jo.long.sets(w0, ps, Go.Goto.vars(), l0, jp) : Pt.Long(ps)}
      +rp = {T.room(ps, lp) : Le.Room(ps)}
      +jg = {([Le.Known{G.Goes(), 0}], ({==}, ({==}, {==}))) : J.Sets(ps, zs, [G.Goes()])}
      +js = {([Le.Known{G.Goes(), 0}, Le.Known{G.Taken(), 0}], ({==}, ({==}, {==}))) : J.Sets(y0, y1, [G.Taken(), G.Goes()])}
      +jz = {T.sets.then(y0, y1, zs, [G.Taken(), G.Goes()], List.append(&2, U32, Bo.Bottom.vars(), List.append(&2, U32, Go.Goto.vars(), [G.Goes()])), js, T.sets.then(y1, w0, zs, Bo.Bottom.vars(), List.append(&2, U32, Go.Goto.vars(), [G.Goes()]), jb, T.sets.then(w0, ps, zs, Go.Goto.vars(), [G.Goes()], jp, jg))) : J.Sets(y0, zs, Lt.Jump.vars())}
      +lz = {Jo.long.sets(ps, zs, [G.Goes()], lp, jg) : Pt.Long(zs)}
      +rz = {T.room(zs, lz) : Le.Room(zs)}
      +nx = {U32.add(xl, 1) : U32}
      +more = {U32.is_ne(k, 0) : Bool}
      +hv = Lt.Jump.vars()
      +go = {[G.Goes()] : List<&2, U32>}
      +j1 = {Pt.in.after(v, u, [J.Link.word(two, G.At.mode())], Nil{}, Te.Spot(alt, e), wr, i1) : W.In(u, 0, Te.Spot(alt, e))}
      +j2 = {Pt.in.after(v, u, [J.Link.word(two, G.At.mode())], Nil{}, U32.add(Te.Spot(alt, e), 1), wr, i2) : W.In(u, 0, U32.add(Te.Spot(alt, e), 1))}
      +hfp = {T.sets.stay(ps, zs, go, Ma.Fp(), alt, rp, {==}, jg, Le.knows(gs, w0, Ma.Fp(), alt, r0, {==}, {==})) : S.Vars.has(zs, Ma.Fp(), alt)}
      +hal = {T.sets.stay(ps, zs, go, Ma.Alt(), fp, rp, {==}, jg, Le.knows(gs, w0, Ma.Alt(), fp, r0, {==}, {==})) : S.Vars.has(zs, Ma.Alt(), fp)}
      +all = {(T.sets.stay(y0, zs, hv, Ma.Code(), J.Goto(), ry, {==}, jz, T.sets.stay(xs, y0, go, Ma.Code(), J.Goto(), rx, {==}, Pt.on(xs, g), code)), (T.sets.stay(ps, zs, go, Ma.Many.var(), 1, rp, {==}, jg, Le.knows(gs, w0, Ma.Many.var(), 1, r0, {==}, {==})), (T.sets.stay(ps, zs, go, Ma.Next(), nx, rp, {==}, jg, Le.knows(gs, w0, Ma.Next(), nx, r0, {==}, {==})),
        (T.sets.stay(y0, zs, hv, Ma.Left(), k, ry, {==}, jz, T.sets.stay(xs, y0, go, Ma.Left(), k, rx, {==}, Pt.on(xs, g), hk)), (T.sets.stay(ps, zs, go, Ma.To(), alt, rp, {==}, jg, Le.knows(gs, w0, Ma.To(), alt, r0, {==}, {==})), (T.sets.stay(ps, zs, go, Ma.PD(), e, rp, {==}, jg, Le.knows(gs, w0, Ma.PD(), e, r0, {==}, {==})),
          (T.sets.stay(ps, zs, go, Ma.RL(), G.Bottom.bytes(), rp, {==}, jg, Le.knows(gs, w0, Ma.RL(), G.Bottom.bytes(), r0, {==}, {==})), (T.sets.stay(ps, zs, go, Ma.RH(), yh, rp, {==}, jg, Le.knows(gs, w0, Ma.RH(), yh, r0, {==}, {==})), Unit{})))))))) : Le.Has.all(Te.Us(nx, k, alt, e, G.Bottom.bytes(), yh), zs)}
      +ws = {Le.Puts(Te.New(more, nx, k, alt, e), zs) : List<&2, U32>}
      +fs = {Te.Given(alt, e, G.Bottom.bytes(), yh) : St.Stores()}
      +je = {Te.sets(more, zs, nx, k, alt, e) : J.Sets(zs, ws, Te.End.vars())}
      +jy = {T.sets.then(vs, xs, y0, Pt.Head.vars(), go, jx, Pt.on(xs, g)) : J.Sets(vs, y0, Pt.Begin.vars())}
      +ja = {T.sets.then(vs, y0, ws, Pt.Begin.vars(), List.append(&2, U32, Lt.Jump.vars(), Te.End.vars()), jy, T.sets.then(y0, zs, ws, Lt.Jump.vars(), Te.End.vars(), jz, je)) : J.Sets(vs, ws, Lt.All.vars())}
      +ay = {T.sets.stay(vs, y0, Pt.Begin.vars(), G.Again(), 0, rv, {==}, jy, again) : S.Vars.has(y0, G.Again(), 0)}
      +ap = {Pt.apart(v, two, alt, e, G.Bottom.bytes(), yh, (place, (fz, (i1, i2)))) : Gi.Apart(Te.Given(alt, e, G.Bottom.bytes(), yh), two)}
      (ws, (St.After(fs, u), (quiet.run(ps, u, zs, u, ws, St.After(fs, u), T.sets.stay(y0, zs, hv, G.Again(), 0, ry, {==}, jz, ay), Te.ends(more, zs, u, nx, k, alt, e, G.Bottom.bytes(), yh, rz, all, j1, j2, {==})),
        (Gi.tracks(None{}, Nil{}, Nil{}, False{}, False{}, ws, fs, u, n, ms, two, cs, s, (j2, (j1, Unit{})), fz, {==}, ap, Lt.alone.mode(ws, v, u, n, ms, two, cs, s, fz, wr, Jo.tracks(None{}, Nil{}, Nil{}, False{}, False{}, vs, ws, Lt.All.vars(), v, n, ms, two, cs, s, rv, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))), ja, tr))),
          (ja, (T.writes.then(v, u, St.After(fs, u), [J.Link.word(two, G.At.mode())], Nil{}, [Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)], Nil{}, wr, Pt.given.writes(u, alt, e, G.Bottom.bytes(), yh, j1, j2)),
            ((T.sets.stay(zs, ws, Te.End.vars(), G.Mode(), Bo.Moved(m), rz, {==}, je, T.sets.stay(ps, zs, go, G.Mode(), Bo.Moved(m), rp, {==}, jg, T.sets.stay(w0, ps, Go.Goto.vars(), G.Mode(), Bo.Moved(m), r0, {==}, jp, hm))),
                Gi.one(fs, u, two, 49n, Bo.Moved(m), (j2, (j1, Unit{})), Lt.links.out(two, fs, ap), fz, {==}, lm)),
              (Pt.placed(more, zs, nx, k, alt, e, rz), (T.sets.stay(zs, ws, Te.End.vars(), Ma.Fp(), alt, rz, {==}, je, hfp), T.sets.stay(zs, ws, Te.End.vars(), Ma.Alt(), fp, rz, {==}, je, hal))))))))))


# Up to the operation
# -------------------

def before.run(+y0: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +sp: S.Vars.has(Lj.Start(y0), Ma.Sp(), 1), +bef: J.Runs(G.Before(), Lj.Start(y0), v, ws, u)) -> J.Runs(L.Before.code(), y0, v, ws, u):
  Lj.when.yes(G.Safe(), G.Before(), Ma.End(), Lj.Start(y0), v, 1, ws, u, R.bin(Sh.Bin.eq{}, G.V(Ma.Sp()), G.K(1), Lj.Start(y0), v, 1, 1, 1, sp, {==}, {==}), {==}, bef)

def op.run(+ws: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>, +ht: S.Vars.has(ws, G.Taken(), 0), +hf: S.Vars.has(ws, G.Fail(), 0), +hc: S.Vars.has(ws, Ma.Code(), J.Goto()), +op: J.Runs(Ma.Op.code(Ma.Op.goto_one{}), ws, u, ps, u)) -> J.Runs(L.Op.code(), ws, u, ps, u):
  Lj.when.yes(Ma.Eq(G.Changed(), G.K(0)), Bh.Does.op(), Ma.End(), ws, u, 1, ps, u, R.bin(Sh.Bin.eq{}, G.Changed(), G.K(0), ws, u, 0, 0, 1, R.bin(Sh.Bin.or{}, G.V(G.Taken()), G.V(G.Fail()), ws, u, 0, 0, 0, ht, hf, {==}), {==}, {==}), {==},
    Lj.when.yes(G.Op.is(Ma.Op.goto_one{}), Ma.Op.code(Ma.Op.goto_one{}), Sh.Code.if{L.Op.exp(Ma.Op.jump_one{}), Ma.Op.code(Ma.Op.jump_one{}), Ma.Op.code(Ma.Op.jump_two{}), Ma.End()}, ws, u, 1, ps, u, R.bin(Sh.Bin.eq{}, G.V(Ma.Code()), G.K(J.Goto()), ws, u, J.Goto(), J.Goto(), 1, hc, {==}, {==}), {==}, op))

def which(+n: U32, +xs: List<&2, U32>, +b: Mm.Buffers, +hc: S.Vars.has(xs, Ma.Code(), J.Goto())) -> {Me.Exp.eval(Bh.Which(), n, xs, b) == Some{Bh.Number(Bh.Jump.goto{})} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, xs, Ma.Code(), 0), Some{J.Goto()}, hc) : {Maybe.bind(&2, U32, U32, _, x => Me.Bin.eval(Sh.Bin.and{}, x, 127)) == Some{Bh.Number(Bh.Jump.goto{})} : Maybe<&2, U32>}
  {==}

def unchanged(+n: U32, +ws: List<&2, U32>, +b: Mm.Buffers, +ht: S.Vars.has(ws, G.Taken(), 0), +hf: S.Vars.has(ws, G.Fail(), 0)) -> {Me.Exp.eval(Bh.Quiet(), n, ws, b) == Some{1} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Taken(), 0), Some{0}, ht) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, x => Maybe.bind(&2, U32, U32, Me.At(U32, ws, G.Fail(), 0), y => Me.Bin.eval(Sh.Bin.or{}, x, y))), x => Me.Bin.eval(Sh.Bin.eq{}, x, 0)) == Some{1} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Fail(), 0), Some{0}, hf) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, y => Me.Bin.eval(Sh.Bin.or{}, 0, y)), x => Me.Bin.eval(Sh.Bin.eq{}, x, 0)) == Some{1} : Maybe<&2, U32>}
  {==}

# x: where the pass begins; ps, u: what the lane sees behind the operation, where its slice is in b4
def Stepped(+n: U32, +x: Me.St, +ps: List<&2, U32>, +u: Mm.Buffers, +start: U32, +size: Nat) -> Data:
  Hp.Ex(Mm.Buffers, b4 => Gc.And(Gc.And({Lc.Behind(n, x) == Me.St{ps, b4} : Me.St}, {L.Run(Pa.Pass(), n, x) == L.Does(Lc.After.code(), n, Lc.Behind(n, x)) : Maybe<&2, Me.St>}), V.Sees(ps, u, b4, start, size)))

def steps.four(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +xs: List<&2, U32>, +g: U32, +a: U32, +ws: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>, +start: U32, +size: Nat, +lx: Pt.Long(xs), +s: V.Sees(vs, v, bs, start, size), +st: S.Vars.has(vs, G.Stage(), 0), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +mk: J.Runs(G.Group.op(Vd.To()), xs, v, Pt.On(xs, g), v), +gn: {U32.is_ne(g, 0) == True{} : Bool}, +hg: S.Vars.has(Pt.On(xs, g), G.Goes(), g), +ha: S.Vars.has(Pt.On(xs, g), G.Again(), a), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +sp: S.Vars.has(Lj.Start(Pt.On(xs, g)), Ma.Sp(), 1), +bef: J.Runs(G.Before(), Lj.Start(Pt.On(xs, g)), v, ws, u), +ht: S.Vars.has(ws, G.Taken(), 0), +hf: S.Vars.has(ws, G.Fail(), 0), +hk: S.Vars.has(ws, Ma.Code(), J.Goto()), +op: J.Runs(Ma.Op.code(Ma.Op.goto_one{}), ws, u, ps, u), +b1: Mm.Buffers, +b2: Mm.Buffers, +b3: Mm.Buffers, +r1: {L.Does(L.Fetch.code(), n, Me.St{vs, bs}) == Some{Me.St{xs, b1}} : Maybe<&2, Me.St>}, +r2: {L.Does(G.Group.op(Vd.To()), n, Me.St{xs, b1}) == Some{Me.St{Pt.On(xs, g), b2}} : Maybe<&2, Me.St>}, +r3: {L.Does(L.Before.code(), n, Me.St{Pt.On(xs, g), b2}) == Some{Me.St{ws, b3}} : Maybe<&2, Me.St>},
  h: V.Ended(L.Op.code(), n, ws, b3, ps, u, start, size)) -> Stepped(n, Me.St{vs, bs}, ps, u, start, size):
  (+b4, (+r4, +s4)) = h
  +x = {Me.St{vs, bs} : Me.St}
  +x1 = {Me.St{xs, b1} : Me.St}
  +x2 = {Me.St{Pt.On(xs, g), b2} : Me.St}
  +x3 = {Me.St{ws, b3} : Me.St}
  +x4 = {Me.St{ps, b4} : Me.St}
  +o = {Bh.Jump.goto{} : Bh.Jump}
  +j = {((r1, (r2, (r3, r4))), ((st, which(n, xs, b1, hc)), ((g, (hg, gn)), ((a, ha), unchanged(n, ws, b3, ht, hf))))) : Bh.Steps(o, n, x, x1, x2, x3, x4)}
  (b4, ((Bh.is.behind(o, n, x, x1, x2, x3, x4, lx, j), Bh.behind(o, n, x, x1, x2, x3, x4, lx, j)), s4))

def steps.three(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +xs: List<&2, U32>, +g: U32, +a: U32, +ws: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>, +start: U32, +size: Nat, +lx: Pt.Long(xs), +s: V.Sees(vs, v, bs, start, size), +st: S.Vars.has(vs, G.Stage(), 0), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +mk: J.Runs(G.Group.op(Vd.To()), xs, v, Pt.On(xs, g), v), +gn: {U32.is_ne(g, 0) == True{} : Bool}, +hg: S.Vars.has(Pt.On(xs, g), G.Goes(), g), +ha: S.Vars.has(Pt.On(xs, g), G.Again(), a), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +sp: S.Vars.has(Lj.Start(Pt.On(xs, g)), Ma.Sp(), 1), +bef: J.Runs(G.Before(), Lj.Start(Pt.On(xs, g)), v, ws, u), +ht: S.Vars.has(ws, G.Taken(), 0), +hf: S.Vars.has(ws, G.Fail(), 0), +hk: S.Vars.has(ws, Ma.Code(), J.Goto()), +op: J.Runs(Ma.Op.code(Ma.Op.goto_one{}), ws, u, ps, u), +b1: Mm.Buffers, +b2: Mm.Buffers, +r1: {L.Does(L.Fetch.code(), n, Me.St{vs, bs}) == Some{Me.St{xs, b1}} : Maybe<&2, Me.St>}, +r2: {L.Does(G.Group.op(Vd.To()), n, Me.St{xs, b1}) == Some{Me.St{Pt.On(xs, g), b2}} : Maybe<&2, Me.St>}, h: V.Ended(L.Before.code(), n, Pt.On(xs, g), b2, ws, u, start, size)) -> Stepped(n, Me.St{vs, bs}, ps, u, start, size):
  (+b3, (+r3, +s3)) = h
  steps.four(n, vs, v, bs, xs, g, a, ws, u, ps, start, size, lx, s, st, head, mk, gn, hg, ha, hc, sp, bef, ht, hf, hk, op, b1, b2, b3, r1, r2, r3, V.does(L.Op.code(), n, ws, u, b3, ps, u, start, size, {==}, s3, op.run(ws, u, ps, ht, hf, hk, op)))

def steps.two(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +xs: List<&2, U32>, +g: U32, +a: U32, +ws: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>, +start: U32, +size: Nat, +lx: Pt.Long(xs), +s: V.Sees(vs, v, bs, start, size), +st: S.Vars.has(vs, G.Stage(), 0), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +mk: J.Runs(G.Group.op(Vd.To()), xs, v, Pt.On(xs, g), v), +gn: {U32.is_ne(g, 0) == True{} : Bool}, +hg: S.Vars.has(Pt.On(xs, g), G.Goes(), g), +ha: S.Vars.has(Pt.On(xs, g), G.Again(), a), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +sp: S.Vars.has(Lj.Start(Pt.On(xs, g)), Ma.Sp(), 1), +bef: J.Runs(G.Before(), Lj.Start(Pt.On(xs, g)), v, ws, u), +ht: S.Vars.has(ws, G.Taken(), 0), +hf: S.Vars.has(ws, G.Fail(), 0), +hk: S.Vars.has(ws, Ma.Code(), J.Goto()), +op: J.Runs(Ma.Op.code(Ma.Op.goto_one{}), ws, u, ps, u), +b1: Mm.Buffers, +r1: {L.Does(L.Fetch.code(), n, Me.St{vs, bs}) == Some{Me.St{xs, b1}} : Maybe<&2, Me.St>}, h: V.Ended(G.Group.op(Vd.To()), n, xs, b1, Pt.On(xs, g), v, start, size)) -> Stepped(n, Me.St{vs, bs}, ps, u, start, size):
  (+b2, (+r2, +s2)) = h
  steps.three(n, vs, v, bs, xs, g, a, ws, u, ps, start, size, lx, s, st, head, mk, gn, hg, ha, hc, sp, bef, ht, hf, hk, op, b1, b2, r1, r2, V.does(L.Before.code(), n, Pt.On(xs, g), v, b2, ws, u, start, size, {==}, s2, before.run(Pt.On(xs, g), v, ws, u, sp, bef)))

def steps.one(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +xs: List<&2, U32>, +g: U32, +a: U32, +ws: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>, +start: U32, +size: Nat, +lx: Pt.Long(xs), +s: V.Sees(vs, v, bs, start, size), +st: S.Vars.has(vs, G.Stage(), 0), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +mk: J.Runs(G.Group.op(Vd.To()), xs, v, Pt.On(xs, g), v), +gn: {U32.is_ne(g, 0) == True{} : Bool}, +hg: S.Vars.has(Pt.On(xs, g), G.Goes(), g), +ha: S.Vars.has(Pt.On(xs, g), G.Again(), a), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +sp: S.Vars.has(Lj.Start(Pt.On(xs, g)), Ma.Sp(), 1), +bef: J.Runs(G.Before(), Lj.Start(Pt.On(xs, g)), v, ws, u), +ht: S.Vars.has(ws, G.Taken(), 0), +hf: S.Vars.has(ws, G.Fail(), 0), +hk: S.Vars.has(ws, Ma.Code(), J.Goto()), +op: J.Runs(Ma.Op.code(Ma.Op.goto_one{}), ws, u, ps, u), h: V.Ended(L.Fetch.code(), n, vs, bs, xs, v, start, size)) -> Stepped(n, Me.St{vs, bs}, ps, u, start, size):
  (+b1, (+r1, +s1)) = h
  steps.two(n, vs, v, bs, xs, g, a, ws, u, ps, start, size, lx, s, st, head, mk, gn, hg, ha, hc, sp, bef, ht, hf, hk, op, b1, r1, V.does(G.Group.op(Vd.To()), n, xs, v, b1, Pt.On(xs, g), v, start, size, {==}, s1, mk))

# LEMMA
def steps(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +xs: List<&2, U32>, +g: U32, +a: U32, +ws: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>, +start: U32, +size: Nat, +lx: Pt.Long(xs), +s: V.Sees(vs, v, bs, start, size), +st: S.Vars.has(vs, G.Stage(), 0), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +mk: J.Runs(G.Group.op(Vd.To()), xs, v, Pt.On(xs, g), v), +gn: {U32.is_ne(g, 0) == True{} : Bool}, +hg: S.Vars.has(Pt.On(xs, g), G.Goes(), g), +ha: S.Vars.has(Pt.On(xs, g), G.Again(), a), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +sp: S.Vars.has(Lj.Start(Pt.On(xs, g)), Ma.Sp(), 1), +bef: J.Runs(G.Before(), Lj.Start(Pt.On(xs, g)), v, ws, u), +ht: S.Vars.has(ws, G.Taken(), 0), +hf: S.Vars.has(ws, G.Fail(), 0), +hk: S.Vars.has(ws, Ma.Code(), J.Goto()), +op: J.Runs(Ma.Op.code(Ma.Op.goto_one{}), ws, u, ps, u)) -> Stepped(n, Me.St{vs, bs}, ps, u, start, size):
  steps.one(n, vs, v, bs, xs, g, a, ws, u, ps, start, size, lx, s, st, head, mk, gn, hg, ha, hc, sp, bef, ht, hf, hk, op, V.does(L.Fetch.code(), n, vs, v, bs, xs, v, start, size, {==}, s, head))

# Both parts
# ----------

# what the lane has behind the operation. ps are the variables vs, after some of these were set
def Mid.vars() -> List<&2, U32>:
  List.append(&2, U32, Pt.Begin.vars(), List.append(&2, U32, [G.Taken(), G.Goes()], List.append(&2, U32, Bo.Bottom.vars(), Go.Goto.vars())))

def Mid(+vs: List<&2, U32>, +ps: List<&2, U32>, +xl: U32) -> Data:
  Gc.And(J.Sets(vs, ps, Mid.vars()), Gc.And(S.Vars.has(ps, G.KF(), xl), Gc.And(S.Vars.has(ps, G.Goes(), 1), Gc.And(S.Vars.has(ps, G.Taken(), 0), S.Vars.has(ps, G.Fail(), 0)))))

# ps, u: what it sees there
def Whole(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +xl: U32, +m: U32, +e: U32, +alt: U32, +fp: U32, +nn: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space) -> Type:
  Sigma<List<&2, U32>, ps => Sigma<Mm.Buffers, u => Gc.And(Stepped(n, Me.St{vs, bs}, ps, u, start, size), Gc.And(Mid(vs, ps, xl), J.Writes(v, u, [J.Link.word(two, G.At.mode())], Nil{}))) & Closed(vs, v, ps, u, xl, m, e, alt, fp, nn, ms, two, cs, s)>>

def of.parts(+n: U32, +bs: Mm.Buffers, +start: U32, +size: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +xl: U32, +xh: U32, +yh: U32, +p: U32, +m: U32, +q: U32, +e: U32, +alt: U32, +fp: U32, +k: U32, +g: U32, +nn: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space,
  +l: Pt.Long(vs), +jx: J.Sets(vs, xs, Pt.Head.vars()), +code: S.Vars.has(xs, Ma.Code(), J.Goto()), +hk: S.Vars.has(xs, Ma.Left(), k), +sp: S.Vars.has(xs, Ma.Sp(), 1), +yes: {U32.is_ne(g, 0) == True{} : Bool}, +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +mj: J.Runs(G.Group.op(Vd.To()), xs, v, Pt.On(xs, g), v),
  +again: S.Vars.has(vs, G.Again(), 0), +sl: Pt.Slot(v, two, alt, e), +tr: Lt.Alone(vs, v, nn, ms, two, cs, s), +se: V.Sees(vs, v, bs, start, size), +st: S.Vars.has(vs, G.Stage(), 0), h: La.Parts(Pt.On(xs, g), v, two, xl, xh, yh, m, 4294967295, q, k, p, e, alt, fp)) -> Whole(n, vs, v, bs, start, size, xl, m, e, alt, fp, nn, ms, two, cs, s):
  match h:
    case Tuple{+w0, Tuple{+u, Tuple{+bef, Tuple{+op, Tuple{+jb, Tuple{+wr, Tuple{Tuple{+kf, Tuple{+hg, Tuple{+ht, Tuple{+hf, +hc}}}}, Tuple{+hm, +lm}}}}}}}}:
      +y0 = {Pt.On(xs, g) : List<&2, U32>}
      +y1 = {Lj.Start(y0) : List<&2, U32>}
      +gs = {Go.Gs(xl, G.Bottom.bytes(), yh, e, alt, fp) : Le.Sets()}
      +ps = {Le.Puts(gs, w0) : List<&2, U32>}
      +rv = {T.room(vs, l) : Le.Room(vs)}
      +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx) : Pt.Long(xs)}
      +rx = {T.room(xs, lx) : Le.Room(xs)}
      +go = {[G.Goes()] : List<&2, U32>}
      +ly = {Jo.long.sets(xs, y0, go, lx, Pt.on(xs, g)) : Pt.Long(y0)}
      +l1 = {La.slen(y0, ly) : Pt.Long(y1)}
      +l0 = {Jo.long.sets(y1, w0, Bo.Bottom.vars(), l1, jb) : Pt.Long(w0)}
      +r0 = {T.room(w0, l0) : Le.Room(w0)}
      +jp = {(gs, ({==}, ({==}, {==}))) : J.Sets(w0, ps, Go.Goto.vars())}
      +js = {([Le.Known{G.Goes(), 0}, Le.Known{G.Taken(), 0}], ({==}, ({==}, {==}))) : J.Sets(y0, y1, [G.Taken(), G.Goes()])}
      +jy = {T.sets.then(vs, xs, y0, Pt.Head.vars(), go, jx, Pt.on(xs, g)) : J.Sets(vs, y0, Pt.Begin.vars())}
      +jv = {T.sets.then(vs, y0, ps, Pt.Begin.vars(), List.append(&2, U32, [G.Taken(), G.Goes()], List.append(&2, U32, Bo.Bottom.vars(), Go.Goto.vars())), jy, T.sets.then(y0, y1, ps, [G.Taken(), G.Goes()], List.append(&2, U32, Bo.Bottom.vars(), Go.Goto.vars()), js, T.sets.then(y1, w0, ps, Bo.Bottom.vars(), Go.Goto.vars(), jb, jp))) : J.Sets(vs, ps, Mid.vars())}
      (ps, (u, ((steps(n, vs, v, bs, xs, g, 0, w0, u, ps, start, size, lx, se, st, head, mj, yes, Le.knows([Le.Known{G.Goes(), g}], xs, G.Goes(), g, rx, {==}, {==}), T.sets.stay(vs, y0, Pt.Begin.vars(), G.Again(), 0, rv, {==}, jy, again), code,
          La.start(y0, Ma.Sp(), 1, {==}, {==}, T.sets.stay(xs, y0, go, Ma.Sp(), 1, rx, {==}, Pt.on(xs, g), sp)), bef, ht, hf, hc, op),
        ((jv, (T.sets.stay(w0, ps, Go.Goto.vars(), G.KF(), xl, r0, {==}, jp, kf), (T.sets.stay(w0, ps, Go.Goto.vars(), G.Goes(), 1, r0, {==}, jp, hg), (T.sets.stay(w0, ps, Go.Goto.vars(), G.Taken(), 0, r0, {==}, jp, ht), T.sets.stay(w0, ps, Go.Goto.vars(), G.Fail(), 0, r0, {==}, jp, hf))))), wr)),
        closed(vs, v, xs, xl, yh, p, m, e, alt, fp, k, g, nn, ms, two, cs, s, w0, u, l, jx, code, hk, again, sl, tr, jb, wr, hm, lm))))

def known(+n: U32, +bs: Mm.Buffers, +start: U32, +size: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +xl: U32, +xh: U32, +yh: U32, +p: U32, +m: U32, +q: U32, +e: U32, +alt: U32, +fp: U32, +k: U32, +g: U32, +nn: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space,
  +l: Pt.Long(vs), +tr: Lt.Alone(vs, v, nn, ms, two, cs, s), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +jx: J.Sets(vs, xs, Pt.Head.vars()), +mk: R.Is(Pt.Mark(), xs, v, g), +gn: {U32.is_eq(g, 0) == False{} : Bool}, +x1: S.Vars.has(xs, Ma.PD(), p), +x2: S.Vars.has(xs, Ma.PE(), e), +x3: S.Vars.has(xs, Ma.Alt(), alt), +x4: S.Vars.has(xs, Ma.Fp(), fp),
  +a1: S.Vars.has(xs, Ma.Code(), J.Goto()), +a2: S.Vars.has(xs, Ma.XL(), xl), +a3: S.Vars.has(xs, Ma.XHi(), xh), +a4: S.Vars.has(xs, Ma.YL(), G.Bottom.bytes()), +a5: S.Vars.has(xs, Ma.YHi(), yh), +b1: S.Vars.has(xs, G.Late.var(), q), +b2: S.Vars.has(xs, Ma.Left(), k), +b3: S.Vars.has(xs, Ma.Sp(), 1), +b4: S.Vars.has(xs, G.Fail(), 0),
  +c1: {U32.is_eq(xh, 1920) == False{} : Bool}, +c3: {J.Jump.learns(q, k) == False{} : Bool}, +c4: {U32.and(q, 1) == 0 : U32}, +hm: S.Vars.has(vs, G.Mode(), m), +again: S.Vars.has(vs, G.Again(), 0), +th: La.There(v, two, xl, m, p), +sl: Pt.Slot(v, two, alt, e), +se: V.Sees(vs, v, bs, start, size), +st: S.Vars.has(vs, G.Stage(), 0), +mj: J.Runs(G.Group.op(Vd.To()), xs, v, Pt.On(xs, g), v), f: Lt.Free(vs, two)) -> Whole(n, vs, v, bs, start, size, xl, m, e, alt, fp, nn, ms, two, cs, s):
  match f:
    case Tuple{+f1, Tuple{+f2, Tuple{+f3, +f4}}}:
      +y0 = {Pt.On(xs, g) : List<&2, U32>}
      +rv = {T.room(vs, l) : Le.Room(vs)}
      +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx) : Pt.Long(xs)}
      +rx = {T.room(xs, lx) : Le.Room(xs)}
      +o = {Pt.on(xs, g) : J.Sets(xs, y0, [G.Goes()])}
      +ly = {Jo.long.sets(xs, y0, [G.Goes()], lx, o) : Pt.Long(y0)}
      +jy = {T.sets.then(vs, xs, y0, Pt.Head.vars(), [G.Goes()], jx, o) : J.Sets(vs, y0, Pt.Begin.vars())}
      +b = Pt.Begin.vars()
      +go = {[G.Goes()] : List<&2, U32>}
      of.parts(n, bs, start, size, vs, v, xs, xl, xh, yh, p, m, q, e, alt, fp, k, g, nn, ms, two, cs, s, l, jx, a1, b2, b3, Pt.ne(g, gn), head, mj, again, sl, tr, se, st,
        La.parts(y0, v, two, xl, xh, yh, m, 4294967295, q, k, p, e, alt, fp, ly, (T.sets.stay(xs, y0, go, Ma.Code(), J.Goto(), rx, {==}, o, a1), (T.sets.stay(xs, y0, go, Ma.XL(), xl, rx, {==}, o, a2), (T.sets.stay(xs, y0, go, Ma.XHi(), xh, rx, {==}, o, a3), (T.sets.stay(xs, y0, go, Ma.YL(), G.Bottom.bytes(), rx, {==}, o, a4), (T.sets.stay(xs, y0, go, Ma.YHi(), yh, rx, {==}, o, a5),
          (T.sets.stay(vs, y0, b, G.On(), 1, rv, {==}, jy, f1), (T.sets.stay(vs, y0, b, G.Mode(), m, rv, {==}, jy, hm), (T.sets.stay(vs, y0, b, G.Rel(), Gr.U(Sl.Slice.links(two)), rv, {==}, jy, f2), (T.sets.stay(vs, y0, b, G.Join(), 0, rv, {==}, jy, f3), (T.sets.stay(vs, y0, b, G.Watch(), 4294967295, rv, {==}, jy, f4), (T.sets.stay(xs, y0, go, G.Late.var(), q, rx, {==}, o, b1),
            (T.sets.stay(xs, y0, go, Ma.Left(), k, rx, {==}, o, b2), (T.sets.stay(xs, y0, go, Ma.Sp(), 1, rx, {==}, o, b3), (T.sets.stay(xs, y0, go, G.Fail(), 0, rx, {==}, o, b4), (T.sets.stay(xs, y0, go, Ma.PD(), p, rx, {==}, o, x1), (T.sets.stay(xs, y0, go, Ma.PE(), e, rx, {==}, o, x2), (T.sets.stay(xs, y0, go, Ma.Alt(), alt, rx, {==}, o, x3), T.sets.stay(xs, y0, go, Ma.Fp(), fp, rx, {==}, o, x4)))))))))))))))))),
          th, (c1, ({==}, (c3, c4)))))

# From the kind of the turn
# -------------------------

def of.met(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +p: U32, +e: U32, +alt: U32, +fp: U32, +m: U32, +q: U32, +k: U32, +nn: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +l: Pt.Long(vs), +tr: Lt.Alone(vs, v, nn, ms, two, cs, s), +se: V.Sees(vs, v, bs, start, size), b: Ls.Before(vs, v, xs, two, w, p, e, alt, fp, m, q, k), h: Lm.Met(n, vs, v, xs, bs, q, k)) -> Whole(n, vs, v, bs, start, size, T.D(xs, Ma.XL()), m, e, alt, fp, nn, ms, two, cs, s):
  match b h:
    case Tuple{Tuple{+head, +jx}, Tuple{Tuple{+rd, Tuple{+x1, Tuple{+x2, Tuple{+x3, +x4}}}}, Tuple{Tuple{_, Tuple{_, Tuple{+ag, +st}}}, Tuple{_, Tuple{Tuple{+hm, +lm}, Tuple{+gr, +sl}}}}}}
      Tuple{Tuple{Tuple{Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, +a5}}}}, Tuple{Tuple{+b1, Tuple{+b2, Tuple{+b3, +b4}}}, Tuple{+c1, Tuple{+c3, +c4}}}}, +bw}, Tuple{Tuple{+g, Tuple{Tuple{+mk, +gn}, +mj}}, _}}:
      known(n, bs, start, size, vs, v, xs, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YHi()), p, m, q, e, alt, fp, k, g, nn, ms, two, cs, s, l, tr, head, jx, mk, gn, x1, x2, x3, x4, a1, a2, a3, a4, a5, b1, b2, b3, b4, c1, c3, c4, hm, ag, (bw, (gr, (lm, rd))), sl, se, st, mj, Lt.free(vs, v, nn, ms, two, cs, s, tr))

# LEMMA. As pass of ./lanes_last_slice.bend, up to the operation and behind it, without the question what may come between
def whole(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +p: U32, +e: U32, +alt: U32, +fp: U32, +m: U32, +q: U32, +k: U32, +nn: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +l: Pt.Long(vs), +tr: Lt.Alone(vs, v, nn, ms, two, cs, s), +se: V.Sees(vs, v, bs, start, size), +b: Ls.Before(vs, v, xs, two, w, p, e, alt, fp, m, q, k), +d: {L.Deed.of(n, Me.St{vs, bs}) == L.Deed.last{} : L.Deed}) -> Whole(n, vs, v, bs, start, size, T.D(xs, Ma.XL()), m, e, alt, fp, nn, ms, two, cs, s):
  match b:
    case Tuple{Tuple{+head, +jx}, Tuple{_, Tuple{Tuple{+hw, Tuple{+fl, _}}, Tuple{Tuple{+la, Tuple{+le, Tuple{+nl, +ev}}}, _}}}}:
      of.met(n, vs, v, xs, bs, start, size, w, p, e, alt, fp, m, q, k, nn, ms, two, cs, s, l, tr, se, b, Lm.met(n, vs, v, xs, bs, start, size, w, q, k, l, hw, fl, la, le, nl, ev, se, head, jx, d))
