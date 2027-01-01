# The entry of a function, and how its run comes to the body
# ===========================================================
#
# enter of ./plain_lane_enter.bend, which says of a collection that it starts the function again, and when there is one. Its parts are those of that file

import Base
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ./plain_gc_steps.bend as St0
import ../lane_enter.bend as Me0
import ../seen_col/plain_lane_here.bend as He0
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../../Compiler/Runtime/proofs/lane_own.bend as Lo
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Lw
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../lane_here.bend as He
import ../lane_roots.bend as Rs
import ../seen_col/plain_lane_collect.bend as Lc0
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/lane_collected.bend as Lcd
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Runtime/lanes.bend as Rl
import ../lane_far.bend as Fa
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_room.bend as Rm
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../lanes_apart.bend as Ap
import ../../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../../Compiler/Runtime/proofs/gc_kept.bend as Ke
import ../../../../../Compiler/Runtime/proofs/gc_list.bend as Li
import ../../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ../../../../../Compiler/Runtime/proofs/lane_rooted.bend as Ro
import ./plain_lane_room_test.bend as Rx0
import ../../../../../Compiler/Select/impl.bend as Sl
import ./plain_sim_run.bend as Sr0
import ./plain_gc_spec.bend as Gc0
import ./plain_lane_collected.bend as Lcd0
import ../../../../../Compiler/Select/proofs/sim_begin.bend as B
import ../../../../../Compiler/Runtime/proofs/gc_locals.bend as Lx
import ../../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../../Compiler/Native/proofs/checked_leg.bend as Clg
import ./plain_sim_begin.bend as B0
import ../../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../../Compiler/Select/proofs/sim_steps.bend as Sb
import ../lane_start.bend as Ls
import ../../../../../Compiler/Runtime/proofs/lane_found.bend as Lf
import ./plain_lane_start.bend as Ls0
import ../../../../../Shared/proofs/nums.bend as Nu
import ./plain_lane_leg.bend as Ll0
import ../../../../../Compiler/Runtime/proofs/gc_enter.bend as Ge
import ../../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ./plain_lane_enter.bend as En0
import ../seen_law/lanes_block.bend as Bl0

# the code c of f comes to its body with p steps and the words ws2 in the memory l: at once, or by a collection, which starts f again. As Starts of ../seen_law/lanes_block.bend
def Starts(b: Bool, +own9: Gv9.Wide, +us: Me0.Words(), +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +ws: Me0.Words(), +n: Nat, +c: Nt.Ins, +p: Nat, +l: Ss.Here, +ws2: Me0.Words()) -> Data:
  match b:
    case False{}:
      Gc.And({p == n : Nat}, Gc.And({l == Ss.Here{m, r, g, new, old} : Ss.Here}, {ws2 == ws : Me0.Words()}))
    case True{}:
      Gc.And({n == 2n+p : Nat}, Gv9.Passes(own9, n, c, ws, Lm.St(m, r, Fa.Eng(far, g), us), fs, P.Stop{p, f, ws2, Me0.State(us, far, l)}))

def Goes(+own9: Gv9.Wide, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +ws: Me0.Words(), +f: Nt.Fn, +n: Nat, +m0: Nat, +c: Nt.Ins, +c0: Nt.Ins, -G: Data) -> Type:
  @+p: Nat -> @+i: Nat -> @+l: Ss.Here -> @+ws2: Me0.Words() -> En0.Ready(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, m0, n, p, i, l, ws2, ws) -> Starts(Bl0.Asks(m0, r), own9, us, far, m, r, g, new, old, fs, f, ws, n, c, p, l, ws2) -> {Gv9.Ins.run(own9, n, c, ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Gv9.Ins.run(own9, p, c0, ws2, Me0.State(us, far, l), fs) : Nt.Res} -> (@+h: P.Stop -> Gv9.Passes(own9, p, c0, ws2, Me0.State(us, far, l), fs, h) -> Gv9.Passes(own9, n, c, ws, Lm.St(m, r, Fa.Eng(far, g), us), fs, h)) -> G

def starts(+own9: Gv9.Wide, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: Me0.Words(), +side: He0.Side(Gv9.low(own9), y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Me0.Given(y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, +p: Nat, +ys: Gc.Tree, +vs: Gc.Tree, +m2: Me0.Words(), +r2: Gc.Regs, +g2: Hp.Eng, +cs: Me0.Spots(), +ws2: Me0.Words(), +fc: {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n0)}) == Some{Lq.Collect.fun(n0)} : Maybe<&2, Nt.Fun>}, +yes: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +rd: En0.Ready(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, 1n+a, 2n+p, p, Lq.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(vs)), Ss.Here{m2, r2, g2, Nil{}, cs}, ws2, ws), +eq: {Gv9.Leg.run(own9, 1n+p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs) == Leg.goto(p, Nt.Wd.hdr{0n, f}, ws2, Lm.St(m2, r2, Fa.Eng(far, g2), us)) : Nt.Res}) -> Starts(Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))), own9, us, far, m, r, g, new, old, fs, f, ws, 2n+p, B.Head.ins(a, f, n0, c0), p, Ss.Here{m2, r2, g2, Nil{}, cs}, ws2):
  ((+fine, (_, (_, +has))), _) = given
  (_, (+side2, (+room2, (_, (+len2, _))))) = rd
  +l2 = {Equal.trans(Nat, Nv.Wds.length(ws2), Gc.Tree.count(xs), n0, len2, en) : {Nv.Wds.length(ws2) == n0 : Nat}}
  (%Equal.sym(Bool, Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))), True{}, yes) : Starts(_, own9, us, far, m, r, g, new, old, fs, f, ws, 2n+p, B.Head.ins(a, f, n0, c0), p, Ss.Here{m2, r2, g2, Nil{}, cs}, ws2); ({==}, En0.ask.pass(own9, m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, fits, yes, En0.some.words(own9, He.Own(q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), 0n, Nt.Wd.none{}), m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, {==}, len), len, fc, 1n+p, P.Stop{p, f, ws2, Lm.St(m2, r2, Fa.Eng(far, g2), us)}, Clg.passes(Gv9.rule(own9), 1n+p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs, P.Stop{p, f, ws2, Lm.St(m2, r2, Fa.Eng(far, g2), us)},
    (%Equal.sym(Nt.Res, Gv9.Leg.run(own9, 1n+p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Leg.goto(p, Nt.Wd.hdr{0n, f}, ws2, Lm.St(m2, r2, Fa.Eng(far, g2), us)), eq) : Clg.Hits(Gv9.rule(own9), _, fs, P.Stop{p, f, ws2, Lm.St(m2, r2, Fa.Eng(far, g2), us)}); (f, ({==}, (B.Head.ins(a, f, n0, c0), ((%Equal.sym(Bool, Ck.Is.bulk(f), False{}, Me0.head.no(y, fs, f, n0, a, c0, has, found)) : {Nt.Fun.code(Bool.pick(Maybe<&2, Nt.Fun>, _, None{}, Nt.Fun.find(fs, f)), List.length(&2, Nt.Wd, ws2)) == Some{B.Head.ins(a, f, n0, c0)} : Maybe<&2, Nt.Ins>}; Me0.code.is(f, n0, B.Head.ins(a, f, n0, c0), ws2, fs, found, l2)), (True{}, {==}))))))))))

def after(+own9: Gv9.Wide, e: Lc.End, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: Me0.Words(), +side: He0.Side(Gv9.low(own9), y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Me0.Given(y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, -G: Data, +p: Nat, +ds: Me0.Blks(), +ys: Gc.Tree, +vs: Gc.Tree, +fl: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +rx: A.Rep(ds, xs, ys), +rz: A.Rep(ds, zs, vs), +sx: Lc.Sees.all(ys, m, new, old, ks, ws), +sz: He.Seen(ks, w, x, m, new, old, vs), +ey: {Gc.Tree.count(ys) == n0 : Nat},
  +fc: {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n0)}) == Some{Lq.Collect.fun(n0)} : Maybe<&2, Nt.Fun>}, +yes: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +fin: Lc.End.is(y, q, Gc.Lim.none{}, ks, w, x, m, g, ws, ys, vs, 1n+a, ds, e),
  rn: Gc.Runs(p, Hp.Eng.max(g), Gv9.Leg.run(own9, 1n+p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Ls.End.res(far, e, us, p, f)), few: ({Gv9.Ins.run(own9, 2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.more{} : Nt.Res} -> Gc.Lt(2n+p, Nat.add(3n, Gc.Steps(max))) -> G), full: (@+s: Nt.State -> {Gv9.Ins.run(own9, 2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res} -> G), go: Goes(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, fs, ws, f, 2n+p, 1n+a, B.Head.ins(a, f, n0, c0), c0, G)) -> G:
  match e fin rn:
    case Lc.End.goes{+m2, +r2, +g2, +cs, +ws2, +ys1, +vs1} +fin1 Inl{+eq}:
      +l2 = {Ss.Here{m2, r2, g2, Nil{}, cs} : Ss.Here}
      +lx = {Equal.trans(Nat, Nv.Wds.length(ws), n0, Gc.Tree.count(xs), len, Equal.sym(Nat, Gc.Tree.count(xs), n0, en)) : {Nv.Wds.length(ws) == Gc.Tree.count(xs) : Nat}}
      +rd = {En0.land(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, ds, ys, vs, ws, 1n+a, 2n+p, p, ((L.le.up(2n, p), K.le.refl(2n+p)), Inr{{==}}), lx, side, Me0.given.pure(y, fs, x, xs, zs, given), Me0.given.watch(y, fs, x, xs, zs, given), fl, rx, rz, sx, sz, m2, r2, g2, cs, ws2, ys1, vs1, fin1) : En0.Ready(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, 1n+a, 2n+p, p, Lq.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(vs)), l2, ws2, ws)}
      go(p)(Lq.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(vs)))(l2)(ws2)(rd)(starts(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, p, ys, vs, m2, r2, g2, cs, ws2, fc, yes, fits, rd, eq))(En0.goes.eq(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, p, ys, vs, m2, r2, g2, cs, ws2, fc, yes, fits, rd, eq))(+h => k => En0.goes.pass(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, p, ys, vs, m2, r2, g2, cs, ws2, fc, yes, fits, rd, eq, h, k))
    case Lc.End.full{+m2, +r2, +g2} _ Inl{+eq}:
      full(Lm.St(m2, r2, Fa.Eng(far, g2), us))(En0.leg.eq(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, p, fc, yes, fits, Leg.done(Nt.Status.memory(), Lm.St(m2, r2, Fa.Eng(far, g2), us)), eq))
    case +e0 _ Inr{Tuple{+more, +lt}}:
      few(En0.leg.eq(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, p, fc, yes, fits, Nt.Res.more{}, more))(En0.steps.few(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, side, p, lt))

def ask.col(+own9: Gv9.Wide, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: Me0.Words(), +side: He0.Side(Gv9.low(own9), y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Me0.Given(y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, -G: Data, +p: Nat, +ds: Me0.Blks(), +ys: Gc.Tree, +vs: Gc.Tree, +fl: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +rx: A.Rep(ds, xs, ys), +rz: A.Rep(ds, zs, vs), +sx: Lc.Sees.all(ys, m, new, old, ks, ws), +sz: He.Seen(ks, w, x, m, new, old, vs), +yes: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, col: Ls0.Collected(own9, far, y, q, Gc.Lim.none{}, ks, us, fs, w, x, m, r, g, ws, ys, vs, 1n+a, f, ds), few: ({Gv9.Ins.run(own9, 2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.more{} : Nt.Res} -> Gc.Lt(2n+p, Nat.add(3n, Gc.Steps(max))) -> G), full: (@+s: Nt.State -> {Gv9.Ins.run(own9, 2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res} -> G), go: Goes(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, fs, ws, f, 2n+p, 1n+a, B.Head.ins(a, f, n0, c0), c0, G)) -> G:
  match col:
    case Tuple{+e, Tuple{+fin, runs}}:
      +ey = {Me0.ys.count(m, new, old, ks, ws, ys, n0, len, sx) : {Gc.Tree.count(ys) == n0 : Nat}}
      after(own9, e, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, G, p, ds, ys, vs, fl, rx, rz, sx, sz, ey, En0.collector(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found), yes, En0.ask.fits(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, Me0.given.fine(y, fs, x, xs, zs, given), side, 1n+a, small), fin, En0.runs.at(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, p, ys, ey, Ls.End.res(far, e, us, p, f), runs(p)), few, full, go)

def ask.two(+own9: Gv9.Wide, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: Me0.Words(), +side: He0.Side(Gv9.low(own9), y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Me0.Given(y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, -G: Data, +p: Nat, ro: Me0.Roots(ks, w, x, m, new, old, max, zs, xs, ws), +yes: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, few: ({Gv9.Ins.run(own9, 2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.more{} : Nt.Res} -> Gc.Lt(2n+p, Nat.add(3n, Gc.Steps(max))) -> G), full: (@+s: Nt.State -> {Gv9.Ins.run(own9, 2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res} -> G), go: Goes(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, fs, ws, f, 2n+p, 1n+a, B.Head.ins(a, f, n0, c0), c0, G), +sk9: Gv9.Side(own9, ks, g, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))) -> G:
  match ro:
    case Tuple{+ds, Tuple{+fl, Tuple{Tuple{+ys, Tuple{+rx, +sx}}, Tuple{+vs, Tuple{+rz, +sz}}}}}:
      ask.col(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, G, p, ds, ys, vs, fl, rx, rz, sx, sz, yes, En0.collect(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, ds, ys, vs, fl, rx, rz, sx, sz, sk9), few, full, go)

def ask.at(+own9: Gv9.Wide, n: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: Me0.Words(), +side: He0.Side(Gv9.low(own9), y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Me0.Given(y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, -G: Data, +yes: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, few: ({Gv9.Ins.run(own9, n, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.more{} : Nt.Res} -> Gc.Lt(n, Nat.add(3n, Gc.Steps(max))) -> G), full: (@+s: Nt.State -> {Gv9.Ins.run(own9, n, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res} -> G), go: Goes(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, fs, ws, f, n, 1n+a, B.Head.ins(a, f, n0, c0), c0, G), +sk9: Gv9.Side(own9, ks, g, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))) -> G:
  match n few full go:
    case 0n few0 _ _:
      few0(Sr0.run.if(own9, 0n, True{}, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n0)}, Sl.Exp.locs(n0, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])}, c0, ws, Lm.St(m, r, Fa.Eng(far, g), us), fs, Rx0.room.test(own9, m, r, Fa.Eng(far, g), us, a, ws, True{}, En0.ask.fits(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, Me0.given.fine(y, fs, x, xs, zs, given), side, 1n+a, small), yes)))({==})
    case 1n few0 _ _:
      few0(En0.ask.one(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, yes, En0.roots(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, ws, side, holds), sk9))({==})
    case 2n+(+p) few0 full0 go0:
      ask.two(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, G, p, En0.roots(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, ws, side, holds), yes, few0, full0, go0, sk9)

def ask.if(+own9: Gv9.Wide, b: Bool, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: Me0.Words(), +side: He0.Side(Gv9.low(own9), y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Me0.Given(y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, -G: Data, +n: Nat, +e: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == b : Bool}, few: ({Gv9.Ins.run(own9, n, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.more{} : Nt.Res} -> Gc.Lt(n, Nat.add(3n, Gc.Steps(max))) -> G), full: (@+s: Nt.State -> {Gv9.Ins.run(own9, n, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res} -> G), go: Goes(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, fs, ws, f, n, 1n+a, B.Head.ins(a, f, n0, c0), c0, G), +sk9: Gv9.Side(own9, ks, g, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))) -> G:
  match b:
    case True{}:
      ask.at(own9, n, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, G, e, few, full, go, sk9)
    case False{}:
      +room = {Ge.room.of(r, 1n+a, K.lt.not(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r)), e)) : Gc.Regs.room(r, 1n+a)}
      +fits = {En0.ask.fits(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, Me0.given.fine(y, fs, x, xs, zs, given), side, 1n+a, small) : {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}}
      go(n)(Gc.Tree.count(zs))(Ss.Here{m, r, g, new, old})(ws)(En0.now(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, ws, 1n+a, n, side, holds, Equal.trans(Nat, Nv.Wds.length(ws), n0, Gc.Tree.count(xs), len, Equal.sym(Nat, Gc.Tree.count(xs), n0, en)), room))((%Equal.sym(Bool, Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))), False{}, e) : Starts(_, own9, us, far, m, r, g, new, old, fs, f, ws, n, B.Head.ins(a, f, n0, c0), n, Ss.Here{m, r, g, new, old}, ws); ({==}, ({==}, {==}))))(En0.has.run(own9, m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, fits, room, n))(+h => k => En0.has.pass(own9, m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, fits, room, n, h, k))

def enter(+own9: Gv9.Wide, m0: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +c0: Nt.Ins, +ws: Me0.Words(), +side: He0.Side(Gv9.low(own9), y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Me0.Given(y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat},
  +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(m0, f, n0, c0)} : Maybe<&2, Nt.Fun>}, -G: Data, +n: Nat, few: ({Gv9.Ins.run(own9, n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.more{} : Nt.Res} -> Gc.Lt(n, Nat.add(3n, Gc.Steps(max))) -> G), full: (@+s: Nt.State -> {Gv9.Ins.run(own9, n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res} -> G),
  go: Goes(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, fs, ws, f, n, m0, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), c0, G), +sk9: Gv9.Side(own9, ks, g, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))) -> G:
  match m0 small found few full go:
    case 0n _ _ _ _ go0:
      go0(n)(Gc.Tree.count(zs))(Ss.Here{m, r, g, new, old})(ws)(En0.now(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, ws, 0n, n, side, holds, Equal.trans(Nat, Nv.Wds.length(ws), n0, Gc.Tree.count(xs), len, Equal.sym(Nat, Gc.Tree.count(xs), n0, en)), En0.side.room(own9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, side)))(({==}, ({==}, {==})))({==})(+h => k => k)
    case 1n+(+a) +small0 +found0 few0 full0 go0:
      ask.if(own9, Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))), y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small0, found0, G, n, {==}, few0, full0, go0, sk9)
