# The way of a lane from a call, when it leaves the watched words
# ===============================================================
#
# LEMMA by.call: as `road` of ./lanes_road_law.bend, with the rule of ./lanes_kept_behind.bend, which allows no watched word, for a call that does not go to the collector. Made from that file.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../Model/shared/memory.bend as Mm
import ./lanes_ways.bend as Wy
import ./lane_named.bend as Nm
import ./lane_next.bend as Nx
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_kept_next.bend as Kn
import ./lanes_turns.bend as Tu
import ./lanes_there.bend as Te
import ./lanes_says.bend as Sy
import ./lanes_track.bend as Tr
import ./lanes_quits.bend as Qt
import ./lanes_meets.bend as Mt
import ./lanes_road.bend as Rl
import ./lanes_road_law.bend as Rw
import ./lanes_kept_behind.bend as Kb

# PREMISE: Done.law of ./lanes_road_law.bend with the rule of ./lanes_kept_behind.bend. Rt.done and Rt.output go to no collector, so they touch no watched word
def Done.behind.law() -> Type:
  @+n9: Nat -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+b: Fl.Val -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go ->
    @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() -> Nm.Fix.fine(x) -> Bl.Fix.lanes(x) -> Bl.Where.fine(p, zs) -> {Ss.Call.is_good(Ss.Call.done{b}) == True{} : Bool} -> {Sy.Shut(ps, Kb.Rule(n9, x, p)) == True{} : Bool} ->
      Tu.Given(g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh) -> Rl.End(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as)

# the registers are those of the space, whatever the engine answers
def roomy(+x: Ss.Fix, s: S.Space, +m: Bl.Words(), e: Hp.Eng, +oks: List<&2, Bool>, +c: Ss.Call, h: Kb.Roomy(x, Bl.Space.here(s, m, Tu.Eng.with(e, Nil{})), c)) -> Kb.Roomy(x, Bl.Space.here(s, m, Tu.Eng.with(e, oks)), c):
  match s e h:
    case S.Space{_, _, _, _, _, S.Lay{_, _}} Hp.Eng{_, _, _} h:
      h

def wrong.road(+n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, w: {Ss.Call.step(N.Prog.blocks(g), c) == Fl.Step.wrong{} : Fl.Step}) -> Rl.Road(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  Inl{Rl.wrong.at(x, N.Prog.blocks(g), Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, bl, w)}

def whole.road(+n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +wi: Bl.Where.is(l, N.Prog.layout(g), cs, s, p), +bs: Tr.Acts(), +d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), a: Gc.And(Sy.Along(as, bs), {Tr.Ends.turn(bs) == True{} : Bool}), t: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), cl: Tu.Clear(bs, Some{Mt.Pose.call(d)}, g, z, v), wy: Rl.Ways(g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, bs), sy: Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, Kb.Rule(n9, x, p), ps, N.Prog.two(g), z, v),
  h: Gc.Alt({Ss.Call.step(N.Prog.blocks(g), c) == Fl.Step.wrong{} : Fl.Step}, Gc.Alt(Mt.Next(1n, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, cs, d, z2, u, hs), Mt.Returned(bs, g, z, v)))) -> Rl.Road(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Inl{w}:
      wrong.road(n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, bl, w)
    case Inr{h}:
      Inr{Inl{(bs, (d, (z2, (u, (hs, (a, (t, (cl, ((h, wy), sy)))))))))}}

def arrives.road(+n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +wi: Bl.Where.is(l, N.Prog.layout(g), cs, s, p), +d: Ss.Call, +j: Nat, +o2: Ss.Go, +vs: Bl.Words(), +k: Ss.Here, +i: Nat, ho: Mt.Hop(N.Prog.blocks(g), c, d), ke: Bl.Kept(p, c, zs, i), cm: Rw.Cells.kept(p, Rw.Now(s, cs, e, oks), i, c, ws, d, vs, k), ca: Bl.Calls.at(x, p, Rw.Now(s, cs, e, oks), zs, d, j, o2, vs, k, i, n, o, ws), h: Tu.Arrives(True{}, True{}, Kb.Rule(n9, x, p), ps, g, x, l, z, v, cs, s, p, zs, i, c, o, as, d, vs, k)) -> Rl.Road(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Tuple{+bs, Tuple{+z2, Tuple{+u, Tuple{+m, Tuple{+s2, Tuple{+w2, Tuple{+hs, Tuple{al, Tuple{Tuple{_, Tuple{lt, fr}}, Tuple{t, Tuple{Tuple{Tuple{cl, Tuple{Tuple{wa, ew}, li}}, Tuple{Tuple{ek, wh}, Tuple{ph, Tuple{en, ft}}}}, Tuple{Tuple{Tuple{fo, +wo}, Tuple{Tuple{_, cr}, sy}}, st}}}}}}}}}}}}:
      whole.road(n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, fi, la, wf, bl, wi, bs, Mt.Pose{d, w2, m, s2, zs}, z2, u, hs, (al, lt), t, cr, (p, (i, (o, wo))), sy, Rw.next.road(n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, fi, la, wf, bl, wi, d, j, o2, vs, k, i, ho, ke, cm, ca, bs, z2, u, m, s2, w2, hs, fr, cl, wa, ew, li, ek, wh, ph, en, ft, fo, st, wo))

def ends.road(+n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +en: {n == Rw.Steps(x) : Nat}, +as: Tr.Acts(), +oks: List<&2, Bool>, +r: Maybe<&2, Nt.Res>, wy: Rl.Why(l, x, c, r), h: Tu.Ends(True{}, True{}, Kb.Rule(n9, x, p), ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, r)) -> Rl.Road(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Tuple{+bs, Tuple{+z2, Tuple{+u, Tuple{_, Tuple{+hs, Tuple{Tuple{al, Tuple{le, bh}}, Tuple{t, Tuple{q, Tuple{_, Tuple{Tuple{Tuple{Tuple{_, cr}, Tuple{+i, wh}}, sy}, _}}}}}}}}}}:
      Inr{Inr{(bs, (z2, (u, (hs, (r, ((al, ((%en : Gc.Le(Wy.Turns(bs), Wy.Bound(x, _)); le), bh)), (t, (q, ((cr, ((p, (i, (o, wh))), wy)), sy)))))))))}}

def both.ends(+n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +en: {n == Rw.Steps(x) : Nat}, +as: Tr.Acts(), +oks: List<&2, Bool>, +r: Nt.Res, wy: Rl.Why(l, x, c, Some{r}), +l1: Gc.Lt(0n, l), h: Gc.Alt(Tu.Ends(True{}, True{}, Kb.Rule(n9, x, p), ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, Some{r}), Tu.Ends(True{}, True{}, Kb.Rule(n9, x, p), ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, None{}))) -> Rl.Road(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Inl{h}:
      ends.road(n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, Some{r}, wy, h)
    case Inr{h}:
      ends.road(n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, None{}, l1, h)

def both.calls(+n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +en: {n == Rw.Steps(x) : Nat}, +as: Tr.Acts(), +oks: List<&2, Bool>, +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +wi: Bl.Where.is(l, N.Prog.layout(g), cs, s, p), +d: Ss.Call, +j: Nat, +o2: Ss.Go, +vs: Bl.Words(), +k: Ss.Here, +i: Nat, ho: Mt.Hop(N.Prog.blocks(g), c, d), ke: Bl.Kept(p, c, zs, i), cm: Rw.Cells.kept(p, Rw.Now(s, cs, e, oks), i, c, ws, d, vs, k), ca: Bl.Calls.at(x, p, Rw.Now(s, cs, e, oks), zs, d, j, o2, vs, k, i, n, o, ws), +l1: Gc.Lt(0n, l), h: Gc.Alt(Tu.Arrives(True{}, True{}, Kb.Rule(n9, x, p), ps, g, x, l, z, v, cs, s, p, zs, i, c, o, as, d, vs, k), Tu.Ends(True{}, True{}, Kb.Rule(n9, x, p), ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, None{}))) -> Rl.Road(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Inl{h}:
      arrives.road(n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, fi, la, wf, bl, wi, d, j, o2, vs, k, i, ho, ke, cm, ca, h)
    case Inr{h}:
      ends.road(n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, None{}, l1, h)

def marked(+n9: Nat, x: Ss.Fix, p: Bl.Where) -> Tu.Marked(Kb.Rule(n9, x, p)):
  match x p:
    case Ss.Fix{_, _, _, _, _} Bl.Where{_, _, _, _, _, _}:
      {==}

def calls.any(+n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +en: {n == Rw.Steps(x) : Nat}, +as: Tr.Acts(), +oks: List<&2, Bool>, +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +wi: Bl.Where.is(l, N.Prog.layout(g), cs, s, p), +sh: {Sy.Shut(ps, Kb.Rule(n9, x, p)) == True{} : Bool}, near: Tu.Nexts.near(Kb.Rule(n9, x, p), ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks), help: Tu.Helper.calls(Kb.Rule(n9, x, p), ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks), +d: Ss.Call, +j: Nat, +lt: Gc.Lt(j, n), ho: Mt.Hop(N.Prog.blocks(g), c, d), +o2: Ss.Go, +vs: Bl.Words(), +k: Ss.Here, +i: Nat, ke: Bl.Kept(p, c, zs, i), cm: Rw.Cells.kept(p, Rw.Now(s, cs, e, oks), i, c, ws, d, vs, k),
  nc: Bl.Next.call(x, p, Rw.Now(s, cs, e, oks), n, o, ws, c, d, j, o2, vs, k), +ca: Bl.Calls.at(x, p, Rw.Now(s, cs, e, oks), zs, d, j, o2, vs, k, i, n, o, ws), gk: Kr.Goes.kept(Kb.Rule(n9, x, p), x, p, Rw.Now(s, cs, e, oks), n, o, ws, j, o2, vs, k), nr: Tu.Near.call(x, p, Rw.Now(s, cs, e, oks), n, o, ws, j, o2, vs, k), h: Gc.Alt({l == 0n : Nat}, Gc.Lt(0n, l))) -> Rl.Road(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Inl{+e0}:
      arrives.road(n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, fi, la, wf, bl, wi, d, j, o2, vs, k, i, ho, ke, cm, ca, near(d)(j)(o2)(vs)(k)(i)(lt)(ca)(nc)(nr)(gk)(%Equal.sym(Nat, l, 0n, e0) : Bl.Same.arrays(_, Bl.Space.here(s, S.Cells.mem(cs), e), k); Rw.arrays.zero(Bl.Space.here(s, S.Cells.mem(cs), e), k)))
    case Inr{+l1}:
      both.calls(n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, fi, la, wf, bl, wi, d, j, o2, vs, k, i, ho, ke, cm, ca, l1, help(d)(j)(o2)(vs)(k)(i)(l1)(lt)(ca)(nc)(nr)(gk))

def quits.any(+n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +en: {n == Rw.Steps(x) : Nat}, +as: Tr.Acts(), +oks: List<&2, Bool>, +sh: {Sy.Shut(ps, Kb.Rule(n9, x, p)) == True{} : Bool}, near: Tu.Quits.near(Kb.Rule(n9, x, p), ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks), help: Tu.Helper.ends(Kb.Rule(n9, x, p), ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks), +r: Nt.Res, +er: {r == Rw.Run.of(x, p, Rw.Now(s, cs, e, oks), n, o, ws) : Nt.Res}, +ie: Qt.Is.end(r, 0n), wy: Rl.Why(l, x, c, Some{r}), ne: Bl.Next.end(x, p, Rw.Now(s, cs, e, oks), n, o, ws, r), ke: Kr.Ends.kept(Kb.Rule(n9, x, p), x, p, Rw.Now(s, cs, e, oks), n, o, ws, r), nr: Tu.Near.end(x, p, Rw.Now(s, cs, e, oks), n, o, ws, r), h: Gc.Alt({l == 0n : Nat}, Gc.Lt(0n, l))) -> Rl.Road(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Inl{+e0}:
      ends.road(n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, Some{r}, wy, near(r)(er)(ne)(nr)(ke)(%Equal.sym(Nat, l, 0n, e0) : Qt.Is.end(r, _); ie)(%Equal.sym(Nat, l, 0n, e0) : Qt.End.arrays(_, S.Cells.mem(cs), r); Rw.arrays.first(S.Cells.mem(cs), r)))
    case Inr{+l1}:
      both.ends(n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, r, wy, l1, help(r)(l1)(er)(ne)(nr)(ke)(ie))

def has.not(+n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +f: Nt.Fn, +ef: {f == Ss.Call.fn(c) : Nt.Fn}, +no: {Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == None{} : Maybe<&2, Nt.Ins>}, h: Gc.Alt({Ss.Call.step(Ss.Fix.bs(x), c) == Fl.Step.wrong{} : Fl.Step}, Nx.Has(Bl.Lane.fs(x), Ss.Call.fn(c), ws))) -> Rl.Road(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Inl{w}:
      Inl{(0n, (Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, ({==}, (Inl{{==}}, Inl{w}))))}
    case Inr{Tuple{+b, +y}}:
      K.none.some(Nt.Ins, Rl.Road(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as), b, {Equal.trans(Maybe<&2, Nt.Ins>, None{}, Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)), Some{b}, Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)), None{}, no),
        (%Equal.sym(Nt.Fn, f, Ss.Call.fn(c), ef) : {Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), _), List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>}; y)) : {None{} == Some{b} : Maybe<&2, Nt.Ins>}})

def last.any(+n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +en: {n == Rw.Steps(x) : Nat}, +as: Tr.Acts(), +oks: List<&2, Bool>, +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +wi: Bl.Where.is(l, N.Prog.layout(g), cs, s, p), +sh: {Sy.Shut(ps, Kb.Rule(n9, x, p)) == True{} : Bool}, +gd: {Ss.Call.is_good(c) == True{} : Bool}, +th: S.There(N.Prog.blocks(g), c), +al: Bl.Lane.all(p, Rw.Now(s, cs, e, oks), Ss.Call.trees(c), ws), +nm: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, near: Tu.Quits.near(Kb.Rule(n9, x, p), ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks), help: Tu.Helper.ends(Kb.Rule(n9, x, p), ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks), +r: Nt.Res, +er: {r == Rw.Run.of(x, p, Rw.Now(s, cs, e, oks), n, o, ws) : Nt.Res}, +ie: Qt.Is.end(r, 0n), wy: Rl.Why(l, x, c, Some{r}), h: Kn.Ends.last(Kb.Rule(n9, x, p), x, p, Rw.Now(s, cs, e, oks), n, o, ws, r)) -> Rl.Road(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Inl{Tuple{ne, Tuple{ke, nr}}}:
      quits.any(n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, sh, near, help, r, er, ie, wy, ne, ke, nr, Rw.zero.or(l))
    case Inr{Tuple{+f, Tuple{+nf, +no}}}:
      has.not(n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, bl, f, Rw.named.same(f, Ss.Call.fn(c), o, nf, nm), no, Te.code(x, p, Rw.Now(s, cs, e, oks), c, ws, fi, la, gd, al, (%bl : S.There(_, c); th)))

def next.any(+n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +en: {n == Rw.Steps(x) : Nat}, +as: Tr.Acts(), +oks: List<&2, Bool>, +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +wi: Bl.Where.is(l, N.Prog.layout(g), cs, s, p), +sh: {Sy.Shut(ps, Kb.Rule(n9, x, p)) == True{} : Bool}, near: Tu.Nexts.near(Kb.Rule(n9, x, p), ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks), help: Tu.Helper.calls(Kb.Rule(n9, x, p), ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks), +d: Ss.Call, +j: Nat, fu: Rd.Fuel(n, 3n, j), ho: Mt.Hop(N.Prog.blocks(g), c, d), nw: Rw.News(x, p, Rw.Now(s, cs, e, oks), zs, c, n, o, ws), h: Kn.Is.next(Kb.Rule(n9, x, p), x, p, Rw.Now(s, cs, e, oks), zs, c, d, j, n, o, ws)) -> Rl.Road(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match fu h:
    case Tuple{+lt, _} Tuple{+o2, Tuple{+vs, Tuple{+k, Tuple{+i, Tuple{Tuple{+ke, Tuple{cm, +nc}}, Tuple{+ca, Tuple{gk, nr}}}}}}}:
      calls.any(n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, fi, la, wf, bl, wi, sh, near, help, d, j, lt, ho, o2, vs, k, i, ke, (cm, nw(d)(j)(o2)(vs)(k)(i)(ke)(nc)), nc, ca, gk, nr, Rw.zero.or(l))

def split(+n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +en: {n == Rw.Steps(x) : Nat}, +as: Tr.Acts(), +oks: List<&2, Bool>, +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +wi: Bl.Where.is(l, N.Prog.layout(g), cs, s, p), +sh: {Sy.Shut(ps, Kb.Rule(n9, x, p)) == True{} : Bool}, +gd: {Ss.Call.is_good(c) == True{} : Bool}, +th: S.There(N.Prog.blocks(g), c), +al: Bl.Lane.all(p, Rw.Now(s, cs, e, oks), Ss.Call.trees(c), ws), +nm: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, near: Tu.Nexts.near(Kb.Rule(n9, x, p), ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks), help: Tu.Helper.calls(Kb.Rule(n9, x, p), ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks), qnear: Tu.Quits.near(Kb.Rule(n9, x, p), ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks), qhelp: Tu.Helper.ends(Kb.Rule(n9, x, p), ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks),
  nw: Rw.News(x, p, Rw.Now(s, cs, e, oks), zs, c, n, o, ws), h: Kn.Goal(Kb.Rule(n9, x, p), x, p, Rw.Now(s, cs, e, oks), zs, c, ws, o, n, Rw.Run.of(x, p, Rw.Now(s, cs, e, oks), n, o, ws))) -> Rl.Road(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Inl{w}:
      Inl{(0n, (Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, ({==}, (Inl{{==}}, w))))}
    case Inr{Inl{Tuple{Tuple{+st, +r}, e9}}}:
      last.any(n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, fi, la, wf, bl, wi, sh, gd, th, al, nm, qnear, qhelp, Rw.Run.of(x, p, Rw.Now(s, cs, e, oks), n, o, ws), {==}, Rw.stuck.end(Rw.Run.of(x, p, Rw.Now(s, cs, e, oks), n, o, ws), r), Rw.why.of(l, x, c, Rw.Run.of(x, p, Rw.Now(s, cs, e, oks), n, o, ws), Inl{(st, r)}), e9)
    case Inr{Inr{Inl{Tuple{Tuple{+r, +li}, e9}}}}:
      last.any(n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, fi, la, wf, bl, wi, sh, gd, th, al, nm, qnear, qhelp, Rw.Run.of(x, p, Rw.Now(s, cs, e, oks), n, o, ws), {==}, Rw.memory.end(Rw.Run.of(x, p, Rw.Now(s, cs, e, oks), n, o, ws), r), Rw.why.of(l, x, c, Rw.Run.of(x, p, Rw.Now(s, cs, e, oks), n, o, ws), Inr{(r, li)}), e9)
    case Inr{Inr{Inr{Inl{Tuple{+i, Tuple{+u, Tuple{+d, Tuple{+j, Tuple{pa, Tuple{st, Tuple{Tuple{ei, ke}, Tuple{fu, nx}}}}}}}}}}}}:
      next.any(n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, fi, la, wf, bl, wi, sh, near, help, d, j, fu, (%Equal.sym(S.Blocks(), N.Prog.blocks(g), Ss.Fix.bs(x), bl) : Mt.Hop(_, c, d); Inl{(i, (u, ((pa, (st, ei)), ke)))}), nw, nx)
    case Inr{Inr{Inr{Inr{Tuple{+d, Tuple{+j, Tuple{st, Tuple{ov, Tuple{_, Tuple{fu, nx}}}}}}}}}}:
      next.any(n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, fi, la, wf, bl, wi, sh, near, help, d, j, fu, (%Equal.sym(S.Blocks(), N.Prog.blocks(g), Ss.Fix.bs(x), bl) : Mt.Hop(_, c, d); Inr{(st, ov)}), nw, nx)

def Turned(+n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts()) -> Type:
  Sigma<&2, &1, List<&2, Bool>, oks => Tu.Helper.calls(Kb.Rule(n9, x, p), ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks) & (Tu.Helper.ends(Kb.Rule(n9, x, p), ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks) & (Tu.Nexts.near(Kb.Rule(n9, x, p), ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks) & Tu.Quits.near(Kb.Rule(n9, x, p), ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks)))>

def turned(news: Rw.New.law(), +n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +wi: Bl.Where.is(l, N.Prog.layout(g), cs, s, p), +sh: {Sy.Shut(ps, Kb.Rule(n9, x, p)) == True{} : Bool}, +go: Ss.T(Rd.Call.goes(c)), +gd: {Ss.Call.is_good(c) == True{} : Bool}, +th: S.There(N.Prog.blocks(g), c), +ti: Bl.Lane.tight(x, p, Bl.Space.here(s, S.Cells.mem(cs), e), zs), +al: Bl.Lane.all(p, Bl.Space.here(s, S.Cells.mem(cs), e), Ss.Call.trees(c), ws),
  +nm: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +su: {Ss.Go.suits(o, c) == True{} : Bool}, +no: Kb.Roomy(x, Rw.Now(s, cs, e, Nil{}), c), h: Turned(n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, Rw.Steps(x), as)) -> Rl.Road(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Tuple{+oks, Tuple{help, Tuple{qhelp, Tuple{near, qnear}}}}:
      +a2 = {Rw.all.with(p, s, S.Cells.mem(cs), e, oks, Ss.Call.trees(c), ws, al) : Bl.Lane.all(p, Rw.Now(s, cs, e, oks), Ss.Call.trees(c), ws)}
      split(n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, Rw.Steps(x), {==}, as, oks, fi, la, wf, bl, wi, sh, gd, th, a2, nm, near, help, qnear, qhelp,
        news(x)(p)(Rw.Now(s, cs, e, oks))(zs)(c)(ws)(o)(Rw.Steps(x))(fi)(la)(wf)(go)(gd)(Rw.tight.with(x, p, s, S.Cells.mem(cs), e, oks, zs, la, ti))(a2)(nm)(su),
        Kb.next(n9, x, p, Rw.Now(s, cs, e, oks), zs, c, ws, o, Rw.Steps(x), Rw.Steps(x), fi, la, wf, go, gd, Rw.tight.with(x, p, s, S.Cells.mem(cs), e, oks, zs, la, ti), a2, nm, su, {==}, K.le.refl(Rw.Steps(x)), roomy(x, s, S.Cells.mem(cs), e, oks, c, no)))

def given.at(news: Rw.New.law(), turns: Tu.Turns.law(), +n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +sh: {Sy.Shut(ps, Kb.Rule(n9, x, p)) == True{} : Bool}, +go: Ss.T(Rd.Call.goes(c)), +gd: {Ss.Call.is_good(c) == True{} : Bool}, +no: Kb.Roomy(x, Rw.Now(s, cs, e, Nil{}), c), +gi: Tu.Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh)) -> Rl.Road(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  (((w, (+bl, (_, (+wi, (+ti, (+al, ((+nm, +su), _))))))), (((_, +th), _), _)), _) = gi
  turned(news, n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, fi, la, wf, bl, wi, sh, go, gd, th, ti, al, nm, su, no, turns(Kb.Rule(n9, x, p))(ps)(g)(x)(l)(c)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(Rw.Steps(x))(as)(zh)(vh)(hh)(fi)(la)(marked(n9, x, p))(sh)(gi))

def by.call(news: Rw.New.law(), turns: Tu.Turns.law(), done: Done.behind.law(), +n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +sh: {Sy.Shut(ps, Kb.Rule(n9, x, p)) == True{} : Bool}, +gd: {Ss.Call.is_good(c) == True{} : Bool}, +no: Kb.Roomy(x, Rw.Now(s, cs, e, Nil{}), c), +gi: Tu.Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh)) -> Rl.Road(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match c no gd gi:
    case Ss.Call.done{+b} +no +gd +gi:
      Inr{Inr{done(n9)(ps)(g)(x)(l)(b)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(as)(zh)(vh)(hh)(fi)(la)(wf)(gd)(sh)(gi)}}
    case Ss.Call.block{+f, +w0, +b, +fs} +no +gd +gi:
      given.at(news, turns, n9, ps, g, x, l, Ss.Call.block{f, w0, b, fs}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, fi, la, wf, sh, {==}, gd, no, gi)
    case Ss.Call.eval{+b, +fs} +no +gd +gi:
      given.at(news, turns, n9, ps, g, x, l, Ss.Call.eval{b, fs}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, fi, la, wf, sh, {==}, gd, no, gi)
    case Ss.Call.apply{+t, +a, +b, +fs} +no +gd +gi:
      given.at(news, turns, n9, ps, g, x, l, Ss.Call.apply{t, a, b, fs}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, fi, la, wf, sh, {==}, gd, no, gi)
    case Ss.Call.call{+t, +q, +a, +b, +fs} +no +gd +gi:
      given.at(news, turns, n9, ps, g, x, l, Ss.Call.call{t, q, a, b, fs}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, fi, la, wf, sh, {==}, gd, no, gi)
