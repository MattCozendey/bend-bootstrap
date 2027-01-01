# The pass and the save of a lane that works again
# ================================================
#
# A lane that left hears of its offer, and its own work is still needed (Again of ./lanes_left_ways.bend). LEMMA saved: its pass ends, and the save behind it ends, and what they leave. U: the memory of the state with the cells that the pass left
# (./lanes_ghost.bend: the same words); the save starts from it.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/leave_end_text.bend as Et
import ../../Machine/proofs/left_goes.bend as Lg
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_again_has.bend as Ah
import ./lanes_again_rds.bend as Ar
import ./lanes_back_cut.bend as Bc
import ./lanes_back_found.bend as Bf
import ./lanes_back_save.bend as Sb
import ./lanes_again_tops.bend as Tp
import ./lanes_back_words.bend as Bw
import ./lanes_ghost.bend as Gh
import ./lanes_gives_facts.bend as Gf
import ./lanes_heard.bend as He
import ./lanes_kept_same.bend as Ks
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as La
import ./lanes_left_again.bend as At
import ./lanes_left_case.bend as Ca
import ./lanes_left_facts.bend as Fa
import ./lanes_left_owned.bend as Lo
import ./lanes_left_reads.bend as Ld
import ./lanes_left_state.bend as Lt
import ./lanes_left_ways_join.bend as Lj
import ./lanes_left_which.bend as Lh
import ./lanes_main.bend as M
import ./lanes_noted_left.bend as Nd
import ./lanes_now.bend as N
import ./lanes_ready_moved.bend as Mv
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_rests_first.bend as F
import ./lanes_rests_regs.bend as Rr
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_waits_done.bend as Wd
import ./lanes_waits_open.bend as O
import ./lanes_waits_rds.bend as Rd
import ./lanes_waits_ready.bend as Wr
import ./lanes_waits_save.bend as Ws
import ./lanes_waits_top.bend as Wt

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Ms() -> Data:
  Maybe<&2, Me.St>

def U(+cs: Mm.Buffers, +d: Mm.Buffer) -> Mm.Buffers:
  Gh.At(cs, d)

# What comes out
# --------------

def Ended(+g: N.Prog, +k: Nat, +tn: U32, +b: Bool, +p: U32, +i: Nat, +v: Mm.Buffers, +cl: S.Cells, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +ys: Xs(), +c1: Mm.Buffers, +d: Mm.Buffer) -> Data:
  Gc.And(Gc.And({Me.Code.run(Pa.Pass(), Gr.U(1n+k), 0, 0, vs, bs) == Some{Me.St{ys, c1}} : Ms()}, Gc.And({Mm.Buffers.at(c1, 1) == Some{d} : Maybe<&2, Mm.Buffer>}, Bw.Ends(N.Prog.two(g), 1n+k, cs, c1, d))),
    Gc.And(Ah.Vars(k, N.Prog.two(g), tn, b, p, i, Rd.Results(N.Prog.two(g), i, v, v0, v1, v2, v3, v4, v5, v6, v7), v, vs, ys), Wr.Tolds(v, N.Prog.two(g), cs, b, Gr.U(1n+i), v0, v1, v2, v3, v4, v5, v6, v7)))

def Put(+g: N.Prog, +k: Nat, +i: Nat, +v: Mm.Buffers, +cl: S.Cells, +cs: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +ys: Xs(), +c1: Mm.Buffers, +d: Mm.Buffer, +w: Mm.Buffers) -> Data:
  Gc.And({La.Does(La.Left.code(), Gr.U(1n+k), Me.St{ys, c1}) == Some{Me.St{ys, w}} : Ms()}, Gc.And(Mv.Moved(N.Prog.two(g), 1n+k, Ar.Cut(N.Prog.two(g), i, v, v0, v1, v2, v3, v4, v5, v6, v7), U(cs, d), w), F.Keep(g, k, cl, U(cs, d), w)))

def Saved(+g: N.Prog, +k: Nat, +tn: U32, +b: Bool, +p: U32, +i: Nat, +v: Mm.Buffers, +cl: S.Cells, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Hp.Ex(U32, v0 => Hp.Ex(U32, v1 => Hp.Ex(U32, v2 => Hp.Ex(U32, v3 => Hp.Ex(U32, v4 => Hp.Ex(U32, v5 => Hp.Ex(U32, v6 => Hp.Ex(U32, v7 => Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, c1 => Hp.Ex(Mm.Buffer, d => Hp.Ex(Mm.Buffers, w =>
    Gc.And(Ended(g, k, tn, b, p, i, v, cl, vs, bs, cs, v0, v1, v2, v3, v4, v5, v6, v7, ys, c1, d), Put(g, k, i, v, cl, cs, v0, v1, v2, v3, v4, v5, v6, v7, ys, c1, d, w))))))))))))))

# What Top finds
# --------------

def num(z: S.Task) -> Nat:
  match z:
    case S.Task{+own, _, _, +es}:
      Nat.add(S.Own.count(own), 1n+List.length(&2, S.Entry, es))

def sum(+i: Nat, +own: Maybe<&2, S.Own>, +w: S.Own, +es: List<&2, S.Entry>, +e: {own == Some{w} : Maybe<&2, S.Own>}, +n: {i == 1n+List.length(&2, S.Entry, es) : Nat}) -> {Nat.add(S.Own.count(own), 1n+List.length(&2, S.Entry, es)) == 1n+i : Nat}:
  %Equal.sym(Maybe<&2, S.Own>, own, Some{w}, e) : {Nat.add(S.Own.count(_), 1n+List.length(&2, S.Entry, es)) == 1n+i : Nat}
  %n : {1n+_ == 1n+i : Nat}
  {==}

def moves(+two: Nat, +k: Nat, +j: Nat, +cs: Mm.Buffers, +u: Mm.Buffers, +v: Mm.Buffers, +uw: S.View.of(cs, 1n+k, two, u), +vw: S.View.of(cs, 1n+k, two, v), h: Tp.Tops(k, two, j, cs, u)) -> Tp.Tops(k, two, j, cs, v):
  match h:
    case Tuple{+sa, Tuple{+a, Tuple{+wa, Tuple{+ph, Tuple{+hs, +t}}}}}:
      (sa, (a, (wa, (ph, (Wd.ctl(two, 1n+k, 40n, sa, cs, u, v, {==}, uw, vw, hs), t)))))

def tops.of(+g: N.Prog, +bk: U32, +e: U32, +said: Re.Nats(), +cl: S.Cells, +cs: Mm.Buffers, +k: Nat, +i: Nat, +v: Mm.Buffers, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: List<&2, S.Entry>, +sm: Sw.Small(N.Prog.two(g)), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +h8: Gc.Le(1n+i, 8n), +re: N.Cells.real(N.Prog.layout(g), cs, cl), +wh: M.Whole(cs, 1), +ej: {Nat.add(S.Own.count(own), 1n+List.length(&2, S.Entry, es)) == 1n+i : Nat}, h: N.Task.leaves(g, bk, e, said, cl, cs, Lj.Task(own, k, id, o, r, fs, es))) -> Tp.Tops(k, N.Prog.two(g), i, cs, v):
  match h:
    case Tuple{_, Tuple{_, Tuple{+u, Tuple{+uw, Tuple{_, Tuple{_, Tuple{+s, Tuple{+hs, +ll}}}}}}}}:
      moves(N.Prog.two(g), k, i, cs, u, v, uw, vw, Tp.tops(g, own, es, r, fs, id, cl, k, i, s, cs, u, sm, uw, h8, re, wh, hs, Lt.regs(g, 1n+k, own, es, r, fs, id, cl, s, u, ll), ej, ll))

def tops.in(+g: N.Prog, +e: U32, +said: Re.Nats(), +cl: S.Cells, +cs: Mm.Buffers, +k: Nat, +i: Nat, +v: Mm.Buffers, +z: S.Task, +sm: Sw.Small(N.Prog.two(g)), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +h8: Gc.Le(1n+i, 8n), +re: N.Cells.real(N.Prog.layout(g), cs, cl), +wh: M.Whole(cs, 1), +ej: {num(z) == 1n+i : Nat}, h: Lh.Leaving(z, g, e, said, cl, cs, 1n+k)) -> Tp.Tops(k, N.Prog.two(g), i, cs, v):
  match h:
    case Tuple{+b, Tuple{+own, Tuple{+id, Tuple{+o, Tuple{+r, Tuple{+fs, Tuple{+es, Tuple{+ez, +lv}}}}}}}}:
      tops.of(g, Me.Bit(b), e, said, cl, cs, k, i, v, own, id, o, r, fs, es, sm, vw, h8, re, wh, (%ez : {num(_) == 1n+i : Nat}; ej), lv)

def mine.has(+k: Nat) -> {S.Nats.has([1n+k], 1n+k) == True{} : Bool}:
  %Equal.sym(Bool, Bool.or(Nat.is_eq(1n+k, 1n+k), False{}), Nat.is_eq(1n+k, 1n+k), K.or.f(Nat.is_eq(1n+k, 1n+k))) : {_ == True{} : Bool}
  K.eq.refl(1n+k)

def tops.at(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +own: Maybe<&2, S.Own>, +o: S.Offer, +r: Nc.Beside, +fr: S.Frames(), +es: List<&2, S.Entry>, +ia: N.Task.in(Ca.Ts(b, a), Lj.Task(own, k, id, o, r, fr, es)), +ie: {i == 1n+List.length(&2, S.Entry, es) : Nat}, pr: Ca.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id), mi: Lt.Mine(g, own, 1n+k, id, cl, v)) -> Tp.Tops(k, N.Prog.two(g), i, cs, v):
  match pr ba mi:
    case Tuple{_, Tuple{_, Tuple{Tuple{+sm, Tuple{Tuple{+wh, _}, Tuple{+sy, _}}}, +mo}}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+vw, Tuple{Tuple{Tuple{+h8, _}, _}, Tuple{+re, _}}}}}}} Tuple{+i1, Tuple{+o1, Tuple{+f1, Tuple{_, Tuple{+eo, _}}}}}:
      +z = {Lj.Task(own, k, id, o, r, fr, es) : S.Task}
      tops.in(g, e, S.Said.ids(N.All.said(a)), cl, cs, k, i, v, z, sm, vw, h8, re, wh, sum(i, own, S.Own{i1, o1, f1}, es, eo, ie),
        Lh.task(Ca.Ix(b, j), g, q, s, c, e, wd, 1n+k, S.Said.ids(N.All.said(a)), cl, cs, 1n+k, sm, sy, z, mine.has(k), Gf.at(Ca.Ts(b, a), z, Ca.Ix(b, j), O.T(g, q, s, c, e, wd), 1n+k, S.Said.ids(N.All.said(a)), cl, cs, Wt.tasks(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, mo), ia)))

# The pass
# --------

def enough(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, h: Fa.Decided(k, two, tn, b, vs, bs)) -> Le.Enough(vs):
  match h:
    case Tuple{Tuple{+en, _}, _}:
      en

def small(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, h: Fa.Decided(k, two, tn, b, vs, bs)) -> Se.Small(1n+k):
  match h:
    case Tuple{Tuple{_, Tuple{+sl, _}}, _}:
      sl

def small2(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, h: Fa.Decided(k, two, tn, b, vs, bs)) -> Sw.Small(two):
  match h:
    case Tuple{Tuple{_, Tuple{_, +sm}}, _}:
      sm

def keeps.none(+k: Nat, +sl: Se.Small(1n+k)) -> {0 == To.Keeps(Gr.U(1n+k), G.Mode.none()) : U32}:
  %Equal.sym(U32, U32.or(Gr.U(1n+k), 0), Gr.U(1n+k), He.or.zero(Gr.U(1n+k))) : {0 == Me.Pick(_, 0, 24) : U32}
  %Equal.sym(Bool, U32.is_eq(Gr.U(1n+k), 0), False{}, Ld.not.first(k, sl)) : {0 == Bool.pick(U32, Bool.not(_), 0, 24) : U32}
  {==}

def pages(+cs: Mm.Buffers, h: Hp.Ex(Nat, q => Nd.Sized(cs, q))) -> Hp.Ex(U32, n => {W.Size(cs, 1) == Some{n} : Mu()}):
  match h:
    case Tuple{+q, Tuple{+e, _}}:
      (U32.mul(U32.from_nat(q), 16384), e)

# the record has a result, or never will, and its own work is still needed
def Hears(+two: Nat, +id: Nat, +b: Bool, +cs: Mm.Buffers, +v: Mm.Buffers, +cl: S.Cells) -> Data:
  Hp.Ex(Bool, lf => Hp.Ex(U32, t => Hp.Ex(U32, y => Hp.Ex(Et.Heard, hd => Hp.Ex(U32, x => Hp.Ex(Nat, own => Gc.And(Lo.Record(cs, id, b, Et.Heard.word(hd), y, lf, t),
    Gc.And(Gc.And(S.Link.is(v, two, 102, S.Bytes(own)), Gc.And(S.Note.is(cs, own, U32.add(9, Me.Bit(b)), x), Gc.And(Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()), {Nat.is_eq(own, id) == False{} : Bool}))), Gc.And(Lg.Now(hd), {U32.is_ne(x, 0) == False{} : Bool})))))))))

def pass.reads(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +lf: Bool, +t: U32, +y: U32, +hd: Et.Heard, +x: U32, +own: Nat, +sa: U32, +a1: Nat, +wa: A.Val, +ph: A.Val, +hs: {Me.Read(v, 0, 40) == Some{sa} : Mu()}, +t1: Ld.Top(k, N.Prog.two(g), i, cs, sa, At.Tops{a1, U32.from_nat(1n+i), 0, wa, ph}), +rc: Lo.Record(cs, id, Bool.not(c), Et.Heard.word(hd), y, lf, t), +ho: S.Link.is(v, N.Prog.two(g), 102, S.Bytes(own)), +hx: S.Note.is(cs, own, U32.add(9, Me.Bit(Bool.not(c))), x), +so: Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()), +ne: {Nat.is_eq(own, id) == False{} : Bool}, +nw: Lg.Now(hd), +nx: {U32.is_ne(x, 0) == False{} : Bool}, ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id)) -> Bf.Some.found(k, N.Prog.two(g), tn, Bool.not(c), p, i, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, At.Tops{a1, U32.from_nat(1n+i), 0, wa, ph}, vs, cs):
  match ba:
    case Tuple{+ks, Tuple{+dc, Tuple{+fs, Tuple{+bo, +st}}}}:
      Bf.reads(k, N.Prog.two(g), tn, Bool.not(c), p, f, w, i, id, bw, e, xs, sa, lf, t, y, vs, bs, cs, v, N.Prog.layout(g), cl, ks, dc, fs, bo, hs, st, hd, x, own, rc, ho, hx, so, ne, nw, nx, At.Tops{a1, U32.from_nat(1n+i), 0, wa, ph}, t1)

def pass(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +tw: Sv.Twin(cs, bs), +wh: M.Whole(cs, 1), +bb: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id), ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id), tp: Tp.Tops(k, N.Prog.two(g), i, cs, v), h: Hears(N.Prog.two(g), id, Bool.not(c), cs, v, cl)) -> Bf.Some.passes(k, N.Prog.two(g), tn, Bool.not(c), p, i, v, vs, bs, cs):
  match ba tp h:
    case Tuple{+ks, Tuple{+dc, _}} Tuple{+sa, Tuple{+a1, Tuple{+wa, Tuple{+ph, Tuple{+hs, +t1}}}}} Tuple{+lf, Tuple{+t, Tuple{+y, Tuple{+hd, Tuple{+x, Tuple{+own, Tuple{+rc, Tuple{Tuple{+ho, Tuple{+hx, Tuple{+so, +ne}}}, Tuple{+nw, +nx}}}}}}}}}:
      Bf.found.ends(k, N.Prog.two(g), tn, Bool.not(c), p, i, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, At.Tops{a1, U32.from_nat(1n+i), 0, wa, ph}, vs, bs, cs, tw, ks, pages(cs, Nd.pages(cs, wh)), Wd.vars(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, kn), ({==}, keeps.none(k, small(k, N.Prog.two(g), tn, Bool.not(c), vs, bs, dc))),
        pass.reads(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, lf, t, y, hd, x, own, sa, a1, wa, ph, hs, t1, rc, ho, hx, so, ne, nw, nx, bb))

# The save
# --------

# the first buffer is the same
def ctl(+v: Mm.Buffers, +d: Mm.Buffer, +j: U32, +x: U32, h: {Me.Read(v, 0, j) == Some{x} : Mu()}) -> {Me.Read(U(v, d), 0, j) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(U(v, d), 0, j), Me.Read(v, 0, j), Some{x}, Gh.same(v, U(v, d), 0, j, Gh.zero(v, d)), h)

def has.at(+two: Nat, +ys: Xs(), +v: Mm.Buffers, +d: Mm.Buffer, h: Sv.Has(two, ys, v)) -> Sv.Has(two, ys, U(v, d)):
  match h:
    case Tuple{Tuple{+a, Tuple{+b, Tuple{+c, +e}}}, Tuple{+x0, Tuple{+x1, Tuple{+x2, Tuple{+x3, +x4}}}}}:
      ((ctl(v, d, U32.add(Gr.U(Sl.Slice.links(two)), 44), T.D(ys, G.Fc()), a), (ctl(v, d, U32.add(Gr.U(Sl.Slice.links(two)), 21), T.D(ys, G.Join()), b), (ctl(v, d, U32.add(Gr.U(Sl.Slice.links(two)), 20), T.D(ys, G.Ent()), c), ctl(v, d, U32.add(Gr.U(Sl.Slice.links(two)), 45), T.D(ys, G.Ripe()), e)))),
        (ctl(v, d, 10, T.D(ys, Ma.Acc()), x0), (ctl(v, d, 9, T.D(ys, Ma.Sp()), x1), (ctl(v, d, 8, T.D(ys, Ma.Alt()), x2), (ctl(v, d, 7, T.D(ys, Ma.Fp()), x3), ctl(v, d, 6, T.D(ys, Ma.Pc()), x4))))))

# a variable that is there has all before it
def Diff(n: Nat, +i: U32, +j: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(Bool.not(U32.is_eq(j, i)), Diff(p, i, U32.inc(j)))

def far.if(z: Bool, +p: Nat, +y: U32, +rest: Xs(), +i: U32, +j: U32, +x: U32, d: {Bool.and(Bool.not(z), Diff(p, i, U32.inc(j))) == True{} : Bool}, h: {Bool.pick(Mu(), z, Some{y}, Me.At(U32, rest, i, U32.inc(j))) == Some{x} : Mu()}, more: {Diff(p, i, U32.inc(j)) == True{} : Bool} -> {Me.At(U32, rest, i, U32.inc(j)) == Some{x} : Mu()} -> {Nat.is_le(p, List.length(&2, U32, rest)) == True{} : Bool}) -> {Nat.is_le(p, List.length(&2, U32, rest)) == True{} : Bool}:
  match z:
    case True{}:
      K.ff({Nat.is_le(p, List.length(&2, U32, rest)) == True{} : Bool}, d)
    case False{}:
      more(d)(h)

def far(n: Nat, vs: Xs(), +i: U32, +j: U32, +x: U32, d: {Diff(n, i, j) == True{} : Bool}, h: {Me.At(U32, vs, i, j) == Some{x} : Mu()}) -> {Nat.is_le(n, List.length(&2, U32, vs)) == True{} : Bool}:
  match n vs d h:
    case 0n vs _ _:
      K.le.of_zero(List.length(&2, U32, vs))
    case 1n+(+p) Nil{} _ h:
      K.none.some(U32, {Nat.is_le(1n+p, 0n) == True{} : Bool}, x, h)
    case 1n+(+p) Con{+y, +rest} d h:
      far.if(U32.is_eq(j, i), p, y, rest, i, j, x, d, h, dd => hh => far(p, rest, i, U32.inc(j), x, dd, hh))

def long(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +rd: U32, +v: Mm.Buffers, +vs: Xs(), +ys: Xs(), h: Ah.Vars(k, two, tn, b, p, j, rd, v, vs, ys)) -> L.Room(ys):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+x, _}}}}}}}}}}}}}}}}}}}}, _}:
      Le.room(ys, far(U32.to_nat(G.Vars()), ys, G.Vars(), 0, T.D(vs, G.Vars()), {==}, x))

def put.of(+g: N.Prog, +k: Nat, +i: Nat, +v: Mm.Buffers, +cl: S.Cells, +cs: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +ys: Xs(), +c1: Mm.Buffers, +d: Mm.Buffer, +er: {T.D(ys, G.Ready()) == U32.and(Rd.Results(N.Prog.two(g), i, v, v0, v1, v2, v3, v4, v5, v6, v7), To.Mask(1n+i)) : U32}, h: Bc.Cuts(g, k, cl, ys, i, U(cs, d), c1)) -> Hp.Ex(Mm.Buffers, w => Put(g, k, i, v, cl, cs, v0, v1, v2, v3, v4, v5, v6, v7, ys, c1, d, w)):
  match h:
    case Tuple{+w, Tuple{+go, Tuple{+mv, +kp}}}:
      (w, (go, ((%er : Mv.Moved(N.Prog.two(g), 1n+k, U32.and(_, To.Mask(i)), U(cs, d), w); mv), kp)))

def put(+g: N.Prog, +k: Nat, +tn: U32, +b: Bool, +p: U32, +i: Nat, +v: Mm.Buffers, +cl: S.Cells, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +ys: Xs(), +c1: Mm.Buffers, +d: Mm.Buffer, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +hi: Gc.Le(1n+i, 8n), +s0: S.Control.is(v, 0, 0), +l4: S.Link.is(v, N.Prog.two(g), 17, 4), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +hv: Sv.Has(N.Prog.two(g), ys, v), +rs: Sv.Rests(N.Prog.two(g), 1n+k, ys), +en: Le.Enough(vs), h: Ended(g, k, tn, b, p, i, v, cl, vs, bs, cs, v0, v1, v2, v3, v4, v5, v6, v7, ys, c1, d)) -> Hp.Ex(Mm.Buffers, w => Put(g, k, i, v, cl, cs, v0, v1, v2, v3, v4, v5, v6, v7, ys, c1, d, w)):
  match h:
    case Tuple{Tuple{+go, Tuple{+ed, Tuple{+pa, +on}}}, Tuple{+va, _}}:
      +two = {N.Prog.two(g) : Nat}
      +rd = {Rd.Results(two, i, v, v0, v1, v2, v3, v4, v5, v6, v7) : U32}
      put.of(g, k, i, v, cl, cs, v0, v1, v2, v3, v4, v5, v6, v7, ys, c1, d, Ah.ready(k, two, tn, b, p, i, rd, v, vs, ys, va), Bc.cuts(g, k, cl, ys, i, U(cs, d), c1, hl, ro, hi, Ah.ent(k, two, tn, b, p, i, rd, v, vs, ys, va), rs,
        Sb.saves(g, k, cl, ys, U(cs, d), c1, U(v, d), hl, ro, Gh.view(two, 1n+k, cs, U(cs, d), v, d, W.with.same(cs, 1, d), on, vw), ctl(v, d, 0, 0, s0), ctl(v, d, U32.add(Gr.U(Sl.Slice.links(two)), 17), 4, l4), has.at(two, ys, v, d, hv), rs, pa)))

def both(+g: N.Prog, +k: Nat, +tn: U32, +b: Bool, +p: U32, +i: Nat, +v: Mm.Buffers, +cl: S.Cells, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +ys: Xs(), +c1: Mm.Buffers, +d: Mm.Buffer, +a: Ended(g, k, tn, b, p, i, v, cl, vs, bs, cs, v0, v1, v2, v3, v4, v5, v6, v7, ys, c1, d), h: Hp.Ex(Mm.Buffers, w => Put(g, k, i, v, cl, cs, v0, v1, v2, v3, v4, v5, v6, v7, ys, c1, d, w))) -> Saved(g, k, tn, b, p, i, v, cl, vs, bs, cs):
  match h:
    case Tuple{+w, +q}:
      (v0, (v1, (v2, (v3, (v4, (v5, (v6, (v7, (ys, (c1, (d, (w, (a, q)))))))))))))

def saves(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +ro: Re.Room(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs), +s0: S.Control.is(v, 0, 0), ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id), cp: Lj.Cpu(cs, 1n+k, N.Prog.two(g)), h: Bf.Some.passes(k, N.Prog.two(g), tn, Bool.not(c), p, i, v, vs, bs, cs)) -> Saved(g, k, tn, Bool.not(c), p, i, v, cl, vs, bs, cs):
  match ba cp h:
    case Tuple{+ks, Tuple{+dc, Tuple{_, Tuple{_, Tuple{+vw, Tuple{Tuple{Tuple{+h8, +h17}, Tuple{Tuple{+a20, +a44}, _}}, _}}}}}} Tuple{+v1x, Tuple{+vw1, Tuple{+be, Tuple{+z, Tuple{+sv, +nz}}}}} Tuple{+v0, Tuple{+v1, Tuple{+v2, Tuple{+v3, Tuple{+v4, Tuple{+v5, Tuple{+v6, Tuple{+v7, Tuple{+ys, Tuple{+c1, Tuple{+d, Tuple{Tuple{+go, +en2}, Tuple{+va, +to}}}}}}}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +q = {Bool.not(c) : Bool}
      +kc = {Ks.flip(bs, cs, ks) : Ks.Same(cs, bs)}
      +rd = {Ws.reads(z, two, 1n+k, cs, bs, v1x, kc, vw1, sv) : Rr.Reads(z, bs, Ko.Start(1n+k, two))}
      +bl = {Ws.below.move(two, 1n+k, cs, v1x, v, vw1, vw, be) : Lj.Below(two, v)}
      +rw = {Rd.Results(two, i, v, v0, v1, v2, v3, v4, v5, v6, v7) : U32}
      +en = {enough(k, two, tn, q, vs, bs, dc) : Le.Enough(vs)}
      +sm = {small2(k, two, tn, q, vs, bs, dc) : Sw.Small(two)}
      +ee = {((go, en2), (va, to)) : Ended(g, k, tn, q, p, i, v, cl, vs, bs, cs, v0, v1, v2, v3, v4, v5, v6, v7, ys, c1, d)}
      both(g, k, tn, q, p, i, v, cl, vs, bs, cs, v0, v1, v2, v3, v4, v5, v6, v7, ys, c1, d, ee, put(g, k, tn, q, p, i, v, cl, vs, bs, cs, v0, v1, v2, v3, v4, v5, v6, v7, ys, c1, d, l64, ro, h8, s0, h17, vw,
        Ah.has(z, k, two, tn, q, p, i, rw, v, vs, ys, cs, bs, sm, kc, vw, a20, a44, bl, rd, Wd.regs(z, k, two, tn, vs, bs, rd, nz, rs, Wd.wheres(k, two, tn, q, vs, bs, dc)), va, va),
        Ah.rests(k, two, tn, q, p, i, rw, v, vs, ys, cs, sm, vw, a44, bl, long(k, two, tn, q, p, i, rw, v, vs, ys, va), va), en, ee))

def ends(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +pp: Ca.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), pr: Ca.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), +s0: S.Control.is(v, 0, 0), +ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id), mi: Ca.Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, i, id), h: Hears(N.Prog.two(g), id, Bool.not(c), cs, v, cl)) -> Saved(g, k, tn, Bool.not(c), p, i, v, cl, vs, bs, cs):
  match pr mi:
    case Tuple{Tuple{+ro, Tuple{+l64, Tuple{+tw, Tuple{+ep, Tuple{+kn, +rs}}}}}, Tuple{_, Tuple{Tuple{+sm, Tuple{Tuple{+wh, _}, _}}, _}}} Tuple{+own, Tuple{+o, Tuple{+r, Tuple{+fr, Tuple{+es, Tuple{+ia, Tuple{+ie, Tuple{+mm, +cp}}}}}}}}:
      saves(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, kn, ro, l64, rs, s0, ba, cp, pass(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, kn, tw, wh, ba, ba, tops.at(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, own, o, r, fr, es, ia, ie, pp, ba, mm), h))

# LEMMA
def saved(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, ca: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), +mi: Ca.Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, i, id), h: Hears(N.Prog.two(g), id, Bool.not(c), cs, v, cl)) -> Saved(g, k, tn, Bool.not(c), p, i, v, cl, vs, bs, cs):
  match ca:
    case Tuple{+pr, Tuple{+s0, +ba}}:
      ends(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, pr, pr, s0, ba, mi, h)
