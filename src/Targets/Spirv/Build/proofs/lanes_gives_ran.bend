# A lane that gives its work up, over its pass and its save
# =========================================================
#
# ./lanes_gives_found.bend has the pass, ./lanes_gives_now.bend what the lane knows after it, and ./lanes_gives_save.bend the save. Given says of the memory w after the save how it came from cs, the memory of the state. LEMMA done: so it is
# enough to show the state in each such w.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/leave_end_text.bend as Et
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/state.bend as Ls
import ./lanes_after_at.bend as At
import ./lanes_gives_found.bend as Gf
import ./lanes_gives_now.bend as Gn
import ./lanes_gives_pass.bend as Gp
import ./lanes_gives_save.bend as Gv
import ./lanes_gives_step.bend as St
import ./lanes_gives_two.bend as Gt
import ./lanes_gives_vars.bend as Wv
import ./lanes_joins_keeps.bend as Jk
import ./lanes_kept_same.bend as Ks
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as La
import ./lanes_left_facts.bend as Fa
import ./lanes_left_found.bend as Lx
import ./lanes_left_law.bend as Ll
import ./lanes_left_pass.bend as Lp
import ./lanes_left_reads.bend as Ld
import ./lanes_left_ways_join.bend as Lj
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_on_view.bend as V
import ./lanes_saved_places.bend as Pl
import ./lanes_ready_moved.bend as Mv
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_rest_word.bend as Pv
import ./lanes_rests_first.bend as F
import ./lanes_rests_regs.bend as Rr
import ./lanes_saved.bend as Sa
import ./lanes_saves_on.bend as So
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S
import ./lanes_stay_ways.bend as Wz
import ./lanes_steps.bend as T
import ./lanes_takes_on.bend as Tk
import ./lanes_waits_done.bend as Wd
import ./lanes_waits_now.bend as Wn
import ./lanes_waits_open.bend as O
import ./lanes_waits_save.bend as Ws

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Out() -> Data:
  Maybe<&2, Me.St>

# HOW w CAME FROM cs. v: what the lane saw in cs
def Given(+g: N.Prog, +k: Nat, +cl: S.Cells, +cs: Mm.Buffers, +bs: Mm.Buffers, +id: Nat, +b: Bool, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, ds => Hp.Ex(Mm.Buffers, v1 => Gc.And(Gc.And(Gt.First(id, b, bs, ds), St.Rest(ds, w)), Gc.And(Gc.And(S.View.of(ds, 1n+k, N.Prog.two(g), v1), {Me.Write(v, 1, U32.add(Ls.At(id), Gp.Later(b)), 1) == Some{v1} : Maybe<&2, Mm.Buffers>}),
    Gc.And(Gv.Freed(N.Prog.two(g), 1n+k, v1, w), Sa.Keeps(Re.Zones(g, 1n+k, cl, Gt.Rc(id, b), [17], Nil{}), cs, w))))))

# the same as of ./lanes_waits_done.bend, but the pass writes
def Done(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +wc: Wz.Cells(), +u0: Mm.Buffers) -> Type:
  Sigma<&2, &1, Xs(), zs => Sigma<&2, &1, Mm.Buffers, c2 => Gc.And({Me.Code.run(Pa.Pass(), La.Here.n(h), 0, 0, vs, bs) == Some{Me.St{zs, c2}} : Out()}, Bt.Vars.has(zs, Ma.Run(), 0)) & Ll.Now(False{}, h, Me.St{zs, c2}, wc, u0)>>

# The word of the record
# ----------------------

def later(b: Bool, +cs: Mm.Buffers, +id: Nat, +y: U32, +lf: Bool, +t: U32, h: Lx.Record(cs, id, b, y, lf, t)) -> S.Note.is(cs, id, Gp.Later(b), t):
  match b h:
    case True{} Tuple{_, Tuple{_, Tuple{_, h}}}:
      h
    case False{} Tuple{_, Tuple{_, Tuple{_, h}}}:
      h

def note(+two: Nat, +l: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +id: Nat, +i: U32, +t: U32, vw: S.View.of(cs, l, two, v), h: S.Note.is(cs, id, i, t)) -> S.Note.is(v, id, i, t):
  match vw:
    case Tuple{_, Tuple{_, Tuple{+e, _}}}:
      Se.read.same(cs, v, U32.add(Ls.At(id), i), t, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 1), Mm.Buffers.at(cs, 1), e), h)

# The slice after the two writes
# ------------------------------

# a word of v that is not the link 17
def on(+two: Nat, +id: Nat, +b: Bool, +v: Mm.Buffers, +v1: Mm.Buffers, +v2: Mm.Buffers, +i: U32, +x: U32, +w1: {Me.Write(v, 1, U32.add(Ls.At(id), Gp.Later(b)), 1) == Some{v1} : Maybe<&2, Mm.Buffers>}, +w2: {Me.Write(v1, 0, Gt.Lk17(two), 0) == Some{v2} : Maybe<&2, Mm.Buffers>}, +ne: {U32.is_eq(i, Gt.Lk17(two)) == False{} : Bool}, h: {Me.Read(v, 0, i) == Some{x} : Mu()}) -> {Me.Read(v2, 0, i) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(v2, 0, i), Me.Read(v1, 0, i), Some{x}, W.other(v1, 0, Gt.Lk17(two), 0, v2, 0, i, w2, (%Equal.sym(Bool, U32.is_eq(i, Gt.Lk17(two)), False{}, ne) : {Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.not(_)) == True{} : Bool}; {==})),
    Equal.trans(Mu(), Me.Read(v1, 0, i), Me.Read(v, 0, i), Some{x}, W.other(v, 1, U32.add(Ls.At(id), Gp.Later(b)), 1, v1, 0, i, w1, {==}), h))

# the word p of the slice is not the link 17
def apart(+two: Nat, +p: Nat, +ro: Re.Room(two), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +h: {Nat.is_eq(Nat.sub(p, Sl.Slice.links(two)), 17n) == False{} : Bool}) -> {U32.is_eq(Gr.U(p), Gt.Lk17(two)) == False{} : Bool}:
  +q = Nat.add(Sl.Slice.links(two), 17n)
  +e = {Gn.miss.if(U32.is_eq(Gn.Adr(two, 0n, p), Gn.Adr(two, 0n, q)), two, 0n, 0n, p, {==}, {==}, {==}, hp, ro, Gn.own.hit(two, 0n, p, False{}, h)) : {U32.is_eq(Gn.Adr(two, 0n, p), Gn.Adr(two, 0n, q)) == False{} : Bool}}
  %Gr.nat(Sl.Slice.links(two), 17n) : {U32.is_eq(Gr.U(p), _) == False{} : Bool}
  %Equal.sym(U32, Gr.U(Nat.add(0n, p)), Gn.Adr(two, 0n, p), Gr.nat(0n, p)) : {U32.is_eq(_, Gr.U(q)) == False{} : Bool}
  %Equal.sym(U32, Gr.U(Nat.add(0n, q)), Gn.Adr(two, 0n, q), Gr.nat(0n, q)) : {U32.is_eq(Gn.Adr(two, 0n, p), _) == False{} : Bool}
  e

def ctl(+two: Nat, +id: Nat, +b: Bool, +v: Mm.Buffers, +v1: Mm.Buffers, +v2: Mm.Buffers, +p: Nat, +x: U32, +ro: Re.Room(two), +w1: {Me.Write(v, 1, U32.add(Ls.At(id), Gp.Later(b)), 1) == Some{v1} : Maybe<&2, Mm.Buffers>}, +w2: {Me.Write(v1, 0, Gt.Lk17(two), 0) == Some{v2} : Maybe<&2, Mm.Buffers>}, +hp: Gc.Le(1n+p, 128n), +h0: {Nat.is_eq(Nat.sub(p, Sl.Slice.links(two)), 17n) == False{} : Bool}, h: S.Control.is(v, Gr.U(p), x)) -> S.Control.is(v2, Gr.U(p), x):
  on(two, id, b, v, v1, v2, Gr.U(p), x, w1, w2, apart(two, p, ro, F.low(two, p, hp), h0), h)

def link(+two: Nat, +id: Nat, +b: Bool, +v: Mm.Buffers, +v1: Mm.Buffers, +v2: Mm.Buffers, +q: Nat, +x: U32, +ro: Re.Room(two), +w1: {Me.Write(v, 1, U32.add(Ls.At(id), Gp.Later(b)), 1) == Some{v1} : Maybe<&2, Mm.Buffers>}, +w2: {Me.Write(v1, 0, Gt.Lk17(two), 0) == Some{v2} : Maybe<&2, Mm.Buffers>}, +hq: Gc.Le(1n+q, 128n), +h0: {Nat.is_eq(q, 17n) == False{} : Bool}, h: S.Link.is(v, two, Gr.U(q), x)) -> S.Link.is(v2, two, Gr.U(q), x):
  +z = Sl.Slice.links(two)
  %Gr.nat(z, q) : {Me.Read(v2, 0, _) == Some{x} : Mu()}
  on(two, id, b, v, v1, v2, Gr.U(Nat.add(z, q)), x, w1, w2, apart(two, Nat.add(z, q), ro, Sl.link.word(two, q, hq), (%Equal.sym(Nat, Nat.sub(Nat.add(z, q), z), q, K.sub.add(z, q)) : {Nat.is_eq(_, 17n) == False{} : Bool}; h0)), (%Equal.sym(U32, Gr.U(Nat.add(z, q)), U32.add(Gr.U(z), Gr.U(q)), Gr.nat(z, q)) : {Me.Read(v, 0, _) == Some{x} : Mu()}; h))

# What the save needs
# -------------------

def Fin(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +rv: U32, +v: Mm.Buffers, +vs: Xs(), +zs: Xs()) -> Data:
  L.Has.all(Wv.Fin(1n+k, two, tn, b, p, Tk.Val(v, two, 22), rv, vs), zs)

def placed(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +rv: U32, +v: Mm.Buffers, +vs: Xs(), +zs: Xs(), h: Fin(k, two, tn, b, p, rv, v, vs, zs)) -> Wn.Where(k, two, tn, b, p, vs, zs):
  match h:
    case Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, Tuple{+a5, Tuple{+a6, Tuple{+b1, Tuple{+b2, Tuple{+b3, Tuple{+b4, Tuple{+b5, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+va, _}}}}}}}}}}}}}}}}}}}}}}}}:
      ((a1, (a2, (a3, (a4, (a5, (a6, Unit{})))))), ((b1, (b2, (b3, (b4, (b5, Unit{}))))), va))

def rests(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +rv: U32, +v: Mm.Buffers, +vs: Xs(), +zs: Xs(), +r: L.Room(zs), h: Fin(k, two, tn, b, p, rv, v, vs, zs)) -> Gc.And(Sv.Rests(two, 1n+k, zs), Gv.None(zs)):
  match h:
    case Tuple{_, Tuple{+ba, Tuple{_, Tuple{_, Tuple{+rl, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+fa, Tuple{_, Tuple{+hf, Tuple{_, Tuple{_, Tuple{+hr, _}}}}}}}}}}}}}}}}}:
      ((r, ((fa, rl), (ba, Ws.asks(zs, 0, 0, hf, hr, {==})))), (hf, hr))

def vals(c: S.Cpu, +k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +rv: U32, +id: Nat, +u: Mm.Buffers, +bs: Mm.Buffers, +v: Mm.Buffers, +v1: Mm.Buffers, +v2: Mm.Buffers, +vs: Xs(), +zs: Xs(), +ro: Re.Room(two), +sm: Sw.Small(two), +ks: Ks.Same(u, bs), +vw: S.View.of(u, 1n+k, two, v), +w1: {Me.Write(v, 1, U32.add(Ls.At(id), Gp.Later(b)), 1) == Some{v1} : Maybe<&2, Mm.Buffers>}, +w2: {Me.Write(v1, 0, Gt.Lk17(two), 0) == Some{v2} : Maybe<&2, Mm.Buffers>},
  +rd: Rr.Reads(c, bs, Ko.Start(1n+k, two)), +rg: Rr.Two.regs(c, vs), h: Fin(k, two, tn, b, p, rv, v, vs, zs)) -> Gv.Vals(two, zs, v2):
  match c rd rg h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+a6, Tuple{_, Tuple{_, Tuple{+a9, _}}}} Tuple{+g6, +g9} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+hs, Tuple{_, Tuple{_, Tuple{+r1, Tuple{_, Tuple{_, Tuple{+r4, _}}}}}}}}}}}}}}}}}}}}}}:
      (Ws.val(S.Link(v2, two, 22), zs, G.Spec(), Tk.Val(v, two, 22), hs, link(two, id, b, v, v1, v2, 22n, Tk.Val(v, two, 22), ro, w1, w2, {==}, {==}, Tk.val(u, two, 1n+k, v, 22n, {==}, sm, vw))),
        (ctl(two, id, b, v, v1, v2, 9n, T.D(zs, Ma.Sp()), ro, w1, w2, {==}, {==}, Ws.word(two, 1n+k, 9n, Ma.Sp(), sp, u, bs, v, vs, zs, {==}, ks, vw, g9, r4, a9)), ctl(two, id, b, v, v1, v2, 6n, T.D(zs, Ma.Pc()), ro, w1, w2, {==}, {==}, Ws.word(two, 1n+k, 6n, Ma.Pc(), pc, u, bs, v, vs, zs, {==}, ks, vw, g6, r1, a6))))

def runs(+two: Nat, +l: Nat, +zs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +f: {Nm.fits(Nu.n30(), Ko.Size(two)) == True{} : Bool}, +vw: S.View.of(bs, l, two, v), +s0: S.Control.is(v, 0, 0), h: Sv.Rests(two, l, zs)) -> Ws.Runs(two, l, zs, bs):
  match h:
    case Tuple{+r, Tuple{+fr, Tuple{+ba, _}}}:
      Ws.ran(two, l, zs, bs, So.Out.vars(two, zs, v), So.Out(two, zs, v), So.saves(two, Gr.U(l), zs, v, bs, Ko.Start(l, two), 0, ((r, Sv.sized(two, l, bs, v, f, vw)), (fr, (s0, {==}))), Sv.sees(two, l, zs, bs, v, f, ba, vw)))

# After the save
# --------------

# the shared memory is as the first write left it
def rest(+two: Nat, +l: Nat, +ds: Mm.Buffers, +v1: Mm.Buffers, +w: Mm.Buffers, +vd: S.View.of(ds, l, two, v1), h: Gv.Freed(two, l, v1, w)) -> St.Rest(ds, w):
  match h:
    case Tuple{+x, Tuple{+vx, Tuple{Tuple{_, +sh}, _}}}:
      Mv.shares(ds, v1, x, w, Mv.shared.of(two, l, ds, v1, vd), Mv.shared.of(two, l, w, x, vx), sh)

def saved(+g: N.Prog, +k: Nat, +cl: S.Cells, +cs: Mm.Buffers, +bs: Mm.Buffers, +id: Nat, +b: Bool, +v: Mm.Buffers, +v1: Mm.Buffers, +v2: Mm.Buffers, +ds: Mm.Buffers, +c2: Mm.Buffers, +zs: Xs(), +y: Me.St, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +tw: Sv.Twin(cs, bs), +a: Gt.First(id, b, bs, ds), +t: Gt.Then(N.Prog.two(g), 1n+k, ds, c2), +vd: S.View.of(ds, 1n+k, N.Prog.two(g), v1), +w1: {Me.Write(v, 1, U32.add(Ls.At(id), Gp.Later(b)), 1) == Some{v1} : Maybe<&2, Mm.Buffers>},
  +vc: S.View.of(c2, 1n+k, N.Prog.two(g), v2), +w2: {Me.Write(v1, 0, Gt.Lk17(N.Prog.two(g)), 0) == Some{v2} : Maybe<&2, Mm.Buffers>}, +s0: S.Control.is(v2, 0, 0), +hv: Gv.Vals(N.Prog.two(g), zs, v2), +no: Gv.None(zs), +h: Sv.Rests(N.Prog.two(g), 1n+k, zs), +e: {La.Does(La.Save.code(), Gr.U(1n+k), Me.St{zs, c2}) == Some{y} : Maybe<&2, Me.St>}) -> Given(g, k, cl, cs, bs, id, b, v, C.St.bs(y)):
  +two = N.Prog.two(g)
  +f = Ws.fit(two, ro)
  +zn = Re.Zones(g, 1n+k, cl, Gt.Rc(id, b), [17], Nil{})
  +fr = {Gv.freed(two, 1n+k, zs, c2, y, v1, v2, f, vc, w2, s0, hv, no, h, e) : Gv.Freed(two, 1n+k, v1, C.St.bs(y))}
  (ds, (v1, ((a, rest(two, 1n+k, ds, v1, C.St.bs(y), vd, fr)), ((vd, w1), (fr,
    (cs, (c2, (Gt.freed(g, 1n+k, cl, id, b, cs, bs, ds, c2, hl, ro, tw, a, t), (Pl.from.none(zn, cs),
      Sv.from(two, 1n+k, zn, zs, c2, y, v2, hl, ro, Jk.step(g, 1n+k, cl, Gt.Rc(id, b), [17], Nil{}), Sv.sees(two, 1n+k, zs, c2, v2, f, Sv.based(two, 1n+k, zs, h), vc), s0, h, e))))))))))

# The run
# -------

def Kept(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +cl: S.Cells, +cs: Mm.Buffers, +bs: Mm.Buffers, +id: Nat, +v: Mm.Buffers) -> Type:
  @+w: Mm.Buffers -> Given(g, k, cl, cs, bs, id, Bool.not(c), v, w) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w)

def closes(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +tn: U32, +p: U32, +rv: U32, +v: Mm.Buffers, +v1: Mm.Buffers, +v2: Mm.Buffers, +id: Nat, +ds: Mm.Buffers, +c2: Mm.Buffers, +zs: Xs(), +z: S.Cpu, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +hl: Gc.Le(2n+k, 64n), +tw: Sv.Twin(cs, bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}),
  +ks: Ks.Same(bs, cs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +hp: S.Link.is(cs, N.Prog.two(g), U32.add(G.At.pieces(), Me.Bit(Bool.not(c))), p), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +s0: S.Control.is(v, 0, 0), +sv: S.Cpu.saved(z, v), +rg: Rr.Two.regs(z, vs), +fi: Gt.First(id, Bool.not(c), bs, ds), +th: Gt.Then(N.Prog.two(g), 1n+k, ds, c2),
  +vd: S.View.of(ds, 1n+k, N.Prog.two(g), v1), +w1: {Me.Write(v, 1, U32.add(Ls.At(id), Gp.Later(Bool.not(c))), 1) == Some{v1} : Maybe<&2, Mm.Buffers>}, +vc: S.View.of(c2, 1n+k, N.Prog.two(g), v2), +w2: {Me.Write(v1, 0, Gt.Lk17(N.Prog.two(g)), 0) == Some{v2} : Maybe<&2, Mm.Buffers>},
  +go: {Me.Code.run(Pa.Pass(), Gr.U(1n+k), 0, 0, vs, bs) == Some{Me.St{zs, c2}} : Out()}, +en: Le.Enough(vs), +r0: Bt.Vars.has(zs, Ma.Run(), 0), +ln: {List.length(&2, U32, zs) == List.length(&2, U32, vs) : Nat}, +fn: Fin(k, N.Prog.two(g), tn, Bool.not(c), p, rv, v, vs, zs), op: Kept(g, q, s, c, e, wd, d, k, w0, most, a, j, us, cl, cs, bs, id, v), ru: Ws.Runs(N.Prog.two(g), 1n+k, zs, c2)) ->
    Done(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match ru:
    case Tuple{+y, +e2}:
      +two = N.Prog.two(g)
      +b = Bool.not(c)
      +kc = {Ks.flip(bs, cs, ks) : Ks.Same(cs, bs)}
      +r = {Lp.many(vs, zs, en, ln) : L.Room(zs)}
      +rn = {rests(k, two, tn, b, p, rv, v, vs, zs, r, fn) : Gc.And(Sv.Rests(two, 1n+k, zs), Gv.None(zs))}
      +rd = {Ws.reads(z, two, 1n+k, cs, bs, v, kc, vw, sv) : Rr.Reads(z, bs, Ko.Start(1n+k, two))}
      (zs, (c2, ((go, r0), Gn.join(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, id, ds, c2, v2, tn, p, v, zs, r, ln, ks, hp, ep, vw, s0, hl, ro, fi, th, vc, dc, kn, placed(k, two, tn, b, p, rv, v, vs, zs, fn),
        (y, (e2, op(C.St.bs(y), saved(g, k, cl, cs, bs, id, b, v, v1, v2, ds, c2, zs, y, hl, ro, tw, fi, th, vd, w1, vc, w2, ctl(two, id, b, v, v1, v2, 0n, 0, ro, w1, w2, {==}, {==}, s0), vals(z, k, two, tn, b, p, rv, id, cs, bs, v, v1, v2, vs, zs, ro, sm, kc, vw, w1, w2, rd, rg, fn), K.p2.snd(Sv.Rests(two, 1n+k, zs), Gv.None(zs), rn), K.p2.fst(Sv.Rests(two, 1n+k, zs), Gv.None(zs), rn), e2))))))))

def views(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +tn: U32, +p: U32, +rv: U32, +v: Mm.Buffers, +id: Nat, +ds: Mm.Buffers, +c2: Mm.Buffers, +zs: Xs(), +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +hl: Gc.Le(2n+k, 64n), +tw: Sv.Twin(cs, bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs),
  +ks: Ks.Same(bs, cs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +hp: S.Link.is(cs, N.Prog.two(g), U32.add(G.At.pieces(), Me.Bit(Bool.not(c))), p), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +s0: S.Control.is(v, 0, 0), +fi: Gt.First(id, Bool.not(c), bs, ds), +th: Gt.Then(N.Prog.two(g), 1n+k, ds, c2),
  +go: {Me.Code.run(Pa.Pass(), Gr.U(1n+k), 0, 0, vs, bs) == Some{Me.St{zs, c2}} : Out()}, +en: Le.Enough(vs), +r0: Bt.Vars.has(zs, Ma.Run(), 0), +ln: {List.length(&2, U32, zs) == List.length(&2, U32, vs) : Nat}, +fn: Fin(k, N.Prog.two(g), tn, Bool.not(c), p, rv, v, vs, zs), op: Kept(g, q, s, c, e, wd, d, k, w0, most, a, j, us, cl, cs, bs, id, v), cp: Hp.Ex(S.Cpu, z => S.Cpu.saved(z, v)), h: Hp.Ex(Mm.Buffers, v1 => Hp.Ex(Mm.Buffers, v2 => Gt.Views(N.Prog.two(g), 1n+k, id, Bool.not(c), v, v1, v2, ds, c2)))) -> Done(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match cp h:
    case Tuple{+z, +sv} Tuple{+v1, Tuple{+v2, Tuple{Tuple{+vd, +w1}, Tuple{+vc, +w2}}}}:
      +two = N.Prog.two(g)
      +b = Bool.not(c)
      +kc = {Ks.flip(bs, cs, ks) : Ks.Same(cs, bs)}
      +rn = {rests(k, two, tn, b, p, rv, v, vs, zs, Lp.many(vs, zs, en, ln), fn) : Gc.And(Sv.Rests(two, 1n+k, zs), Gv.None(zs))}
      +rd = {Ws.reads(z, two, 1n+k, cs, bs, v, kc, vw, sv) : Rr.Reads(z, bs, Ko.Start(1n+k, two))}
      closes(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, tn, p, rv, v, v1, v2, id, ds, c2, zs, z, ro, sm, hl, tw, ep, kn, ks, dc, hp, vw, s0, sv, Wd.low(z, k, two, tn, vs, bs, rd, rs, Wd.wheres(k, two, tn, b, vs, bs, dc)), fi, th, vd, w1, vc, w2, go, en, r0, ln, fn, op, runs(two, 1n+k, zs, c2, v2, Ws.fit(two, ro), vc, ctl(two, id, b, v, v1, v2, 0n, 0, ro, w1, w2, {==}, {==}, s0), K.p2.fst(Sv.Rests(two, 1n+k, zs), Gv.None(zs), rn)))

def mid(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +tn: U32, +p: U32, +rv: U32, +v: Mm.Buffers, +id: Nat, +t: U32, +c2: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +hl: Gc.Le(2n+k, 64n), +tw: Sv.Twin(cs, bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs),
  +ks: Ks.Same(bs, cs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +hp: S.Link.is(cs, N.Prog.two(g), U32.add(G.At.pieces(), Me.Bit(Bool.not(c))), p), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +s0: S.Control.is(v, 0, 0), +nt: S.Note.is(cs, id, Gp.Later(Bool.not(c)), t), +lk: S.Link.is(v, N.Prog.two(g), 17, 4), op: Kept(g, q, s, c, e, wd, d, k, w0, most, a, j, us, cl, cs, bs, id, v),
  m: Gt.Mid(N.Prog.two(g), 1n+k, id, Bool.not(c), bs, c2), h: Wv.Rested.at(1n+k, N.Prog.two(g), tn, Bool.not(c), p, Tk.Val(v, N.Prog.two(g), 22), rv, vs, bs, c2)) -> Done(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match m h:
    case Tuple{+ds, Tuple{+fi, +th}} Tuple{+zs, Tuple{+go, Tuple{Tuple{+en, Tuple{+r0, +ln}}, +fn}}}:
      +two = N.Prog.two(g)
      +b = Bool.not(c)
      views(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, tn, p, rv, v, id, ds, c2, zs, ro, sm, hl, tw, ep, kn, rs, ks, dc, hp, vw, s0, fi, th, go, en, r0, ln, fn, op, Wd.saved(two, 1n+k, cs, v, sm, vw),
        Gt.views(two, 1n+k, id, b, 4, t, v, cs, bs, ds, c2, K.p2.fst({Nm.fits(Nu.n32(), Sl.Slice.size(two)) == True{} : Bool}, {Nm.fits(Nu.n30(), Sl.Slice.size(two)) == True{} : Bool}, sm), tw, vw, fi, th, lk, note(two, 1n+k, cs, v, id, Gp.Later(b), t, vw, nt)))

def found(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +tn: U32, +p: U32, +v: Mm.Buffers, +id: Nat, +t: U32, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +hl: Gc.Le(2n+k, 64n), +tw: Sv.Twin(cs, bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs),
  +ks: Ks.Same(bs, cs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +hp: S.Link.is(cs, N.Prog.two(g), U32.add(G.At.pieces(), Me.Bit(Bool.not(c))), p), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +s0: S.Control.is(v, 0, 0), +nt: S.Note.is(cs, id, Gp.Later(Bool.not(c)), t), +lk: S.Link.is(v, N.Prog.two(g), 17, 4), op: Kept(g, q, s, c, e, wd, d, k, w0, most, a, j, us, cl, cs, bs, id, v),
  h: Gf.Rested(k, N.Prog.two(g), tn, Bool.not(c), p, id, v, vs, bs)) -> Done(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Tuple{+rv, Tuple{+c2, Tuple{+m, +at}}}:
      mid(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, tn, p, rv, v, id, t, c2, ro, sm, hl, tw, ep, kn, rs, ks, dc, hp, vw, s0, nt, lk, op, Gt.mid(N.Prog.two(g), 1n+k, id, Bool.not(c), bs, c2, m), at)

# LEMMA
def done(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +sa: U32, +lf: Bool, +t: U32, +y: U32, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +hl: Gc.Le(2n+k, 64n), +tw: Sv.Twin(cs, bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs),
  +s0: S.Control.is(v, 0, 0), ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Mu()}, +rc: Lx.Record(cs, id, Bool.not(c), y, lf, t), +hq: {(Et.Here(Gr.U(1n+k), w) && lf) == True{} : Bool}, op: Kept(g, q, s, c, e, wd, d, k, w0, most, a, j, us, cl, cs, bs, id, v)) -> Done(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match ba:
    case Tuple{+ks, Tuple{+dc, Tuple{Tuple{+hp, +ff}, Tuple{+bo, Tuple{+vw, Tuple{Tuple{Tuple{+h8, +lk}, +le}, +st}}}}}}:
      found(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, tn, p, v, id, t, ro, sm, hl, tw, ep, kn, rs, ks, dc, hp, vw, s0, later(Bool.not(c), cs, id, y, lf, t, rc), lk, op,
        Gf.rested(k, N.Prog.two(g), tn, Bool.not(c), p, f, w, i, id, bw, e, xs, sa, lf, t, y, vs, bs, cs, v, N.Prog.layout(g), cl, ks, dc, (hp, ff), bo, hs, (vw, (((h8, lk), le), st)), rc, Wd.vars(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, kn), hq))

# LEMMA
def run(+h: La.Here, +wc: Wz.Cells(), +u0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, d: Done(h, vs, bs, wc, u0), +y: Me.St, +e: {La.Run(Pa.Pass(), La.Here.n(h), Me.St{vs, bs}) == Some{y} : Out()}, +q: Bool, +v: La.Var(y, Ma.Run(), Me.Bit(q))) -> Ll.Now(q, h, y, wc, u0):
  match d:
    case Tuple{+zs, Tuple{+c2, Tuple{Tuple{+go, +r0}, w}}}:
      Gn.ended(h, wc, u0, La.Here.n(h), vs, bs, zs, c2, y, q, go, r0, e, v, w)
