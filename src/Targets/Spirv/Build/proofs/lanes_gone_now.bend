# What is known of a lane that gives its work up, behind its pass
# ==============================================================
#
# As ./lanes_again_now.bend, where the pass wrote 5 at the link 17 and the lane stops. LEMMA facts: Now of ./lanes_left_law.bend for Run 0, when the save ends and the state behind it is there.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_after_at.bend as Aa
import ./lanes_again_now.bend as An
import ./lanes_again_runs.bend as Rr2
import ./lanes_again_runs.bend as Ru
import ./lanes_back_save.bend as Sb
import ./lanes_fails.bend as F
import ./lanes_ghost.bend as Gh
import ./lanes_gone_pass.bend as Gp
import ./lanes_gone_words.bend as Gw
import ./lanes_kept_same.bend as Ks
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as La
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_facts.bend as Fa
import ./lanes_left_law.bend as Ll
import ./lanes_left_starts.bend as Lc
import ./lanes_links.bend as Ln
import ./lanes_lost.bend as Lo
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rests_first.bend as Fr
import ./lanes_rests_known.bend as Kn
import ./lanes_saves_on.bend as So
import ./lanes_state.bend as S
import ./lanes_steps.bend as Ns
import ./lanes_waits_now.bend as Wn
import ./lanes_waits_open.bend as O
import ./lanes_waits_save.bend as Wa

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Ms() -> Data:
  Maybe<&2, Me.St>

def Not(b: Bool) -> Data:
  {b == False{} : Bool}

# The memory behind the pass
# --------------------------

def word(+two: Nat, +l: Nat, +u: Mm.Buffers, +c1: Mm.Buffers, +j: U32, +ne: Not(U32.is_eq(j, Sb.L17(two, l))), h: Gw.Went(5, two, l, u, c1)) -> {Me.Read(c1, 0, j) == Me.Read(u, 0, j) : Mu()}:
  match h:
    case Tuple{Tuple{+s, _}, Tuple{_, Tuple{_, +w}}}:
      An.word.if(U32.is_lt(j, Maybe.default(&2, U32, W.Size(u, 0), 0)), two, l, u, c1, j, ne, s, w, {==})

def low(+two: Nat, +k: Nat, +cs: Mm.Buffers, +d: Mm.Buffer, +c1: Mm.Buffers, +p: Nat, +x: U32, +ro: Re.Room(two), +hl: Gc.Le(2n+k, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +pa: Gw.Went(5, two, 1n+k, Ru.U(cs, d), c1), +h: {Me.Read(cs, 0, Gr.U(p)) == Some{x} : Mu()}) -> {Me.Read(c1, 0, Gr.U(p)) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(c1, 0, Gr.U(p)), Me.Read(Ru.U(cs, d), 0, Gr.U(p)), Some{x}, word(two, 1n+k, Ru.U(cs, d), c1, Gr.U(p), An.first.not(two, k, p, ro, hl, hp), pa), Ru.ctl(cs, d, Gr.U(p), x, h))

def first.link(+two: Nat, +k: Nat, +cs: Mm.Buffers, +d: Mm.Buffer, +c1: Mm.Buffers, +q: Nat, +x: U32, +ro: Re.Room(two), +hl: Gc.Le(2n+k, 64n), +hq: Gc.Le(1n+q, 128n), +pa: Gw.Went(5, two, 1n+k, Ru.U(cs, d), c1), +h: S.Link.is(cs, two, Gr.U(q), x)) -> S.Link.is(c1, two, Gr.U(q), x):
  +z = Sl.Slice.links(two)
  %Gr.nat(z, q) : {Me.Read(c1, 0, _) == Some{x} : Mu()}
  low(two, k, cs, d, c1, Nat.add(z, q), x, ro, hl, Sl.link.word(two, q, hq), pa, (%Equal.sym(U32, Gr.U(Nat.add(z, q)), U32.add(Gr.U(z), Gr.U(q)), Gr.nat(z, q)) : {Me.Read(cs, 0, _) == Some{x} : Mu()}; h))

def pieces(b: Bool, +two: Nat, +k: Nat, +cs: Mm.Buffers, +d: Mm.Buffer, +c1: Mm.Buffers, +x: U32, +ro: Re.Room(two), +hl: Gc.Le(2n+k, 64n), +pa: Gw.Went(5, two, 1n+k, Ru.U(cs, d), c1), +h: S.Link.is(cs, two, U32.add(G.At.pieces(), Me.Bit(b)), x)) -> S.Link.is(c1, two, U32.add(G.At.pieces(), Me.Bit(b)), x):
  match b:
    case True{}:
      first.link(two, k, cs, d, c1, 1n+U32.to_nat(G.At.pieces()), x, ro, hl, {==}, pa, h)
    case False{}:
      first.link(two, k, cs, d, c1, U32.to_nat(G.At.pieces()), x, ro, hl, {==}, pa, h)

def host(+two: Nat, +l: Nat, +cs: Mm.Buffers, +d: Mm.Buffer, +c1: Mm.Buffers, +j: U32, +x: U32, +h: {Me.Read(cs, 3, j) == Some{x} : Mu()}, pa: Gw.Went(5, two, l, Ru.U(cs, d), c1)) -> {Me.Read(c1, 3, j) == Some{x} : Mu()}:
  match pa:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, +a}}}, _}:
      +u = Ru.U(cs, d)
      Equal.trans(Mu(), Me.Read(c1, 3, j), Me.Read(u, 3, j), Some{x}, Equal.sym(Mu(), Me.Read(u, 3, j), Me.Read(c1, 3, j), Gh.same(c1, u, 3, j, a)), Equal.trans(Mu(), Me.Read(u, 3, j), Me.Read(cs, 3, j), Some{x}, Gh.same(cs, u, 3, j, W.with.other(cs, 1, d, 3, {==})), h))


def sized(+two: Nat, +l: Nat, +cs: Mm.Buffers, +d: Mm.Buffer, +v: Mm.Buffers, +ro: Re.Room(two), +o: Gh.Only(cs, Ru.U(cs, d)), +vw: S.View.of(cs, l, two, v)) -> So.Sized(two, Ru.U(v, d)):
  An.sized(two, l, cs, d, v, ro, o, vw)

def V5(+two: Nat, +v: Mm.Buffers, +d: Mm.Buffer) -> Mm.Buffers:
  Sb.With(two, 5, Ru.U(v, d))

def view(+two: Nat, +l: Nat, +cs: Mm.Buffers, +d: Mm.Buffer, +v: Mm.Buffers, +c1: Mm.Buffers, +ro: Re.Room(two), +o: Gh.Only(cs, Ru.U(cs, d)), +vw: S.View.of(cs, l, two, v), +pa: Gw.Went(5, two, l, Ru.U(cs, d), c1)) -> S.View.of(c1, l, two, V5(two, v, d)):
  Gw.view(5, two, l, Ru.U(cs, d), c1, Ru.U(v, d), sized(two, l, cs, d, v, ro, o, vw), Gh.view(two, l, cs, Ru.U(cs, d), v, d, W.with.same(cs, 1, d), o, vw), pa)

def link(+two: Nat, +l: Nat, +cs: Mm.Buffers, +d: Mm.Buffer, +v: Mm.Buffers, +q: Nat, +x: U32, +ro: Re.Room(two), +o: Gh.Only(cs, Ru.U(cs, d)), +vw: S.View.of(cs, l, two, v), +hq: Gc.Le(1n+q, 128n), +h0: Not(Nat.is_eq(q, 17n)), h: S.Link.is(v, two, Gr.U(q), x)) -> S.Link.is(V5(two, v, d), two, Gr.U(q), x):
  Sb.link(two, 5, Ru.U(v, d), q, x, ro, Sb.in17(two, Ru.U(v, d), sized(two, l, cs, d, v, ro, o, vw)), hq, h0, Ru.ctl(v, d, U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(q)), x, h))

def zero(+two: Nat, +l: Nat, +cs: Mm.Buffers, +d: Mm.Buffer, +v: Mm.Buffers, +ro: Re.Room(two), +o: Gh.Only(cs, Ru.U(cs, d)), +vw: S.View.of(cs, l, two, v), h: S.Control.is(v, 0, 0)) -> S.Control.is(V5(two, v, d), 0, 0):
  Sb.ctl(two, 5, Ru.U(v, d), 0n, 0, ro, Sb.in17(two, Ru.U(v, d), sized(two, l, cs, d, v, ro, o, vw)), {==}, {==}, Ru.ctl(v, d, 0, 0, h))

# The variables
# -------------

def sorts(+l: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +fc: Nat, +rv: U32, +vs: Xs(), +ys: Xs(), h: L.Has.all(Gp.Stay(l, two, tn, b, p, fc, rv, vs), ys)) -> Gc.And(Gc.And(L.Has.all(Lv.Where(l, two, tn), ys), Gc.And(L.Has.all(Kn.Lent(l, b, p), ys), Bt.Vars.has(ys, G.Vars(), Ns.D(vs, G.Vars())))), Gc.And(Bt.Vars.has(ys, G.Ready(), rv), Bt.Vars.has(ys, G.Fc(), Gr.U(fc)))):
  match h:
    case Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, Tuple{+a5, Tuple{+a6, Tuple{+b1, Tuple{+b2, Tuple{+b3, Tuple{+b4, Tuple{+b5, Tuple{+c1, Tuple{+c2, Tuple{+c3, _}}}}}}}}}}}}}}:
      (((a1, (a2, (a3, (a4, (a5, (a6, Unit{})))))), ((b1, (b2, (b3, (b4, (b5, Unit{}))))), c3)), (c1, c2))

def known(+l: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +fc: Nat, +rv: U32, +vs: Xs(), +ys: Xs(), +hf: Bt.Vars.has(ys, G.Fail(), 1), h: L.Has.all(Gp.Stay(l, two, tn, b, p, fc, rv, vs), ys)) -> F.Known(ys, Gr.U(Sl.Slice.links(two)), Me.Bit(b), Gr.U(fc), rv, 1, Gr.U(l), 0):
  match h:
    case Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, Tuple{+a5, Tuple{+a6, Tuple{+b1, Tuple{+b2, Tuple{+b3, Tuple{+b4, Tuple{+b5, Tuple{+c1, Tuple{+c2, Tuple{+c3, _}}}}}}}}}}}}}}:
      (a5, (b1, (c2, (c1, (hf, (a1, b3))))))

def places(+l: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +fc: Nat, +rv: U32, +vs: Xs(), +ys: Xs(), h: L.Has.all(Gp.Stay(l, two, tn, b, p, fc, rv, vs), ys)) -> Gc.And(L.Has.all(Lv.Where(l, two, tn), ys), Gc.And(L.Has.all(Kn.Lent(l, b, p), ys), Bt.Vars.has(ys, G.Vars(), Ns.D(vs, G.Vars())))):
  Lo.fst(Gc.And(L.Has.all(Lv.Where(l, two, tn), ys), Gc.And(L.Has.all(Kn.Lent(l, b, p), ys), Bt.Vars.has(ys, G.Vars(), Ns.D(vs, G.Vars())))), Gc.And(Bt.Vars.has(ys, G.Ready(), rv), Bt.Vars.has(ys, G.Fc(), Gr.U(fc))), sorts(l, two, tn, b, p, fc, rv, vs, ys, h))

def vars(+l: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +fc: Nat, +rv: U32, +vs: Xs(), +ys: Xs(), h: L.Has.all(Gp.Stay(l, two, tn, b, p, fc, rv, vs), ys)) -> Bt.Vars.has(ys, G.Vars(), Ns.D(vs, G.Vars())):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+c3, _}}}}}}}}}}}}}}:
      c3

def room(+vs: Xs(), +ys: Xs(), +h: Bt.Vars.has(ys, G.Vars(), Ns.D(vs, G.Vars()))) -> L.Room(ys):
  Le.room(ys, Rr2.far(U32.to_nat(G.Vars()), ys, G.Vars(), 0, Ns.D(vs, G.Vars()), {==}, h))

# The end
# -------

# LEMMA. w: the memory after the save
def facts(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +tn: U32, +p: U32, +v: Mm.Buffers, +ys: Xs(), +c1: Mm.Buffers, +dd: Mm.Buffer, +zs: Xs(), +w: Mm.Buffers, +ln: {List.length(&2, U32, ys) == List.length(&2, U32, vs) : Nat}, +ro: Re.Room(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +ks: Ks.Same(bs, cs), +o: Gh.Only(cs, Ru.U(cs, dd)), +pa: Gw.Went(5, N.Prog.two(g), 1n+k, Ru.U(cs, dd), c1), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +s0: S.Control.is(v, 0, 0), +hp: S.Link.is(cs, N.Prog.two(g), U32.add(G.At.pieces(), Me.Bit(Bool.not(c))), p), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), wh: Wn.Where(k, N.Prog.two(g), tn, Bool.not(c), p, vs, ys),
  +sv: {La.Does(La.Save.code(), Gr.U(1n+k), Me.St{ys, c1}) == Some{Me.St{zs, w}} : Ms()}, af: Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w)) -> Ll.Now(False{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{ys, c1}, Some{cl}, cs):
  match dc kn wh:
    case Tuple{Tuple{_, Tuple{+sl, +sm}}, Tuple{_, Tuple{_, Tuple{Tuple{+c2, +c4}, _}}}} Tuple{_, Tuple{_, Tuple{_, Tuple{+hv, +hl}}}} Tuple{+wa, Tuple{+wb, +wv}}:
      +two = N.Prog.two(g)
      +l = {1n+k : Nat}
      +kc = {Ks.flip(bs, cs, ks) : Ks.Same(cs, bs)}
      +v2 = {view(two, l, cs, dd, v, c1, ro, o, vw, pa) : S.View.of(c1, l, two, V5(two, v, dd))}
      +r = {room(vs, ys, wv) : L.Room(ys)}
      +hb = {Wn.base(l, two, tn, ys, wa) : Bt.Vars.has(ys, G.Base(), Ko.Start(l, two))}
      +bk = {Wn.banked(k, Bool.not(c), p, ys, wb) : Bt.Vars.has(ys, G.Bank(), Me.Bit(Bool.not(c)))}
      (((V5(two, v, dd), (v2, link(two, l, cs, dd, v, 47n, e, ro, o, vw, {==}, {==}, Lc.of.lane(bs, cs, two, l, v, 47n, G.At.epoch(), e, sm, kc, {==}, {==}, vw, ep)))),
          (Wn.sound(Gr.U(l), Ko.Start(l, two), ys, c1, r, hb, An.ctl.raw(two, l, c1, V5(two, v, dd), v2, zero(two, l, cs, dd, v, ro, o, vw, s0))), Unit{})),
        (Kn.known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), k, tn, Bool.not(c), p, ys, c1, {==}, sl, r, Ln.fine(two, sm), low(two, k, cs, dd, c1, 2n, tn, ro, l64, Fr.low(two, 2n, {==}), pa, Ks.read(cs, bs, 0, 2, tn, kc, c2)), host(two, l, cs, dd, c1, 4, Gr.U(two), Ks.read(cs, bs, 3, 4, Gr.U(two), kc, c4), pa),
          pieces(Bool.not(c), two, k, cs, dd, c1, p, ro, l64, pa, hp), wa, wb, Wn.bank(c, ys, bk), Wa.left(vs, ys, G.Vars(), Gr.U(wd), hv, wv), Equal.trans(Nat, List.length(&2, U32, ys), List.length(&2, U32, vs), List.length(&2, U32, M.Vars(d)), ln, hl)), (Me.St{zs, w}, (sv, af))))
