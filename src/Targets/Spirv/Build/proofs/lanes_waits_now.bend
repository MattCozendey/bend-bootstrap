# After the pass of a lane that found no result: what it knows
# ============================================================
#
# LEMMA now: Now of ./lanes_left_law.bend for a lane that has no turns, from the variables of ./lanes_waits_vars.bend and from the save with the state after it. LEMMA ended: the pass has one end, and there the lane has no turns.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/lens.bend as Le
import ./lanes_after_at.bend as At
import ./lanes_first_knows.bend as Fk
import ./lanes_kept_same.bend as Ks
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as La
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_facts.bend as Fa
import ./lanes_left_law.bend as Ll
import ./lanes_left_pass.bend as Lp
import ./lanes_left_which.bend as Lh
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_rests_known.bend as Kn
import ./lanes_rests_regs.bend as Rr
import ./lanes_state.bend as S
import ./lanes_stay_ways.bend as Wz
import ./lanes_steps.bend as T
import ./lanes_waits_open.bend as O
import ./lanes_waits_save.bend as Sa

def Xs() -> Data:
  List<&2, U32>

def Out() -> Data:
  Maybe<&2, Me.St>

# The end of the pass
# -------------------

def quiet(q: Bool, +zs: Xs(), +a: Bt.Vars.has(zs, Ma.Run(), 0), h: Bt.Vars.has(zs, Ma.Run(), Me.Bit(q))) -> {False{} == q : Bool}:
  match q h:
    case False{} _:
      {==}
    case True{} h:
      K.ft({False{} == True{} : Bool}, Equal.cong(U32, Bool, x => U32.is_eq(x, 0), 0, 1, K.some.inj(U32, 0, 1, Equal.trans(Maybe<&2, U32>, Some{0}, Me.At(U32, zs, Ma.Run(), 0), Some{1}, Equal.sym(Maybe<&2, U32>, Me.At(U32, zs, Ma.Run(), 0), Some{0}, a), h))))

def one.of(+m: Out(), +x: Me.St, +y: Me.St, a: {m == Some{x} : Out()}, b: {m == Some{y} : Out()}) -> {x == y : Me.St}:
  K.some.inj(Me.St, x, y, Equal.trans(Out(), Some{x}, m, Some{y}, Equal.sym(Out(), m, Some{x}, a), b))

# LEMMA
def ended(+h: La.Here, +wc: Wz.Cells(), +u0: Mm.Buffers, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +zs: Xs(), +y: Me.St, +q: Bool, +a: {Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == Some{Me.St{zs, bs}} : Out()}, +r0: Bt.Vars.has(zs, Ma.Run(), 0), +run: {La.Run(Pa.Pass(), n, Me.St{vs, bs}) == Some{y} : Out()}, +v: La.Var(y, Ma.Run(), Me.Bit(q)), w: Ll.Now(False{}, h, Me.St{zs, bs}, wc, u0)) -> Ll.Now(q, h, y, wc, u0):
  +e = {one.of(Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), Me.St{zs, bs}, y, a, run) : {Me.St{zs, bs} == y : Me.St}}
  %e : Ll.Now(q, h, _, wc, u0)
  %quiet(q, zs, r0, (%Equal.sym(Me.St, Me.St{zs, bs}, y, e) : La.Var(_, Ma.Run(), Me.Bit(q)); v)) : Ll.Now(_, h, Me.St{zs, bs}, wc, u0)
  w

# What it knows
# -------------

def Where(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +vs: Xs(), +zs: Xs()) -> Data:
  Gc.And(L.Has.all(Lv.Where(1n+k, two, tn), zs), Gc.And(L.Has.all(Kn.Lent(1n+k, b, p), zs), Bt.Vars.has(zs, G.Vars(), T.D(vs, G.Vars()))))

def placed(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +rv: U32, +v: Mm.Buffers, +vs: Xs(), +zs: Xs(), h: Sa.Fin(k, two, tn, b, p, j, rv, v, vs, zs)) -> Where(k, two, tn, b, p, vs, zs):
  match h:
    case Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, Tuple{+a5, Tuple{+a6, Tuple{+b1, Tuple{+b2, Tuple{+b3, Tuple{+b4, Tuple{+b5, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+va, _}}}}}}}}}}}}}}}}}}}}}}}}:
      ((a1, (a2, (a3, (a4, (a5, (a6, Unit{})))))), ((b1, (b2, (b3, (b4, (b5, Unit{}))))), va))

def bank(c: Bool, +zs: Xs(), h: Bt.Vars.has(zs, G.Bank(), Me.Bit(Bool.not(c)))) -> Bt.Vars.has(zs, G.Bank(), N.Other(Me.Bit(c))):
  %Lh.turn(c) : Bt.Vars.has(zs, G.Bank(), _)
  h

def banked(+k: Nat, +b: Bool, +p: U32, +zs: Xs(), h: L.Has.all(Kn.Lent(1n+k, b, p), zs)) -> Bt.Vars.has(zs, G.Bank(), Me.Bit(b)):
  (a, _) = h
  a

def base(+l: Nat, +two: Nat, +tn: U32, +zs: Xs(), h: L.Has.all(Lv.Where(l, two, tn), zs)) -> Bt.Vars.has(zs, G.Base(), Ko.Start(l, two)):
  (_, (a, _)) = h
  a

def sound(+n: U32, +s: U32, +zs: Xs(), +bs: Mm.Buffers, +r: L.Room(zs), +hb: Bt.Vars.has(zs, G.Base(), s), +h0: {Me.Read(bs, 0, U32.add(s, 0)) == Some{0} : Maybe<&2, U32>}) -> La.Sound(n, Me.St{zs, bs}):
  %Equal.sym(U32, La.Ask(Sh.Exp.at{0, G.K(0)}, n, Me.St{zs, bs}), 0, Fk.ask(zs, bs, Sh.Exp.at{0, G.K(0)}, n, 0, r, Rr.word(s, 0, 0, n, zs, bs, hb, h0))) : {U32.is_ne(_, 0) == False{} : Bool}
  {==}

def After(+h: La.Here, +zs: Xs(), +bs: Mm.Buffers, +wc: Wz.Cells(), +u0: Mm.Buffers) -> Type:
  Sigma<&2, &1, Me.St, y => {La.Does(La.Save.code(), La.Here.n(h), Me.St{zs, bs}) == Some{y} : Out()} & At.After(True{}, h, wc, u0, C.St.bs(y))>

def join(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +tn: U32, +p: U32, +v: Mm.Buffers, +zs: Xs(), +r: L.Room(zs), +ln: {List.length(&2, U32, zs) == List.length(&2, U32, vs) : Nat}, +ks: Ks.Same(bs, cs), +hp: S.Link.is(cs, N.Prog.two(g), U32.add(G.At.pieces(), Me.Bit(Bool.not(c))), p), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +s0: S.Control.is(v, 0, 0),
  dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), wh: Where(k, N.Prog.two(g), tn, Bool.not(c), p, vs, zs), sv: After(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), zs, bs, Some{cl}, cs)) -> Ll.Now(False{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{zs, bs}, Some{cl}, cs):
  match dc kn wh:
    case Tuple{Tuple{_, Tuple{+sl, +sm}}, Tuple{_, Tuple{_, Tuple{Tuple{+c2, +c4}, _}}}} Tuple{_, Tuple{_, Tuple{_, Tuple{+hv, +hn}}}} Tuple{+wa, Tuple{+wb, +wc}}:
      +two = N.Prog.two(g)
      +h = {O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us) : La.Here}
      ((ep, (sound(Gr.U(1n+k), Ko.Start(1n+k, two), zs, bs, r, base(1n+k, two, tn, zs, wa), Sa.raw(two, 1n+k, 0n, 0, cs, bs, v, {==}, Ks.flip(bs, cs, ks), vw, s0)), Unit{})),
        (Kn.known(h, k, tn, Bool.not(c), p, zs, bs, {==}, sl, r, Ln.fine(two, sm), c2, c4, Ks.read(bs, cs, 0, U32.add(Gr.U(Sl.Slice.links(two)), U32.add(G.At.pieces(), Me.Bit(Bool.not(c)))), p, ks, hp), wa, wb, bank(c, zs, banked(k, Bool.not(c), p, zs, wb)), Sa.left(vs, zs, G.Vars(), Gr.U(wd), hv, wc),
          Equal.trans(Nat, List.length(&2, U32, zs), List.length(&2, U32, vs), List.length(&2, U32, M.Vars(d)), ln, hn)), sv))

# LEMMA
def now(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +tn: U32, +p: U32, +i: Nat, +rv: U32, +v: Mm.Buffers, +zs: Xs(), +en: Le.Enough(vs), +ln: {List.length(&2, U32, zs) == List.length(&2, U32, vs) : Nat}, +ks: Ks.Same(bs, cs), +hp: S.Link.is(cs, N.Prog.two(g), U32.add(G.At.pieces(), Me.Bit(Bool.not(c))), p), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +s0: S.Control.is(v, 0, 0),
  +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +fn: Sa.Fin(k, N.Prog.two(g), tn, Bool.not(c), p, i, rv, v, vs, zs), sv: After(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), zs, bs, Some{cl}, cs)) -> Ll.Now(False{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{zs, bs}, Some{cl}, cs):
  join(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, tn, p, v, zs, Lp.many(vs, zs, en, ln), ln, ks, hp, ep, vw, s0, dc, kn, placed(k, N.Prog.two(g), tn, Bool.not(c), p, i, rv, v, vs, zs, fn), sv)
