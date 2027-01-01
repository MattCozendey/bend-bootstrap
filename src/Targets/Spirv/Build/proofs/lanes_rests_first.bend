# What a lane that only saves its words leaves of the rest
# ========================================================
#
# The lane 1 + k saves its words (./lanes_ready_save.bend, ./lanes_rests_save.bend), or keeps what it has saved. So no word of the slice of the first lane moves, and no buffer but control. What the state says of these stays: the question of
# the program, the program itself, the size of the buffers, and the words by which a step is measured.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sg
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/writes.bend as W
import ./lanes_boots.bend as Bo
import ./lanes_lane.bend as La
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_ready_moved.bend as Mv
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_word.bend as Pv
import ./lanes_rests_slice.bend as Rs
import ./lanes_rests_slot.bend as Mw
import ./lanes_saved.bend as Sa
import ./lanes_state.bend as S
import ./lanes_still.bend as Q
import ./lanes_still_end.bend as E
import ./lanes_still_loaded.bend as Lo
import ./lanes_went_still.bend as Sl

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Mu() -> Data:
  Maybe<&2, U32>

def Keep(+g: N.Prog, +k: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Sa.Keeps(Re.Zones(g, 1n+k, cs, Nil{}, Nil{}, Nil{}), u, w)

# The first lane
# --------------

def same(+g: N.Prog, +k: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +p: Nat, +hp: Gc.Le(1n+p, Sg.Slice.size(N.Prog.two(g))), h: Keep(g, k, cs, u, w)) -> Q.Same.at(w, u, p):
  V.same.read(u, w, 0, Gr.U(p), (%Gr.zero.l(Gr.U(p)) : Sp.Same(u, w, 0, _); V.word(g, 1n+k, Nil{}, Nil{}, Nil{}, cs, u, w, 0n, p, Unit{}, ro, {==}, {==}, hp, h)))

def words(n: Nat, +g: N.Prog, +k: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +hn: Gc.Le(n, Sg.Slice.size(N.Prog.two(g))), +h: Keep(g, k, cs, u, w)) -> Q.Words.sim(n, False{}, False{}, Sg.Slice.links(N.Prog.two(g)), u, w):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Inr{same(g, k, cs, u, w, ro, p, hn, h)}, words(p, g, k, cs, u, w, ro, K.le.trans(p, 1n+p, Sg.Slice.size(N.Prog.two(g)), K.le.succ(p, p, K.le.refl(p)), hn), h))

def low(+two: Nat, +p: Nat, +h: Gc.Le(1n+p, 128n)) -> Gc.Le(1n+p, Sg.Slice.size(two)):
  K.le.trans(1n+p, 128n, Sg.Slice.size(two), h, K.le.add(128n, Sg.Slice.links(two)))

def sim(+g: N.Prog, +k: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +sh: Sc.Shared.same(w, u), +h: Keep(g, k, cs, u, w)) -> Q.Sim(False{}, False{}, N.Prog.two(g), u, w):
  +two = N.Prog.two(g)
  (words(Sg.Slice.size(two), g, k, cs, u, w, ro, K.le.refl(Sg.Slice.size(two)), h), (Inl{(same(g, k, cs, u, w, ro, 4n, low(two, 4n, {==}), h), (same(g, k, cs, u, w, ro, 3n, low(two, 3n, {==}), h), (same(g, k, cs, u, w, ro, 2n, low(two, 2n, {==}), h), (same(g, k, cs, u, w, ro, 1n, low(two, 1n, {==}), h), (same(g, k, cs, u, w, ro, 0n, low(two, 0n, {==}), h), Unit{})))))}, sh))

def size(+g: N.Prog, +k: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), h: Keep(g, k, cs, u, w)) -> {W.Size(w, 0) == W.Size(u, 0) : Mu()}:
  Pv.size(u, w, Gr.U(0n), (%Gr.zero.l(Gr.U(0n)) : Sp.Same(u, w, 0, _); V.word(g, 1n+k, Nil{}, Nil{}, Nil{}, cs, u, w, 0n, 0n, Unit{}, ro, {==}, {==}, low(N.Prog.two(g), 0n, {==}), h)))

# The other buffers
# -----------------

def buffer(+b: U32, +u: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +w: Mm.Buffers, +a: Sc.Buffer.same(v, u, b), +c: Sc.Buffer.same(x, w, b), +d: Sc.Buffer.same(x, v, b)) -> Sc.Buffer.same(w, u, b):
  Equal.trans(Mb(), Mm.Buffers.at(w, b), Mm.Buffers.at(x, b), Mm.Buffers.at(u, b), Equal.sym(Mb(), Mm.Buffers.at(x, b), Mm.Buffers.at(w, b), c), Equal.trans(Mb(), Mm.Buffers.at(x, b), Mm.Buffers.at(v, b), Mm.Buffers.at(u, b), d, a))

def shared.of(+u: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +w: Mm.Buffers, a: Sc.Shared.same(v, u), c: Sc.Shared.same(x, w), d: Sc.Shared.same(x, v)) -> Sc.Shared.same(w, u):
  match a c d:
    case Tuple{+a1, Tuple{+a2, +a3}} Tuple{+c1, Tuple{+c2, +c3}} Tuple{+d1, Tuple{+d2, +d3}}:
      (buffer(1, u, v, x, w, a1, c1, d1), (buffer(2, u, v, x, w, a2, c2, d2), buffer(3, u, v, x, w, a3, c3, d3)))

# LEMMA
def shared(+two: Nat, +l: Nat, +u: Mm.Buffers, +w: Mm.Buffers, h: Mw.Moved(two, l, u, w)) -> Sc.Shared.same(w, u):
  match h:
    case Tuple{+v, Tuple{+x, Tuple{Tuple{+vv, +vx}, +si}}}:
      shared.of(u, v, x, w, Mv.shared.of(two, l, u, v, vv), Mv.shared.of(two, l, w, x, vx), Rs.shared(two, v, x, si))

def size.of(+u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +e: Sc.Buffer.same(w, u, b)) -> {W.Size(w, b) == W.Size(u, b) : Mu()}:
  Equal.cong(Mb(), Mu(), m => W.Size.of(m), Mm.Buffers.at(w, b), Mm.Buffers.at(u, b), e)

# LEMMA
def sizes(+u: Mm.Buffers, +w: Mm.Buffers, +z: {W.Size(w, 0) == W.Size(u, 0) : Mu()}, sh: Sc.Shared.same(w, u)) -> Bo.Sizes(u, w):
  match sh:
    case Tuple{+a, Tuple{+b, +c}}:
      (z, (size.of(u, w, 1, a), (size.of(u, w, 2, b), size.of(u, w, 3, c))))

# What the host gives
# -------------------

def whole(+u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +e: Sc.Buffer.same(w, u, b), h: M.Whole(u, b)) -> M.Whole(w, b):
  match h:
    case Tuple{+n, Tuple{+a, +p}}:
      (n, (Equal.trans(Mu(), W.Size(w, b), W.Size(u, b), Some{n}, size.of(u, w, b, e), a), p))

def read(+u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +i: U32, +e: Sc.Buffer.same(w, u, b)) -> {Me.Read(w, b, i) == Me.Read(u, b, i) : Mu()}:
  Equal.cong(Mb(), Mu(), m => Maybe.bind(&2, Mm.Buffer, U32, m, x => Me.Read.of(x, i)), Mm.Buffers.at(w, b), Mm.Buffers.at(u, b), e)

def turns(+r: Bool, +two: Nat, +kk: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +m: Q.Sim(False{}, r, two, u, w), h: Hp.Ex(U32, t => Gc.And(S.Control.is(u, 2, t), Gc.Le(M.Passes(t, two), kk)))) -> Hp.Ex(U32, t => Gc.And(S.Control.is(w, 2, t), Gc.Le(M.Passes(t, two), kk))):
  match h:
    case Tuple{+t, Tuple{+a, +b}}:
      (t, (Q.control.at(False{}, r, two, u, w, 2n, t, m, {==}, {==}, a), b))

# LEMMA
def fits(d: M.Disp, +two: Nat, +wd: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +m: Q.Sim(False{}, False{}, two, u, w), +z: {W.Size(w, 0) == W.Size(u, 0) : Mu()}, sh: Sc.Shared.same(w, u), h: M.Fits(d, two, wd, u)) -> M.Fits(d, two, wd, w):
  match d sh h:
    case M.Disp{+n, +size, +kk} Tuple{+e1, Tuple{+e2, +e3}} Tuple{+a, Tuple{+b, Tuple{Tuple{+c, +c2}, Tuple{+f, Tuple{+r, Tuple{+t, Tuple{+w1, +w2}}}}}}}:
      (a, (b, ((Equal.trans(Mu(), W.Size(w, 0), W.Size(u, 0), Some{size}, z, c), c2), (f, (Equal.trans(Mu(), Me.Read(w, 3, 4), Me.Read(u, 3, 4), Some{Gr.U(two)}, read(u, w, 3, 4, e3), r), (turns(False{}, two, kk, u, w, m, t), (whole(u, w, 1, e1, w1), whole(u, w, 2, e2, w2))))))))

# The program
# -----------

def counted(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +m: Q.Sim(False{}, False{}, two, u, w), +e: Sc.Buffer.same(w, u, 1), h: N.Counted(u)) -> N.Counted(w):
  match h:
    case (+p, (+n, (a, (c, d)))):
      (p, (n, (Q.control.at(False{}, False{}, two, u, w, 34n, p, m, {==}, {==}, a), (Equal.trans(Mu(), W.Size(w, 1), W.Size(u, 1), Some{n}, size.of(u, w, 1, e), c), d))))

# LEMMA
def loaded(g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r1: U32, +e: U32, +wd: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +m: Q.Sim(False{}, False{}, N.Prog.two(g), u, w), sh: Sc.Shared.same(w, u), h: N.Loaded(N.Turn{g, q, s, r1, e, wd}, u)) -> N.Loaded(N.Turn{g, q, s, r1, e, wd}, w):
  match g m sh h:
    case N.Prog{+ps, +k, +y, +top, +two, +ms} +m Tuple{+e1, Tuple{_, +e3}} Tuple{a, Tuple{c, Tuple{d, Tuple{t, o}}}}:
      (a, (Lo.program(q, ps, k, y, top, two, ms, u, w, e3, c), (counted(two, u, w, m, e1, d), (Lo.table(k, u, w, e3, t), o))))

# The measure
# -----------

def link(+two: Nat, +p: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +h: {Nat.is_lt(Nat.add(Sg.Slice.links(two), p), Sg.Slice.size(two)) == True{} : Bool}, +m: Q.Sim(False{}, False{}, two, u, w)) -> Sl.Keeps(two, u, w, Gr.U(p)):
  +q = Nat.add(Sg.Slice.links(two), p)
  %Gr.nat(Sg.Slice.links(two), p) : {Me.Read(u, 0, _) == Me.Read(w, 0, _) : Mu()}
  Equal.sym(Mu(), Me.Read(w, 0, Gr.U(q)), Me.Read(u, 0, Gr.U(q)), Q.same(False{}, False{}, two, u, w, q, h, {==}, m))

def at(+two: Nat, +p: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +h: Gc.Le(1n+p, 128n), +m: Q.Sim(False{}, False{}, two, u, w)) -> Sl.Keeps(two, u, w, Gr.U(p)):
  link(two, p, u, w, K.le.lt(Nat.add(Sg.Slice.links(two), p), Sg.Slice.size(two), Sg.link.word(two, p, h)), m)

# LEMMA
def still(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +m: Q.Sim(False{}, False{}, two, u, w), sh: Sc.Shared.same(w, u)) -> Sl.Same(two, u, w):
  match sh:
    case Tuple{+e1, Tuple{+e2, _}}:
      ((Equal.sym(Mb(), Mm.Buffers.at(w, 1), Mm.Buffers.at(u, 1), e1), (Equal.sym(Mb(), Mm.Buffers.at(w, 2), Mm.Buffers.at(u, 2), e2), Equal.sym(Mu(), Me.Read(w, 0, Gr.U(34n)), Me.Read(u, 0, Gr.U(34n)), Q.same(False{}, False{}, two, u, w, 34n, K.le.lt(34n, Sg.Slice.size(two), low(two, 34n, {==})), {==}, m)))),
        ((at(two, 49n, u, w, {==}, m), (at(two, 100n, u, w, {==}, m), at(two, 57n, u, w, {==}, m))), (at(two, 127n, u, w, {==}, m), (at(two, 121n, u, w, {==}, m), at(two, 124n, u, w, {==}, m)))))

# ALL OF IT. cs: the cells of the state
def Rest(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Q.Sim(False{}, False{}, two, u, w), Gc.And({W.Size(w, 0) == W.Size(u, 0) : Mu()}, Sc.Shared.same(w, u)))

def rest(+g: N.Prog, +k: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +h: Keep(g, k, cs, u, w), m: Mw.Moved(N.Prog.two(g), 1n+k, u, w)) -> Rest(N.Prog.two(g), u, w):
  +sh = {shared(N.Prog.two(g), 1n+k, u, w, m) : Sc.Shared.same(w, u)}
  (sim(g, k, cs, u, w, ro, sh, h), (size(g, k, cs, u, w, ro, h), sh))

def short(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, h: Rest(two, u, w)) -> Sl.Keeps(two, u, w, G.At.short()):
  match h:
    case Tuple{+m, _}:
      at(two, 89n, u, w, {==}, m)
