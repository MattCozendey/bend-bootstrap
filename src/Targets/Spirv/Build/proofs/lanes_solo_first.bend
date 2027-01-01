# A dispatch of the first module before the first call
# ====================================================
#
# LAW `first`: from the state that the host leaves (Body of lanes_solo_host.bend, which is Solo without marks) the first lane runs a dispatch of the machine. Either it ends, and the state is there again with a shorter Way, for the host to
# answer (Asked); or the first call of the turn comes in it (Came of lanes_solo_turns.bend). The other lanes do nothing in this module (`others` of ../../Machine/proofs/wait.bend).

import ../../../../Compiler/Select/proofs/sim_spec.bend as Sx
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/impl.bend as Sh0
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as Ss
import ../../Shader/proofs/loop.bend as Lo
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Sw
import ../../Machine/proofs/together_marks.bend as Mz
import ../../Machine/proofs/host/fresh.bend as Hf
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rest.bend as Re
import ../../Machine/proofs/host/low.bend as Lw
import ../../Machine/proofs/host/over.bend as Ov
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_solo.bend as So
import ./lanes_solo_host.bend as Sh
import ./lanes_first_rest.bend as Fr
import ./lanes_first_turn.bend as Ft
import ./lanes_solo_turns.bend as Tn

def Mst() -> Data:
  Maybe<&2, Me.St>

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# The start
# ---------

# the variables that a dispatch with 1 + n turns starts with
def Vs(z: S.Cpu, +two: Nat, +n: U32) -> B.Vars():
  match z:
    case S.Cpu{pc, +fp, alt, sp, acc}:
      Re.Woken(n, pc, fp, alt, sp, Gr.U(two), acc)

def runs(z: S.Cpu, +two: Nat, +n: U32) -> B.Runs(Vs(z, two, n), two, z, n):
  match z:
    case S.Cpu{_, +fp, _, _, _}:
      ({==}, (({==}, ({==}, ({==}, ({==}, {==})))), ({==}, ({==}, {==}))))

def there(+fp: U32, h: {U32.is_eq(fp, 0) == False{} : Bool}) -> {U32.is_ne(fp, 0) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(fp, 0), False{}, h) : {Bool.not(_) == True{} : Bool}
  {==}

def start(z: S.Cpu, +two: Nat, +n: U32, +v: Mm.Buffers, +cs: Mm.Buffers, +f: A.Fits(two), +w: S.View.of(cs, 0n, two, v), h: S.Cpu.saved(z, v), p: S.Placed(z), r2: S.Control.is(cs, 2, n), r4: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Mu()}) -> {Md.Load(cs) == Some{Me.St{Vs(z, two, n), cs}} : Mst()}:
  match z h p:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, h5}}}} q:
      Re.wakes(cs, n, pc, fp, alt, sp, Gr.U(two), acc, there(fp, q), r2, r4, A.view.read(v, cs, two, 6, pc, f, w, h1), A.view.read(v, cs, two, 7, fp, f, w, h2), A.view.read(v, cs, two, 8, alt, f, w, h3), A.view.read(v, cs, two, 9, sp, f, w, h4), A.view.read(v, cs, two, 10, acc, f, w, h5))

# The end
# -------

# the lane saves its registers
def Saves(y: S.Cpu, +w: Mm.Buffers) -> Mm.Buffers:
  match y:
    case S.Cpu{pc, fp, alt, sp, acc}:
      Sv.Spirv.with_control(Sv.Spirv.with_control(Sv.Spirv.with_control(Sv.Spirv.with_control(Sv.Spirv.with_control(w, 6, pc), 7, fp), 8, alt), 9, sp), 10, acc)

def Wrote5(y: S.Cpu, +w: Mm.Buffers) -> Data:
  match y:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      Gc.And(Re.Saved(w, pc, fp, alt, sp, acc, Saves(S.Cpu{pc, fp, alt, sp, acc}, w)), Lw.Lows(Ov.Keeps(pc, fp, alt, sp, acc), w, Saves(S.Cpu{pc, fp, alt, sp, acc}, w)))

def writes(y: S.Cpu, +w: Mm.Buffers, +g: Lw.Big(w)) -> Wrote5(y, w):
  match y:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      +m1 = Sv.Spirv.with_control(w, 6, pc)
      +w1 = Lw.wrote(w, 6, pc, g, {==})
      +g1 = Lw.big.move(w, m1, g, W.size(w, 0, 6, pc, m1, 0, w1))
      +m2 = Sv.Spirv.with_control(m1, 7, fp)
      +w2 = Lw.wrote(m1, 7, fp, g1, {==})
      +g2 = Lw.big.move(m1, m2, g1, W.size(m1, 0, 7, fp, m2, 0, w2))
      +m3 = Sv.Spirv.with_control(m2, 8, alt)
      +w3 = Lw.wrote(m2, 8, alt, g2, {==})
      +g3 = Lw.big.move(m2, m3, g2, W.size(m2, 0, 8, alt, m3, 0, w3))
      +m4 = Sv.Spirv.with_control(m3, 9, sp)
      +w4 = Lw.wrote(m3, 9, sp, g3, {==})
      +g4 = Lw.big.move(m3, m4, g3, W.size(m3, 0, 9, sp, m4, 0, w4))
      +m5 = Sv.Spirv.with_control(m4, 10, acc)
      +w5 = Lw.wrote(m4, 10, acc, g4, {==})
      ((m1, (m2, (m3, (m4, (w1, (w2, (w3, (w4, w5)))))))),
        (m1, ({==}, (w1, (m2, ({==}, (w2, (m3, ({==}, (w3, (m4, ({==}, (w4, (m5, ({==}, (w5, {==}))))))))))))))))

# one of them in the code
def put(+i: U32, +var: U32, +x: U32, +d: Sh0.Code, +ws: B.Vars(), +m: Mm.Buffers, +m1: Mm.Buffers, +s: Me.St, e: S.Vars.has(ws, var, x), g: Re.Wrote(m, i, x, m1), h: {Me.Code.run(d, 0, 0, 0, ws, m1) == Some{s} : Mst()}) -> {Me.Code.run(Ma.Put(0, Ma.K(i), Ma.V(var), d), 0, 0, 0, ws, m) == Some{s} : Mst()}:
  %Equal.sym(Mu(), Me.At(U32, ws, var, 0), Some{x}, e) : {Maybe.bind(&2, U32, Me.St, _, y => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, 0, i, y), cs => Me.Code.run(d, 0, 0, 0, ws, cs))) == Some{s} : Mst()}
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(m, 0, i, x), Some{m1}, g) : {Maybe.bind(&2, Mm.Buffers, Me.St, _, cs => Me.Code.run(d, 0, 0, 0, ws, cs)) == Some{s} : Mst()}
  h

def save(y: S.Cpu, +ws: B.Vars(), +w: Mm.Buffers, c: S.Vars.cpu(ws, y), h: Wrote5(y, w)) -> {Me.Code.run(Ma.Machine.save(), 0, 0, 0, ws, w) == Some{Me.St{ws, Saves(y, w)}} : Mst()}:
  match y c h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{c1, Tuple{c2, Tuple{c3, Tuple{c4, c5}}}} Tuple{Tuple{+m1, Tuple{+m2, Tuple{+m3, Tuple{+m4, Tuple{w1, Tuple{w2, Tuple{w3, Tuple{w4, w5}}}}}}}}, _}:
      +m5 = Saves(S.Cpu{pc, fp, alt, sp, acc}, w)
      +t = {Me.St{ws, m5} : Me.St}
      +d5 = Ma.End()
      +d4 = Ma.Put(0, Ma.K(10), Ma.V(Ma.Acc()), d5)
      +d3 = Ma.Put(0, Ma.K(9), Ma.V(Ma.Sp()), d4)
      +d2 = Ma.Put(0, Ma.K(8), Ma.V(Ma.Alt()), d3)
      +d1 = Ma.Put(0, Ma.K(7), Ma.V(Ma.Fp()), d2)
      put(6, Ma.Pc(), pc, d1, ws, w, m1, t, c1, w1, put(7, Ma.Fp(), fp, d2, ws, m1, m2, t, c2, w2, put(8, Ma.Alt(), alt, d3, ws, m2, m3, t, c3, w3, put(9, Ma.Sp(), sp, d4, ws, m3, m4, t, c4, w4, put(10, Ma.Acc(), acc, d5, ws, m4, m5, t, c5, w5, {==})))))

# what it leaves
def saved(y: S.Cpu, +w: Mm.Buffers, h: Wrote5(y, w)) -> S.Cpu.saved(y, Saves(y, w)):
  match y h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{a, _}:
      Ov.saved(w, pc, fp, alt, sp, acc, Saves(S.Cpu{pc, fp, alt, sp, acc}, w), a)

def far(y: S.Cpu, +w: Mm.Buffers, +j: U32, +o: {U32.is_lt(j, 12) == False{} : Bool}, h: Wrote5(y, w)) -> {Me.Read(w, 0, j) == Me.Read(Saves(y, w), 0, j) : Mu()}:
  match y h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{_, l}:
      +u = Saves(S.Cpu{pc, fp, alt, sp, acc}, w)
      Equal.sym(Mu(), Me.Read(u, 0, j), Me.Read(w, 0, j), Lw.other(Ov.Keeps(pc, fp, alt, sp, acc), w, u, 0, j, l, (%Equal.sym(Bool, U32.is_lt(j, 12), False{}, o) : {Bool.or(Bool.not(True{}), Bool.not(_)) == True{} : Bool}; {==})))

# the word j, which is none of them
def near(y: S.Cpu, +w: Mm.Buffers, +j: U32, +a1: Ov.Yes(W.Apart(0, 6, 0, j)), +a2: Ov.Yes(W.Apart(0, 7, 0, j)), +a3: Ov.Yes(W.Apart(0, 8, 0, j)), +a4: Ov.Yes(W.Apart(0, 9, 0, j)), +a5: Ov.Yes(W.Apart(0, 10, 0, j)), h: Wrote5(y, w)) -> {Me.Read(w, 0, j) == Me.Read(Saves(y, w), 0, j) : Mu()}:
  match y h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{Tuple{+m1, Tuple{+m2, Tuple{+m3, Tuple{+m4, Tuple{w1, Tuple{w2, Tuple{w3, Tuple{w4, w5}}}}}}}}, _}:
      +u = Saves(S.Cpu{pc, fp, alt, sp, acc}, w)
      +rr : Mu() = Me.Read(w, 0, j)
      Equal.sym(Mu(), Me.Read(u, 0, j), rr, Equal.trans(Mu(), Me.Read(u, 0, j), Me.Read(m4, 0, j), rr, W.other(m4, 0, 10, acc, u, 0, j, w5, a5), Equal.trans(Mu(), Me.Read(m4, 0, j), Me.Read(m3, 0, j), rr, W.other(m3, 0, 9, sp, m4, 0, j, w4, a4),
        Equal.trans(Mu(), Me.Read(m3, 0, j), Me.Read(m2, 0, j), rr, W.other(m2, 0, 8, alt, m3, 0, j, w3, a3), Equal.trans(Mu(), Me.Read(m2, 0, j), Me.Read(m1, 0, j), rr, W.other(m1, 0, 7, fp, m2, 0, j, w2, a2), W.other(w, 0, 6, pc, m1, 0, j, w1, a1))))))

# control is no other buffer
def beside(y: S.Cpu, +w: Mm.Buffers, +c: U32, +o: {U32.is_eq(c, 0) == False{} : Bool}) -> {Mm.Buffers.at(w, c) == Mm.Buffers.at(Saves(y, w), c) : MB()}:
  match y:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      +m1 = Sv.Spirv.with_control(w, 6, pc)
      +m2 = Sv.Spirv.with_control(m1, 7, fp)
      +m3 = Sv.Spirv.with_control(m2, 8, alt)
      +m4 = Sv.Spirv.with_control(m3, 9, sp)
      +u = Sv.Spirv.with_control(m4, 10, acc)
      Equal.sym(MB(), Mm.Buffers.at(u, c), Mm.Buffers.at(w, c), Equal.trans(MB(), Mm.Buffers.at(u, c), Mm.Buffers.at(m4, c), Mm.Buffers.at(w, c), Bh.other(m4, 10, acc, c, o), Equal.trans(MB(), Mm.Buffers.at(m4, c), Mm.Buffers.at(m3, c), Mm.Buffers.at(w, c), Bh.other(m3, 9, sp, c, o),
        Equal.trans(MB(), Mm.Buffers.at(m3, c), Mm.Buffers.at(m2, c), Mm.Buffers.at(w, c), Bh.other(m2, 8, alt, c, o), Equal.trans(MB(), Mm.Buffers.at(m2, c), Mm.Buffers.at(m1, c), Mm.Buffers.at(w, c), Bh.other(m1, 7, fp, c, o), Bh.other(w, 6, pc, c, o))))))

# n words from i on
def words(n: Nat, +y: S.Cpu, +w: Mm.Buffers, +i: Nat, +hi: Gc.Le(12n, i), +f: S.Yes(Nm.fits(Nu.n32(), Nat.add(i, n))), +h: Wrote5(y, w)) -> S.Words.both(n, w, 0, i, Saves(y, w), 0, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +fp : S.Yes(Nm.fits(Nu.n32(), Nat.add(i, p))) = Nm.fits.le(Nu.n32(), Nat.add(i, p), Nat.add(i, 1n+p), Ft.less(i, p, Nat.add(i, 1n+p), K.le.refl(Nat.add(i, 1n+p))), f)
      (far(y, w, Gr.U(Nat.add(i, p)), Ft.no.lt(Nat.add(i, p), 12n, fp, {==}, K.le.trans(12n, i, Nat.add(i, p), hi, K.le.add(i, p))), h), words(p, y, w, i, hi, fp, h))

def saves.size(y: S.Cpu, +w: Mm.Buffers) -> B.Same.size(w, Saves(y, w), 0):
  match y:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      +m1 = Sv.Spirv.with_control(w, 6, pc)
      +m2 = Sv.Spirv.with_control(m1, 7, fp)
      +m3 = Sv.Spirv.with_control(m2, 8, alt)
      +m4 = Sv.Spirv.with_control(m3, 9, sp)
      +m5 = Sv.Spirv.with_control(m4, 10, acc)
      B.size.back(w, m1, m5, 0, Hf.size(w, 6, pc), B.size.back(m1, m2, m5, 0, Hf.size(m1, 7, fp), B.size.back(m2, m3, m5, 0, Hf.size(m2, 8, alt), B.size.back(m3, m4, m5, 0, Hf.size(m3, 9, sp), Hf.size(m4, 10, acc)))))

# LEMMA: what may come after it may come before it
def back(+keep: Bool, +two: Nat, +y: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +f: A.Fits(two), +h: Wrote5(y, w), n: So.Near(keep, two, Saves(y, w), u)) -> So.Near(keep, two, w, u):
  ((e0, sz), (k, ((a1, (a2, (a3, a4))), ((p1, p2), ((l4, lm), (g1, (g2, e3))))))) = n
  +v = Saves(y, w)
  +o = Sl.Slice.links(two)
  +es = {Equal.cong(MB(), Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(w, 1), Mm.Buffers.at(v, 1), beside(y, w, 1, {==})) : {W.Size(w, 1) == W.Size(v, 1) : Maybe<&2, U32>}}
  +fl : S.Yes(Nm.fits(Nu.n32(), o)) = Nm.fits.le(Nu.n32(), o, Sl.Slice.size(two), A.link.all(two), A.size.fits(two, f))
  ((Equal.trans(Mu(), Me.Read(w, 0, 0), Me.Read(v, 0, 0), Me.Read(u, 0, 0), near(y, w, 0, {==}, {==}, {==}, {==}, {==}, h), e0), B.size.back(w, v, u, 0, saves.size(y, w), sz)),
    (Bh.low.back(keep, w, v, u, es, Inr{(near(y, w, 4, {==}, {==}, {==}, {==}, {==}, h), (near(y, w, 3, {==}, {==}, {==}, {==}, {==}, h), Unit{}))}, k),
      ((Bh.both.trans(18n, w, v, u, 16n, words(18n, y, w, 16n, {==}, {==}, h), a1), (Bh.both.trans(3n, w, v, u, 35n, words(3n, y, w, 35n, {==}, {==}, h), a2), (Bh.both.trans(7n, w, v, u, 39n, words(7n, y, w, 39n, {==}, {==}, h), a3),
          Bh.both.trans(Nat.sub(o, 50n), w, v, u, 50n, words(Nat.sub(o, 50n), y, w, 50n, {==}, (%Equal.sym(Nat, Nat.add(50n, Nat.sub(o, 50n)), o, K.le.sub(50n, o, {==})) : S.Yes(Nm.fits(Nu.n32(), _)); fl), h), a4)))),
        ((Bh.count.back(Unit, Unit, w, v, u, far(y, w, 34, {==}, h), es, t => t, p1), Bh.pages.back.of(w, v, u, 38, 2, far(y, w, 38, {==}, h), p2)),
          ((Bh.both.trans(4n, w, v, u, Nat.add(o, 96n), words(4n, y, w, Nat.add(o, 96n), {==}, (%Equal.sym(Nat, Nat.add(Nat.add(o, 96n), 4n), Nat.add(o, 100n), K.add.assoc(o, 96n, 4n)) : S.Yes(Nm.fits(Nu.n32(), _)); A.link.fits(100n, two, f, {==})), h), l4), Equal.trans(Maybe<&2, U32>, S.Link(w, two, G.At.mode()), S.Link(v, two, G.At.mode()), S.Link(u, two, G.At.mode()), Bh.mode.same(two, w, v, words(1n, y, w, Nat.add(o, 49n), {==}, (%Equal.sym(Nat, Nat.add(Nat.add(o, 49n), 1n), Nat.add(o, 50n), K.add.assoc(o, 49n, 1n)) : S.Yes(Nm.fits(Nu.n32(), _)); A.link.fits(50n, two, f, {==})), h)), lm)),
            (Bh.memory.back(two, w, v, u, (far(y, w, G.Reg.base(), {==}, h), Bh.mode.same(two, w, v, words(1n, y, w, Nat.add(o, 49n), {==}, (%Equal.sym(Nat, Nat.add(Nat.add(o, 49n), 1n), Nat.add(o, 50n), K.add.assoc(o, 49n, 1n)) : S.Yes(Nm.fits(Nu.n32(), _)); A.link.fits(50n, two, f, {==})), h))), beside(y, w, 1, {==}), g1), (Bh.arrays.back(w, v, u, beside(y, w, 2, {==}), g2), Equal.trans(MB(), Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(u, 3), beside(y, w, 3, {==}), e3))))))))

def way(k: Nat, +d: B.Driver, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +y: S.Cpu, +w: Mm.Buffers, +f: A.Fits(N.Prog.two(g)), +h: Wrote5(y, w), x: So.Way(k, d, g, fx, s, keep, o, xs, z, w)) -> So.Way(k, d, g, fx, s, keep, o, xs, z, Saves(y, w)):
  match k x:
    case 0n no:
      no
    case 1n+p Tuple{t, c}:
      (t, +u => n => c(u)(back(keep, N.Prog.two(g), y, w, u, f, h, n)))

# What stays of the view
# ----------------------

def Behind(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  S.Words.both(128n, v, 0, Sl.Slice.links(two), w, 0, Sl.Slice.links(two))

def link(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +i: U32, +x: U32, +b: Behind(two, v, w), +j: S.Yes(Nat.is_lt(U32.to_nat(i), 128n)), h: S.Link.is(v, two, i, x)) -> S.Link.is(w, two, i, x):
  +o = Sl.Slice.links(two)
  +k = U32.to_nat(i)
  +e : {U32.add(Gr.U(o), i) == Gr.U(Nat.add(o, k)) : U32} = Equal.trans(U32, U32.add(Gr.U(o), i), U32.add(Gr.U(o), Gr.U(k)), Gr.U(Nat.add(o, k)), Equal.cong(U32, U32, y => U32.add(Gr.U(o), y), i, Gr.U(k), Equal.trans(U32, i, U32.from_nat(k), Gr.U(k), Equal.sym(U32, U32.from_nat(k), i, Na.from.to(i)), Nm.u32.from(k))), Gr.add.nat(o, k))
  Equal.trans(Mu(), S.Link(w, two, i), S.Link(v, two, i), Some{x}, (%Equal.sym(U32, U32.add(Gr.U(o), i), Gr.U(Nat.add(o, k)), e) : {Me.Read(w, 0, _) == Me.Read(v, 0, _) : Mu()};
    Equal.sym(Mu(), Me.Read(v, 0, Gr.U(Nat.add(o, k))), Me.Read(w, 0, Gr.U(Nat.add(o, k))), Bh.both.at(128n, k, v, 0, o, w, j, b))), h)

def quiet(+two: Nat, +e: U32, +v: Mm.Buffers, +w: Mm.Buffers, +b: Behind(two, v, w), h: B.Root.quiet(two, e, v)) -> B.Root.quiet(two, e, w):
  ((h1, (h2, (h3, (h5, h6)))), (((h7, he), ((+m0, (h8, cm)), (h9, l))), ((+c, (h10, m)), (h11, (h12, (h13, (h80, (h84, (+ln, (h57, l6)))))))))) = h
  ((link(v, w, two, 17, 0, b, {==}, h1), (link(v, w, two, 20, 0, b, {==}, h2), (link(v, w, two, 21, 0, b, {==}, h3), (link(v, w, two, 44, 0, b, {==}, h5), link(v, w, two, 45, 0, b, {==}, h6))))),
    (((link(v, w, two, G.At.park(), 0, b, {==}, h7), link(v, w, two, G.At.echo(), 0, b, {==}, he)), ((m0, (link(v, w, two, G.At.mode(), m0, b, {==}, h8), cm)), (link(v, w, two, G.At.epoch(), e, b, {==}, h9), l))),
      ((c, (link(v, w, two, G.At.class(), c, b, {==}, h10), m)), (link(v, w, two, G.At.ground(), 0, b, {==}, h11), (link(v, w, two, G.At.hole(), 0, b, {==}, h12), (link(v, w, two, G.At.last(), 0, b, {==}, h13), (link(v, w, two, G.At.used(), 0, b, {==}, h80), (link(v, w, two, G.At.away.now(), 0, b, {==}, h84), (ln, (link(v, w, two, G.At.less(), ln, b, {==}, h57), l6))))))))))

def blank(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +b: Behind(two, v, w), h: So.Blank(v, two)) -> So.Blank(w, two):
  (q, (x, y)) = h
  (quiet(two, 0, v, w, b, q), (link(v, w, two, G.At.asks(), 0, b, {==}, x), link(v, w, two, G.At.short(), 0, b, {==}, y)))

def memory(+v: Mm.Buffers, +w: Mm.Buffers, +e: {Mz.Sizes(w) == Mz.Sizes(v) : Tr.Tree<U32>}, h: B.Memory(v)) -> B.Memory(w):
  Bh.memory.size(w, v, Equal.trans(Mu(), W.Size(w, 1), Tr.Tree.get(U32, Mz.Sizes(w), 1), W.Size(v, 1), Equal.sym(Mu(), Tr.Tree.get(U32, Mz.Sizes(w), 1), W.Size(w, 1), Mz.size.at(w, 1)),
    Equal.trans(Mu(), Tr.Tree.get(U32, Mz.Sizes(w), 1), Tr.Tree.get(U32, Mz.Sizes(v), 1), W.Size(v, 1), Equal.cong(Tr.Tree<U32>, Mu(), t => Tr.Tree.get(U32, t, 1), Mz.Sizes(w), Mz.Sizes(v), e), Mz.size.at(v, 1))), h)

def memory.saves(+y: S.Cpu, +w: Mm.Buffers, h: B.Memory(w)) -> B.Memory(Saves(y, w)):
  Bh.memory.size(Saves(y, w), w, Equal.cong(MB(), Mu(), m => W.Size.of(m), Mm.Buffers.at(Saves(y, w), 1), Mm.Buffers.at(w, 1), Equal.sym(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(Saves(y, w), 1), beside(y, w, 1, {==}))), h)

def moved(+y: S.Cpu, +w: Mm.Buffers, +i: U32, +x: U32, e: {Me.Read(w, 0, i) == Me.Read(Saves(y, w), 0, i) : Mu()}, h: S.Control.is(w, i, x)) -> S.Control.is(Saves(y, w), i, x):
  %e : {_ == Some{x} : Mu()}
  h

def count.saves(+y: S.Cpu, +w: Mm.Buffers, +g: Wrote5(y, w), h: B.Count.zero(w)) -> B.Count.zero(Saves(y, w)):
  match h:
    case Inl{z}:
      Inl{moved(y, w, G.Reg.start(), 0, far(y, w, G.Reg.start(), {==}, g), z)}
    case Inr{Tuple{z, Tuple{m, q}}}:
      Inr{(moved(y, w, G.Reg.base(), G.Start.bytes(), far(y, w, G.Reg.base(), {==}, g), z), ((%Equal.cong(MB(), Mu(), m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, 128)), Mm.Buffers.at(w, 1), Mm.Buffers.at(Saves(y, w), 1), beside(y, w, 1, {==})) : {_ == Some{0} : Mu()}; m), Bh.arrays.there(w, Saves(y, w), Equal.sym(MB(), Mm.Buffers.at(w, 2), Mm.Buffers.at(Saves(y, w), 2), beside(y, w, 2, {==})), q)))}

def five.saves(+y: S.Cpu, +w: Mm.Buffers, +g: Wrote5(y, w), h: S.Control.is(w, 5, 0)) -> S.Control.is(Saves(y, w), 5, 0):
  moved(y, w, 5, 0, near(y, w, 5, {==}, {==}, {==}, {==}, {==}, g), h)

# The dispatch
# ------------

def Run(+m: Nat, +cs: Mm.Buffers) -> Mst():
  Ss.Shader.run(Ma.Machine.shader(), m, 0, cs)

# the first lane has started, and does its loop
def Works(+m: Nat, +cs: Mm.Buffers) -> Mst():
  Me.St.then(Md.Load(cs), vs => bs => Tn.Loop(m, vs, bs))

# the dispatch ends, and leaves the buffers u for the host. The Way is shorter. It wrote no word of control behind its machine (Tail), and not the program (`machine` of ../../Machine/proofs/code_kept.bend)
def Ends(+k: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +r: U32, +w: Nat, +xs: Md.Bytes(), +m: Nat, +cs: Mm.Buffers) -> Type:
  Sigma<B.Vars(), ws => Sigma<Mm.Buffers, u => Gc.And({Run(m, cs) == Some{Me.St{ws, u}} : Mst()}, Fr.Tail(N.Prog.two(g), cs, u)) & Sigma<Nat, j => Gc.Le(1n+j, k) & Sh.Asked(j, d, o, g, fx, s, r, w, xs, u)>>>

# v has the program of cs, and its memory and arrays are as long
def Shares(+v: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And({Mm.Buffers.at(v, 3) == Mm.Buffers.at(cs, 3) : MB()}, Gc.And({W.Size(v, 1) == W.Size(cs, 1) : Mu()}, {W.Size(v, 2) == W.Size(cs, 2) : Mu()}))

def size.of(+v: Mm.Buffers, +cs: Mm.Buffers, +b: U32, e: {Mm.Buffers.at(v, b) == Mm.Buffers.at(cs, b) : MB()}) -> {W.Size(v, b) == W.Size(cs, b) : Mu()}:
  Equal.cong(MB(), Mu(), m => W.Size.of(m), Mm.Buffers.at(v, b), Mm.Buffers.at(cs, b), e)

def shares.view(+two: Nat, +v: Mm.Buffers, +cs: Mm.Buffers, h: S.View.of(cs, 0n, two, v)) -> Shares(v, cs):
  (_, (_, (a, (b, c)))) = h
  (c, (size.of(v, cs, 1, a), size.of(v, cs, 2, b)))

def size.like(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +e: {Mz.Sizes(w) == Mz.Sizes(v) : Tr.Tree<U32>}) -> {W.Size(w, b) == W.Size(v, b) : Mu()}:
  Equal.trans(Mu(), W.Size(w, b), Tr.Tree.get(U32, Mz.Sizes(w), b), W.Size(v, b), Equal.sym(Mu(), Tr.Tree.get(U32, Mz.Sizes(w), b), W.Size(w, b), Mz.size.at(w, b)),
    Equal.trans(Mu(), Tr.Tree.get(U32, Mz.Sizes(w), b), Tr.Tree.get(U32, Mz.Sizes(v), b), W.Size(v, b), Equal.cong(Tr.Tree<U32>, Mu(), t => Tr.Tree.get(U32, t, b), Mz.Sizes(w), Mz.Sizes(v), e), Mz.size.at(v, b)))

# LEMMA: a run from v to w keeps that
def shares(+v: Mm.Buffers, +w: Mm.Buffers, +cs: Mm.Buffers, l: Tn.Like(v, w), h: Shares(v, cs)) -> Shares(w, cs):
  (+e, c) = l
  (c2, (s1, s2)) = h
  (Equal.trans(MB(), Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(cs, 3), c, c2), (Equal.trans(Mu(), W.Size(w, 1), W.Size(v, 1), W.Size(cs, 1), size.like(v, w, 1, e), s1), Equal.trans(Mu(), W.Size(w, 2), W.Size(v, 2), W.Size(cs, 2), size.like(v, w, 2, e), s2)))

# the lane is at a call, or behind one, with i turns after the next one, and n passes of the loop. v: its view. It wrote no word of control behind its machine, in no slice (Tail), and not the program
def Comes(+o: B.Says, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +r: U32, +w: Nat, +m: Nat, +cs: Mm.Buffers) -> Type:
  Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, v => Sigma<Mm.Buffers, u => Sigma<U32, i => Sigma<Nat, n => Gc.And({Works(m, cs) == Tn.Loop(n, ws, u) : Mst()}, Gc.And(Gc.And(B.Runs(ws, N.Prog.two(g), y, i), Gc.Le(1n+U32.to_nat(i), n)),
    Gc.And(Gc.And(Gc.And(S.View.of(u, 0n, N.Prog.two(g), v), Gc.And(Fr.Tail(N.Prog.two(g), cs, u), Shares(v, cs))), Gc.And(So.Blank(v, N.Prog.two(g)), A.Rest(g, r, 0, w, u))), Gc.And(B.Memory(v), Gc.And(B.Count.zero(v), Gc.And({o == B.Says.has{} : B.Says}, Gc.And(S.Placed(y), S.Control.is(v, 5, 0)))))))) & B.Came(True{}, g, fx, s, y, v)>>>>>>

# A DISPATCH OF THE FIRST MODULE. m: the most passes of the loop. n: the turns after the first one, as the host wrote them
def First.law() -> Type:
  @+k: Nat -> @+d: B.Driver -> @+o: B.Says -> @+g: N.Prog -> @+fx: Sx.Fix -> @+s: Fl.Step -> @+r: U32 -> @+w: Nat -> @+xs: Md.Bytes() -> @+cs: Mm.Buffers -> @+n: U32 -> @+m: Nat -> Gc.Le(1n+U32.to_nat(n), m) -> S.Control.is(cs, 2, n) -> {Me.Read(cs, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Mu()} ->
    Sh.Body(k, o, d, g, fx, s, r, 0, w, xs, cs) -> Either<Ends(k, d, o, g, fx, s, r, w, xs, m, cs), Comes(o, g, fx, s, r, w, m, cs)>

def works(+m: Nat, +cs: Mm.Buffers, +vs: B.Vars(), a: {Md.Load(cs) == Some{Me.St{vs, cs}} : Mst()}) -> {Works(m, cs) == Tn.Loop(m, vs, cs) : Mst()}:
  %Equal.sym(Mst(), Md.Load(cs), Some{Me.St{vs, cs}}, a) : {Me.St.then(_, us => bs => Tn.Loop(m, us, bs)) == Tn.Loop(m, vs, cs) : Mst()}
  {==}

# the lane works from the start of the dispatch, and saves
def run(+m: Nat, +cs: Mm.Buffers, +ws: B.Vars(), +cs2: Mm.Buffers, +u: Mm.Buffers, b: {Works(m, cs) == Some{Me.St{ws, cs2}} : Mst()}, c: {Me.Code.run(Ma.Machine.save(), 0, 0, 0, ws, cs2) == Some{Me.St{ws, u}} : Mst()}) -> {Run(m, cs) == Some{Me.St{ws, u}} : Mst()}:
  +end = {Sh0.Code.if{Sh0.Exp.lane{}, Ma.End(), Ma.Machine.save(), Ma.End()} : Sh0.Code}
  %Equal.sym(Mst(), Works(m, cs), Some{Me.St{ws, cs2}}, b) : {Me.St.then(_, us => bs => Me.Code.run(end, 0, 0, 0, us, bs)) == Some{Me.St{ws, u}} : Mst()}
  %Equal.sym(Mst(), Me.Code.run(Ma.Machine.save(), 0, 0, 0, ws, cs2), Some{Me.St{ws, u}}, c) : {Me.St.then(_, us => bs => Some{Me.St{us, bs}}) == Some{Me.St{ws, u}} : Mst()}
  {==}

def big(+two: Nat, +cs: Mm.Buffers, +w: Mm.Buffers, +f: A.Fits(two), h: S.View.of(cs, 0n, two, w)) -> Lw.Big(w):
  (_, (z, _)) = h
  (Gr.U(Sl.Slice.size(two)), (z, Sw.u.lt(127n, Sl.Slice.size(two), {==}, A.size.fits(two, f), {==})))

# all that the view has at the end of the loop, where the lane saves its registers. cs2 are all buffers there, and u after it
def stops.of(+j: Nat, +k: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +r: U32, +n0: Nat, +xs: Md.Bytes(), +m: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +cs2: Mm.Buffers, +q: U32, +f: A.Fits(N.Prog.two(g)), +g5: Wrote5(y, w), le: Gc.Le(1n+j, k),
  l: {Works(m, cs) == Some{Me.St{ws, cs2}} : Mst()}, +st: S.Control.is(w, 0, q), sa: Tn.Same(N.Prog.two(g), v, w), t: Fr.Tail(N.Prog.two(g), cs, cs2), c: B.Count.zero(w), five: S.Control.is(w, 5, 0), bl: So.Blank(v, N.Prog.two(g)), rs: A.Rest(g, r, 0, n0, cs), mem: B.Memory(v),
  wy: So.Way(j, d, g, fx, s, Tn.Asked(q), o, xs, y, w), h: Ft.Both(N.Prog.two(g), Me.Code.run(Ma.Machine.save(), 0, 0, 0, ws, cs2), cs2, ws, Saves(y, w)), sv: S.Words.both(128n, w, 0, Sl.Slice.links(N.Prog.two(g)), Saves(y, w), 0, Sl.Slice.links(N.Prog.two(g)))) -> Ends(k, d, o, g, fx, s, r, n0, xs, m, cs):
  (b1, (b2, _)) = sa
  (+u, (e, (+vw, t2))) = h
  +two = N.Prog.two(g)
  +tl = {Bh.both.trans(Nat.sub(Nat.mul(N.Lanes.most(), Sl.Slice.size(two)), Sl.Slice.links(two)), cs, cs2, u, Sl.Slice.links(two), t, t2) : Fr.Tail(two, cs, u)}
  +x = Saves(y, w)
  +b = {Bh.both.trans(128n, v, w, x, Sl.Slice.links(two), b1, sv) : Behind(two, v, x)}
  +st2 = {moved(y, w, 0, q, near(y, w, 0, {==}, {==}, {==}, {==}, {==}, g5), st) : S.Control.is(x, 0, q)}
  (ws, (u, ((run(m, cs, ws, cs2, u, l, e), tl), (j, (le, (x, (y, (((vw, saved(y, w, g5)), ((blank(two, v, x, b, bl), Fr.rest(g, r, 0, n0, cs, u, tl, (x, vw), rs)),
    (((q, st2), five.saves(y, w, g5, five)), (memory.saves(y, w, memory(v, w, b2, mem)), count.saves(y, w, g5, c))))),
      (%Equal.sym(U32, Sv.Spirv.control(x, 0), q, Bh.control(x, 0, q, st2)) : So.Way(j, d, g, fx, s, Bh.Keep(_), o, xs, y, x); way(j, d, g, fx, s, Tn.Asked(q), o, xs, y, y, w, f, g5, wy))))))))))

def links.saves(+two: Nat, +y: S.Cpu, +w: Mm.Buffers, +f: A.Fits(two), +h: Wrote5(y, w)) -> S.Words.both(128n, w, 0, Sl.Slice.links(two), Saves(y, w), 0, Sl.Slice.links(two)):
  +o = Sl.Slice.links(two)
  words(128n, y, w, o, {==}, (%Equal.sym(Nat, Nat.add(o, 128n), Sl.Slice.size(two), K.add.comm(o, 128n)) : S.Yes(Nm.fits(Nu.n32(), _)); A.size.fits(two, f)), h)

# a view of the first lane has the program
def program(+two: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, h: S.View.of(cs, 0n, two, v)) -> {Mm.Buffers.at(v, 3) == Mm.Buffers.at(cs, 3) : MB()}:
  (_, (_, (_, (_, c)))) = h
  c

def after(+k: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +r: U32, +n0: Nat, +xs: Md.Bytes(), +m: Nat, +cs: Mm.Buffers, +vs: B.Vars(), +v: Mm.Buffers, +f: A.Fits(N.Prog.two(g)), +v0: S.View.of(cs, 0n, N.Prog.two(g), v), +a: {Md.Load(cs) == Some{Me.St{vs, cs}} : Mst()}, bl: So.Blank(v, N.Prog.two(g)), rs: A.Rest(g, r, 0, n0, cs), mem: B.Memory(v),
  h: Tn.After(k, d, g, fx, s, o, xs, m, vs, v, cs)) -> Either<Ends(k, d, o, g, fx, s, r, n0, xs, m, cs), Comes(o, g, fx, s, r, n0, m, cs)>:
  match h:
    case Inl{Tuple{+ws, Tuple{+y, Tuple{+w, Tuple{+cs2, Tuple{+q, Tuple{+j, Tuple{Tuple{+l, Tuple{Tuple{_, +cpu}, Tuple{+st, Tuple{Tuple{sa, Tuple{+vw, t}}, Tuple{c, Tuple{kept, le}}}}}}, wy}}}}}}}}:
      +two = N.Prog.two(g)
      +g5 = {writes(y, w, big(two, cs2, w, f, vw)) : Wrote5(y, w)}
      +sv = links.saves(two, y, w, f, g5)
      Inl{stops.of(j, k, d, o, g, fx, s, r, n0, xs, m, cs, v, ws, y, w, cs2, q, f, g5, le, Equal.trans(Mst(), Works(m, cs), Tn.Loop(m, vs, cs), Some{Me.St{ws, cs2}}, works(m, cs, vs, a), l), st, sa, t, c, kept, bl, rs, mem, wy, Ft.both(Ma.Machine.save(), two, ws, w, cs2, ws, Saves(y, w), f, {==}, vw, save(y, ws, w, cpu, g5), sv), sv)}
    case Inr{Tuple{+ws, Tuple{+y, Tuple{+w, Tuple{+cs2, Tuple{+i, Tuple{+n, Tuple{Tuple{+l, Tuple{rn, Tuple{Tuple{Tuple{+b1, Tuple{+b2, +e3}}, Tuple{+vw, +t}}, Tuple{c, e}}}}, x}}}}}}}}:
      +two = N.Prog.two(g)
      Inr{(ws, (y, (w, (cs2, (i, (n, (((%Equal.sym(Mst(), Md.Load(cs), Some{Me.St{vs, cs}}, a) : {Me.St.then(_, us => bs => Tn.Loop(m, us, bs)) == Tn.Loop(n, ws, cs2) : Mst()}; l), (rn, (((vw, (t, shares(v, w, cs, (b2, e3), shares.view(two, v, cs, v0)))), (blank(two, v, w, b1, bl), Fr.rest(g, r, 0, n0, cs, cs2, t, (w, vw), rs))), (memory(v, w, b2, mem), (c, e))))), x)))))))}

def placed(k: Nat, +d: B.Driver, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, x: So.Way(k, d, g, fx, s, keep, o, xs, z, v)) -> S.Placed(z) & So.Way(k, d, g, fx, s, keep, o, xs, z, v):
  match k x:
    case 0n no:
      Bh.never(S.Placed(z) & So.Way(0n, d, g, fx, s, keep, o, xs, z, v), no)
    case 1n++p Tuple{+t, f}:
      (t, (t, f))

def fits(+g: N.Prog, +r: U32, +n0: Nat, +cs: Mm.Buffers, h: A.Rest(g, r, 0, n0, cs)) -> A.Fits(N.Prog.two(g)):
  (((f, _), _), _) = h
  f

def goes(+k: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +r: U32, +n0: Nat, +xs: Md.Bytes(), +cs: Mm.Buffers, +n: U32, +m: Nat, +le: Gc.Le(1n+U32.to_nat(n), m), r2: S.Control.is(cs, 2, n), r4: {Me.Read(cs, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Mu()}, +v: Mm.Buffers, +z: S.Cpu, +keep: Bool, +vw: S.View.of(cs, 0n, N.Prog.two(g), v), sd: S.Cpu.saved(z, v),
  +st: S.Control.is(v, 0, 0), bl: So.Blank(v, N.Prog.two(g)), +rs: A.Rest(g, r, 0, n0, cs), five: S.Control.is(v, 5, 0), mem: B.Memory(v), c: B.Count.zero(v), x: S.Placed(z) & So.Way(k, d, g, fx, s, keep, o, xs, z, v)) -> Either<Ends(k, d, o, g, fx, s, r, n0, xs, m, cs), Comes(o, g, fx, s, r, n0, m, cs)>:
  (p, wy) = x
  +two = N.Prog.two(g)
  +f = {fits(g, r, n0, cs, rs) : A.Fits(two)}
  after(k, d, o, g, fx, s, r, n0, xs, m, cs, Vs(z, two, n), v, f, vw, start(z, two, n, v, cs, f, vw, sd, p, r2, r4), bl, rs, mem, Tn.turns(k, d, g, fx, s, o, xs, m, n, Vs(z, two, n), z, v, cs, keep, f, le, runs(z, two, n), vw, st, five, c, wy))

def body(+k: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +r: U32, +n0: Nat, +xs: Md.Bytes(), +cs: Mm.Buffers, +n: U32, +m: Nat, +le: Gc.Le(1n+U32.to_nat(n), m), r2: S.Control.is(cs, 2, n), r4: {Me.Read(cs, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Mu()}, h: Sh.Body(k, o, d, g, fx, s, r, 0, n0, xs, cs)) ->
  Either<Ends(k, d, o, g, fx, s, r, n0, xs, m, cs), Comes(o, g, fx, s, r, n0, m, cs)>:
  (+v, (+z, (+keep, (((+vw, (sd, +st)), ((bl, +rs), (five, (mem, c)))), wy)))) = h
  goes(k, d, o, g, fx, s, r, n0, xs, cs, n, m, le, r2, r4, v, z, keep, vw, sd, st, bl, rs, five, mem, c, placed(k, d, g, fx, s, keep, o, xs, z, v, wy))

# LAW: a dispatch of the first module keeps the state before the first call, or the call comes in it
def first() -> First.law():
  +k => +d => +o => +g => +fx => +s => +r => +w => +xs => +cs => +n => +m => +le => r2 => r4 => h => body(k, d, o, g, fx, s, r, w, xs, cs, n, m, le, r2, r4, h)
