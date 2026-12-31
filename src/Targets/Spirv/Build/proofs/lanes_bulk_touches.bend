# The words that a turn at a marked instruction touches are those that the lane may use
# =====================================================================================
#
# Sv.Fine of ./lanes_scan_view.bend for such a turn. LEMMA moves: a turn that moves cells, when the lane noted no frame since its call (a lane that has noted one collects no more in this call). LEMMA early: the turn at the
# start of a block that has a new one touches no memory, so it does not matter what the lane noted.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32.bend as Us
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/dispatch.bend as Di
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/passes_step.bend as Ps
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/note_code.bend as Nc
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_touches.bend as Kt
import ../../Machine/proofs/bulk_touched.bend as Bt
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_view.bend as O
import ./lanes_own_notes.bend as On
import ./lanes_scan_view.bend as Sv

# What the symbols stand for
# --------------------------

# the frame starts at the local 8 + g, so its words in control start 2 * g after the word 16
def Frame(+g: Nat) -> U32:
  Gr.U(Nat.add(8n, g))

def First(+g: Nat) -> Nat:
  Nat.add(16n, Nat.add(g, g))

def Words(+pc: U32, +g: Nat, +two: Nat) -> List<&2, U32>:
  [0, pc, Frame(g), Gr.U(First(g)), Gr.U(Sl.Slice.links(two))]

# four locals of the frame are there
def Room(+g: Nat, +two: Nat) -> Data:
  Li.Le(Nat.add(Nat.add(g, g), 8n), Sv.Room(two))

# Zones
# -----

def to.u(+x: U32) -> {x == Gr.U(U32.to_nat(x)) : U32}:
  Equal.trans(U32, x, U32.from_nat(U32.to_nat(x)), Gr.U(U32.to_nat(x)), Equal.sym(U32, U32.from_nat(U32.to_nat(x)), x, Us.back(x)), Nm.u32.from(U32.to_nat(x)))

# the word d after the word s, when d is p after l
def spot(+s: Nat, +l: Nat, +d: U32) -> {U32.add(Gr.U(s), d) == Gr.U(Nat.add(Nat.add(s, l), U32.to_nat(U32.sub(d, Gr.U(l))))) : U32}:
  +x = U32.sub(d, Gr.U(l))
  +p = U32.to_nat(x)
  %Gr.back(d, Gr.U(l)) : {U32.add(Gr.U(s), _) == Gr.U(Nat.add(Nat.add(s, l), p)) : U32}
  %Equal.sym(U32, x, Gr.U(p), to.u(x)) : {U32.add(Gr.U(s), U32.add(_, Gr.U(l))) == Gr.U(Nat.add(Nat.add(s, l), p)) : U32}
  Gr.eq([s, l, p], [], Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{2n}}, Gr.G.n{Li.E.v{1n}}}}, Gr.G.n{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}}, {==})

def fixed(+two: Nat, +i: U32, +d: U32, +l: Kt.Yes(U32.is_lt(U32.sub(d, 16), 48)), e: {i == U32.add(0, d) : U32}) -> Sv.In(Sv.Room(two), 16n, i):
  (U32.to_nat(U32.sub(d, 16)), (K.le.trans(1n+U32.to_nat(U32.sub(d, 16)), 48n, Sv.Room(two), Di.less.nat(U32.sub(d, 16), 48, l), Li.le.add(48n, Nat.add(64n, Nat.mul(32n, two)))), Equal.trans(U32, i, U32.add(0, d), Gr.U(Nat.add(16n, U32.to_nat(U32.sub(d, 16)))), e, spot(0n, 16n, d))))

def local(+two: Nat, +g: Nat, +i: U32, +d: U32, +r: Room(g, two), +l: Kt.Yes(U32.is_lt(U32.sub(d, 0), 8)), e: {i == U32.add(U32.add(Gr.U(First(g)), 0), d) : U32}) -> Sv.In(Sv.Room(two), 16n, i):
  +p = U32.to_nat(U32.sub(d, 0))
  (Nat.add(Nat.add(g, g), p), (Li.le([g, p, Sv.Room(two)], [Li.Two{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{1n}}}, Li.E.v{2n}, (r, (Di.less.nat(U32.sub(d, 0), 8, l), Unit{})), {==}),
    K.trans3(U32, i, U32.add(U32.add(Gr.U(First(g)), 0), d), U32.add(Gr.U(First(g)), d), Gr.U(Nat.add(16n, Nat.add(Nat.add(g, g), p))), e, Equal.cong(U32, U32, z => U32.add(z, d), U32.add(Gr.U(First(g)), 0), Gr.U(First(g)), Gr.zero(Gr.U(First(g)))),
      Equal.trans(U32, U32.add(Gr.U(First(g)), d), Gr.U(Nat.add(Nat.add(First(g), 0n), p)), Gr.U(Nat.add(16n, Nat.add(Nat.add(g, g), p))), spot(First(g), 0n, d),
        Gr.eq([g, p], [], Gr.G.n{Li.E.a{Li.E.a{Li.E.a{Li.E.k{16n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Li.E.k{0n}}, Li.E.v{1n}}}, Gr.G.n{Li.E.a{Li.E.k{16n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{1n}}}}, {==})))))

def scans(+two: Nat, +i: U32, +d: U32, +l: Kt.Yes(U32.is_lt(U32.sub(d, 96), 4)), e: {i == U32.add(U32.add(Gr.U(Sl.Slice.links(two)), 0), d) : U32}) -> Sv.In(4n, Sv.Scans(two), i):
  +w = Gr.U(Sl.Slice.links(two))
  (U32.to_nat(U32.sub(d, 96)), (Di.less.nat(U32.sub(d, 96), 4, l), K.trans3(U32, i, U32.add(U32.add(w, 0), d), U32.add(w, d), Gr.U(Nat.add(Sv.Scans(two), U32.to_nat(U32.sub(d, 96)))), e, Equal.cong(U32, U32, z => U32.add(z, d), U32.add(w, 0), w, Gr.zero(w)), spot(Sl.Slice.links(two), 96n, d))))

def control(+pc: U32, +g: Nat, +two: Nat, +i: U32, +r: Room(g, two), h: Kt.Placed(Bt.Zones(), Words(pc, g, two), i)) -> Gc.Alt(Sv.In(Sv.Room(two), 16n, i), Gc.Alt(Sv.In(4n, Sv.Scans(two), i), Sv.In(2n, 4n, i))):
  match h:
    case Inl{Tuple{+d, Tuple{l, e}}}:
      Inl{fixed(two, i, d, l, e)}
    case Inr{Inl{Tuple{+d, Tuple{l, e}}}}:
      Inl{local(two, g, i, d, r, l, e)}
    case Inr{Inr{Inl{Tuple{+d, Tuple{l, e}}}}}:
      Inr{Inl{scans(two, i, d, l, e)}}
    case Inr{Inr{Inr{z}}}:
      Empty.absurd(Gc.Alt(Sv.In(Sv.Room(two), 16n, i), Gc.Alt(Sv.In(4n, Sv.Scans(two), i), Sv.In(2n, 4n, i))), z)

def Zones.of(moves: Bool) -> Kt.Zones():
  match moves:
    case True{}:
      Bt.Moves()
    case False{}:
      Bt.Zones()

def placed(moves: Bool, +ss: List<&2, U32>, +i: U32, h: Kt.Placed(Zones.of(moves), ss, i)) -> Kt.Placed(Bt.Zones(), ss, i):
  match moves:
    case True{}:
      h
    case False{}:
      h

def own(ts: T.Touches(), +moves: Bool, +pc: U32, +g: Nat, +two: Nat, +r: Room(g, two), h: Kt.All(ts, Zones.of(moves), Words(pc, g, two))) -> Sv.Touches.own(ts, two):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{_, +b, +i}, +rest} Tuple{Inl{Tuple{e, _}}, q}:
      (Inl{e}, own(rest, moves, pc, g, two, r, q))
    case Con{T.Touch{_, +b, +i}, +rest} Tuple{Inr{Inl{e}}, q}:
      (Inr{Inl{e}}, own(rest, moves, pc, g, two, r, q))
    case Con{T.Touch{_, +b, +i}, +rest} Tuple{Inr{Inr{Tuple{e, p}}}, q}:
      (Inr{Inr{(e, control(pc, g, two, i, r, placed(moves, Words(pc, g, two), i, p)))}}, own(rest, moves, pc, g, two, r, q))

# No word of the memory
# ---------------------

def free(ts: T.Touches(), +ss: List<&2, U32>, +i: U32, h: Kt.All(ts, Bt.Zones(), ss)) -> Nc.Free(ts, 1, i):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{_, +b, +j}, +rest} Tuple{Inl{Tuple{_, z}}, _}:
      K.ff(Nc.Free(Con{T.Touch{True{}, b, j}, rest}, 1, i), z)
    case Con{T.Touch{_, +b, +j}, +rest} Tuple{Inr{Inl{e}}, q}:
      ((%Equal.sym(U32, b, 3, e) : {Nc.Is.at(_, j, 1, i) == False{} : Bool}; {==}), free(rest, ss, i, q))
    case Con{T.Touch{_, +b, +j}, +rest} Tuple{Inr{Inr{Tuple{e, _}}}, q}:
      ((%Equal.sym(U32, b, 0, e) : {Nc.Is.at(_, j, 1, i) == False{} : Bool}; {==}), free(rest, ss, i, q))

def frees.halves(ys: N.Halfs(), +a: Nat, +ts: T.Touches(), +ss: List<&2, U32>, +last: O.Ps(), +h: Kt.All(ts, Bt.Zones(), ss), g: O.Frees(last, ts)) -> O.Frees(List.append(&2, Nc.Note, On.Halves(ys, a), last), ts):
  match ys:
    case Nil{}:
      g
    case Con{N.Half{+lo, +hi}, +rest}:
      (free(ts, ss, U32.add(Ls.At(a), 0), h), (free(ts, ss, U32.add(Ls.At(a), 1), h), frees.halves(rest, 1n+a, ts, ss, last, h, g)))

def frees(ys: N.Halfs(), +n: Nat, +s: S.Space, +ts: T.Touches(), +ss: List<&2, U32>, +h: Kt.All(ts, Bt.Zones(), ss)) -> O.Frees(On.Notes(ys, n, s), ts):
  match ys:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      +a = Nat.sub(S.Space.watch(s, 0n), 1n)
      frees.halves(Con{x, rest}, S.Space.watch(s, n), ts, ss, [On.Cell(a, 0, Gr.U(Nat.add(n, 1n+List.length(&2, N.Half, rest))))], h, (free(ts, ss, U32.add(Ls.At(a), 0), h), Unit{}))

# What is known when the turn starts
# ----------------------------------

def Two(+n: Nat) -> Nat:
  Ps.Two(n)

# twice the local d of the frame
def rule(+g: Nat, +d: Nat) -> {Me.Bin.eval(Sh.Bin.shl{}, U32.add(U32.add(Frame(g), 0), Gr.U(d)), 1) == Some{U32.add(U32.add(Gr.U(First(g)), 0), Gr.U(Nat.add(d, d)))} : Maybe<&2, U32>}:
  %Gr.eq([g, d], [], Gr.G.n{Li.E.a{Li.E.a{Li.E.k{8n}, Li.E.v{0n}}, Li.E.v{1n}}}, Gr.G.a{Gr.G.a{Gr.G.n{Li.E.a{Li.E.k{8n}, Li.E.v{0n}}}, Gr.G.k{0}}, Gr.G.n{Li.E.v{1n}}}, {==}) : {Me.Bin.eval(Sh.Bin.shl{}, _, 1) == Some{U32.add(U32.add(Gr.U(First(g)), 0), Gr.U(Nat.add(d, d)))} : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.shl{}, Gr.U(Nat.add(Nat.add(8n, g), d)), 1), Some{Gr.U(Two(Nat.add(Nat.add(8n, g), d)))}, Some{U32.add(U32.add(Gr.U(First(g)), 0), Gr.U(Nat.add(d, d)))}, Pw.twice(Nat.add(Nat.add(8n, g), d)),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Gr.U(Two(Nat.add(Nat.add(8n, g), d))), U32.add(U32.add(Gr.U(First(g)), 0), Gr.U(Nat.add(d, d))),
      Gr.eq([g, d], [], Gr.G.n{Li.E.a{Li.E.a{Li.E.a{Li.E.k{8n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.a{Li.E.a{Li.E.a{Li.E.k{8n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.k{0n}}}}, Gr.G.a{Gr.G.a{Gr.G.n{Li.E.a{Li.E.k{16n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}}, Gr.G.k{0}}, Gr.G.n{Li.E.a{Li.E.v{1n}, Li.E.v{1n}}}}, {==})))

def rules(+pc: U32, +g: Nat, +two: Nat) -> Kn.Rules.hold(Bt.Rules(), Words(pc, g, two)):
  (rule(g, 0n), (rule(g, 1n), (rule(g, 2n), (rule(g, 3n), Unit{}))))

def zeros(+x: U32) -> {x == U32.add(U32.add(x, 0), 0) : U32}:
  Equal.sym(U32, U32.add(U32.add(x, 0), 0), x, Equal.trans(U32, U32.add(U32.add(x, 0), 0), U32.add(x, 0), x, Gr.zero(U32.add(x, 0)), Gr.zero(x)))

def word(+w: Mm.Buffers, +pc: U32, +d: U32, +x: U32, h: {Me.Read(w, 3, U32.add(pc, d)) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(w, 3, U32.add(U32.add(pc, 0), d)) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(U32, U32.add(pc, 0), pc, Gr.zero(pc)) : {Me.Read(w, 3, U32.add(_, d)) == Some{x} : Maybe<&2, U32>}
  h

# the instruction at pc, for the function k
def Code(+w: Mm.Buffers, +pc: U32, +k: U32) -> Data:
  K.P2({Me.Read(w, 3, pc) == Some{189} : Maybe<&2, U32>}, K.P2({Me.Read(w, 3, U32.add(pc, 1)) == Some{k} : Maybe<&2, U32>}, {Me.Read(w, 3, U32.add(pc, 2)) == Some{0} : Maybe<&2, U32>}))

def is.num(+x: U32) -> {x == U32.add(0, x) : U32}:
  Equal.sym(U32, U32.add(0, x), x, Gr.zero.l(x))

def side(+w: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +k: U32, c: Code(w, pc, k)) -> Kn.Side.holds(Bt.Side(k), w, Words(pc, g, two)):
  match c:
    case Tuple{c0, Tuple{c1, c2}}:
      (Unit{}, (rules(pc, g, two), ((189, (word(w, pc, 0, 189, (%Equal.sym(U32, U32.add(pc, 0), pc, Gr.zero(pc)) : {Me.Read(w, 3, _) == Some{189} : Maybe<&2, U32>}; c0)), Inl{{==}})), ((k, (word(w, pc, 1, k, c1), Inl{is.num(k)})), ((0, (word(w, pc, 2, 0, c2), Inl{{==}})), Unit{})))))

# a variable of the machine with any value
def Some.at(+zs: Gt.Vars(), +i: U32) -> Data:
  Sigma<&2, &2, U32, x => K.P2({Me.At(U32, zs, i, 0) == Some{x} : Maybe<&2, U32>}, Unit)>

def some.of(+zs: Gt.Vars(), +i: U32, h: Sigma<&2, &2, U32, x => {Me.At(U32, zs, i, 0) == Some{x} : Maybe<&2, U32>}>) -> Some.at(zs, i):
  match h:
    case Tuple{+x, e}:
      (x, (e, Unit{}))

def some(+zs: Gt.Vars(), +i: U32, +f: La.Fits(zs), h: Ts.Yes(Gt.Has(Gt.First(), i, 0))) -> Some.at(zs, i):
  some.of(zs, i, Ts.some(zs, i, 0, La.fits.has(zs, i, f, h)))

# the variables that the turn uses
def Has(+zs: Gt.Vars(), +pc: U32, +g: Nat, +two: Nat) -> Data:
  K.P2(La.V(zs, Ma.Pc(), pc), K.P2(La.V(zs, Ma.Fp(), Frame(g)), K.P2(La.V(zs, G.Rel(), Gr.U(Sl.Slice.links(two))), K.P2(La.V(zs, G.Goes(), 0), La.V(zs, G.Again(), 0)))))

def vars(+zs: Gt.Vars(), +pc: U32, +g: Nat, +two: Nat, +f: La.Fits(zs), h: Has(zs, pc, g, two)) -> Kn.Vars.hold(Bt.Vars(), zs, Words(pc, g, two)):
  match h:
    case Tuple{a, Tuple{b, Tuple{c, Tuple{d, e}}}}:
      ((pc, (a, Inl{zeros(pc)})), ((Frame(g), (b, Inl{zeros(Frame(g))})), ((Gr.U(Sl.Slice.links(two)), (c, Inl{zeros(Gr.U(Sl.Slice.links(two)))})), ((0, (d, Inl{{==}})), ((0, (e, Inl{{==}})),
        (some(zs, Ma.Code(), f, {==}), (some(zs, Ma.PA(), f, {==}), (some(zs, Ma.PB(), f, {==}), (some(zs, Ma.Many.var(), f, {==}), (some(zs, Ma.W(), f, {==}), (some(zs, Ma.U(), f, {==}), Unit{})))))))))))

def touches(+moves: Bool, +zs: Gt.Vars(), +w: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +k: U32, +f: La.Fits(zs), +h: Has(zs, pc, g, two), +c: Code(w, pc, k), +fair: Bt.Fair(k, Zones.of(moves))) -> Kt.All(T.Code.touches(G.Group.turn(), 0, 0, 0, zs, w), Zones.of(moves), Words(pc, g, two)):
  Kt.code(G.Group.turn(), Bt.Vars(), Nil{}, Nil{}, Bt.Side(k), Zones.of(moves), 0, 0, 0, zs, w, Words(pc, g, two), fair, vars(zs, pc, g, two, f, h), Unit{}, Unit{}, side(w, pc, g, two, k, c))

# LEMMA: k is 1 (Rt.slide) or 2 (Rt.scan)
def moves(+zs: Gt.Vars(), +w: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +k: U32, +n: Nat, +s: S.Space, +f: La.Fits(zs), +h: Has(zs, pc, g, two), +c: Code(w, pc, k), +r: Room(g, two), +fair: Bt.Fair(k, Bt.Moves())) -> Sv.Fine(two, Nil{}, n, s, T.Code.touches(G.Group.turn(), 0, 0, 0, zs, w)):
  (Unit{}, own(T.Code.touches(G.Group.turn(), 0, 0, 0, zs, w), True{}, pc, g, two, r, touches(True{}, zs, w, pc, g, two, k, f, h, c, fair)))

# LEMMA
def early(+zs: Gt.Vars(), +w: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +ys: N.Halfs(), +n: Nat, +s: S.Space, +f: La.Fits(zs), +h: Has(zs, pc, g, two), +c: Code(w, pc, 3), +r: Room(g, two)) -> Sv.Fine(two, ys, n, s, T.Code.touches(G.Group.turn(), 0, 0, 0, zs, w)):
  +ts = T.Code.touches(G.Group.turn(), 0, 0, 0, zs, w)
  +a = touches(False{}, zs, w, pc, g, two, 3, f, h, c, Bt.fair.early())
  (frees(ys, n, s, ts, Words(pc, g, two), a), own(ts, False{}, pc, g, two, r, a))
