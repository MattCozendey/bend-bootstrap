# WHAT THE FIRST LANE TOUCHES IN A DISPATCH THAT BEGINS WITHOUT A CALL
# ====================================================================
#
# The start, the decision behind it, and the last code: all their touches are in the first lane's part of the deal (./lanes_boots_zones.bend). The tests of the texts are ../../Machine/proofs/first_known.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/first_may.bend as Fm
import ../../Machine/proofs/lane_zones.bend as Lz
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_zones.bend as Zn
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_marks.bend as Ma
import ../../Machine/proofs/touched.bend as To
import ../../Machine/proofs/touched_there.bend as Th
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/areas.bend as A
import ./lanes_boots_zones.bend as Bz
import ../../Machine/impl.bend as Mac
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/lane_union.bend as Lu
import ../../Machine/proofs/lane_text.bend as Lt
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/owner_start_text.bend as Yo
import ../../Machine/proofs/boots_hears.bend as Bh
import ../../Machine/proofs/control_sites.bend as Cs
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_mine.bend as Km
import ../../Machine/proofs/known_less.bend as Le
import ../../Link/proofs/turn_mem.bend as Tm
import ../../Machine/proofs/idle_known.bend as Ik
import ../../Machine/proofs/idle_symbols.bend as Is
import ../../Machine/proofs/idle_loops.bend as Ip
import ../../Machine/proofs/idle_cells.bend as Ic
import ../../Machine/proofs/first_known.bend as Fk
import ../../Machine/proofs/first_zones.bend as Fz
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_boots_decide.bend as De
import ./lanes_boots_start.bend as Bs

def Xs() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mst() -> Data:
  Maybe<&2, Me.St>

# From the touches of control to the zones
# ----------------------------------------

def control(+w: Bool, +c: U32, +i: U32, +two: Nat, +b: Bool, +k: Nat, +cod: U32, +arr: U32, +mem: U32, +z: Tr.Tree<U32>, +e1: {Tr.Tree.get(U32, z, 1) == Some{mem} : Maybe<&2, U32>}, +e2: {Tr.Tree.get(U32, z, 2) == Some{arr} : Maybe<&2, U32>}, +e3: {Tr.Tree.get(U32, z, 3) == Some{cod} : Maybe<&2, U32>},
  +a: Yes(Th.There(T.Touch{w, c, i}, z)), +f1: Yes(Sc.Buffer.is_known(c)), +f2: Yes(Bool.not(w) || Bool.not(U32.is_eq(c, 3))), m: Fz.Zoned(two, b, k, T.Touch{w, c, i})) -> Yes(Zo.Zones.have(Bz.Part(two, b, Fz.W(k), cod, arr, mem), T.Touch{w, c, i})):
  match m:
    case Inl{+x}:
      Bz.one(w, c, i, two, b, Fz.W(k), cod, arr, mem, z, e1, e2, e3, f1)(a)(f2)((%Equal.sym(Bool, U32.is_eq(c, 0), False{}, x) : Yes(Bool.not(_) || Fm.Word.may(w, two, U32.to_nat(i))); {==}))
    case Inr{Tuple{+e, +g}}:
      %Equal.sym(U32, c, 0, e) : Yes(Zo.Zones.have(Bz.Part(two, b, Fz.W(k), cod, arr, mem), T.Touch{w, _, i}))
      Bz.front.at(0n, two, b, Fz.W(k), cod, arr, mem, T.Touch{w, 0, i}, g)

def inside(ts: T.Touches(), +two: Nat, +b: Bool, +k: Nat, +cod: U32, +arr: U32, +mem: U32, +z: Tr.Tree<U32>, +e1: {Tr.Tree.get(U32, z, 1) == Some{mem} : Maybe<&2, U32>}, +e2: {Tr.Tree.get(U32, z, 2) == Some{arr} : Maybe<&2, U32>}, +e3: {Tr.Tree.get(U32, z, 3) == Some{cod} : Maybe<&2, U32>}, a: Th.All.there(ts, z), f: Zn.All.fair(ts), m: Fz.Every(ts, two, b, k)) -> Zo.Inside(ts, Bz.Part(two, b, Fz.W(k), cod, arr, mem)):
  match ts a f m:
    case Nil{} _ _ _:
      Unit{}
    case Con{T.Touch{+w, +c, +i}, +rest} Tuple{a1, a2} Tuple{+f1, f2} Tuple{m1, m2}:
      (control(w, c, i, two, b, k, cod, arr, mem, z, e1, e2, e3, a1, K.and.l(Sc.Buffer.is_known(c), Bool.not(w) || Bool.not(U32.is_eq(c, 3)), f1), K.and.r(Sc.Buffer.is_known(c), Bool.not(w) || Bool.not(U32.is_eq(c, 3)), f1), m1),
        inside(rest, two, b, k, cod, arr, mem, z, e1, e2, e3, a2, f2, m2))

def Of(+c: Sh.Code, +vs: Xs(), +m: Mm.Buffers) -> T.Touches():
  T.Code.touches(c, 0, 0, 0, vs, m)

# LEMMA: a code that ends, whose text writes no word of the program, and whose words of control are in the zones of the first lane
def whole(+c: Sh.Code, +vs: Xs(), +m: Mm.Buffers, +s: Me.St, +two: Nat, +b: Bool, +k: Nat, +cod: U32, +arr: U32, +mem: U32, e: Bz.Sizes(Ma.Sizes(m), cod, arr, mem), +f: Cs.Fits(two), +hk: Yes(Nat.is_lt(k, 7n)), +o: Yes(Lz.Sites.fair(To.Code.sites(c, Nil{}))), +run: {Me.Code.run(c, 0, 0, 0, vs, m) == Some{s} : Mst()},
  h: Km.All(Of(c, vs, m), Fk.Zones(b, k), Fz.Syms(two))) -> Zo.Inside(Of(c, vs, m), Bz.Part(two, b, Fz.W(k), cod, arr, mem)):
  (+e1, (+e2, +e3)) = e
  inside(Of(c, vs, m), two, b, k, cod, arr, mem, Ma.Sizes(m), e1, e2, e3, Th.code(c, 0, 0, 0, vs, m, Ma.Sizes(m), s, run, {==}),
    Lz.fair(Of(c, vs, m), To.Code.sites(c, Nil{}), Nil{}, 0, vs, o, To.code(c, Nil{}, 0, 0, 0, Nil{}, vs, vs, m, Lz.leaves.none(c), Unit{})), Fz.every(Of(c, vs, m), two, b, k, f, hk, h))

# What it knows when it starts
# ----------------------------

def links(+two: Nat) -> {A.First(Y.Areas(two), 1n) == Is.Rel(two) : U32}:
  Equal.cong(Nat, U32, n => Gr.U(n), Nat.double(Ln.Halves(two)), Nat.add(128n, Nat.mul(32n, two)), Ln.halves(two))

def place(+two: Nat, +d: U32) -> {U32.add(0, U32.add(A.First(Y.Areas(two), 1n), d)) == U32.add(Kn.Sum([2], Fz.Syms(two)), d) : U32}:
  %Equal.sym(U32, A.First(Y.Areas(two), 1n), Is.Rel(two), links(two)) : {U32.add(0, U32.add(_, d)) == U32.add(Kn.Sum([2], Fz.Syms(two)), d) : U32}
  Gr.eq(Nil{}, [Is.Rel(two), d], Gr.G.a{Gr.G.k{0}, Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{0}}, Gr.G.v{1n}}, {==})

def Cel(+two: Nat, +d: U32, +f: Kn.Fact, +cs: Mm.Buffers) -> Data:
  Ic.Cel(cs, U32.add(Kn.Sum([2], Fz.Syms(two)), d), f, Fz.Syms(two))

def cel(+two: Nat, +d: U32, +x: U32, +cs: Mm.Buffers, +h: V.Holds(1n, d, x, Y.Areas(two), 0, cs)) -> Cel(two, d, Ik.Num(x), cs):
  Ic.num(cs, U32.add(0, U32.add(A.First(Y.Areas(two), 1n), d)), U32.add(Kn.Sum([2], Fz.Syms(two)), d), x, Fz.Syms(two), K.p2.fst({Me.Read(cs, 0, A.Addr(Y.Areas(two), 0, 1n, d)) == Some{x} : Maybe<&2, U32>}, {A.Has(Y.Areas(two), 1n, d) == True{} : Bool}, h), place(two, d))

def ask.is(k: Yo.Ask, +ss: Xs()) -> Kn.Is(Kn.Fact.one{Nil{}, [0, 1, 2]}, Yo.Ask.num(k), ss):
  match k:
    case Yo.Ask.none{}:
      Inl{{==}}
    case Yo.Ask.memory{}:
      Inr{Inl{{==}}}
    case Yo.Ask.flat{}:
      Inr{Inr{Inl{{==}}}}

# what it asked the host for
def asked(+k: Yo.Ask, +two: Nat, +cs: Mm.Buffers, +h: V.Holds(1n, G.At.asks(), Yo.Ask.num(k), Y.Areas(two), 0, cs)) -> Cel(two, 123, Kn.Fact.one{Nil{}, [0, 1, 2]}, cs):
  (Yo.Ask.num(k), ((%place(two, 123) : {Me.Read(cs, 0, _) == Some{Yo.Ask.num(k)} : Maybe<&2, U32>}; K.p2.fst({Me.Read(cs, 0, A.Addr(Y.Areas(two), 0, 1n, 123)) == Some{Yo.Ask.num(k)} : Maybe<&2, U32>}, {A.Has(Y.Areas(two), 1n, 123) == True{} : Bool}, h)), ask.is(k, Fz.Syms(two))))

def start.vars(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +vs: Xs(), +r: L.Room(vs), h: L.Has.all(V.Un(De.Before(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac), Y.Areas(two)), vs)) -> Kn.Vars.hold(Fk.Start.vars(), vs, Fz.Syms(two)):
  match h:
    case Tuple{+h0, Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, Tuple{+h6, Tuple{+h7, Tuple{+h8, Tuple{+h9, Tuple{+h10, Tuple{+h11, Tuple{+h12, Tuple{+h13, Tuple{+h14, Tuple{+h15, Tuple{+h16, _}}}}}}}}}}}}}}}}}:
      +ss = Fz.Syms(two)
      (Ip.num(vs, ss, G.On(), 1, h3), (Ip.num(vs, ss, G.Base(), 0, h0), (Ip.num(vs, ss, G.Me(), 0, h1), (Ip.num(vs, ss, G.Fail(), 0, h6), (Ip.num(vs, ss, G.Goes(), 0, h7), (Ip.num(vs, ss, G.Again(), 0, h8), (Ip.num(vs, ss, G.Late.var(), 0, h9), (Ip.num(vs, ss, G.Wish(), 0, h10), (Ip.num(vs, ss, G.Flat(), 0, h11), (Ip.num(vs, ss, G.T2(), 0, h12), (Ip.num(vs, ss, G.U0(), 0, h13), (Ip.num(vs, ss, G.FL(), 0, h14), (Ip.num(vs, ss, G.FH(), 0, h15), (Ip.num(vs, ss, G.Watch(), 0, h16), (Ip.num(vs, ss, Pr.Peer.parent_bit(), 0, h4), (Ip.free(vs, ss, G.Turns(), r, {==}), ((w, (h5, Unit{})), (Ip.free(vs, ss, G.Rel(), r, {==}), (Ip.free(vs, ss, Mac.Two(), r, {==}), (Ip.free(vs, ss, G.Bank(), r, {==}), (Ip.free(vs, ss, Mac.Run(), r, {==}), (Ip.free(vs, ss, G.Stage(), r, {==}), (Ip.free(vs, ss, G.Fc(), r, {==}), (Ip.free(vs, ss, G.Ent(), r, {==}), (Ip.free(vs, ss, G.T(), r, {==}), (Ip.free(vs, ss, G.J(), r, {==}), (Ip.free(vs, ss, G.Aside(), r, {==}), (Ip.free(vs, ss, G.CH(), r, {==}), (Ip.free(vs, ss, G.KL(), r, {==}), (Ip.free(vs, ss, G.KH(), r, {==}), (Ip.free(vs, ss, G.Mode(), r, {==}), (Ip.free(vs, ss, G.Join(), r, {==}), (Ip.free(vs, ss, G.Ripe(), r, {==}), (Ip.free(vs, ss, G.Early.var(), r, {==}), (Ip.free(vs, ss, G.Piece(), r, {==}), (Ip.free(vs, ss, G.Spec(), r, {==}), (Ip.free(vs, ss, G.Ready(), r, {==}), Unit{})))))))))))))))))))))))))))))))))))))

def start.words(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +se: U32, +rd: U32, +cl: U32, +k: Yo.Ask, +cs: Mm.Buffers, h: V.All(De.Words(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), Y.Areas(two), 0, cs), +we: V.Holds(1n, G.At.echo(), 0, Y.Areas(two), 0, cs), +wa: V.Holds(1n, G.At.asks(), Yo.Ask.num(k), Y.Areas(two), 0, cs)) -> Kn.Cells.hold(Fk.Start.cells(b, q), cs, Fz.Syms(two)):
  match h:
    case Tuple{+w0, Tuple{+w1, Tuple{+w2, Tuple{+w3, Tuple{+w4, Tuple{+w5, Tuple{+w6, Tuple{+w7, Tuple{+w8, Tuple{+w9, Tuple{+w10, Tuple{+w11, Tuple{+w12, Tuple{+w13, Tuple{+w14, Tuple{+w15, _}}}}}}}}}}}}}}}}:
      (cel(two, 48, Me.Bit(b), cs, w11), (cel(two, 44, 0, cs, w9), (cel(two, 45, 0, cs, w10), (cel(two, 104, 0, cs, we), (cel(two, 20, 0, cs, w5), (cel(two, 21, 0, cs, w6), (cel(two, 49, Bh.Md(q), cs, w13), (cel(two, 119, 0, cs, w14), (cel(two, 124, 0, cs, w12), (asked(k, two, cs, wa), Unit{}))))))))))

def start.heard(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +se: U32, +rd: U32, +cl: U32, +k: Yo.Ask, +hr: U32, +al: U32, +tw: U32, +sh: U32, +cs: Mm.Buffers, +h: V.All(De.Words(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), Y.Areas(two), 0, cs), e: V.All([V.Cell{1n, G.At.echo(), A.Num{0}}], Y.Areas(two), 0, cs), a: V.All(Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), Y.Areas(two), 0, cs)) -> Kn.Cells.hold(Fk.Start.cells(b, q), cs, Fz.Syms(two)):
  match e a:
    case Tuple{+we, _} Tuple{_, Tuple{_, Tuple{_, Tuple{+wa, _}}}}:
      start.words(two, b, q, tn, w, pc, kp, ax, sp, ac, se, rd, cl, k, cs, h, we, wa)

def start.cells(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, gv: Bs.Vals, +cs: Mm.Buffers, h: Bs.Given(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, cs)) -> Kn.Cells.hold(Fk.Start.cells(b, q), cs, Fz.Syms(two)):
  match gv h:
    case Bs.Vals{+se, +rd, +cl, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +k, +hr, +al, +tw, +sh, +sa, +wb, +ep, +x, +o} Tuple{+wd, Tuple{+he, Tuple{+aw, _}}}:
      start.heard(two, b, q, tn, w, pc, kp, ax, sp, ac, se, rd, cl, k, hr, al, tw, sh, cs, wd, he, aw)

# The start and the decision
# --------------------------

def Env.vs(e: Kn.Env) -> List<&2, Kn.Var>:
  match e:
    case Kn.Env{v, _}:
      v

def Start(+two: Nat, +b: Bool, +q: Bool, +vs: Xs(), +cs: Mm.Buffers) -> Data:
  K.P2(Cs.Fits(two), K.P2({Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, K.P2(Kn.Vars.hold(Fk.Start.vars(), vs, Fz.Syms(two)), Kn.Cells.hold(Fk.Start.cells(b, q), cs, Fz.Syms(two)))))

def starts(+two: Nat, +b: Bool, +q: Bool, +k: Nat, +vs: Xs(), +cs: Mm.Buffers, +s: Me.St, +cod: U32, +arr: U32, +mem: U32, e: Bz.Sizes(Ma.Sizes(cs), cod, arr, mem), +hk: Yes(Nat.is_lt(k, 7n)), +run: {Me.Code.run(Fk.Start(), 0, 0, 0, vs, cs) == Some{s} : Mst()}, h: Start(two, b, q, vs, cs)) -> Zo.Inside(Of(Fk.Start(), vs, cs), Bz.Part(two, b, Fz.W(k), cod, arr, mem)):
  match h:
    case Tuple{+f, Tuple{+g, Tuple{+hv, +hw}}}:
      whole(Fk.Start(), vs, cs, s, two, b, k, cod, arr, mem, e, f, hk, Lt.start.fair(), run, Km.code(Fk.Start(), Fk.Start.vars(), Fk.Start.cells(b, q), Fk.Fars(), Fk.Side(), Fk.Zones(b, k), 0, 0, 0, vs, cs, Fz.Syms(two), Fk.start.fair(b, q, k, hk), hv, hw, Fz.fars(two, f), Fz.side(two, cs, g)))

def begun(+two: Nat, +b: Bool, +q: Bool, +vs: Xs(), +cs: Mm.Buffers, +us: Xs(), +ms: Mm.Buffers, +run: {Me.Code.run(Fk.Start(), 0, 0, 0, vs, cs) == Some{Me.St{us, ms}} : Mst()}, h: Start(two, b, q, vs, cs)) -> K.P2(Kn.Env.holds(Fk.Decide.env(b, q), us, ms, Fz.Syms(two)), Tm.Same(cs, ms, 3)):
  match h:
    case Tuple{+f, Tuple{+g, Tuple{+hv, +hw}}}:
      Le.after(Fk.Start(), Fk.Start.vars(), Fk.Start.cells(b, q), Fk.Fars(), Fk.Side(), Fk.Decide.env(b, q), 0, vs, cs, Fz.Syms(two), us, ms, run, Fk.start.under(b, q), hv, hw, Fz.fars(two, f), Fz.side(two, cs, g))

def decides.of(+two: Nat, +b: Bool, +q: Bool, +k: Nat, +us: Xs(), +ms: Mm.Buffers, +s: Me.St, +cod: U32, +arr: U32, +mem: U32, e: Bz.Sizes(Ma.Sizes(ms), cod, arr, mem), +f: Cs.Fits(two), +hk: Yes(Nat.is_lt(k, 7n)), +g: {Me.Read(ms, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +run: {Me.Code.run(Re.Loop(), 0, 0, 0, us, ms) == Some{s} : Mst()}, h: Kn.Env.holds(Fk.Decide.env(b, q), us, ms, Fz.Syms(two))) -> Zo.Inside(Of(Re.Loop(), us, ms), Bz.Part(two, b, Fz.W(k), cod, arr, mem)):
  match h:
    case Tuple{+hv, +hw}:
      whole(Re.Loop(), us, ms, s, two, b, k, cod, arr, mem, e, f, hk, Lt.pass.fair(), run, Km.code(Re.Loop(), Fk.Decide.vars(b, q), Fk.Start.cells(b, q), Fk.Fars(), Fk.Side(), Fk.Zones(b, k), 0, 0, 0, us, ms, Fz.Syms(two), Fk.decide.fair(b, q, k, hk), hv, hw, Fz.fars(two, f), Fz.side(two, ms, g)))

def read3(+m: Mm.Buffers, +cs: Mm.Buffers, +x: U32, s: Tm.Same(m, cs, 3), h: {Me.Read(m, 3, 4) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(cs, 3, 4) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(cs, 3, 4), Me.Read(m, 3, 4), Some{x}, Tm.same.read(m, cs, 3, 4, s), h)

# LEMMA: the first pass decides
def decides(+two: Nat, +b: Bool, +q: Bool, +k: Nat, +vs: Xs(), +cs: Mm.Buffers, +us: Xs(), +ms: Mm.Buffers, +s: Me.St, +cod: U32, +arr: U32, +mem: U32, +e: Bz.Sizes(Ma.Sizes(ms), cod, arr, mem), +hk: Yes(Nat.is_lt(k, 7n)), +r1: {Me.Code.run(Fk.Start(), 0, 0, 0, vs, cs) == Some{Me.St{us, ms}} : Mst()}, +r2: {Me.Code.run(Re.Loop(), 0, 0, 0, us, ms) == Some{s} : Mst()}, +h: Start(two, b, q, vs, cs)) -> Zo.Inside(Of(Re.Loop(), us, ms), Bz.Part(two, b, Fz.W(k), cod, arr, mem)):
  +a = {begun(two, b, q, vs, cs, us, ms, r1, h) : K.P2(Kn.Env.holds(Fk.Decide.env(b, q), us, ms, Fz.Syms(two)), Tm.Same(cs, ms, 3))}
  +hr = {K.p2.snd(Cs.Fits(two), K.P2({Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, K.P2(Kn.Vars.hold(Fk.Start.vars(), vs, Fz.Syms(two)), Kn.Cells.hold(Fk.Start.cells(b, q), cs, Fz.Syms(two)))), h) : K.P2({Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, K.P2(Kn.Vars.hold(Fk.Start.vars(), vs, Fz.Syms(two)), Kn.Cells.hold(Fk.Start.cells(b, q), cs, Fz.Syms(two))))}
  decides.of(two, b, q, k, us, ms, s, cod, arr, mem, e, K.p2.fst(Cs.Fits(two), K.P2({Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, K.P2(Kn.Vars.hold(Fk.Start.vars(), vs, Fz.Syms(two)), Kn.Cells.hold(Fk.Start.cells(b, q), cs, Fz.Syms(two)))), h), hk,
    read3(cs, ms, Gr.U(two), K.p2.snd(Kn.Env.holds(Fk.Decide.env(b, q), us, ms, Fz.Syms(two)), Tm.Same(cs, ms, 3), a), K.p2.fst({Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, K.P2(Kn.Vars.hold(Fk.Start.vars(), vs, Fz.Syms(two)), Kn.Cells.hold(Fk.Start.cells(b, q), cs, Fz.Syms(two))), hr)), r2,
    K.p2.fst(Kn.Env.holds(Fk.Decide.env(b, q), us, ms, Fz.Syms(two)), Tm.Same(cs, ms, 3), a))

# The end
# -------

# what the last code must know
def Ends(+two: Nat, +b: Bool, +k: Nat, +us: Xs(), +ds: Mm.Buffers) -> Data:
  K.P2(Cs.Fits(two), K.P2({Me.Read(ds, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, K.P2(L.Room(us), K.P2(K.P2(S.Link.is(ds, two, 48, Me.Bit(b)), S.Link.is(ds, two, 17, 0)),
    K.P2(S.Vars.has(us, G.On(), 1), K.P2(S.Vars.has(us, G.Rel(), Gr.U(Sl.Slice.links(two))), K.P2(S.Vars.has(us, Mac.Two(), Gr.U(two)), K.P2(S.Vars.has(us, G.Bank(), Me.Bit(b)), K.P2(S.Vars.has(us, G.Vars(), Fz.W(k)), K.P2(S.Vars.has(us, G.Base(), 0), K.P2(S.Vars.has(us, G.Me(), 0), K.P2(S.Vars.has(us, G.Fail(), 0), K.P2(S.Vars.has(us, G.Fc(), 0), K.P2(S.Vars.has(us, G.Ent(), 0), S.Vars.has(us, G.Ripe(), 0)))))))))))))))

def linked(+two: Nat, +ds: Mm.Buffers, +d: U32, +x: U32, +h: S.Link.is(ds, two, d, x)) -> Cel(two, d, Ik.Num(x), ds):
  Ic.num(ds, U32.add(Gr.U(Sl.Slice.links(two)), d), U32.add(Kn.Sum([2], Fz.Syms(two)), d), x, Fz.Syms(two), h, Is.sym.by(Gr.U(Sl.Slice.links(two)), d))

def ends.code(+two: Nat, +b: Bool, +k: Nat, +us: Xs(), +ds: Mm.Buffers, +hk: Yes(Nat.is_lt(k, 7n)), h: Ends(two, b, k, us, ds)) -> Km.All(Of(Lu.End(), us, ds), Fk.Zones(b, k), Fz.Syms(two)):
  match h:
    case Tuple{+f, Tuple{+g, Tuple{+r, Tuple{Tuple{+l48, +l17}, Tuple{+on, Tuple{+rel, Tuple{+tw, Tuple{+bk, Tuple{+wi, Tuple{+ba, Tuple{+me, Tuple{+fa, Tuple{+fc, Tuple{+en, +ri}}}}}}}}}}}}}}:
      +ss = Fz.Syms(two)
      Km.code(Lu.End(), Fk.End.vars(b, Fz.W(k)), Fk.End.cells(b), Fk.Fars(), Fk.Side(), Fk.Zones(b, k), 0, 0, 0, us, ds, ss, Fk.end.fair(b, k, hk),
        (Ip.num(us, ss, G.On(), 1, on), (Ip.sym(us, ss, G.Rel(), 2, Gr.U(Sl.Slice.links(two)), rel, {==}), (Ip.sym(us, ss, Mac.Two(), 5, Gr.U(two), tw, {==}), (Ip.num(us, ss, G.Bank(), Me.Bit(b), bk), (Ip.num(us, ss, G.Vars(), Fz.W(k), wi), (Ip.num(us, ss, G.Base(), 0, ba), (Ip.num(us, ss, G.Me(), 0, me), (Ip.num(us, ss, G.Fail(), 0, fa), (Ip.num(us, ss, G.Fc(), 0, fc), (Ip.num(us, ss, G.Ent(), 0, en), (Ip.num(us, ss, G.Ripe(), 0, ri), (Ip.free(us, ss, G.Aside(), r, {==}), (Ip.free(us, ss, G.Wish(), r, {==}), (Ip.free(us, ss, G.T2(), r, {==}), (Ip.free(us, ss, G.T(), r, {==}), (Ip.free(us, ss, G.J(), r, {==}), (Ip.free(us, ss, G.U0(), r, {==}), (Ip.free(us, ss, G.Mode(), r, {==}), (Ip.free(us, ss, Mac.Run(), r, {==}), (Ip.free(us, ss, G.Turns(), r, {==}), Unit{})))))))))))))))))))), (linked(two, ds, 48, Me.Bit(b), l48), (linked(two, ds, 17, 0, l17), Unit{})), Fz.fars(two, f), Fz.side(two, ds, g))

def fits.of(+two: Nat, +b: Bool, +k: Nat, +us: Xs(), +ds: Mm.Buffers, h: Ends(two, b, k, us, ds)) -> Cs.Fits(two):
  match h:
    case Tuple{+f, _}:
      f

def end.fair() -> Yes(Lz.Sites.fair(To.Code.sites(Lu.End(), Nil{}))):
  {==}

# LEMMA
def ends(+two: Nat, +b: Bool, +k: Nat, +us: Xs(), +ds: Mm.Buffers, +s: Me.St, +cod: U32, +arr: U32, +mem: U32, e: Bz.Sizes(Ma.Sizes(ds), cod, arr, mem), +hk: Yes(Nat.is_lt(k, 7n)), +run: {Me.Code.run(Lu.End(), 0, 0, 0, us, ds) == Some{s} : Mst()}, +h: Ends(two, b, k, us, ds)) -> Zo.Inside(Of(Lu.End(), us, ds), Bz.Part(two, b, Fz.W(k), cod, arr, mem)):
  whole(Lu.End(), us, ds, s, two, b, k, cod, arr, mem, e, fits.of(two, b, k, us, ds, h), hk, end.fair(), run, ends.code(two, b, k, us, ds, hk, h))
