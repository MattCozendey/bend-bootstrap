import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/act.bend as Ac
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/rule.bend as Qr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_host.bend as Lh
import ./lanes_like_rest.bend as Lr
import ./lanes_follow_way.bend as Fw
import ./lanes_follow_same.bend as Fs
import ./lanes_follow_end.bend as Fe
import ./lanes_follow_gift.bend as Fg
import ./lanes_follow_gave.bend as Fv
import ./lanes_follow_grant.bend as Fr

# Ask.law of ./lanes_follow_way.bend
# ==================================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Mbs() -> Data:
  Maybe<&2, Mm.Buffers>

# The buffers of the model at the next dispatch
def Later(g: Bool, +a: U32, +z: Mm.Buffers) -> Mm.Buffers:
  match g:
    case True{}:
      Su.Stale.in(z, Su.Count(a))
    case False{}:
      z

def later(g: Bool, +a: U32, +vs: Fw.Vs(), +z: Mm.Buffers, +b: Nat, +r: Md.Rest) -> {Su.Stale(g, a, Md.Cfg.on{vs, z, b, r}) == Md.Cfg.on{vs, Later(g, a, z), b, r} : Md.Cfg}:
  match g:
    case True{}:
      {==}
    case False{}:
      {==}

def gives(+most: U32, +p: {Md.Plain(most) == False{} : Bool}) -> {Md.Has.host(most) == Md.Gives(most) : Bool}:
  %Equal.sym(Bool, Md.Plain(most), False{}, p) : {(_ || Md.Gives(most)) == Md.Gives(most) : Bool}
  {==}

# what the host of the model made of m5, and the two sides behind it
def Kept4(+pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +two: Nat, +g: Mm.Buffers) -> Data:
  K.P2(Lo.Big(g), K.P2(S.Control.is(g, 1, 0), K.P2({Me.Read(g, 3, 4) == Some{Gr.U(two)} : Mu()}, Ov.Kept(g, pc, fp, alt, sp, acc))))

def After(+rs: Fw.Rs()) -> Fw.Rs():
  Sv.Spirv.rest(Sv.Spirv.Round, rs)

def Gone(+gs: Fw.Grants()) -> Fw.Grants():
  Sv.Spirv.rest(Maybe<&2, Nat>, gs)

# what the answer does to the pages of the memory: the two sides have as many now, and the count of the model is not told; or the arrays got pages, and the memory and its count are as they were
def Paid(+most: U32, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Sa.Alt({Md.Has.host(most) == False{} : Bool}, Sa.Alt(K.P2(S.Control.is(v, 3, 1), Sigma<&2, &2, U32, k => K.P2(K.P2(F.Pages(z, 1, k), F.Pages(w, 1, k)), F.Untold(z, 34))>), K.P2(S.Control.is(v, 3, 2), K.P2(F.Size.same(m, z, 1), K.P2(F.Word.same(m, z, 34), F.Untold(z, 38))))))

def To.paid(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +c: Md.Cfg, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +qs: Md.Bytes(), +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Sigma<&2, &2, Fw.Vs(), us2 => Sigma<&2, &2, Mm.Buffers, m2 => K.P2({Mk.Step(c, most) == Fw.On(us2, m2, 1n, ts, gs, xs, qs) : Md.Cfg}, K.P2(Fw.Ready(two, most, n, True{}, hs, us2, m2, d1, u), Paid(most, m, v, u, m2)))>>

def to.ready(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +c: Md.Cfg, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +qs: Md.Bytes(), +d1: S.Cpu, +u: Mm.Buffers, h: To.paid(two, most, n, hs, m, v, c, ts, gs, xs, qs, d1, u)) -> Fw.To.ready(two, most, n, True{}, hs, c, ts, gs, xs, qs, d1, u):
  (+us2, h1) = h
  (+m2, h2) = h1
  (e, h3) = h2
  (r, _) = h3
  (us2, (m2, (e, r)))

# Fw.Ask.at with an answer y of the model, and for any rounds and answers that start with it
def Ask.by(+y: Maybe<&2, Nat>, +two: Nat, +most: U32, +n: Nat, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers) -> Type:
  @+q: Qr.Rule -> @+hs: L.Hs() -> @+us: Fw.Vs() -> @+m: Mm.Buffers -> @+rs: Fw.Rs() -> @+tz: {Sv.Spirv.turn(rs) == 0n : Nat} -> @+gs: Fw.Grants() -> @+ya: {Sv.Spirv.answer(gs) == y : Maybe<&2, Nat>} -> @+xs: Md.Bytes() -> @+x: List<&2, Word(8n)> -> @+qs: Md.Bytes() -> @+o: Fw.Stopped(two, most, n, Con{w, hs}, us, m, d, v) ->
    @+h: Fs.Good(Qr.Step(q, Fw.On(us, m, 0n, rs, gs, xs, Con{x, qs}), most)) -> K.P2(Fw.Same(q, Fw.On(us, m, 0n, rs, gs, xs, Con{x, qs}), most),
      K.P2(F.Over(Fw.On(us, m, 0n, rs, gs, xs, Con{x, qs}), 4), To.paid(two, most, n, hs, m, v, Fw.On(us, m, 0n, rs, gs, xs, Con{x, qs}), After(rs), Gone(gs), xs, Con{x, qs}, d, w)))

def Done(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +m5: Mm.Buffers, +a: U32, +k: U32, +y: Maybe<&2, Nat>, +w: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, b => Sigma<&2, &2, U32, x => K.P2({Md.Granted(m5, a, k, y, most) == Some{Sv.Spirv.with_control(b, 4, x)} : Mbs()}, K.P2(K.P2(Lo.Big(b), Fr.Like(m5, b)), K.P2(L.Sim(Md.Has.host(most), two, n, True{}, hs, Later(Md.Gives(most), a, Fr.Ready(b, x)), w), Paid(most, m, v, w, Later(Md.Gives(most), a, Fr.Ready(b, x))))))>>

# The pages
# ---------
def one.two(-G: Type, +v: Mm.Buffers, a: S.Control.is(v, 3, 1), b: S.Control.is(v, 3, 2)) -> G:
  K.ft(G, Equal.cong(Mu(), Bool, x => U32.is_eq(Maybe.default(&2, U32, x, 0), 1), Some{1}, Some{2}, Equal.trans(Mu(), Some{1}, Me.Read(v, 0, 3), Some{2}, Equal.sym(Mu(), Me.Read(v, 0, 3), Some{1}, a), b)))

def less.same(+z: Mm.Buffers, +w: Mm.Buffers, +b: U32, +s: U32, ez: {W.Size(z, b) == Some{s} : Mu()}, ew: {W.Size(w, b) == Some{s} : Mu()}) -> Sa.Less(z, w, b):
  (s, (ez, Inr{(s, (ew, Inl{Lr.le.same(s)}))}))

def longs(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, p: N.Break.puts(v, w, two)) -> K.P2(N.Longer(v, w, 1), N.Longer(v, w, 2)):
  (p0, _) = p
  (_, p1) = p0
  (_, p2) = p1
  (_, p3) = p2
  (_, p4) = p3
  (_, p5) = p4
  (_, p6) = p5
  (_, p7) = p6
  (_, p8) = p7
  (g1, p9) = p8
  (g2, _) = p9
  (g1, g2)

def parts(+host: Bool, +two: Nat, +n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, s: L.Sim(host, two, n, False{}, hs, m, v)) -> K.P2(L.Words(two, F.Asked(v), False{}, m, v), K.P2(K.P2(F.Pages.like(host, m, v), L.Even(host, m, v)), Sa.Lesses(m, v))):
  (ws, s1) = s
  (pe, s2) = s1
  (mt, _) = s2
  (_, mt1) = mt
  (_, ls) = mt1
  (ws, (pe, ls))

def less.one(+m: Mm.Buffers, +v: Mm.Buffers, +z: Mm.Buffers, +w: Mm.Buffers, +s: F.Size.same(m, z, 1), l: Sa.Lesses(m, v), g: K.P2(N.Longer(v, w, 1), N.Longer(v, w, 2))) -> Sa.Less(z, w, 1):
  (_, l1) = l
  (l2, _) = l1
  (+g1, _) = g
  Fs.less(m, z, w, 1, s, Lh.less(m, v, w, 1, l2, g1))

def less.two(+m: Mm.Buffers, +v: Mm.Buffers, +z: Mm.Buffers, +w: Mm.Buffers, +s: F.Size.same(m, z, 2), l: Sa.Lesses(m, v), g: K.P2(N.Longer(v, w, 1), N.Longer(v, w, 2))) -> Sa.Less(z, w, 2):
  (_, l1) = l
  (_, l2) = l1
  (_, +g2) = g
  Fs.less(m, z, w, 2, s, Lh.less(m, v, w, 2, l2, g2))

# while the program asks for pages of the memory, both have as many
def even(+m: Mm.Buffers, +v: Mm.Buffers, +as: {F.Asked(v) == True{} : Bool}, +v3: S.Control.is(v, 3, 1), h: L.Even(True{}, m, v)) -> F.Size.same(m, v, 1):
  match h:
    case Inl{e}:
      e
    case Inr{e}:
      K.ft(F.Size.same(m, v, 1), (%Lo.control(v, 3, 1, v3) : {(True{} && U32.is_eq(_, 1)) == False{} : Bool}; (%as : {(_ && U32.is_eq(Sv.Spirv.control(v, 3), 1)) == False{} : Bool}; e)))

def Thirds(+most: U32, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  K.P2(Gc.Alt(Gc.And(S.Control.is(v, 0, 4), S.Control.is(v, 3, 2)), Gc.And(F.Size.same(v, w, 2), F.Word.same(v, w, 38))), Hp.Ex(U32, a => Hp.Ex(U32, b => Gc.And(Gc.And(F.Pages(v, 1, a), F.Pages(w, 1, b)), Lr.Grew(v, w, most, a, b)))))

def arrays(+v: Mm.Buffers, +w: Mm.Buffers, +v3: S.Control.is(v, 3, 1), h: Gc.Alt(Gc.And(S.Control.is(v, 0, 4), S.Control.is(v, 3, 2)), Gc.And(F.Size.same(v, w, 2), F.Word.same(v, w, 38)))) -> K.P2(F.Size.same(v, w, 2), F.Word.same(v, w, 38)):
  match h:
    case Inl{Tuple{_, b}}:
      one.two(K.P2(F.Size.same(v, w, 2), F.Word.same(v, w, 38)), v, v3, b)
    case Inr{Tuple{a, b}}:
      (a, b)

def arrays.to(+m: Mm.Buffers, +z: Mm.Buffers, +w: Mm.Buffers, +s2: F.Size.same(m, z, 2), +e8: F.Word.same(m, z, 38), h: Gc.And(F.Size.same(m, w, 2), Lr.Two(m, w))) -> Gc.And(F.Size.same(z, w, 2), Lr.Two(z, w)):
  (x, y) = h
  (Equal.trans(Mu(), W.Size(w, 2), W.Size(m, 2), W.Size(z, 2), x, Equal.sym(Mu(), W.Size(z, 2), W.Size(m, 2), s2)), Fs.two.to(m, z, w, e8, y))

def like.one(+most: U32, +m: Mm.Buffers, +v: Mm.Buffers, +z: Mm.Buffers, +w: Mm.Buffers, +q: U32, +v3: S.Control.is(v, 3, 1), pz: F.Pages(z, 1, q), pw: F.Pages(w, 1, q), +s2: F.Size.same(m, z, 2), +e8: F.Word.same(m, z, 38), un: F.Untold(z, 34), h: F.Pages.like(True{}, m, v), t: Thirds(most, v, w)) -> F.Pages.like(True{}, z, w):
  (a, _) = h
  (+e2, +t2) = a
  (b, _) = t
  (arrays.to(m, z, w, s2, e8, Lr.arrays.move(m, v, w, e2, t2, arrays(v, w, v3, b))), (q, (q, (Lr.le.same(q), ((pz, pw), Inr{Inr{Inr{un}}})))))

def no.wants(+v: Mm.Buffers, +v3: S.Control.is(v, 3, 2), h: F.Wants(v)) -> Empty:
  (_, a) = h
  one.two(Empty, v, a, v3)

def size.pages(+z: Mm.Buffers, +w: Mm.Buffers, +b: U32, +q: U32, h: F.Pages(z, b, q), g: F.Pages(w, b, q)) -> F.Size.same(z, w, b):
  (_, a) = h
  (_, c) = g
  Equal.trans(Mu(), W.Size(w, b), Some{U32.mul(q, 16384)}, W.Size(z, b), c, Equal.sym(Mu(), W.Size(z, b), Some{U32.mul(q, 16384)}, a))

def like.two(+most: U32, +m: Mm.Buffers, +v: Mm.Buffers, +z: Mm.Buffers, +w: Mm.Buffers, +q: U32, +v3: S.Control.is(v, 3, 2), pz: F.Pages(z, 2, q), pw: F.Pages(w, 2, q), +s1: F.Size.same(m, z, 1), +e4: F.Word.same(m, z, 34), un: F.Untold(z, 38), h: F.Pages.like(True{}, m, v), t: Thirds(most, v, w)) -> F.Pages.like(True{}, z, w):
  (_, o) = h
  (_, b) = t
  ((size.pages(z, w, 2, q, pz, pw), Inr{Inr{un}}), Fs.one.to(m, z, w, s1, e4, Lr.one.of(m, v, w, most, no.wants(v, v3), o, b)))

def less.pages(+z: Mm.Buffers, +w: Mm.Buffers, +b: U32, +q: U32, h: F.Pages(z, b, q), g: F.Pages(w, b, q)) -> Sa.Less(z, w, b):
  (_, a) = h
  (_, c) = g
  less.same(z, w, b, U32.mul(q, 16384), a, c)

# The answer, for each buffer
# ---------------------------
def given.like(+d: Mm.Buffer, +m: Mm.Buffers, +q: U32, +b: U32, +h0: {U32.is_eq(0, b) == False{} : Bool}, +h3: {U32.is_eq(3, b) == False{} : Bool}, t1: {Sa.Words.of(Mm.Buffers.at(Fr.Given(m, b, q, d), 1)) == Sa.Words.of(Mm.Buffers.at(m, 1)) : Sa.Ws()}, t2: {Sa.Words.of(Mm.Buffers.at(Fr.Given(m, b, q, d), 2)) == Sa.Words.of(Mm.Buffers.at(m, 2)) : Sa.Ws()}) -> Fr.Like(m, Fr.Given(m, b, q, d)):
  (Fr.given.other(d, m, b, q, 0, h0), (Fr.given.other(d, m, b, q, 3, h3), (t1, t2)))

def words.other(+d: Mm.Buffer, +m: Mm.Buffers, +b: U32, +q: U32, +c: U32, +h: {U32.is_eq(c, b) == False{} : Bool}) -> {Sa.Words.of(Mm.Buffers.at(Fr.Given(m, b, q, d), c)) == Sa.Words.of(Mm.Buffers.at(m, c)) : Sa.Ws()}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Sa.Ws(), a => Sa.Words.of(a), Mm.Buffers.at(Fr.Given(m, b, q, d), c), Mm.Buffers.at(m, c), Fr.given.other(d, m, b, q, c, h))

def pages.fits(+w: Mm.Buffers, +b: U32, +q: U32, h: F.Pages(w, b, q)) -> Yes(U32.is_lt(q, 65536)):
  (l, _) = h
  l

def size.at(+m: Mm.Buffers, +z: Mm.Buffers, +c: U32, e: {Mm.Buffers.at(z, c) == Mm.Buffers.at(m, c) : Maybe<&2, Mm.Buffer>}) -> F.Size.same(m, z, c):
  Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), a => W.Size.of(a), Mm.Buffers.at(z, c), Mm.Buffers.at(m, c), e)

def granted(+d: Mm.Buffer, +m5: Mm.Buffers, +b: U32, +p: U32, +y: U32, +q: U32, +y0: Maybe<&2, Nat>, +most: U32, +hh: {Md.Has.host(most) == True{} : Bool}, +lb: Yes(U32.is_lt(b, 3)), +e: {Mm.Buffers.at(m5, b) == Some{d} : Maybe<&2, Mm.Buffer>}, +ep: {Sv.Spirv.pages(d) == p : U32}, +gg: {Sv.Spirv.grown(y0, p, y, Md.Cap(most)) == q : U32}) ->
  {Md.Granted(m5, b, y, y0, most) == Some{Sv.Spirv.with_control(Fr.Given(m5, b, q, d), 4, q)} : Mbs()}:
  Equal.trans(Mbs(), Md.Granted(m5, b, y, y0, most), Sv.Spirv.grow(m5, b, y, y0, Md.Cap(most)), Some{Sv.Spirv.with_control(Fr.Given(m5, b, q, d), 4, q)}, Md.granted.cap(m5, b, y, y0, most, hh), Fr.grow(d, m5, b, p, y, q, y0, Md.Cap(most), lb, e, ep, gg))

def made.one(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +m5: Mm.Buffers, +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5), +bg: Lo.Big(m5), +f5: S.Control.is(m, 5, 0), +as: {F.Asked(v) == True{} : Bool}, +p: N.Break.puts(v, w, two), +s: L.Sim(Md.Has.host(most), two, n, False{}, Con{w, hs}, m, v), +d: Mm.Buffer, +y: U32, +y0: Maybe<&2, Nat>, +q: U32, +e: {Mm.Buffers.at(m5, 1) == Some{d} : Maybe<&2, Mm.Buffer>}, +gv: {Md.Gives(most) == True{} : Bool}, +hh: {Md.Has.host(most) == True{} : Bool}, +v3: S.Control.is(v, 3, 1), +w4: S.Control.is(w, 4, q), +w5: S.Control.is(w, 5, 0), +pw: F.Pages(w, 1, q), t: Thirds(most, v, w),
  ps: K.P2(L.Words(two, F.Asked(v), False{}, m, v), K.P2(K.P2(F.Pages.like(Md.Has.host(most), m, v), L.Even(Md.Has.host(most), m, v)), Sa.Lesses(m, v))), eg: {Md.Granted(m5, 1, y, y0, most) == Some{Sv.Spirv.with_control(Fr.Given(m5, 1, q, d), 4, q)} : Mbs()}) -> Done(two, most, n, hs, m, v, m5, 1, y, y0, w):
  (_, ps1) = ps
  (pe, +ls) = ps1
  (pg, _) = pe
  +b0 = Fr.Given(m5, 1, q, d)
  +lk = {given.like(d, m5, q, 1, {==}, {==}, Fr.given.words(d, m5, 1, q, e), words.other(d, m5, 1, q, 2, {==})) : Fr.Like(m5, b0)}
  +b1 = {Fr.like.big(m5, b0, bg, lk) : Lo.Big(b0)}
  +ws = {Ov.Keeps(pc, fp, alt, sp, acc) : List<&2, Lo.Low>}
  +z = Fr.Ready(b0, q)
  +gz = {Lo.big.move(b0, z, b1, Lo.size(Fr.Puts(q), b0, z, 0, Fr.puts(b0, q, b1))) : Lo.Big(z)}
  +z1 = Fv.Stale(z, 34, 35)
  +nw = {Fr.now.stale(Fr.N(two), q, m, z, 34, 35, gz, {==}, {==}, {==}, ({==}, ({==}, ({==}, {==}))), Fr.now(Fr.N(two), pc, fp, alt, sp, acc, m, m5, b0, q, l, b1, lk, f5)) : Fr.Now(Fr.N(two), q, m, z1)}
  +pz = {(pages.fits(w, 1, q, pw), K.trans3(Mu(), W.Size(z1, 1), W.Size(z, 1), W.Size(b0, 1), Some{U32.mul(q, 16384)}, Fv.stale.size(z, 34, 35, gz, {==}, {==}, 1), Lo.size(Fr.Puts(q), b0, z, 1, Fr.puts(b0, q, b1)), Fr.given.size(d, m5, 1, q))) : F.Pages(z1, 1, q)}
  +so = {Equal.trans(Mu(), W.Size(z1, 2), W.Size(z, 2), W.Size(m, 2), Fv.stale.size(z, 34, 35, gz, {==}, {==}, 2), size.at(m, z, 2, Fr.buffer(ws, m, m5, b0, q, l, b1, 2, {==}, Fr.given.other(d, m5, 1, q, 2, {==})))) : F.Size.same(m, z1, 2)}
  +eo = {Equal.trans(Mu(), Me.Read(z1, 0, 38), Me.Read(z, 0, 38), Me.Read(m, 0, 38), Fv.stale.word(z, 34, 35, gz, {==}, {==}, 38, {==}), Fr.way(ws, m, m5, b0, q, l, b1, Fr.given.other(d, m5, 1, q, 0, {==}), 38, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, Unit{}))))) : F.Word.same(m, z1, 38)}
  +un = {Fv.stale.told(z, 34, 35, gz, {==}, {==}, {==}) : F.Untold(z1, 34)}
  +lg = {longs(v, w, two, p) : K.P2(N.Longer(v, w, 1), N.Longer(v, w, 2))}
  (b0, (q, (eg, ((b1, lk), ((%Equal.sym(Bool, Md.Gives(most), True{}, gv) : L.Sim(Md.Has.host(most), two, n, True{}, hs, Later(_, 1, z), w);
    Fr.sim.now(Md.Has.host(most), two, n, hs, q, m, v, z1, w, as, nw, w4, w5, (%Equal.sym(Bool, Md.Has.host(most), True{}, hh) : F.Pages.like(_, z1, w); like.one(most, m, v, z1, w, q, v3, pz, pw, so, eo, un, (%hh : F.Pages.like(_, m, v); pg), t)), less.pages(z1, w, 1, q, pz, pw), less.two(m, v, z1, w, so, ls, lg), p, s)),
    (%Equal.sym(Bool, Md.Gives(most), True{}, gv) : Paid(most, m, v, w, Later(_, 1, z)); Inr{Inl{(v3, (q, ((pz, pw), un)))}}))))))

def made.two(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +m5: Mm.Buffers, +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5), +bg: Lo.Big(m5), +f5: S.Control.is(m, 5, 0), +as: {F.Asked(v) == True{} : Bool}, +p: N.Break.puts(v, w, two), +s: L.Sim(Md.Has.host(most), two, n, False{}, Con{w, hs}, m, v), +d: Mm.Buffer, +y: U32, +y0: Maybe<&2, Nat>, +q: U32, +e: {Mm.Buffers.at(m5, 2) == Some{d} : Maybe<&2, Mm.Buffer>}, +gv: {Md.Gives(most) == True{} : Bool}, +hh: {Md.Has.host(most) == True{} : Bool}, +v3: S.Control.is(v, 3, 2), +w4: S.Control.is(w, 4, q), +w5: S.Control.is(w, 5, 0), +pw: F.Pages(w, 2, q), t: Thirds(most, v, w),
  ps: K.P2(L.Words(two, F.Asked(v), False{}, m, v), K.P2(K.P2(F.Pages.like(Md.Has.host(most), m, v), L.Even(Md.Has.host(most), m, v)), Sa.Lesses(m, v))), eg: {Md.Granted(m5, 2, y, y0, most) == Some{Sv.Spirv.with_control(Fr.Given(m5, 2, q, d), 4, q)} : Mbs()}) -> Done(two, most, n, hs, m, v, m5, 2, y, y0, w):
  (_, ps1) = ps
  (pe, +ls) = ps1
  (pg, _) = pe
  +b0 = Fr.Given(m5, 2, q, d)
  +lk = {given.like(d, m5, q, 2, {==}, {==}, words.other(d, m5, 2, q, 1, {==}), Fr.given.words(d, m5, 2, q, e)) : Fr.Like(m5, b0)}
  +b1 = {Fr.like.big(m5, b0, bg, lk) : Lo.Big(b0)}
  +ws = {Ov.Keeps(pc, fp, alt, sp, acc) : List<&2, Lo.Low>}
  +z = Fr.Ready(b0, q)
  +gz = {Lo.big.move(b0, z, b1, Lo.size(Fr.Puts(q), b0, z, 0, Fr.puts(b0, q, b1))) : Lo.Big(z)}
  +z1 = Fv.Stale(z, 38, 39)
  +nw = {Fr.now.stale(Fr.N(two), q, m, z, 38, 39, gz, {==}, {==}, {==}, ({==}, ({==}, ({==}, {==}))), Fr.now(Fr.N(two), pc, fp, alt, sp, acc, m, m5, b0, q, l, b1, lk, f5)) : Fr.Now(Fr.N(two), q, m, z1)}
  +pz = {(pages.fits(w, 2, q, pw), K.trans3(Mu(), W.Size(z1, 2), W.Size(z, 2), W.Size(b0, 2), Some{U32.mul(q, 16384)}, Fv.stale.size(z, 38, 39, gz, {==}, {==}, 2), Lo.size(Fr.Puts(q), b0, z, 2, Fr.puts(b0, q, b1)), Fr.given.size(d, m5, 2, q))) : F.Pages(z1, 2, q)}
  +so = {Equal.trans(Mu(), W.Size(z1, 1), W.Size(z, 1), W.Size(m, 1), Fv.stale.size(z, 38, 39, gz, {==}, {==}, 1), size.at(m, z, 1, Fr.buffer(ws, m, m5, b0, q, l, b1, 1, {==}, Fr.given.other(d, m5, 2, q, 1, {==})))) : F.Size.same(m, z1, 1)}
  +eo = {Equal.trans(Mu(), Me.Read(z1, 0, 34), Me.Read(z, 0, 34), Me.Read(m, 0, 34), Fv.stale.word(z, 38, 39, gz, {==}, {==}, 34, {==}), Fr.way(ws, m, m5, b0, q, l, b1, Fr.given.other(d, m5, 2, q, 0, {==}), 34, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, Unit{}))))) : F.Word.same(m, z1, 34)}
  +un = {Fv.stale.told(z, 38, 39, gz, {==}, {==}, {==}) : F.Untold(z1, 38)}
  +lg = {longs(v, w, two, p) : K.P2(N.Longer(v, w, 1), N.Longer(v, w, 2))}
  (b0, (q, (eg, ((b1, lk), ((%Equal.sym(Bool, Md.Gives(most), True{}, gv) : L.Sim(Md.Has.host(most), two, n, True{}, hs, Later(_, 2, z), w);
    Fr.sim.now(Md.Has.host(most), two, n, hs, q, m, v, z1, w, as, nw, w4, w5, (%Equal.sym(Bool, Md.Has.host(most), True{}, hh) : F.Pages.like(_, z1, w); like.two(most, m, v, z1, w, q, v3, pz, pw, so, eo, un, (%hh : F.Pages.like(_, m, v); pg), t)), less.one(m, v, z1, w, so, ls, lg), less.pages(z1, w, 2, q, pz, pw), p, s)),
    (%Equal.sym(Bool, Md.Gives(most), True{}, gv) : Paid(most, m, v, w, Later(_, 2, z)); Inr{Inr{(v3, (so, (eo, un)))}}))))))

# no host: the answer is 0
def like.none(+m: Mm.Buffers, +v: Mm.Buffers, +z: Mm.Buffers, +w: Mm.Buffers, +e4: F.Word.same(m, z, 34), +e8: F.Word.same(m, z, 38), h: F.Pages.like(False{}, m, v), g: Gc.And(F.Word.same(v, w, 34), F.Word.same(v, w, 38))) -> F.Pages.like(False{}, z, w):
  (a, b) = h
  (c, d) = g
  (Fs.word.to(m, z, w, 34, e4, Lr.word.move(m, v, w, 34, a, c)), Fs.word.to(m, z, w, 38, e8, Lr.word.move(m, v, w, 38, b, d)))

def made.none(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +m5: Mm.Buffers, +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5), +bg: Lo.Big(m5), +f5: S.Control.is(m, 5, 0), +as: {F.Asked(v) == True{} : Bool}, +p: N.Break.puts(v, w, two), +s: L.Sim(Md.Has.host(most), two, n, False{}, Con{w, hs}, m, v), +a: U32, +k: U32, +y: Maybe<&2, Nat>, +gv: {Md.Gives(most) == False{} : Bool}, +hh: {Md.Has.host(most) == False{} : Bool}, +w4: S.Control.is(w, 4, 0), +w5: S.Control.is(w, 5, 0), t: Gc.And(F.Word.same(v, w, 34), F.Word.same(v, w, 38)),
  ps: K.P2(L.Words(two, F.Asked(v), False{}, m, v), K.P2(K.P2(F.Pages.like(Md.Has.host(most), m, v), L.Even(Md.Has.host(most), m, v)), Sa.Lesses(m, v)))) -> Done(two, most, n, hs, m, v, m5, a, k, y, w):
  (_, ps1) = ps
  (pe, +ls) = ps1
  (pg, _) = pe
  +lk = {({==}, ({==}, ({==}, {==}))) : Fr.Like(m5, m5)}
  +ws = {Ov.Keeps(pc, fp, alt, sp, acc) : List<&2, Lo.Low>}
  +z = Fr.Ready(m5, 0)
  +lg = {longs(v, w, two, p) : K.P2(N.Longer(v, w, 1), N.Longer(v, w, 2))}
  (m5, (0, (Md.granted.none(m5, a, k, y, most, hh), ((bg, lk), ((%Equal.sym(Bool, Md.Gives(most), False{}, gv) : L.Sim(Md.Has.host(most), two, n, True{}, hs, Later(_, a, z), w);
    Fr.sim.now(Md.Has.host(most), two, n, hs, 0, m, v, z, w, as, Fr.now(Fr.N(two), pc, fp, alt, sp, acc, m, m5, m5, 0, l, bg, lk, f5), w4, w5, (%Equal.sym(Bool, Md.Has.host(most), False{}, hh) : F.Pages.like(_, z, w); like.none(m, v, z, w, Fr.way(ws, m, m5, m5, 0, l, bg, {==}, 34, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, Unit{})))), Fr.way(ws, m, m5, m5, 0, l, bg, {==}, 38, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, Unit{})))), (%hh : F.Pages.like(_, m, v); pg), t)),
      less.one(m, v, z, w, size.at(m, z, 1, Fr.buffer(ws, m, m5, m5, 0, l, bg, 1, {==}, {==})), ls, lg), less.two(m, v, z, w, size.at(m, z, 2, Fr.buffer(ws, m, m5, m5, 0, l, bg, 2, {==}, {==})), ls, lg), p, s)), Inl{hh})))))

# The next dispatch
# -----------------
def put.word(+m5: Mm.Buffers, +b: Mm.Buffers, +x: U32, +bg: Lo.Big(b), +lk: Fr.Like(m5, b), +j: U32, +y: U32, ap: Yes(W.Apart(0, 4, 0, j)), h: S.Control.is(m5, j, y)) -> S.Control.is(Sv.Spirv.with_control(b, 4, x), j, y):
  +g = Sv.Spirv.with_control(b, 4, x)
  K.trans3(Mu(), Me.Read(g, 0, j), Me.Read(b, 0, j), Me.Read(m5, 0, j), Some{y}, W.other(b, 0, 4, x, g, 0, j, Lo.wrote(b, 4, x, bg, {==}), ap), Fr.word(m5, b, j, Fr.like.zero(m5, b, lk)), h)

def put.code(+m5: Mm.Buffers, +b: Mm.Buffers, +x: U32, +two: U32, +bg: Lo.Big(b), +lk: Fr.Like(m5, b), h: {Me.Read(m5, 3, 4) == Some{two} : Mu()}) -> {Me.Read(Sv.Spirv.with_control(b, 4, x), 3, 4) == Some{two} : Mu()}:
  +g = Sv.Spirv.with_control(b, 4, x)
  Equal.trans(Mu(), Me.Read(g, 3, 4), Me.Read(m5, 3, 4), Some{two}, Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), a => W.Read.at(a, 4), Mm.Buffers.at(g, 3), Mm.Buffers.at(m5, 3), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(g, 3), Mm.Buffers.at(b, 3), Mm.Buffers.at(m5, 3), Sa.at.stays(b, 0, 4, x, g, 3, Lo.wrote(b, 4, x, bg, {==}), {==}), Fr.like.three(m5, b, lk))), h)

def put.kept(+m5: Mm.Buffers, +b: Mm.Buffers, +x: U32, +bg: Lo.Big(b), +lk: Fr.Like(m5, b), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, k: Ov.Kept(m5, pc, fp, alt, sp, acc)) -> Ov.Kept(Sv.Spirv.with_control(b, 4, x), pc, fp, alt, sp, acc):
  (k6, k1) = k
  (k7, k2) = k1
  (k8, k3) = k2
  (k9, k10) = k3
  (put.word(m5, b, x, bg, lk, 6, pc, {==}, k6), (put.word(m5, b, x, bg, lk, 7, fp, {==}, k7), (put.word(m5, b, x, bg, lk, 8, alt, {==}, k8), (put.word(m5, b, x, bg, lk, 9, sp, {==}, k9), put.word(m5, b, x, bg, lk, 10, acc, {==}, k10)))))

def ready(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, o: Lv.Other, +z: Mm.Buffers, +z1: Mm.Buffers, +w: Mm.Buffers, +st: S.Control.is(w, 0, 0), e: {Lv.Other.next(o) == 0 : U32}, s: L.Sim(Md.Has.host(most), two, n, True{}, hs, z1, w)) ->
  Fw.Ready(two, most, n, True{}, hs, Lv.Vars(T.Kept{1, 0, pc, fp, alt, sp, Gr.U(two), acc, z}, o), z1, S.Cpu{pc, fp, alt, sp, acc}, w):
  match o:
    case Lv.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w0, +fs, +fe, +fm}:
      (({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==})), (s, ((st, {==}), ({==}, Equal.cong(U32, Mu(), x => Some{x}, next, 0, e)))))

def step(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +v: Mm.Buffers, +m5: Mm.Buffers, +w: Mm.Buffers, +a: U32, +k: U32, +y: Maybe<&2, Nat>, +rs: Fw.Rs(), +tz: {Sv.Spirv.turn(rs) == 0n : Nat}, +gs: Fw.Grants(), +ya: {Sv.Spirv.answer(gs) == y : Maybe<&2, Nat>}, +xs: Md.Bytes(), +qs: Md.Bytes(), +c: Md.Cfg, +z: Mm.Buffers, +x: U32,
  +e: {Mk.Step(c, most) == Su.After(4, a, Md.Serve(4, m5, a, k, Md.Rest{rs, gs, xs, qs}, most), most) : Md.Cfg}, +eg: {Md.Granted(m5, a, k, y, most) == Some{Sv.Spirv.with_control(z, 4, x)} : Mbs()}, +st: S.Control.is(w, 0, 0),
  f: Lv.Fresh(Md.Next(Sv.Spirv.with_control(z, 4, x), Md.Rest{rs, Gone(gs), xs, qs}), T.Kept{1, 0, pc, fp, alt, sp, Gr.U(two), acc, Fr.Ready(z, x)}, 1n, Md.Rest{After(rs), Gone(gs), xs, qs}), s: L.Sim(Md.Has.host(most), two, n, True{}, hs, Later(Md.Gives(most), a, Fr.Ready(z, x)), w), pd: Paid(most, m, v, w, Later(Md.Gives(most), a, Fr.Ready(z, x)))) ->
  To.paid(two, most, n, hs, m, v, c, After(rs), Gone(gs), xs, qs, S.Cpu{pc, fp, alt, sp, acc}, w):
  (+o, f1) = f
  (nx, +f2) = f1
  +g4 = Sv.Spirv.with_control(z, 4, x)
  +r1 = {Md.Rest{rs, Gone(gs), xs, qs} : Md.Rest}
  +r2 = {Md.Rest{After(rs), Gone(gs), xs, qs} : Md.Rest}
  +kp = {T.Kept{1, 0, pc, fp, alt, sp, Gr.U(two), acc, Fr.Ready(z, x)} : T.Kept}
  +eh = {(%Equal.sym(Maybe<&2, Nat>, Sv.Spirv.answer(gs), y, ya) : {Md.Granted(m5, a, k, _, most) == Some{Sv.Spirv.with_control(z, 4, x)} : Mbs()}; eg) : {Md.Granted(m5, a, k, Sv.Spirv.answer(gs), most) == Some{Sv.Spirv.with_control(z, 4, x)} : Mbs()}}
  +e1 = {(%eh : {Mk.Step(c, most) == Su.Stale(Md.Gives(most), a, Md.Next.if(_, r1)) : Md.Cfg}; e) : {Mk.Step(c, most) == Su.Stale(Md.Gives(most), a, Md.Next(g4, r1)) : Md.Cfg}}
  +e2 = {(%f2 : {Mk.Step(c, most) == Su.Stale(Md.Gives(most), a, _) : Md.Cfg}; e1) : {Mk.Step(c, most) == Su.Stale(Md.Gives(most), a, Md.Cfg.on{Lv.Vars(kp, o), Fr.Ready(z, x), 1n, r2}) : Md.Cfg}}
  (Lv.Vars(kp, o), (Later(Md.Gives(most), a, Fr.Ready(z, x)), (Equal.trans(Md.Cfg, Mk.Step(c, most), Su.Stale(Md.Gives(most), a, Md.Cfg.on{Lv.Vars(kp, o), Fr.Ready(z, x), 1n, r2}), Md.Cfg.on{Lv.Vars(kp, o), Later(Md.Gives(most), a, Fr.Ready(z, x)), 1n, r2}, e2, later(Md.Gives(most), a, Lv.Vars(kp, o), Fr.Ready(z, x), 1n, r2)),
    (ready(two, most, n, hs, pc, fp, alt, sp, acc, o, Fr.Ready(z, x), Later(Md.Gives(most), a, Fr.Ready(z, x)), w, st, nx, s), pd))))

def gone(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +v: Mm.Buffers, +m5: Mm.Buffers, +w: Mm.Buffers, +a: U32, +k: U32, +y: Maybe<&2, Nat>, +rs: Fw.Rs(), +tz: {Sv.Spirv.turn(rs) == 0n : Nat}, +gs: Fw.Grants(), +ya: {Sv.Spirv.answer(gs) == y : Maybe<&2, Nat>}, +xs: Md.Bytes(), +qs: Md.Bytes(), +c: Md.Cfg,
  +e: {Mk.Step(c, most) == Su.After(4, a, Md.Serve(4, m5, a, k, Md.Rest{rs, gs, xs, qs}, most), most) : Md.Cfg}, +st: S.Control.is(w, 0, 0), +nn: Yes(U32.is_ne(fp, 0)), +o1: S.Control.is(m5, 1, 0), +o4: {Me.Read(m5, 3, 4) == Some{Gr.U(two)} : Mu()}, +kp: Ov.Kept(m5, pc, fp, alt, sp, acc), h: Done(two, most, n, hs, m, v, m5, a, k, y, w)) ->
  To.paid(two, most, n, hs, m, v, c, After(rs), Gone(gs), xs, qs, S.Cpu{pc, fp, alt, sp, acc}, w):
  (+z, h1) = h
  (+x, h2) = h1
  (eg, h3) = h2
  (h4, h5) = h3
  (+bz, +lk) = h4
  (s, pd) = h5
  step(two, most, n, hs, pc, fp, alt, sp, acc, m, v, m5, w, a, k, y, rs, tz, gs, ya, xs, qs, c, z, x, e, eg, st, 
    (%tz : Lv.Fresh(Md.Next(Sv.Spirv.with_control(z, 4, x), Md.Rest{rs, Gone(gs), xs, qs}), T.Kept{1, U32.from_nat(_), pc, fp, alt, sp, Gr.U(two), acc, Md.Ready(Sv.Spirv.with_control(z, 4, x), _)}, 1n+_, Md.Rest{After(rs), Gone(gs), xs, qs});
      Ov.next.fresh(Sv.Spirv.with_control(z, 4, x), rs, Gone(gs), xs, qs, pc, fp, alt, sp, Gr.U(two), acc, Fr.put.big(z, x, bz), nn, put.word(m5, z, x, bz, lk, 1, 0, {==}, o1), put.code(m5, z, x, Gr.U(two), bz, lk, o4), put.kept(m5, z, x, bz, lk, pc, fp, alt, sp, acc, kp))), s, pd)

# The question
# ------------
def five(a: Mu(), b: Mu(), h: Yes(Qr.Asks.pages(a, b))) -> {b == Some{0} : Mu()}:
  match a b:
    case None{} None{}:
      K.ff({None{} == Some{0} : Mu()}, h)
    case None{} Some{+y}:
      K.ff({Some{y} == Some{0} : Mu()}, h)
    case Some{_} None{}:
      K.ff({None{} == Some{0} : Mu()}, h)
    case Some{+x} Some{+y}:
      Equal.cong(U32, Mu(), z => Some{z}, y, 0, Q.eq.of(y, 0, K.and.r(Bool.or(U32.is_eq(x, 1), U32.is_eq(x, 2)), U32.is_eq(y, 0), h)))

def asks.of(x: Mu(), +a: Mu(), +b: Mu(), +fp: U32, +e: {x == Some{4} : Mu()}, h: Yes(Qr.Asks.of(x, Some{fp}, a, b))) -> K.P2(Yes(U32.is_ne(fp, 0)), {b == Some{0} : Mu()}):
  +g = {(%e : Yes(Qr.Asks.of(_, Some{fp}, a, b)); h) : Yes(Bool.and(U32.is_ne(fp, 0), Qr.Asks.pages(a, b)))}
  (K.and.l(U32.is_ne(fp, 0), Qr.Asks.pages(a, b), g), five(a, b, K.and.r(U32.is_ne(fp, 0), Qr.Asks.pages(a, b), g)))

def nz(+q: Qr.Rule, +most: U32, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +two: U32, o: Lv.Other, +m: Mm.Buffers, +r: Md.Rest, +st: S.Control.is(m, 0, 4), h: Fs.Good(Qr.Step(q, Md.Cfg.on{Lv.Vars(T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, o), m, 0n, r}, most))) -> K.P2(Yes(U32.is_ne(fp, 0)), S.Control.is(m, 5, 0)):
  match o:
    case Lv.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      asks.of(Me.Read(m, 0, 0), Me.Read(m, 0, 3), Me.Read(m, 0, 5), fp, st, Fs.guard(q, Md.Cfg.on{Lv.Vars(T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, Lv.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}), m, 0n, r}, most, {==}, h))

def served(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +a: U32, +k: U32, +y: Maybe<&2, Nat>, +rs: Fw.Rs(), +tz: {Sv.Spirv.turn(rs) == 0n : Nat}, +gs: Fw.Grants(), +ya: {Sv.Spirv.answer(gs) == y : Maybe<&2, Nat>}, +xs: Md.Bytes(), +qs: Md.Bytes(), +c: Md.Cfg, +mk: {Mk.Cfg.mark(c) == False{} : Bool},
  +nn: K.P2(Yes(U32.is_ne(fp, 0)), S.Control.is(m, 5, 0)), +st: S.Control.is(w, 0, 0), +s: L.Sim(Md.Has.host(most), two, n, False{}, Con{w, hs}, m, v), dn: @+pc: U32 -> @+fp: U32 -> @+alt: U32 -> @+sp: U32 -> @+acc: U32 -> @+m5: Mm.Buffers -> @+l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5) -> @+bg: Lo.Big(m5) -> @+f5: S.Control.is(m, 5, 0) -> Done(two, most, n, hs, m, v, m5, a, k, y, w), h: Ac.Served(c, m, pc, fp, alt, sp, acc, Md.Rest{rs, gs, xs, qs}, most, 4, a, k)) -> To.paid(two, most, n, hs, m, v, c, After(rs), Gone(gs), xs, qs, S.Cpu{pc, fp, alt, sp, acc}, w):
  (+m5, h1) = h
  (e, h2) = h1
  (+kp, +l) = h2
  +fx = {Fe.fixed.of(Md.Has.host(most), two, n, False{}, Con{w, hs}, m, v, s) : L.Fixed(two, n, m, v)}
  +bg = {Lr.fixed.big(two, n, m, v, fx) : Lo.Big(m)}
  +g5 = {Lo.big.move(m, m5, bg, Lo.size(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 0, l)) : Lo.Big(m5)}
  +on = {Fe.one.of(two, n, m, v, fx) : K.P2(S.Control.is(m, 1, 0), {Me.Read(m, 3, 4) == Some{Gr.U(two)} : Mu()})}
  gone(two, most, n, hs, pc, fp, alt, sp, acc, m, v, m5, w, a, k, y, rs, tz, gs, ya, xs, qs, c, Equal.trans(Md.Cfg, Mk.Step(c, most), Su.Step(c, most), Su.After(4, a, Md.Serve(4, m5, a, k, Md.Rest{rs, gs, xs, qs}, most), most), Fs.plain(c, most, mk), e), st, K.p2.fst(Yes(U32.is_ne(fp, 0)), S.Control.is(m, 5, 0), nn),
    Ov.low(m, m5, pc, fp, alt, sp, acc, 1, 0, l, {==}, K.p2.fst(S.Control.is(m, 1, 0), {Me.Read(m, 3, 4) == Some{Gr.U(two)} : Mu()}, on)), Equal.trans(Mu(), Me.Read(m5, 3, 4), Me.Read(m, 3, 4), Some{Gr.U(two)}, Lo.other(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 3, 4, l, {==}), K.p2.snd(S.Control.is(m, 1, 0), {Me.Read(m, 3, 4) == Some{Gr.U(two)} : Mu()}, on)),
    kp, dn(pc)(fp)(alt)(sp)(acc)(m5)(l)(g5)(K.p2.snd(Yes(U32.is_ne(fp, 0)), S.Control.is(m, 5, 0), nn)))

def go(d: S.Cpu, +q: Qr.Rule, +two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +us: Fw.Vs(), +left: U32, +o: Lv.Other, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +a: U32, +k: U32, +y: Maybe<&2, Nat>, +rs: Fw.Rs(), +tz: {Sv.Spirv.turn(rs) == 0n : Nat}, +gs: Fw.Grants(), +ya: {Sv.Spirv.answer(gs) == y : Maybe<&2, Nat>}, +xs: Md.Bytes(), +qs: Md.Bytes(), +r3: S.Control.is(m, 3, a), +r4: S.Control.is(m, 4, k),
  +ms: S.Control.is(m, 0, 4), +st: S.Control.is(w, 0, 0), +e: Fs.At(us, m, d, Gr.U(two), 0, left, o), +s: L.Sim(Md.Has.host(most), two, n, False{}, Con{w, hs}, m, v), dn: @+pc: U32 -> @+fp: U32 -> @+alt: U32 -> @+sp: U32 -> @+acc: U32 -> @+m5: Mm.Buffers -> @+l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5) -> @+bg: Lo.Big(m5) -> @+f5: S.Control.is(m, 5, 0) -> Done(two, most, n, hs, m, v, m5, a, k, y, w), +h: Fs.Good(Qr.Step(q, Fw.On(us, m, 0n, rs, gs, xs, qs), most))) -> K.P2(Fw.Same(q, Fw.On(us, m, 0n, rs, gs, xs, qs), most), K.P2(F.Over(Fw.On(us, m, 0n, rs, gs, xs, qs), 4), To.paid(two, most, n, hs, m, v, Fw.On(us, m, 0n, rs, gs, xs, qs), After(rs), Gone(gs), xs, qs, d, w))):
  match d:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      +r = {Md.Rest{rs, gs, xs, qs} : Md.Rest}
      +bg = {Lr.fixed.big(two, n, m, v, Fe.fixed.of(Md.Has.host(most), two, n, False{}, Con{w, hs}, m, v, s)) : Lo.Big(m)}
      +vs = {Lv.Vars(T.Kept{0, left, pc, fp, alt, sp, Gr.U(two), acc, m}, o) : Fw.Vs()}
      +c = {Fe.Cfg(two, left, pc, fp, alt, sp, acc, o, m, r) : Md.Cfg}
      +nn = {nz(q, most, left, pc, fp, alt, sp, acc, Gr.U(two), o, m, r, ms, (%e : Fs.Good(Qr.Step(q, Fw.On(_, m, 0n, rs, gs, xs, qs), most)); h)) : K.P2(Yes(U32.is_ne(fp, 0)), S.Control.is(m, 5, 0))}
      (Fs.same(q, Fw.On(us, m, 0n, rs, gs, xs, qs), most, h),
        ((%Equal.sym(Fw.Vs(), us, vs, e) : F.Over(Fw.On(_, m, 0n, rs, gs, xs, qs), 4); Fe.over(two, left, pc, fp, alt, sp, acc, o, m, r, 4, ms)),
         (%Equal.sym(Fw.Vs(), us, vs, e) : To.paid(two, most, n, hs, m, v, Fw.On(_, m, 0n, rs, gs, xs, qs), After(rs), Gone(gs), xs, qs, S.Cpu{pc, fp, alt, sp, acc}, w);
           served(two, most, n, hs, pc, fp, alt, sp, acc, m, v, w, a, k, y, rs, tz, gs, ya, xs, qs, c, Fe.no.mark(two, left, pc, fp, alt, sp, acc, o, m, r), nn, st, s, dn, Ac.over(c, m, left, pc, fp, alt, sp, Gr.U(two), acc, 0n, r, most, 4, a, k, bg, (o, {==}), ms, r3, r4)))))

def form(+q: Qr.Rule, +two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +us: Fw.Vs(), +d: S.Cpu, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +a: U32, +k: U32, +y: Maybe<&2, Nat>, +rs: Fw.Rs(), +tz: {Sv.Spirv.turn(rs) == 0n : Nat}, +gs: Fw.Grants(), +ya: {Sv.Spirv.answer(gs) == y : Maybe<&2, Nat>}, +xs: Md.Bytes(), +qs: Md.Bytes(), +r3: S.Control.is(m, 3, a), +r4: S.Control.is(m, 4, k),
  +ms: S.Control.is(m, 0, 4), +st: S.Control.is(w, 0, 0), e: Sigma<&2, &2, U32, left => Sigma<&2, &2, Lv.Other, o => Fs.At(us, m, d, Gr.U(two), 0, left, o)>>, +s: L.Sim(Md.Has.host(most), two, n, False{}, Con{w, hs}, m, v), dn: @+pc: U32 -> @+fp: U32 -> @+alt: U32 -> @+sp: U32 -> @+acc: U32 -> @+m5: Mm.Buffers -> @+l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5) -> @+bg: Lo.Big(m5) -> @+f5: S.Control.is(m, 5, 0) -> Done(two, most, n, hs, m, v, m5, a, k, y, w), +h: Fs.Good(Qr.Step(q, Fw.On(us, m, 0n, rs, gs, xs, qs), most))) -> K.P2(Fw.Same(q, Fw.On(us, m, 0n, rs, gs, xs, qs), most), K.P2(F.Over(Fw.On(us, m, 0n, rs, gs, xs, qs), 4), To.paid(two, most, n, hs, m, v, Fw.On(us, m, 0n, rs, gs, xs, qs), After(rs), Gone(gs), xs, qs, d, w))):
  (+left, e1) = e
  (+o, e2) = e1
  go(d, q, two, most, n, hs, us, left, o, m, v, w, a, k, y, rs, tz, gs, ya, xs, qs, r3, r4, ms, st, e2, s, dn, h)

# a word of the question is the same in the model
def asked.word(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +i: U32, +x: U32, +as: {F.Asked(v) == True{} : Bool}, +f: {F.Free(i, True{}, False{}) == False{} : Bool}, +l: Yes(U32.is_lt(i, 127)), s: L.Sim(Md.Has.host(most), two, n, False{}, hs, m, v), +z: S.Control.is(v, i, x)) -> S.Control.is(m, i, x):
  (a, s1) = s
  (_, s2) = s1
  (_, +fx) = s2
  Equal.trans(Mu(), Me.Read(m, 0, i), Me.Read(v, 0, i), Some{x}, L.word.is(two, F.Asked(v), False{}, m, v, i, a, Lr.fixed.size(two, n, m, v, fx), Lo.big.in(m, i, Lr.fixed.big(two, n, m, v, fx), l), (%Equal.sym(Bool, F.Asked(v), True{}, as) : {F.Free(i, _, False{}) == False{} : Bool}; f)), z)

def status(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, p: N.Break.puts(v, w, two)) -> S.Control.is(w, 0, 0):
  (p0, _) = p
  (a, _) = p0
  a

def st.sim(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, h: Fw.Stopped(two, most, n, hs, us, m, d, v)) -> L.Sim(Md.Has.host(most), two, n, False{}, hs, m, v):
  (_, h1) = h
  (s, _) = h1
  s

def st.at(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, h: Fw.Stopped(two, most, n, hs, us, m, d, v)) -> Sigma<&2, &2, U32, left => Sigma<&2, &2, Lv.Other, o => Fs.At(us, m, d, Gr.U(two), 0, left, o)>>:
  (f, h1) = h
  (_, r) = h1
  Fs.at(us, m, d, two, 0, f, r)

def there.one(+two: Nat, +most: U32, +v: Mm.Buffers, +hh: {Md.Has.host(most) == True{} : Bool}, +as: {F.Asked(v) == True{} : Bool}, +v3: S.Control.is(v, 3, 1), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +m5: Mm.Buffers, +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5), +p: U32, pv: F.Pages(v, 1, p), ps: K.P2(L.Words(two, F.Asked(v), False{}, m, v), K.P2(K.P2(F.Pages.like(Md.Has.host(most), m, v), L.Even(Md.Has.host(most), m, v)), Sa.Lesses(m, v)))) -> Fr.There(m5, 1, p):
  (_, ps1) = ps
  (pe, _) = ps1
  (pg, ev) = pe
  Fr.there(m5, 1, p, Lr.pages.move(m, m5, 1, p, Lr.pages.move(v, m, 1, p, pv, Equal.sym(Mu(), W.Size(v, 1), W.Size(m, 1), even(m, v, as, v3, (%hh : L.Even(_, m, v); ev)))), Lo.size(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 1, l)))

def with.one(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +m5: Mm.Buffers, +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5), +bg: Lo.Big(m5), +f5: S.Control.is(m, 5, 0), +as: {F.Asked(v) == True{} : Bool}, +p: N.Break.puts(v, w, two), +s: L.Sim(Md.Has.host(most), two, n, False{}, Con{w, hs}, m, v),
  +y: U32, +r: U32, +q: U32, +gv: {Md.Gives(most) == True{} : Bool}, +hh: {Md.Has.host(most) == True{} : Bool}, +v3: S.Control.is(v, 3, 1), +w4: S.Control.is(w, 4, q), +w5: S.Control.is(w, 5, 0), +pw: F.Pages(w, 1, q), t: Thirds(most, v, w), +y0: Maybe<&2, Nat>, +gg: {Sv.Spirv.grown(y0, r, y, Md.Cap(most)) == q : U32}, d: Fr.There(m5, 1, r)) -> Done(two, most, n, hs, m, v, m5, 1, y, y0, w):
  (+d, d1) = d
  (+e, ep) = d1
  made.one(two, most, n, hs, pc, fp, alt, sp, acc, m, v, w, m5, l, bg, f5, as, p, s, d, y, y0, q, e, gv, hh, v3, w4, w5, pw, t, parts(Md.Has.host(most), two, n, Con{w, hs}, m, v, s), granted(d, m5, 1, r, y, q, y0, most, hh, {==}, e, ep, gg))

def ask.one(+two: Nat, +most: U32, +n: Nat, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +gv: {Md.Gives(most) == True{} : Bool}, +hh: {Md.Has.host(most) == True{} : Bool}, +st: S.Control.is(v, 0, 4), +p: N.Break.puts(v, w, two), +y: U32, +r: U32, +k: U32, +v3: S.Control.is(v, 3, 1), +v4: S.Control.is(v, 4, y), +pv: F.Pages(v, 1, r), +pw: F.Pages(w, 1, k), +w4: S.Control.is(w, 4, k), +w5: S.Control.is(w, 5, 0), +y0: Maybe<&2, Nat>, +gg: {Sv.Spirv.grown(y0, r, y, Md.Cap(most)) == k : U32}, +t: Thirds(most, v, w)) -> Ask.by(y0, two, most, n, d, v, w):
  +as = {Lr.asked.is(v, 4, st) : {F.Asked(v) == True{} : Bool}}
  +q => +hs => +us => +m => +rs => +tz => +gs => +ya => +xs => +x => +qs => +o => +h =>
    form(q, two, most, n, hs, us, d, m, v, w, 1, y, y0, rs, tz, gs, ya, xs, Con{x, qs}, asked.word(two, most, n, Con{w, hs}, m, v, 3, 1, as, {==}, {==}, st.sim(two, most, n, Con{w, hs}, us, m, d, v, o), v3), asked.word(two, most, n, Con{w, hs}, m, v, 4, y, as, {==}, {==}, st.sim(two, most, n, Con{w, hs}, us, m, d, v, o), v4),
      Fe.status(Md.Has.host(most), two, n, False{}, Con{w, hs}, m, v, 4, st.sim(two, most, n, Con{w, hs}, us, m, d, v, o), st), status(v, w, two, p), st.at(two, most, n, Con{w, hs}, us, m, d, v, o), st.sim(two, most, n, Con{w, hs}, us, m, d, v, o),
      +pc => +fp => +alt => +sp => +acc => +m5 => +l => +bg => +f5 => with.one(two, most, n, hs, pc, fp, alt, sp, acc, m, v, w, m5, l, bg, f5, as, p, st.sim(two, most, n, Con{w, hs}, us, m, d, v, o), y, r, k, gv, hh, v3, w4, w5, pw, t, y0, gg, there.one(two, most, v, hh, as, v3, pc, fp, alt, sp, acc, m, m5, l, r, pv, parts(Md.Has.host(most), two, n, Con{w, hs}, m, v, st.sim(two, most, n, Con{w, hs}, us, m, d, v, o)))), h)

def two.same(+m: Mm.Buffers, +v: Mm.Buffers, h: F.Pages.like(True{}, m, v)) -> F.Size.same(m, v, 2):
  (a, _) = h
  (e, _) = a
  e

def there.two(+two: Nat, +most: U32, +v: Mm.Buffers, +hh: {Md.Has.host(most) == True{} : Bool}, +as: {F.Asked(v) == True{} : Bool}, +v3: S.Control.is(v, 3, 2), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +m5: Mm.Buffers, +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5), +p: U32, pv: F.Pages(v, 2, p), ps: K.P2(L.Words(two, F.Asked(v), False{}, m, v), K.P2(K.P2(F.Pages.like(Md.Has.host(most), m, v), L.Even(Md.Has.host(most), m, v)), Sa.Lesses(m, v)))) -> Fr.There(m5, 2, p):
  (_, ps1) = ps
  (pe, _) = ps1
  (pg, ev) = pe
  Fr.there(m5, 2, p, Lr.pages.move(m, m5, 2, p, Lr.pages.move(v, m, 2, p, pv, Equal.sym(Mu(), W.Size(v, 2), W.Size(m, 2), two.same(m, v, (%hh : F.Pages.like(_, m, v); pg)))), Lo.size(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 2, l)))

def with.two(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +m5: Mm.Buffers, +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5), +bg: Lo.Big(m5), +f5: S.Control.is(m, 5, 0), +as: {F.Asked(v) == True{} : Bool}, +p: N.Break.puts(v, w, two), +s: L.Sim(Md.Has.host(most), two, n, False{}, Con{w, hs}, m, v),
  +y: U32, +r: U32, +q: U32, +gv: {Md.Gives(most) == True{} : Bool}, +hh: {Md.Has.host(most) == True{} : Bool}, +v3: S.Control.is(v, 3, 2), +w4: S.Control.is(w, 4, q), +w5: S.Control.is(w, 5, 0), +pw: F.Pages(w, 2, q), t: Thirds(most, v, w), +y0: Maybe<&2, Nat>, +gg: {Sv.Spirv.grown(y0, r, y, Md.Cap(most)) == q : U32}, d: Fr.There(m5, 2, r)) -> Done(two, most, n, hs, m, v, m5, 2, y, y0, w):
  (+d, d1) = d
  (+e, ep) = d1
  made.two(two, most, n, hs, pc, fp, alt, sp, acc, m, v, w, m5, l, bg, f5, as, p, s, d, y, y0, q, e, gv, hh, v3, w4, w5, pw, t, parts(Md.Has.host(most), two, n, Con{w, hs}, m, v, s), granted(d, m5, 2, r, y, q, y0, most, hh, {==}, e, ep, gg))

def ask.two(+two: Nat, +most: U32, +n: Nat, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +gv: {Md.Gives(most) == True{} : Bool}, +hh: {Md.Has.host(most) == True{} : Bool}, +st: S.Control.is(v, 0, 4), +p: N.Break.puts(v, w, two), +y: U32, +r: U32, +k: U32, +v3: S.Control.is(v, 3, 2), +v4: S.Control.is(v, 4, y), +pv: F.Pages(v, 2, r), +pw: F.Pages(w, 2, k), +w4: S.Control.is(w, 4, k), +w5: S.Control.is(w, 5, 0), +y0: Maybe<&2, Nat>, +gg: {Sv.Spirv.grown(y0, r, y, Md.Cap(most)) == k : U32}, +t: Thirds(most, v, w)) -> Ask.by(y0, two, most, n, d, v, w):
  +as = {Lr.asked.is(v, 4, st) : {F.Asked(v) == True{} : Bool}}
  +q => +hs => +us => +m => +rs => +tz => +gs => +ya => +xs => +x => +qs => +o => +h =>
    form(q, two, most, n, hs, us, d, m, v, w, 2, y, y0, rs, tz, gs, ya, xs, Con{x, qs}, asked.word(two, most, n, Con{w, hs}, m, v, 3, 2, as, {==}, {==}, st.sim(two, most, n, Con{w, hs}, us, m, d, v, o), v3), asked.word(two, most, n, Con{w, hs}, m, v, 4, y, as, {==}, {==}, st.sim(two, most, n, Con{w, hs}, us, m, d, v, o), v4),
      Fe.status(Md.Has.host(most), two, n, False{}, Con{w, hs}, m, v, 4, st.sim(two, most, n, Con{w, hs}, us, m, d, v, o), st), status(v, w, two, p), st.at(two, most, n, Con{w, hs}, us, m, d, v, o), st.sim(two, most, n, Con{w, hs}, us, m, d, v, o),
      +pc => +fp => +alt => +sp => +acc => +m5 => +l => +bg => +f5 => with.two(two, most, n, hs, pc, fp, alt, sp, acc, m, v, w, m5, l, bg, f5, as, p, st.sim(two, most, n, Con{w, hs}, us, m, d, v, o), y, r, k, gv, hh, v3, w4, w5, pw, t, y0, gg, there.two(two, most, v, hh, as, v3, pc, fp, alt, sp, acc, m, m5, l, r, pv, parts(Md.Has.host(most), two, n, Con{w, hs}, m, v, st.sim(two, most, n, Con{w, hs}, us, m, d, v, o)))), h)

def none.at(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +y0: Maybe<&2, Nat>, +gv: {Md.Gives(most) == False{} : Bool}, +hh: {Md.Has.host(most) == False{} : Bool}, +st: S.Control.is(v, 0, 4), +p: N.Break.puts(v, w, two), +w4: S.Control.is(w, 4, 0), +w5: S.Control.is(w, 5, 0), +t: Gc.And(F.Word.same(v, w, 34), F.Word.same(v, w, 38)),
  +q: Qr.Rule, +us: Fw.Vs(), +m: Mm.Buffers, +rs: Fw.Rs(), +tz: {Sv.Spirv.turn(rs) == 0n : Nat}, +gs: Fw.Grants(), +ya: {Sv.Spirv.answer(gs) == y0 : Maybe<&2, Nat>}, +xs: Md.Bytes(), +qs: Md.Bytes(), +o: Fw.Stopped(two, most, n, Con{w, hs}, us, m, d, v), +s: L.Sim(Md.Has.host(most), two, n, False{}, Con{w, hs}, m, v), x3: Sigma<&2, &2, U32, x => S.Control.is(m, 3, x)>, x4: Sigma<&2, &2, U32, x => S.Control.is(m, 4, x)>, +h: Fs.Good(Qr.Step(q, Fw.On(us, m, 0n, rs, gs, xs, qs), most))) -> K.P2(Fw.Same(q, Fw.On(us, m, 0n, rs, gs, xs, qs), most), K.P2(F.Over(Fw.On(us, m, 0n, rs, gs, xs, qs), 4), To.paid(two, most, n, hs, m, v, Fw.On(us, m, 0n, rs, gs, xs, qs), After(rs), Gone(gs), xs, qs, d, w))):
  (+a, r3) = x3
  (+k, r4) = x4
  form(q, two, most, n, hs, us, d, m, v, w, a, k, y0, rs, tz, gs, ya, xs, qs, r3, r4, Fe.status(Md.Has.host(most), two, n, False{}, Con{w, hs}, m, v, 4, s, st), status(v, w, two, p), st.at(two, most, n, Con{w, hs}, us, m, d, v, o), s,
    +pc => +fp => +alt => +sp => +acc => +m5 => +l => +bg => +f5 => made.none(two, most, n, hs, pc, fp, alt, sp, acc, m, v, w, m5, l, bg, f5, Lr.asked.is(v, 4, st), p, s, a, k, y0, gv, hh, w4, w5, t, parts(Md.Has.host(most), two, n, Con{w, hs}, m, v, s)), h)

def ask.none(+two: Nat, +most: U32, +n: Nat, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +y0: Maybe<&2, Nat>, +gv: {Md.Gives(most) == False{} : Bool}, +hh: {Md.Has.host(most) == False{} : Bool}, +st: S.Control.is(v, 0, 4), +p: N.Break.puts(v, w, two), +w4: S.Control.is(w, 4, 0), +w5: S.Control.is(w, 5, 0), +t: Gc.And(F.Word.same(v, w, 34), F.Word.same(v, w, 38))) -> Ask.by(y0, two, most, n, d, v, w):
  +q => +hs => +us => +m => +rs => +tz => +gs => +ya => +xs => +x => +qs => +o => +h =>
    none.at(two, most, n, hs, d, v, w, y0, gv, hh, st, p, w4, w5, t, q, us, m, rs, tz, gs, ya, xs, Con{x, qs}, o, st.sim(two, most, n, Con{w, hs}, us, m, d, v, o), Fe.has(m, 3, Lr.fixed.big(two, n, m, v, Fe.fixed.of(Md.Has.host(most), two, n, False{}, Con{w, hs}, m, v, st.sim(two, most, n, Con{w, hs}, us, m, d, v, o))), {==}),
      Fe.has(m, 4, Lr.fixed.big(two, n, m, v, Fe.fixed.of(Md.Has.host(most), two, n, False{}, Con{w, hs}, m, v, st.sim(two, most, n, Con{w, hs}, us, m, d, v, o))), {==}), h)

def ask.which(+two: Nat, +most: U32, +n: Nat, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +gv: {Md.Gives(most) == True{} : Bool}, +hh: {Md.Has.host(most) == True{} : Bool}, +st: S.Control.is(v, 0, 4), +p: N.Break.puts(v, w, two), +b: U32, +y: U32, +r: U32, +k: U32, f: Gc.Alt({b == 1 : U32}, {b == 2 : U32}), v3: S.Control.is(v, 3, b), +v4: S.Control.is(v, 4, y), pv: F.Pages(v, b, r), pw: F.Pages(w, b, k), +w4: S.Control.is(w, 4, k), +w5: S.Control.is(w, 5, 0), +y0: Maybe<&2, Nat>, +gg: {Sv.Spirv.grown(y0, r, y, Md.Cap(most)) == k : U32}, +t: Thirds(most, v, w)) -> Ask.by(y0, two, most, n, d, v, w):
  match f:
    case Inl{+e}:
      ask.one(two, most, n, d, v, w, gv, hh, st, p, y, r, k, (%e : S.Control.is(v, 3, _); v3), v4, (%e : F.Pages(v, _, r); pv), (%e : F.Pages(w, _, k); pw), w4, w5, y0, gg, t)
    case Inr{+e}:
      ask.two(two, most, n, d, v, w, gv, hh, st, p, y, r, k, (%e : S.Control.is(v, 3, _); v3), v4, (%e : F.Pages(v, _, r); pv), (%e : F.Pages(w, _, k); pw), w4, w5, y0, gg, t)

# the two sides have as many pages of the memory now
def fed.of(+most: U32, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +z: Mm.Buffers, +us: Fw.Vs(), +b: Nat, +r: Md.Rest, h: Paid(most, m, v, w, z)) -> F.Fed(most, Md.Cfg.on{us, z, b, r}, v, w):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{Tuple{_, Tuple{+k, Tuple{Tuple{pz, pw}, _}}}}}:
      Inr{Inr{(k, (pz, pw))}}
    case Inr{Inr{Tuple{v3, Tuple{_, Tuple{_, un}}}}}:
      Inr{Inl{(v3, un)}}

def fed(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +c: Md.Cfg, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +qs: Md.Bytes(), +d: S.Cpu, +w: Mm.Buffers, h: To.paid(two, most, n, hs, m, v, c, ts, gs, xs, qs, d, w)) -> F.Fed(most, Mk.Step(c, most), v, w):
  (+us2, h1) = h
  (+m2, h2) = h1
  (e, h3) = h2
  (_, p) = h3
  %Equal.sym(Md.Cfg, Mk.Step(c, most), Fw.On(us2, m2, 1n, ts, gs, xs, qs), e) : F.Fed(most, _, v, w)
  fed.of(most, m, v, w, m2, us2, 1n, Md.Rest{ts, gs, xs, qs}, p)

def paid.drop(+q: Qr.Rule, +two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +c: Md.Cfg, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +qs: Md.Bytes(), +d: S.Cpu, +w: Mm.Buffers, h: K.P2(Fw.Same(q, c, most), K.P2(F.Over(c, 4), To.paid(two, most, n, hs, m, v, c, ts, gs, xs, qs, d, w)))) -> K.P2(Fw.Same(q, c, most), K.P2(F.Over(c, 4), K.P2(F.Fed(most, Mk.Step(c, most), v, w), Fw.To.ready(two, most, n, True{}, hs, c, ts, gs, xs, qs, d, w)))):
  (a, h1) = h
  (b, +h2) = h1
  (a, (b, (fed(two, most, n, hs, m, v, c, ts, gs, xs, qs, d, w, h2), to.ready(two, most, n, hs, m, v, c, ts, gs, xs, qs, d, w, h2))))

def at.of(+y0: Maybe<&2, Nat>, +two: Nat, +most: U32, +n: Nat, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, f: Ask.by(y0, two, most, n, d, v, w)) -> Fw.Ask.at(two, most, n, d, v, w):
  (y0, +q => +hs => +us => +m => +ts => +gs => +xs => +x => +qs => +g => +b => +o => +h =>
    paid.drop(q, two, most, n, hs, m, v, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, Con{y0, gs}, xs, Con{x, qs}), ts, gs, xs, Con{x, qs}, d, w, f(q)(hs)(us)(m)(Con{Fw.Rd(g, b), ts})({==})(Con{y0, gs})({==})(xs)(x)(qs)(o)(h)))

def ask.host(+two: Nat, +most: U32, +n: Nat, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +gv: {Md.Gives(most) == True{} : Bool}, +hh: {Md.Has.host(most) == True{} : Bool}, +st: S.Control.is(v, 0, 4), +p: N.Break.puts(v, w, two), a: Gc.Alt(S.Control.is(v, 0, 0), F.Granted(most, v, w)), +t: Thirds(most, v, w)) -> Fw.Ask.at(two, most, n, d, v, w):
  match a:
    case Inl{z}:
      Lr.not.four(Fw.Ask.at(two, most, n, d, v, w), v, z, st)
    case Inr{Tuple{+b, Tuple{+y, Tuple{+r, Tuple{+k, Tuple{Tuple{f, Tuple{v3, v4}}, Tuple{Tuple{pv, pw}, Tuple{Tuple{w4, Tuple{w5, _}}, Tuple{lq, le}}}}}}}}}:
      at.of(Fg.Gift(r, y, k), two, most, n, d, v, w, ask.which(two, most, n, d, v, w, gv, hh, st, p, b, y, r, k, f, v3, v4, pv, pw, w4, w5, Fg.Gift(r, y, k), Fg.gift(r, y, k, Md.Cap(most), lq, le), t))

def ask.if(host: Bool, +two: Nat, +most: U32, +n: Nat, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +hh: {Md.Has.host(most) == host : Bool}, +gv: {Md.Gives(most) == host : Bool}, +st: S.Control.is(v, 0, 4), +p: N.Break.puts(v, w, two), a: F.Answers(host, most, v, w)) -> Fw.Ask.at(two, most, n, d, v, w):
  match host a:
    case True{} Tuple{x, t}:
      ask.host(two, most, n, d, v, w, gv, hh, st, p, x, t)
    case False{} Tuple{Inl{z}, _}:
      Lr.not.four(Fw.Ask.at(two, most, n, d, v, w), v, z, st)
    case False{} Tuple{Inr{Tuple{x, y}}, Tuple{t, Tuple{u, _}}}:
      at.of(None{}, two, most, n, d, v, w, ask.none(two, most, n, d, v, w, None{}, gv, hh, st, p, x, y, (t, u)))

def plain(+two: Nat, +most: U32, +n: Nat, e: Fw.Env(two, most, n)) -> {Md.Plain(most) == False{} : Bool}:
  (_, e1) = e
  (p, _) = e1
  p

# LAW, found
def ask() -> Fw.Ask.law():
  +two => +most => +n => +d => +v => +w => e => +st => +p => a =>
    ask.if(Md.Has.host(most), two, most, n, d, v, w, {==}, Equal.sym(Bool, Md.Has.host(most), Md.Gives(most), gives(most, plain(two, most, n, e))), st, p, a)
