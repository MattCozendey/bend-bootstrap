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

def Done(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +m5: Mm.Buffers, +a: U32, +k: U32, +y: Maybe<&2, Nat>, +w: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, b => Sigma<&2, &2, U32, x => K.P2({Md.Granted(m5, a, k, y, most) == Some{Sv.Spirv.with_control(b, 4, x)} : Mbs()}, K.P2(K.P2(Lo.Big(b), Fr.Like(m5, b)), L.Sim(Md.Has.host(most), two, n, True{}, hs, Later(Md.Gives(most), a, Fr.Ready(b, x)), w)))>>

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

def parts(+host: Bool, +two: Nat, +n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, s: L.Sim(host, two, n, False{}, hs, m, v)) -> K.P2(L.Words(two, F.Asked(v), False{}, m, v), K.P2(K.P2(F.Pages.like(host, m, v), L.Even(m, v)), Sa.Lesses(m, v))):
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
def even(+m: Mm.Buffers, +v: Mm.Buffers, +as: {F.Asked(v) == True{} : Bool}, +v3: S.Control.is(v, 3, 1), h: L.Even(m, v)) -> F.Size.same(m, v, 1):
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

def granted(+d: Mm.Buffer, +m5: Mm.Buffers, +b: U32, +p: U32, +y: U32, +q: U32, +most: U32, +hh: {Md.Has.host(most) == True{} : Bool}, +lb: Yes(U32.is_lt(b, 3)), +e: {Mm.Buffers.at(m5, b) == Some{d} : Maybe<&2, Mm.Buffer>}, +ep: {Sv.Spirv.pages(d) == p : U32}, +lq: Yes(U32.is_le(q, Md.Cap(most))), h: Gc.Alt({p == q : U32}, Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(q)))) ->
  {Md.Granted(m5, b, y, Fg.Gift(p, y, q), most) == Some{Sv.Spirv.with_control(Fr.Given(m5, b, q, d), 4, q)} : Mbs()}:
  Equal.trans(Mbs(), Md.Granted(m5, b, y, Fg.Gift(p, y, q), most), Sv.Spirv.grow(m5, b, y, Fg.Gift(p, y, q), Md.Cap(most)), Some{Sv.Spirv.with_control(Fr.Given(m5, b, q, d), 4, q)}, Md.granted.cap(m5, b, y, Fg.Gift(p, y, q), most, hh),
    Fr.grow(d, m5, b, p, y, q, Fg.Gift(p, y, q), Md.Cap(most), lb, e, ep, Fg.gift(p, y, q, Md.Cap(most), lq, h)))

def made.one(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +m5: Mm.Buffers, +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5), +bg: Lo.Big(m5), +f5: S.Control.is(m, 5, 0), +as: {F.Asked(v) == True{} : Bool}, +p: N.Break.puts(v, w, two), +s: L.Sim(Md.Has.host(most), two, n, False{}, Con{w, hs}, m, v), +d: Mm.Buffer, +y: U32, +y0: Maybe<&2, Nat>, +q: U32, +e: {Mm.Buffers.at(m5, 1) == Some{d} : Maybe<&2, Mm.Buffer>}, +gv: {Md.Gives(most) == True{} : Bool}, +hh: {Md.Has.host(most) == True{} : Bool}, +v3: S.Control.is(v, 3, 1), +w4: S.Control.is(w, 4, q), +w5: S.Control.is(w, 5, 0), +pw: F.Pages(w, 1, q), t: Thirds(most, v, w),
  ps: K.P2(L.Words(two, F.Asked(v), False{}, m, v), K.P2(K.P2(F.Pages.like(Md.Has.host(most), m, v), L.Even(m, v)), Sa.Lesses(m, v))), eg: {Md.Granted(m5, 1, y, y0, most) == Some{Sv.Spirv.with_control(Fr.Given(m5, 1, q, d), 4, q)} : Mbs()}) -> Done(two, most, n, hs, m5, 1, y, y0, w):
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
  (b0, (q, (eg, ((b1, lk), (%Equal.sym(Bool, Md.Gives(most), True{}, gv) : L.Sim(Md.Has.host(most), two, n, True{}, hs, Later(_, 1, z), w);
    Fr.sim.now(Md.Has.host(most), two, n, hs, q, m, v, z1, w, as, nw, w4, w5, (%Equal.sym(Bool, Md.Has.host(most), True{}, hh) : F.Pages.like(_, z1, w); like.one(most, m, v, z1, w, q, v3, pz, pw, so, eo, un, (%hh : F.Pages.like(_, m, v); pg), t)), less.pages(z1, w, 1, q, pz, pw), less.two(m, v, z1, w, so, ls, lg), p, s))))))

def made.two(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +m5: Mm.Buffers, +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5), +bg: Lo.Big(m5), +f5: S.Control.is(m, 5, 0), +as: {F.Asked(v) == True{} : Bool}, +p: N.Break.puts(v, w, two), +s: L.Sim(Md.Has.host(most), two, n, False{}, Con{w, hs}, m, v), +d: Mm.Buffer, +y: U32, +y0: Maybe<&2, Nat>, +q: U32, +e: {Mm.Buffers.at(m5, 2) == Some{d} : Maybe<&2, Mm.Buffer>}, +gv: {Md.Gives(most) == True{} : Bool}, +hh: {Md.Has.host(most) == True{} : Bool}, +v3: S.Control.is(v, 3, 2), +w4: S.Control.is(w, 4, q), +w5: S.Control.is(w, 5, 0), +pw: F.Pages(w, 2, q), t: Thirds(most, v, w),
  ps: K.P2(L.Words(two, F.Asked(v), False{}, m, v), K.P2(K.P2(F.Pages.like(Md.Has.host(most), m, v), L.Even(m, v)), Sa.Lesses(m, v))), eg: {Md.Granted(m5, 2, y, y0, most) == Some{Sv.Spirv.with_control(Fr.Given(m5, 2, q, d), 4, q)} : Mbs()}) -> Done(two, most, n, hs, m5, 2, y, y0, w):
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
  (b0, (q, (eg, ((b1, lk), (%Equal.sym(Bool, Md.Gives(most), True{}, gv) : L.Sim(Md.Has.host(most), two, n, True{}, hs, Later(_, 2, z), w);
    Fr.sim.now(Md.Has.host(most), two, n, hs, q, m, v, z1, w, as, nw, w4, w5, (%Equal.sym(Bool, Md.Has.host(most), True{}, hh) : F.Pages.like(_, z1, w); like.two(most, m, v, z1, w, q, v3, pz, pw, so, eo, un, (%hh : F.Pages.like(_, m, v); pg), t)), less.one(m, v, z1, w, so, ls, lg), less.pages(z1, w, 2, q, pz, pw), p, s))))))

# no host: the answer is 0
def like.none(+m: Mm.Buffers, +v: Mm.Buffers, +z: Mm.Buffers, +w: Mm.Buffers, +e4: F.Word.same(m, z, 34), +e8: F.Word.same(m, z, 38), h: F.Pages.like(False{}, m, v), g: Gc.And(F.Word.same(v, w, 34), F.Word.same(v, w, 38))) -> F.Pages.like(False{}, z, w):
  (a, b) = h
  (c, d) = g
  (Fs.word.to(m, z, w, 34, e4, Lr.word.move(m, v, w, 34, a, c)), Fs.word.to(m, z, w, 38, e8, Lr.word.move(m, v, w, 38, b, d)))

def made.none(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +m5: Mm.Buffers, +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5), +bg: Lo.Big(m5), +f5: S.Control.is(m, 5, 0), +as: {F.Asked(v) == True{} : Bool}, +p: N.Break.puts(v, w, two), +s: L.Sim(Md.Has.host(most), two, n, False{}, Con{w, hs}, m, v), +a: U32, +k: U32, +y: Maybe<&2, Nat>, +gv: {Md.Gives(most) == False{} : Bool}, +hh: {Md.Has.host(most) == False{} : Bool}, +w4: S.Control.is(w, 4, 0), +w5: S.Control.is(w, 5, 0), t: Gc.And(F.Word.same(v, w, 34), F.Word.same(v, w, 38)),
  ps: K.P2(L.Words(two, F.Asked(v), False{}, m, v), K.P2(K.P2(F.Pages.like(Md.Has.host(most), m, v), L.Even(m, v)), Sa.Lesses(m, v)))) -> Done(two, most, n, hs, m5, a, k, y, w):
  (_, ps1) = ps
  (pe, +ls) = ps1
  (pg, _) = pe
  +lk = {({==}, ({==}, ({==}, {==}))) : Fr.Like(m5, m5)}
  +ws = {Ov.Keeps(pc, fp, alt, sp, acc) : List<&2, Lo.Low>}
  +z = Fr.Ready(m5, 0)
  +lg = {longs(v, w, two, p) : K.P2(N.Longer(v, w, 1), N.Longer(v, w, 2))}
  (m5, (0, (Md.granted.none(m5, a, k, y, most, hh), ((bg, lk), (%Equal.sym(Bool, Md.Gives(most), False{}, gv) : L.Sim(Md.Has.host(most), two, n, True{}, hs, Later(_, a, z), w);
    Fr.sim.now(Md.Has.host(most), two, n, hs, 0, m, v, z, w, as, Fr.now(Fr.N(two), pc, fp, alt, sp, acc, m, m5, m5, 0, l, bg, lk, f5), w4, w5, (%Equal.sym(Bool, Md.Has.host(most), False{}, hh) : F.Pages.like(_, z, w); like.none(m, v, z, w, Fr.way(ws, m, m5, m5, 0, l, bg, {==}, 34, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, Unit{})))), Fr.way(ws, m, m5, m5, 0, l, bg, {==}, 38, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, Unit{})))), (%hh : F.Pages.like(_, m, v); pg), t)),
      less.one(m, v, z, w, size.at(m, z, 1, Fr.buffer(ws, m, m5, m5, 0, l, bg, 1, {==}, {==})), ls, lg), less.two(m, v, z, w, size.at(m, z, 2, Fr.buffer(ws, m, m5, m5, 0, l, bg, 2, {==}, {==})), ls, lg), p, s))))))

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

def step(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m5: Mm.Buffers, +w: Mm.Buffers, +a: U32, +k: U32, +y: Maybe<&2, Nat>, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +qs: Md.Bytes(), +g: Word(16n), +b: Bool, +c: Md.Cfg, +z: Mm.Buffers, +x: U32,
  +e: {Mk.Step(c, most) == Su.After(4, a, Md.Serve(4, m5, a, k, Md.Rest{Con{Fw.Rd(g, b), ts}, Con{y, gs}, xs, qs}, most), most) : Md.Cfg}, +eg: {Md.Granted(m5, a, k, y, most) == Some{Sv.Spirv.with_control(z, 4, x)} : Mbs()}, +st: S.Control.is(w, 0, 0),
  f: Lv.Fresh(Md.Next(Sv.Spirv.with_control(z, 4, x), Md.Rest{Con{Fw.Rd(g, b), ts}, gs, xs, qs}), T.Kept{1, 0, pc, fp, alt, sp, Gr.U(two), acc, Fr.Ready(z, x)}, 1n, Md.Rest{ts, gs, xs, qs}), s: L.Sim(Md.Has.host(most), two, n, True{}, hs, Later(Md.Gives(most), a, Fr.Ready(z, x)), w)) ->
  Fw.To.ready(two, most, n, True{}, hs, c, ts, gs, xs, qs, S.Cpu{pc, fp, alt, sp, acc}, w):
  (+o, f1) = f
  (nx, +f2) = f1
  +g4 = Sv.Spirv.with_control(z, 4, x)
  +r1 = {Md.Rest{Con{Fw.Rd(g, b), ts}, gs, xs, qs} : Md.Rest}
  +r2 = {Md.Rest{ts, gs, xs, qs} : Md.Rest}
  +kp = {T.Kept{1, 0, pc, fp, alt, sp, Gr.U(two), acc, Fr.Ready(z, x)} : T.Kept}
  +e1 = {(%eg : {Mk.Step(c, most) == Su.Stale(Md.Gives(most), a, Md.Next.if(_, r1)) : Md.Cfg}; e) : {Mk.Step(c, most) == Su.Stale(Md.Gives(most), a, Md.Next(g4, r1)) : Md.Cfg}}
  +e2 = {(%f2 : {Mk.Step(c, most) == Su.Stale(Md.Gives(most), a, _) : Md.Cfg}; e1) : {Mk.Step(c, most) == Su.Stale(Md.Gives(most), a, Md.Cfg.on{Lv.Vars(kp, o), Fr.Ready(z, x), 1n, r2}) : Md.Cfg}}
  (Lv.Vars(kp, o), (Later(Md.Gives(most), a, Fr.Ready(z, x)), (Equal.trans(Md.Cfg, Mk.Step(c, most), Su.Stale(Md.Gives(most), a, Md.Cfg.on{Lv.Vars(kp, o), Fr.Ready(z, x), 1n, r2}), Md.Cfg.on{Lv.Vars(kp, o), Later(Md.Gives(most), a, Fr.Ready(z, x)), 1n, r2}, e2, later(Md.Gives(most), a, Lv.Vars(kp, o), Fr.Ready(z, x), 1n, r2)),
    ready(two, most, n, hs, pc, fp, alt, sp, acc, o, Fr.Ready(z, x), Later(Md.Gives(most), a, Fr.Ready(z, x)), w, st, nx, s))))

def gone(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m5: Mm.Buffers, +w: Mm.Buffers, +a: U32, +k: U32, +y: Maybe<&2, Nat>, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +qs: Md.Bytes(), +g: Word(16n), +b: Bool, +c: Md.Cfg,
  +e: {Mk.Step(c, most) == Su.After(4, a, Md.Serve(4, m5, a, k, Md.Rest{Con{Fw.Rd(g, b), ts}, Con{y, gs}, xs, qs}, most), most) : Md.Cfg}, +st: S.Control.is(w, 0, 0), +nn: Yes(U32.is_ne(fp, 0)), +o1: S.Control.is(m5, 1, 0), +o4: {Me.Read(m5, 3, 4) == Some{Gr.U(two)} : Mu()}, +kp: Ov.Kept(m5, pc, fp, alt, sp, acc), h: Done(two, most, n, hs, m5, a, k, y, w)) ->
  Fw.To.ready(two, most, n, True{}, hs, c, ts, gs, xs, qs, S.Cpu{pc, fp, alt, sp, acc}, w):
  (+z, h1) = h
  (+x, h2) = h1
  (eg, h3) = h2
  (h4, s) = h3
  (+bz, +lk) = h4
  step(two, most, n, hs, pc, fp, alt, sp, acc, m5, w, a, k, y, ts, gs, xs, qs, g, b, c, z, x, e, eg, st, Ov.next.fresh(Sv.Spirv.with_control(z, 4, x), Con{Fw.Rd(g, b), ts}, gs, xs, qs, pc, fp, alt, sp, Gr.U(two), acc, Fr.put.big(z, x, bz), nn, put.word(m5, z, x, bz, lk, 1, 0, {==}, o1), put.code(m5, z, x, Gr.U(two), bz, lk, o4), put.kept(m5, z, x, bz, lk, pc, fp, alt, sp, acc, kp)), s)
