# The first lane takes its place back: the passes of the way back
# ===============================================================
#
# LEMMA home: the passes run until the frames are back, whatever the other lanes write in between. Then the frames, the entries, their frames and the registers are those that the parked place holds (Place of
# park_away.bend), the lane has no work of another lane and no parked place (Back.at).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/order.bend as Or
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./floats/numbers.bend as Fn
import ./floats/mul.bend as Fm
import ./operand.bend as O
import ./words.bend as Wo
import ./writes.bend as W
import ./stores.bend as St
import ./lets.bend as Le
import ./passes_step.bend as Ps
import ./passes_count.bend as Pc
import ./park_words.bend as Pw
import ./park_pass.bend as Pp
import ./passes_code.bend as P
import ./park_kept.bend as Pt
import ./park_turn.bend as Tu
import ./park_twin.bend as Tw
import ./park_rows.bend as Pr
import ./park_regs.bend as Re
import ./park_out.bend as Po
import ./park_whole.bend as Pk
import ./park_round.bend as Ro
import ./sure.bend as Su
import ./park_show.bend as Sw
import ./park_among.bend as Am
import ./park_back.bend as Bk
import ./park_top.bend as Tq
import ./park_away.bend as Aw
import ./touched.bend as To

def Vals() -> Data:
  List<&2, U32>

def MU() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# What is there at the end
# ------------------------

def Back.vars(+two: Nat, +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32) -> Le.Sets():
  [Le.Known{Ma.Fp(), fp}, Le.Known{Ma.Alt(), al}, Le.Known{Ma.Acc(), ac}, Le.Known{Ma.Pc(), pc}, Le.Known{Ma.Sp(), 1}, Le.Known{G.Join(), 1}, Le.Known{G.Aside(), 0}, Le.Known{G.Stage(), 0}, Le.Known{Ma.Run(), 1}, Le.Known{Ma.Two(), Gr.U(two)}, Le.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}]

# r0: where the frames of the entries were in u. r: where they are in d. Of Ready only the bits of the e entries stay
def Back.at(+two: Nat, +r0: Nat, +r: Nat, +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +vars: Vals(), +d: Mm.Buffers) -> Data:
  K.P2(K.P2(Am.Both(Ps.Two(two), d, 0, Pw.Frame0(two), u, 0, Pw.Frame0(two)), Am.Both(16n, d, 0, Pr.Ent0(two), u, 0, Pr.Ent0(two))), K.P2(Am.Both(16n, d, 1, r, u, 1, r0),
    K.P2(K.P2({Me.Read(d, 0, Gr.U(Po.L(two, 119n))) == Some{0} : MU()}, {Me.Read(d, 0, Gr.U(Po.L(two, 17n))) == Some{0} : MU()}),
      K.P2(Le.Has.all(Tq.Four(Gr.U(e), f, rp, U32.and(rd, Tq.Mask(Gr.U(e)))), vars), Le.Has.all(Back.vars(two, e, f, rp, rd, fp, al, ac, pc), vars)))))

# a word of the memory that is no frame of an entry
def Beside(+r: Nat, +x: Nat) -> Data:
  Either<&2, &2, Li.Le(1n+x, r), Li.Le(Nat.add(r, 16n), x)>

# STATEMENT of the last pass, which finds vs and v. b: the base of the frames of the entries. Top writes the two words Before
def Come(+n: U32, +two: Nat, +b: Nat, +r0: Nat, +r: Nat, +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers) -> Type:
  Sigma<Vals(), ws => Sigma<Mm.Buffers, d => {Me.Code.run(G.Park.pass(), n, 0, 0, vs, v) == Some{Me.St{ws, d}} : Maybe<&2, Me.St>} &
    (@+x: Nat -> Pc.Fits(x) -> Beside(r, x) -> {U32.is_eq(Tq.Before(b, 1920), Gr.U(x)) == False{} : Bool} -> {U32.is_eq(Tq.Before(b, 2), Gr.U(x)) == False{} : Bool} -> {Me.Read(d, 1, Gr.U(x)) == Me.Read(v, 1, Gr.U(x)) : MU()}) &
    Back.at(two, r0, r, e, f, rp, rd, fp, al, ac, pc, u, ws, d)>>

# The words, one part of the code after the other
# -----------------------------------------------

def frame.ent(+two: Nat, +k: Nat, +lt: Li.Le(1n+k, Ps.Two(two))) -> Li.Le(1n+Nat.add(Pw.Frame0(two), k), Nat.add(Pr.Ent0(two), 0n)):
  Li.lin([two, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.k{64n}}, Li.Ex.k{0n}}, {==}, (lt, {==}))

def frame.link(+two: Nat, +i: Nat, +k: Nat, +lt: Li.Le(1n+k, Ps.Two(two))) -> {Nat.is_eq(Po.L(two, i), Nat.add(Pw.Frame0(two), k)) == False{} : Bool}:
  Pt.eq.flip(Nat.add(Pw.Frame0(two), k), Po.L(two, i), Pp.lt.ne(Nat.add(Pw.Frame0(two), k), Po.L(two, i), K.le.trans(1n+Nat.add(Pw.Frame0(two), k), Sl.Slice.links(two), Po.L(two, i), Aw.frame.slice(two, k, lt), K.le.add(Sl.Slice.links(two), i))))

# the entries, their frames and the links do not touch the frames
def again.frames(j: Nat, +two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v), +lj: Li.Le(j, Ps.Two(two))) -> Am.Both(j, Bk.Again(two, a, r, v), 0, Pw.Frame0(two), v, 0, Pw.Frame0(two)):
  match j:
    case 0n:
      Unit{}
    case 1n+(+p):
      +y = Nat.add(Pw.Frame0(two), p)
      +ly = Pp.frame.lt(two, p, lj)
      (Equal.trans(MU(), Me.Read(Bk.Again(two, a, r, v), 0, Gr.U(y)), Me.Read(Bk.Rowed(two, a, r, v), 0, Gr.U(y)), Me.Read(v, 0, Gr.U(y)), Bk.kept(two, a, r, v, h, y, ly, frame.link(two, 119n, p, lj), frame.link(two, 17n, p, lj)),
        Tw.stays(16n, 16n, Pr.Ents(False{}, two, a), Pr.Roots(False{}, two, a, r), 0n, v, Pk.tracks(False{}, two, a, r, v, h), 0, y, Po.fits(two, Po.slice.fits(two, v, Pk.slice.of(two, a, r, v, h)), y, ly), {==}, Inr{Inl{frame.ent(two, p, lj)}}, Inl{{==}})),
        again.frames(p, two, a, r, v, h, K.lt.weak(p, Ps.Two(two), K.le.lt(p, Ps.Two(two), lj))))

def again.ents(j: Nat, +two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v), +aw: Pk.Away(two, a, r), +lj: Li.Le(j, 16n)) -> Am.Both(j, Bk.Again(two, a, r, v), 0, Pr.Ent0(two), v, 1, Pr.Note1(two, a)):
  match j:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Bk.ents(two, a, r, v, h, aw, p, lj), again.ents(p, two, a, r, v, h, aw, K.lt.weak(p, 16n, K.le.lt(p, 16n, lj))))

def again.roots(j: Nat, +two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v), +aw: Pk.Away(two, a, r), +lj: Li.Le(j, 16n)) -> Am.Both(j, Bk.Again(two, a, r, v), 1, r, v, 1, Nat.add(Pr.Note1(two, a), 16n)):
  match j:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Bk.roots(two, a, r, v, h, aw, p, lj), again.roots(p, two, a, r, v, h, aw, K.lt.weak(p, 16n, K.le.lt(p, 16n, lj))))

# Clean
# -----

def cleaned.frames(j: Nat, +n: U32, +two: Nat, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, +e: {Me.Code.run(G.Clean(), n, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +h: Sw.Slice(two, vs, v), +lj: Li.Le(j, Ps.Two(two))) -> Am.Both(j, ds, 0, Pw.Frame0(two), v, 0, Pw.Frame0(two)):
  match j:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Tq.clean.frame(n, two, vs, v, ws, ds, e, h, Nat.add(Pw.Frame0(two), p), Aw.frame.from(two, p), Aw.frame.slice(two, p, lj)), cleaned.frames(p, n, two, vs, v, ws, ds, e, h, K.lt.weak(p, Ps.Two(two), K.le.lt(p, Ps.Two(two), lj))))

# the links of the entries stay
def Links.all(j: Nat) -> Bool:
  match j:
    case 0n:
      True{}
    case 1n+p:
      +q = p
      Tq.Clean.links(Nat.add(64n, q)) && Links.all(q)

def link.of(+two: Nat, +p: Nat) -> {Po.L(two, Nat.add(64n, p)) == Nat.add(Pr.Ent0(two), p) : Nat}:
  Equal.sym(Nat, Nat.add(Nat.add(Sl.Slice.links(two), 64n), p), Nat.add(Sl.Slice.links(two), Nat.add(64n, p)), K.add.assoc(Sl.Slice.links(two), 64n, p))

def cleaned.ents(j: Nat, +n: U32, +two: Nat, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, +e: {Me.Code.run(G.Clean(), n, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +h: Sw.Slice(two, vs, v), +lj: Li.Le(j, 16n), +o: Yes(Links.all(j))) -> Am.Both(j, ds, 0, Pr.Ent0(two), v, 0, Pr.Ent0(two)):
  match j:
    case 0n:
      Unit{}
    case 1n+(+p):
      +i = Nat.add(64n, p)
      ((%link.of(two, p) : {Me.Read(ds, 0, Gr.U(_)) == Me.Read(v, 0, Gr.U(_)) : MU()}; Tq.clean.link(n, two, vs, v, ws, ds, e, h, i, K.le.trans(1n+i, 80n, 128n, Bk.ent.link(p, lj), {==}), K.and.l(Tq.Clean.links(i), Links.all(p), o))),
        cleaned.ents(p, n, two, vs, v, ws, ds, e, h, K.lt.weak(p, 16n, K.le.lt(p, 16n, lj)), K.and.r(Tq.Clean.links(i), Links.all(p), o)))

def cleaned.mem(j: Nat, +i: Nat, +n: U32, +two: Nat, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, +e: {Me.Code.run(G.Clean(), n, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +h: Sw.Slice(two, vs, v)) -> Am.Both(j, ds, 1, i, v, 1, i):
  match j:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Tq.clean.mem(n, two, vs, v, ws, ds, e, h, Gr.U(Nat.add(i, p))), cleaned.mem(p, i, n, two, vs, v, ws, ds, e, h))

# Top
# ---

def topped.low(j: Nat, +i: Nat, +b: Nat, +e: Nat, +k: U32, +v: Mm.Buffers, +h1: W.In(v, 1, Tq.Before(b, 1920)), +h2: W.In(St.Do(v, 1, Tq.Before(b, 1920), Gr.U(e)), 1, Tq.Before(b, 2))) -> Am.Both(j, Tq.Topped(b, e, k, v), 0, i, v, 0, i):
  match j:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Tq.topped.slice(b, e, k, v, 0, Gr.U(Nat.add(i, p)), h1, h2, {==}), topped.low(p, i, b, e, k, v, h1, h2))

# r + p is not r + 1918 - y, for the few p
def Far(j: Nat, +y: U32) -> Bool:
  match j:
    case 0n:
      True{}
    case 1n+p:
      +q = p
      Bool.not(U32.is_eq(U32.sub(1918, y), Gr.U(q))) && Far(q, y)

def shift(+x: U32, +y: U32) -> {U32.sub(U32.sub(U32.add(x, 1918), y), x) == U32.sub(1918, y) : U32}:
  Gr.eq(Nil{}, [x, y, 1918], Gr.G.s{Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.v{2n}}, Gr.G.v{1n}}, Gr.G.v{0n}}, Gr.G.s{Gr.G.v{2n}, Gr.G.v{1n}}, {==})

def shift.back(+x: U32, +p: U32) -> {U32.sub(U32.add(x, p), x) == p : U32}:
  Gr.eq(Nil{}, [x, p], Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.v{0n}}, Gr.G.v{1n}, {==})

def far.if(q: Bool, +x: U32, +y: U32, +p: U32, +e: {U32.is_eq(U32.sub(U32.add(x, 1918), y), U32.add(x, p)) == q : Bool}, +o: Yes(Bool.not(U32.is_eq(U32.sub(1918, y), p)))) -> {q == False{} : Bool}:
  match q:
    case True{}:
      +f = {Q.eq.of(U32.sub(U32.add(x, 1918), y), U32.add(x, p), e) : {U32.sub(U32.add(x, 1918), y) == U32.add(x, p) : U32}}
      +g = {Equal.trans(U32, U32.sub(1918, y), U32.sub(U32.add(x, p), x), p, Equal.trans(U32, U32.sub(1918, y), U32.sub(U32.sub(U32.add(x, 1918), y), x), U32.sub(U32.add(x, p), x), Equal.sym(U32, U32.sub(U32.sub(U32.add(x, 1918), y), x), U32.sub(1918, y), shift(x, y)),
        Equal.cong(U32, U32, z => U32.sub(z, x), U32.sub(U32.add(x, 1918), y), U32.add(x, p), f)), shift.back(x, p)) : {U32.sub(1918, y) == p : U32}}
      K.ff({True{} == False{} : Bool}, Equal.trans(Bool, False{}, Bool.not(U32.is_eq(U32.sub(1918, y), p)), True{}, Equal.sym(Bool, Bool.not(U32.is_eq(U32.sub(1918, y), p)), False{}, (%Equal.sym(U32, U32.sub(1918, y), p, g) : {Bool.not(U32.is_eq(_, p)) == False{} : Bool};
        %Equal.sym(Bool, U32.is_eq(p, p), True{}, Wo.same(p)) : {Bool.not(_) == False{} : Bool}; {==})), o))
    case False{}:
      {==}

def before.far(+b: Nat, +r: Nat, +y: U32, +p: Nat, +hb: {Pw.Note0(b) == Nat.add(r, 1918n) : Nat}, +o: Yes(Bool.not(U32.is_eq(U32.sub(1918, y), Gr.U(p))))) -> {U32.is_eq(Tq.Before(b, y), Gr.U(Nat.add(r, p))) == False{} : Bool}:
  %Equal.sym(Nat, Pw.Note0(b), Nat.add(r, 1918n), hb) : {U32.is_eq(U32.sub(Gr.U(_), y), Gr.U(Nat.add(r, p))) == False{} : Bool}
  %Gr.add.nat(r, 1918n) : {U32.is_eq(U32.sub(_, y), Gr.U(Nat.add(r, p))) == False{} : Bool}
  %Gr.add.nat(r, p) : {U32.is_eq(U32.sub(U32.add(Gr.U(r), 1918), y), _) == False{} : Bool}
  far.if(U32.is_eq(U32.sub(U32.add(Gr.U(r), 1918), y), U32.add(Gr.U(r), Gr.U(p))), Gr.U(r), y, Gr.U(p), {==}, o)

def topped.roots(j: Nat, +r: Nat, +b: Nat, +e: Nat, +k: U32, +v: Mm.Buffers, +h1: W.In(v, 1, Tq.Before(b, 1920)), +h2: W.In(St.Do(v, 1, Tq.Before(b, 1920), Gr.U(e)), 1, Tq.Before(b, 2)), +hb: {Pw.Note0(b) == Nat.add(r, 1918n) : Nat}, +o1: Yes(Far(j, 1920)), +o2: Yes(Far(j, 2))) -> Am.Both(j, Tq.Topped(b, e, k, v), 1, r, v, 1, r):
  match j:
    case 0n:
      Unit{}
    case 1n+(+p):
      +t1 = Bool.not(U32.is_eq(U32.sub(1918, 1920), Gr.U(p)))
      +t2 = Bool.not(U32.is_eq(U32.sub(1918, 2), Gr.U(p)))
      (Tq.topped.mem(b, e, k, v, Gr.U(Nat.add(r, p)), h1, h2, before.far(b, r, 1920, p, hb, K.and.l(t1, Far(p, 1920), o1)), before.far(b, r, 2, p, hb, K.and.l(t2, Far(p, 2), o2))), topped.roots(p, r, b, e, k, v, h1, h2, hb, K.and.r(t1, Far(p, 1920), o1), K.and.r(t2, Far(p, 2), o2)))

# The sizes, the table and the base
# ---------------------------------

def two.size(+m: Nat, +p: Tw.Track, +q: Tw.Track, +k: Nat, +v: Mm.Buffers, r: Tw.Rooms(m, p, q, v), +lt: Li.Le(1n+k, m), +c: U32) -> {W.Size(Tw.Two(p, q, k, v), c) == W.Size(v, c) : MU()}:
  (+bp, +bq) = r
  +u = Tw.Go(p, k, v)
  +ip = Tw.to.in(m, p, k, v, bp, lt)
  Equal.trans(MU(), W.Size(Tw.Two(p, q, k, v), c), W.Size(u, c), W.Size(v, c), St.do.size(u, Tw.To.c(q), Gr.U(Nat.add(Tw.To.j(q), k)), Pw.Val(Tw.Get.at(q, k, u)), c, Tw.to.in(m, q, k, u, Tw.bounds.go(m, p, k, v, q, bq, ip), lt)),
    St.do.size(v, Tw.To.c(p), Gr.U(Nat.add(Tw.To.j(p), k)), Pw.Val(Tw.Get.at(p, k, v)), c, ip))

def twins.size(n: Nat, +m: Nat, +p: Tw.Track, +q: Tw.Track, +k: Nat, +v: Mm.Buffers, +h: Tw.Rooms(m, p, q, v), +le: Li.Le(Nat.add(n, k), m), +c: U32) -> {W.Size(Tw.Twins(n, p, q, k, v), c) == W.Size(v, c) : MU()}:
  match n:
    case 0n:
      {==}
    case 1n+(+s):
      +lt = Tw.more(s, k, m, le)
      +u = Tw.Two(p, q, k, v)
      Equal.trans(MU(), W.Size(Tw.Twins(s, p, q, 1n+k, u), c), W.Size(u, c), W.Size(v, c), twins.size(s, m, p, q, 1n+k, u, Tw.rooms.two(m, p, q, k, v, h, lt), Tw.later(s, k, m, le), c), two.size(m, p, q, k, v, h, lt, c))

def again.size(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v), +c: U32) -> {W.Size(Bk.Again(two, a, r, v), c) == W.Size(v, c) : MU()}:
  +u = Bk.Rowed(two, a, r, v)
  +w = Bk.Unparked(two, a, r, v)
  Equal.trans(MU(), W.Size(Bk.Again(two, a, r, v), c), W.Size(w, c), W.Size(v, c), St.do.size(w, 0, Gr.U(Po.L(two, 17n)), 0, c, Po.slice.in(two, w, Pk.slice.of(two, a, r, w, Bk.memory.un(two, a, r, v, h)), Po.L(two, 17n), Po.link.lt(two, 17n, {==}))),
    Equal.trans(MU(), W.Size(w, c), W.Size(u, c), W.Size(v, c), St.do.size(u, 0, Gr.U(Po.L(two, 119n)), 0, c, Po.slice.in(two, u, Pk.slice.of(two, a, r, u, Pk.memory.rows(False{}, two, a, r, v, h)), Po.L(two, 119n), Po.link.lt(two, 119n, {==}))),
      twins.size(16n, 16n, Pr.Ents(False{}, two, a), Pr.Roots(False{}, two, a, r), 0n, v, Pk.tracks(False{}, two, a, r, v, h), {==}, c)))

def again.table(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v)) -> {Me.Read(Bk.Again(two, a, r, v), 3, 4) == Me.Read(v, 3, 4) : MU()}:
  +u = Bk.Rowed(two, a, r, v)
  +w = Bk.Unparked(two, a, r, v)
  Equal.trans(MU(), Me.Read(Bk.Again(two, a, r, v), 3, 4), Me.Read(w, 3, 4), Me.Read(v, 3, 4), Pp.stays(w, 0, Gr.U(Po.L(two, 17n)), 0, 3, 4, Po.slice.in(two, w, Pk.slice.of(two, a, r, w, Bk.memory.un(two, a, r, v, h)), Po.L(two, 17n), Po.link.lt(two, 17n, {==})), {==}),
    Equal.trans(MU(), Me.Read(w, 3, 4), Me.Read(u, 3, 4), Me.Read(v, 3, 4), Pp.stays(u, 0, Gr.U(Po.L(two, 119n)), 0, 3, 4, Po.slice.in(two, u, Pk.slice.of(two, a, r, u, Pk.memory.rows(False{}, two, a, r, v, h)), Po.L(two, 119n), Po.link.lt(two, 119n, {==})), {==}),
      Tw.stays(16n, 16n, Pr.Ents(False{}, two, a), Pr.Roots(False{}, two, a, r), 0n, v, Pk.tracks(False{}, two, a, r, v, h), 3, 4n, {==}, {==}, Inl{{==}}, Inl{{==}})))

def again.base(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v)) -> {Me.Read(Bk.Again(two, a, r, v), 0, 54) == Me.Read(v, 0, 54) : MU()}:
  Equal.trans(MU(), Me.Read(Bk.Again(two, a, r, v), 0, 54), Me.Read(Bk.Rowed(two, a, r, v), 0, 54), Me.Read(v, 0, 54), Bk.kept(two, a, r, v, h, 54n, Po.low.in(two, 54n, {==}), Po.low.off(two, 119n, 54n, {==}), Po.low.off(two, 17n, 54n, {==})),
    Tw.stays(16n, 16n, Pr.Ents(False{}, two, a), Pr.Roots(False{}, two, a, r), 0n, v, Pk.tracks(False{}, two, a, r, v, h), 0, 54n, {==}, {==}, Inr{Inl{K.le.trans(55n, 128n, Nat.add(Pr.Ent0(two), 0n), {==}, Li.lin([two], Nil{}, Li.Ex.k{128n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.k{64n}}, Li.Ex.k{0n}}, {==}, {==}))}}, Inl{{==}}))

def again.mem(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +h: Pk.Memory(two, a, r, v), +x: Nat, +fx: Pc.Fits(x), o: Beside(r, x)) -> {Me.Read(Bk.Again(two, a, r, v), 1, Gr.U(x)) == Me.Read(v, 1, Gr.U(x)) : MU()}:
  Equal.trans(MU(), Me.Read(Bk.Again(two, a, r, v), 1, Gr.U(x)), Me.Read(Bk.Rowed(two, a, r, v), 1, Gr.U(x)), Me.Read(v, 1, Gr.U(x)), Bk.other.link(two, a, r, v, h, Gr.U(x)),
    Tw.stays(16n, 16n, Pr.Ents(False{}, two, a), Pr.Roots(False{}, two, a, r), 0n, v, Pk.tracks(False{}, two, a, r, v, h), 1, x, fx, {==}, Inl{{==}}, Inr{(%Equal.sym(Nat, Nat.add(r, 0n), r, K.add.zero(r)) : Either<&2, &2, Li.Le(1n+x, _), Li.Le(Nat.add(r, 16n), x)>; o)}))

# What the lane knows when it goes back
# -------------------------------------

def Eight(+e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32) -> Le.Sets():
  Pk.Eight(e, f, rp, rd, fp, al, ac, pc)

# the variables after Park.look: it runs, and its stage is no longer 10
def Turning(+two: Nat) -> Le.Sets():
  [Le.Known{Ma.Run(), 1}, Le.Known{Ma.Two(), Gr.U(two)}, Le.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}]

# the sizes and the numbers
def Ground(+two: Nat, +a: Nat, +b: Nat, +r: Nat, +v: Mm.Buffers) -> Data:
  K.P2(K.P2(Pr.Nums(two, a, b, r), Pk.Away(two, a, r)), K.P2(Pk.Memory(two, a, r, v), K.P2(Tq.Tops(two, b, r, v), {Me.Read(v, 3, 4) == Some{Gr.U(two)} : MU()})))

def tops.kin(+two: Nat, +b: Nat, +r: Nat, +v: Mm.Buffers, +m: Mm.Buffers, k: Am.Kin(v, m), h: Tq.Tops(two, b, r, v), +lo: {Me.Read(m, 0, 54) == Me.Read(v, 0, 54) : MU()}) -> Tq.Tops(two, b, r, m):
  (_, (sz, _)) = k
  Tq.tops.move(two, b, r, v, m, h, sz, lo)

def memory.kin(+two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers, +m: Mm.Buffers, k: Am.Kin(v, m), h: Pk.Memory(two, a, r, v)) -> Pk.Memory(two, a, r, m):
  (k0, (+k1, _)) = k
  (h0, (h1, h2)) = h
  (Am.room.kin(v, m, 0, Sl.Slice.size(two), k0, h0), (Am.room.kin(v, m, 1, Nat.add(Pr.Note1(two, a), 40n), k1, h1), Am.room.kin(v, m, 1, Nat.add(r, 16n), k1, h2)))

def ground.kin(+two: Nat, +a: Nat, +b: Nat, +r: Nat, +v: Mm.Buffers, +m: Mm.Buffers, +k: Am.Kin(v, m), h: Ground(two, a, b, r, v), +lo: {Me.Read(m, 0, 54) == Me.Read(v, 0, 54) : MU()}, t: {Me.Read(m, 3, 4) == Me.Read(v, 3, 4) : MU()}) -> Ground(two, a, b, r, m):
  (hn, (hm, (ht, h4))) = h
  (hn, (memory.kin(two, a, r, v, m, k, hm), (tops.kin(two, b, r, v, m, k, ht, lo), Equal.trans(MU(), Me.Read(m, 3, 4), Me.Read(v, 3, 4), Some{Gr.U(two)}, t, h4))))

def ground.memory(+two: Nat, +a: Nat, +b: Nat, +r: Nat, +v: Mm.Buffers, h: Ground(two, a, b, r, v)) -> Pk.Memory(two, a, r, v):
  (_, (hm, _)) = h
  hm

def frames.top(+two: Nat) -> Li.Le(Nat.add(Pw.Frame0(two), Ps.Two(two)), Sl.Slice.size(two)):
  Li.lin([two], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, {==}, {==})

def frames.fit(+two: Nat, +fs: Pc.Fits(Sl.Slice.size(two))) -> Am.To.fit(False{}, two, 0n):
  N.fits.le(Nu.n32(), Nat.add(Pw.Frame0(two), Ps.Two(two)), Sl.Slice.size(two), frames.top(two), fs)

# a word of the slice that is no word of the frames
def all.word(+q: Nat, +two: Nat, +a: Nat, +v: Mm.Buffers, +m: Mm.Buffers, +rs: Pp.Rooms(v, two, a), +fs: Pc.Fits(Sl.Slice.size(two)), +n: Am.Near(two, a, m, Ro.All(q, False{}, two, a, v)), +y: Nat, +ly: Li.Le(1n+y, Sl.Slice.size(two)), +o: Pt.Off(False{}, two, a, 0n, y)) -> {Me.Read(m, 0, Gr.U(y)) == Me.Read(v, 0, Gr.U(y)) : MU()}:
  Equal.trans(MU(), Me.Read(m, 0, Gr.U(y)), Me.Read(Ro.All(q, False{}, two, a, v), 0, Gr.U(y)), Me.Read(v, 0, Gr.U(y)), Am.near.slice(two, a, m, Ro.All(q, False{}, two, a, v), n, y, ly),
    Pt.word(Nat.add(Ro.Words(q), 8n), False{}, two, a, 0n, v, rs, 0, y, Po.fits(two, fs, y, ly), frames.fit(two, fs), o))

# The buffers of the last pass
# ----------------------------

def place.frames(+two: Nat, +a: Nat, +r: Nat, +xs: Le.Sets(), +u: Mm.Buffers, +v: Mm.Buffers, p: Aw.Place(two, a, r, xs, u, v)) -> Am.Both(Ps.Two(two), v, 1, Pw.Note0(a), u, 0, Pw.Frame0(two)):
  ((p1, _), _) = p
  p1

def place.ents(+two: Nat, +a: Nat, +r: Nat, +xs: Le.Sets(), +u: Mm.Buffers, +v: Mm.Buffers, p: Aw.Place(two, a, r, xs, u, v)) -> Am.Both(16n, v, 1, Pr.Note1(two, a), u, 0, Pr.Ent0(two)):
  ((_, p2), _) = p
  p2

def place.roots(+two: Nat, +a: Nat, +r: Nat, +xs: Le.Sets(), +u: Mm.Buffers, +v: Mm.Buffers, p: Aw.Place(two, a, r, xs, u, v)) -> Am.Both(16n, v, 1, Nat.add(Pr.Note1(two, a), 16n), u, 1, r):
  (_, (p3, _)) = p
  p3

def place.says(+two: Nat, +a: Nat, +r: Nat, +xs: Le.Sets(), +u: Mm.Buffers, +v: Mm.Buffers, p: Aw.Place(two, a, r, xs, u, v)) -> Re.Says(xs, two, a, 32n, v):
  (_, (_, p4)) = p
  p4

# m: the buffers when all frames are back. They came from the place, and the place is as it was
def Returned(+two: Nat, +a: Nat, +r0: Nat, +xs: Le.Sets(), +u: Mm.Buffers, +m: Mm.Buffers) -> Data:
  K.P2(K.P2(Am.Both(Ps.Two(two), m, 0, Pw.Frame0(two), u, 0, Pw.Frame0(two)), Am.Both(16n, m, 1, Pr.Note1(two, a), u, 0, Pr.Ent0(two))), K.P2(Am.Both(16n, m, 1, Nat.add(Pr.Note1(two, a), 16n), u, 1, r0), Re.Says(xs, two, a, 32n, m)))

def frames.part(+two: Nat) -> Li.Le(Nat.add(Ps.Two(two), Pw.Frame0(two)), Sl.Slice.size(two)):
  %K.add.comm(Pw.Frame0(two), Ps.Two(two)) : Li.Le(_, Sl.Slice.size(two))
  frames.top(two)

def returned(+q: Nat, +two: Nat, +a: Nat, +r0: Nat, +xs: Le.Sets(), +u: Mm.Buffers, +v: Mm.Buffers, +m: Mm.Buffers, +g: Re.Fill(xs, 32n, 40n), +rs: Pp.Rooms(v, two, a), +fs: Pc.Fits(Sl.Slice.size(two)), +en: Ro.Ends(q, two), +p: Aw.Place(two, a, r0, xs, u, v), +n: Am.Near(two, a, m, Ro.All(q, False{}, two, a, v))) -> Returned(two, a, r0, xs, u, m):
  +y = Ro.All(q, False{}, two, a, v)
  +x = Pr.Note1(two, a)
  +n0 = {K.p2.fst(Am.Both(Sl.Slice.size(two), m, 0, 0n, y, 0, 0n), Am.Both(Am.Long(two), m, 1, Pw.Note0(a), y, 1, Pw.Note0(a)), n) : Am.Both(Sl.Slice.size(two), m, 0, 0n, y, 0, 0n)}
  +n1 = {K.p2.snd(Am.Both(Sl.Slice.size(two), m, 0, 0n, y, 0, 0n), Am.Both(Am.Long(two), m, 1, Pw.Note0(a), y, 1, Pw.Note0(a)), n) : Aw.Same(two, a, y, m)}
  +t = {Am.both.trans(40n, m, 1, x, y, 1, x, v, 1, x, Aw.tail.of(two, a, y, m, n1), Aw.other.all(40n, q, False{}, two, a, v, rs, 1, x, {==})) : Aw.Tail(two, a, v, m)}
  ((Am.both.trans(Ps.Two(two), m, 0, Pw.Frame0(two), y, 0, Pw.Frame0(two), u, 0, Pw.Frame0(two), Am.both.part(Ps.Two(two), Sl.Slice.size(two), Pw.Frame0(two), m, 0, 0n, y, 0, 0n, n0, frames.part(two)),
      Am.both.trans(Ps.Two(two), y, 0, Pw.Frame0(two), v, 1, Pw.Note0(a), u, 0, Pw.Frame0(two), Aw.came.all(Ps.Two(two), q, False{}, two, a, v, rs, frames.fit(two, fs), en, K.le.refl(Ps.Two(two))), place.frames(two, a, r0, xs, u, v, p))),
    Am.both.trans(16n, m, 1, x, v, 1, x, u, 0, Pr.Ent0(two), (%K.add.zero(x) : Am.Both(16n, m, 1, _, v, 1, _); Aw.sixteen(16n, 0n, two, a, v, m, t, {==})), place.ents(two, a, r0, xs, u, v, p))),
    (Am.both.trans(16n, m, 1, Nat.add(x, 16n), v, 1, Nat.add(x, 16n), u, 1, r0, Aw.sixteen(16n, 16n, two, a, v, m, t, {==}), place.roots(two, a, r0, xs, u, v, p)), Aw.says.move(xs, two, a, 32n, v, m, t, g, place.says(two, a, r0, xs, u, v, p))))

# Clean and Top, from the buffers Again on
def Words.back(+two: Nat, +r0: Nat, +r: Nat, +u: Mm.Buffers, +d: Mm.Buffers) -> Data:
  K.P2(K.P2(Am.Both(Ps.Two(two), d, 0, Pw.Frame0(two), u, 0, Pw.Frame0(two)), Am.Both(16n, d, 0, Pr.Ent0(two), u, 0, Pr.Ent0(two))), K.P2(Am.Both(16n, d, 1, r, u, 1, r0), K.P2({Me.Read(d, 0, Gr.U(Po.L(two, 119n))) == Some{0} : MU()}, {Me.Read(d, 0, Gr.U(Po.L(two, 17n))) == Some{0} : MU()})))

def ground.note(+two: Nat, +a: Nat, +b: Nat, +r: Nat, +v: Mm.Buffers, h: Ground(two, a, b, r, v)) -> K.P2({Pw.Note0(b) == Nat.add(r, 1918n) : Nat}, Pk.Away(two, a, r)):
  (((_, (hb, _)), aw), _) = h
  (hb, aw)

def words.back(+n: U32, +two: Nat, +a: Nat, +b: Nat, +r0: Nat, +r: Nat, +e: Nat, +xs: Le.Sets(), +u: Mm.Buffers, +vs: Vals(), +m: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, +k: U32, +hm: Pk.Memory(two, a, r, m), na: K.P2({Pw.Note0(b) == Nat.add(r, 1918n) : Nat}, Pk.Away(two, a, r)), rt: Returned(two, a, r0, xs, u, m),
  +f: {Me.Code.run(G.Clean(), n, 0, 0, vs, Bk.Again(two, a, r, m)) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +hs: Sw.Slice(two, vs, Bk.Again(two, a, r, m)), +h1: W.In(ds, 1, Tq.Before(b, 1920)), +h2: W.In(St.Do(ds, 1, Tq.Before(b, 1920), Gr.U(e)), 1, Tq.Before(b, 2))) -> Words.back(two, r0, r, u, Tq.Topped(b, e, k, ds)):
  (+hb, +aw) = na
  ((t1, t2), (t3, _)) = rt
  +g = Bk.Again(two, a, r, m)
  +d = Tq.Topped(b, e, k, ds)
  +x = Pr.Note1(two, a)
  +fr = Pw.Frame0(two)
  +en = Pr.Ent0(two)
  +i9 = Gr.U(Po.L(two, 119n))
  +i7 = Gr.U(Po.L(two, 17n))
  ((Am.both.trans(Ps.Two(two), d, 0, fr, ds, 0, fr, u, 0, fr, topped.low(Ps.Two(two), fr, b, e, k, ds, h1, h2), Am.both.trans(Ps.Two(two), ds, 0, fr, g, 0, fr, u, 0, fr, cleaned.frames(Ps.Two(two), n, two, vs, g, ws, ds, f, hs, K.le.refl(Ps.Two(two))),
      Am.both.trans(Ps.Two(two), g, 0, fr, m, 0, fr, u, 0, fr, again.frames(Ps.Two(two), two, a, r, m, hm, K.le.refl(Ps.Two(two))), t1))),
    Am.both.trans(16n, d, 0, en, ds, 0, en, u, 0, en, topped.low(16n, en, b, e, k, ds, h1, h2), Am.both.trans(16n, ds, 0, en, g, 0, en, u, 0, en, cleaned.ents(16n, n, two, vs, g, ws, ds, f, hs, {==}, {==}), Am.both.trans(16n, g, 0, en, m, 1, x, u, 0, en, again.ents(16n, two, a, r, m, hm, aw, {==}), t2)))),
    (Am.both.trans(16n, d, 1, r, ds, 1, r, u, 1, r0, topped.roots(16n, r, b, e, k, ds, h1, h2, hb, {==}, {==}), Am.both.trans(16n, ds, 1, r, g, 1, r, u, 1, r0, cleaned.mem(16n, r, n, two, vs, g, ws, ds, f, hs), Am.both.trans(16n, g, 1, r, m, 1, Nat.add(x, 16n), u, 1, r0, again.roots(16n, two, a, r, m, hm, aw, {==}), t3))),
      (Equal.trans(MU(), Me.Read(d, 0, i9), Me.Read(ds, 0, i9), Some{0}, Tq.topped.slice(b, e, k, ds, 0, i9, h1, h2, {==}), Equal.trans(MU(), Me.Read(ds, 0, i9), Me.Read(g, 0, i9), Some{0}, Tq.clean.link(n, two, vs, g, ws, ds, f, hs, 119n, {==}, {==}), Bk.link.park(two, a, r, m, hm))),
        Equal.trans(MU(), Me.Read(d, 0, i7), Me.Read(ds, 0, i7), Some{0}, Tq.topped.slice(b, e, k, ds, 0, i7, h1, h2, {==}), Equal.trans(MU(), Me.Read(ds, 0, i7), Me.Read(g, 0, i7), Some{0}, Tq.clean.link(n, two, vs, g, ws, ds, f, hs, 17n, {==}, {==}), Bk.link.work(two, a, r, m, hm))))))

# The variables
# -------------

# those of Vars of park_back.bend, over the variables before the last pass. c: the word that it began with
def Turned(+two: Nat, +c: Nat, +ws: Vals()) -> Vals():
  Me.With(U32, Tu.Counts(ws, c), G.Stage(), 0, 0)

def Home.sets(+c: Nat, +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32) -> Le.Sets():
  [Le.Known{G.Join(), 1}, Le.Known{Ma.Sp(), 1}, Le.Known{G.Aside(), 0}, Le.Known{Ma.Pc(), pc}, Le.Known{Ma.Acc(), ac}, Le.Known{Ma.Alt(), al}, Le.Known{Ma.Fp(), fp}, Le.Known{G.Ready(), rd}, Le.Known{G.Ripe(), rp}, Le.Known{G.Fc(), f}, Le.Known{G.Ent(), Gr.U(e)}, Le.Known{G.Stage(), 0}, Le.Known{G.CH(), Gr.U(Nat.add(c, 8n))}]

def Home.vars(+two: Nat, +c: Nat, +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +ws: Vals()) -> Vals():
  Bk.Vars(Eight(e, f, rp, rd, fp, al, ac, pc), Turned(two, c, ws))

def home.vars(+two: Nat, +c: Nat, +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +ws: Vals(), +rv: Le.Room(ws), h: Le.Has.all(Turning(two), ws)) ->
  K.P2(Le.Room(Home.vars(two, c, e, f, rp, rd, fp, al, ac, pc, ws)), K.P2(Le.Has.all(Tq.Four(Gr.U(e), f, rp, rd), Home.vars(two, c, e, f, rp, rd, fp, al, ac, pc, ws)), Le.Has.all(Back.vars(two, e, f, rp, rd, fp, al, ac, pc), Home.vars(two, c, e, f, rp, rd, fp, al, ac, pc, ws)))):
  (h1, (h2, (h3, _))) = h
  +s = Home.sets(c, e, f, rp, rd, fp, al, ac, pc)
  (Le.room.puts(s, ws, rv), (Le.looks(Tq.Four(Gr.U(e), f, rp, rd), s, ws, rv, {==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))),
    Le.looks(Back.vars(two, e, f, rp, rd, fp, al, ac, pc), s, ws, rv, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (h1, (h2, (h3, Unit{}))))))))))))))

def Stays() -> Vals():
  [Ma.Fp(), Ma.Alt(), Ma.Acc(), Ma.Pc(), Ma.Sp(), G.Join(), G.Aside(), G.Stage(), Ma.Run(), Ma.Two(), G.Rel()]

# Clean and Top leave them
def back.vars(+n: U32, +two: Nat, +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +vs: Vals(), +v: Mm.Buffers, +zs: Vals(), +d: Mm.Buffers, +g: {Me.Code.run(Bk.Last(), n, 0, 0, vs, v) == Some{Me.St{zs, d}} : Maybe<&2, Me.St>}, h: Le.Has.all(Back.vars(two, e, f, rp, rd, fp, al, ac, pc), vs)) -> Le.Has.all(Back.vars(two, e, f, rp, rd, fp, al, ac, pc), zs):
  Tq.has.same(Back.vars(two, e, f, rp, rd, fp, al, ac, pc), vs, zs, h, Tq.kept.same(Stays(), vs, zs, To.kept(Bk.Last(), n, 0, 0, Stays(), vs, vs, v, Me.St{zs, d}, g, {==}, To.kept.all(Stays(), vs))))

# The last pass
# -------------

def ground.tops(+two: Nat, +a: Nat, +b: Nat, +r: Nat, +v: Mm.Buffers, h: Ground(two, a, b, r, v)) -> K.P2(Tq.Tops(two, b, r, v), {Me.Read(v, 3, 4) == Some{Gr.U(two)} : MU()}):
  (_, (_, t)) = h
  t

def tops.ins(+two: Nat, +b: Nat, +r: Nat, +v: Mm.Buffers, h: Tq.Tops(two, b, r, v)) -> K.P2(W.In(v, 1, Tq.Before(b, 1920)), W.In(v, 1, Tq.Before(b, 2))):
  (i, _) = h
  i

def back.at(+two: Nat, +r0: Nat, +r: Nat, +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +vars: Vals(), +d: Mm.Buffers, w: Words.back(two, r0, r, u, d), h4: Le.Has.all(Tq.Four(Gr.U(e), f, rp, U32.and(rd, Tq.Mask(Gr.U(e)))), vars), hb: Le.Has.all(Back.vars(two, e, f, rp, rd, fp, al, ac, pc), vars)) -> Back.at(two, r0, r, e, f, rp, rd, fp, al, ac, pc, u, vars, d):
  (x, (y, z)) = w
  (x, (y, (z, (h4, hb))))

def rel.back(+two: Nat, +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +vs: Vals(), h: Le.Has.all(Back.vars(two, e, f, rp, rd, fp, al, ac, pc), vs)) -> Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (x, _))))))))))) = h
  x

def away.of(+two: Nat, +a: Nat, +b: Nat, +r: Nat, h: K.P2({Pw.Note0(b) == Nat.add(r, 1918n) : Nat}, Pk.Away(two, a, r))) -> Pk.Away(two, a, r):
  (_, x) = h
  x

def says.of(+two: Nat, +a: Nat, +r0: Nat, +xs: Le.Sets(), +u: Mm.Buffers, +m: Mm.Buffers, h: Returned(two, a, r0, xs, u, m)) -> Re.Says(xs, two, a, 32n, m):
  (_, (_, x)) = h
  x

def fine.size(+two: Nat, +a: Nat, h: Ro.Fine(two, a)) -> Pc.Fits(Sl.Slice.size(two)):
  (_, (x, _)) = h
  x

def kin.table(+v: Mm.Buffers, +m: Mm.Buffers, h: Am.Kin(v, m)) -> {Me.Read(m, 3, 4) == Me.Read(v, 3, 4) : MU()}:
  (_, (_, x)) = h
  x

# the links are behind the frames
def links.after(+two: Nat) -> Li.Le(Nat.add(Pw.Frame0(two), Ps.Two(two)), Po.L(two, 119n)):
  Li.lin([two], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.k{119n}}, {==}, {==})

# what Tq.last gives, with the words of the buffers. hw: the pass itself left the memory
def come.of(+n: U32, +two: Nat, +a: Nat, +b: Nat, +r0: Nat, +r: Nat, +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers, +xs: Le.Sets(), +vm: Vals(), +m: Mm.Buffers, +hm: Pk.Memory(two, a, r, m), +na: K.P2({Pw.Note0(b) == Nat.add(r, 1918n) : Nat}, Pk.Away(two, a, r)), +rt: Returned(two, a, r0, xs, u, m),
  +hs: Sw.Slice(two, vm, Bk.Again(two, a, r, m)), +tp: Tq.Tops(two, b, r, Bk.Again(two, a, r, m)), +hv: Le.Has.all(Back.vars(two, e, f, rp, rd, fp, al, ac, pc), vm), +run: {Me.Code.run(G.Park.pass(), n, 0, 0, vs, v) == Me.Code.run(Bk.Last(), n, 0, 0, vm, Bk.Again(two, a, r, m)) : Maybe<&2, Me.St>},
  hw: @+x: Nat -> {Me.Read(m, 1, Gr.U(x)) == Me.Read(v, 1, Gr.U(x)) : MU()}, l: Tq.Lasted(n, two, b, e, Tq.Four(Gr.U(e), f, rp, U32.and(rd, Tq.Mask(Gr.U(e)))), vm, Bk.Again(two, a, r, m))) -> Come(n, two, b, r0, r, e, f, rp, rd, fp, al, ac, pc, u, vs, v):
  (+ws, (+ds, (+zs, (+k, (+f1, (+f2, h4)))))) = l
  +g = Bk.Again(two, a, r, m)
  +d = Tq.Topped(b, e, k, ds)
  +sz = {Tq.cleaned.leaves(Su.Sized{1}, n, two, vm, g, ws, ds, f1, Tq.clean(n, two, vm, g, hs)) : {W.Size(ds, 1) == W.Size(g, 1) : MU()}}
  +ii = {tops.ins(two, b, r, ds, Tq.tops.move(two, b, r, g, ds, tp, sz, Tq.clean.low(n, two, vm, g, ws, ds, f1, hs))) : K.P2(W.In(ds, 1, Tq.Before(b, 1920)), W.In(ds, 1, Tq.Before(b, 2)))}
  +h1 = {K.p2.fst(W.In(ds, 1, Tq.Before(b, 1920)), W.In(ds, 1, Tq.Before(b, 2)), ii) : W.In(ds, 1, Tq.Before(b, 1920))}
  +h2 = {W.in.move(ds, St.Do(ds, 1, Tq.Before(b, 1920), Gr.U(e)), 1, Tq.Before(b, 2), St.do.size(ds, 1, Tq.Before(b, 1920), Gr.U(e), 1, h1), K.p2.snd(W.In(ds, 1, Tq.Before(b, 1920)), W.In(ds, 1, Tq.Before(b, 2)), ii)) : W.In(St.Do(ds, 1, Tq.Before(b, 1920), Gr.U(e)), 1, Tq.Before(b, 2))}
  (zs, (d, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Park.pass(), n, 0, 0, vs, v), Me.Code.run(Bk.Last(), n, 0, 0, vm, g), Some{Me.St{zs, d}}, run, f2),
    (+x => +fx => o => n1 => n2 => Equal.trans(MU(), Me.Read(d, 1, Gr.U(x)), Me.Read(ds, 1, Gr.U(x)), Me.Read(v, 1, Gr.U(x)), Tq.topped.mem(b, e, k, ds, Gr.U(x), h1, h2, n1, n2), Equal.trans(MU(), Me.Read(ds, 1, Gr.U(x)), Me.Read(g, 1, Gr.U(x)), Me.Read(v, 1, Gr.U(x)), Tq.clean.mem(n, two, vm, g, ws, ds, f1, hs, Gr.U(x)),
        Equal.trans(MU(), Me.Read(g, 1, Gr.U(x)), Me.Read(m, 1, Gr.U(x)), Me.Read(v, 1, Gr.U(x)), again.mem(two, a, r, m, hm, x, fx, o), hw(x)))),
      back.at(two, r0, r, e, f, rp, rd, fp, al, ac, pc, u, zs, d, words.back(n, two, a, b, r0, r, e, xs, u, vm, m, ws, ds, k, hm, na, rt, f1, hs, h1, h2), h4, back.vars(n, two, e, f, rp, rd, fp, al, ac, pc, vm, g, zs, d, f2, hv))))))

def way.home(+vs: Vals(), +v: Mm.Buffers, +two: Nat, +a: Nat, +c: Nat, h: Ro.Goes(False{}, vs, two, a, c, v)) -> K.P2(Ps.Held(vs, Ma.Two(), Gr.U(two)), Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two)))):
  (_, (_, (x, _))) = h
  x

def run.home(+n: U32, +two: Nat, +a: Nat, +c: Nat, +ws: Vals(), +v: Mm.Buffers, h: Ro.Goes(False{}, ws, two, a, c, v), fi: Ro.Fine(two, a), +lt: Li.Le(1n+c, Ps.Two(two)), +ed: {Tu.Done(two, c) == True{} : Bool}) ->
  {Me.Code.run(G.Park.pass(), n, 0, 0, ws, v) == Me.Code.run(Tu.Back(), n, 0, 0, Turned(two, c, ws), Pp.Moved(8n, False{}, two, a, c, v)) : Maybe<&2, Me.St>}:
  (hw, ho) = h
  (+fa, (+fs, +f8)) = fi
  Tu.in(ws, n, two, a, c, v, hw, fa, Ro.fits.next(two, c, f8, lt), fs, Ro.fits.two(two, f8), ho, ed)

def turned.two(+two: Nat, +c: Nat, +ws: Vals(), h: Le.Has.all(Turning(two), ws)) -> K.P2(Ps.Held(Turned(two, c, ws), Ma.Two(), Gr.U(two)), Ps.Held(Turned(two, c, ws), G.Rel(), Gr.U(Sl.Slice.links(two)))):
  (_, (h2, (h3, _))) = h
  +w1 = Tu.Counts(ws, c)
  +x = Gr.U(Nat.add(c, 8n))
  (Ps.held.other(w1, G.Stage(), Ma.Two(), Gr.U(two), 0, {==}, Ps.held.other(ws, G.CH(), Ma.Two(), Gr.U(two), x, {==}, h2)), Ps.held.other(w1, G.Stage(), G.Rel(), Gr.U(Sl.Slice.links(two)), 0, {==}, Ps.held.other(ws, G.CH(), G.Rel(), Gr.U(Sl.Slice.links(two)), x, {==}, h3)))

def ground.nums(+two: Nat, +a: Nat, +b: Nat, +r: Nat, +v: Mm.Buffers, h: Ground(two, a, b, r, v)) -> Pr.Nums(two, a, b, r):
  ((x, _), _) = h
  x

def tops.base(+two: Nat, +b: Nat, +r: Nat, +v: Mm.Buffers, h: Tq.Tops(two, b, r, v)) -> {Me.Read(v, 0, 54) == Some{Gr.U(Nat.mul(8n, b))} : MU()}:
  (_, (_, (_, x))) = h
  x

# the end of the way back, from the buffers m with all frames
def come.home(+n: U32, +two: Nat, +a: Nat, +b: Nat, +r0: Nat, +r: Nat, +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +c: Nat, +ws: Vals(), +w: Mm.Buffers, +m: Mm.Buffers, +gm: Ground(two, a, b, r, m), +rt: Returned(two, a, r0, Eight(e, f, rp, rd, fp, al, ac, pc), u, m), +lk: {Me.Read(m, 0, Gr.U(Po.L(two, 119n))) == Some{Gr.U(Nat.mul(8n, a))} : MU()},
  +le: Li.Le(e, 8n), +fw: Tq.Few(e, f, rp), +rv: Le.Room(ws), +hu: Le.Has.all(Turning(two), ws), +run: {Me.Code.run(G.Park.pass(), n, 0, 0, ws, w) == Me.Code.run(Tu.Back(), n, 0, 0, Turned(two, c, ws), m) : Maybe<&2, Me.St>}, hw: @+x: Nat -> {Me.Read(m, 1, Gr.U(x)) == Me.Read(w, 1, Gr.U(x)) : MU()}) -> Come(n, two, b, r0, r, e, f, rp, rd, fp, al, ac, pc, u, ws, w):
  +xs = Eight(e, f, rp, rd, fp, al, ac, pc)
  +vm = Home.vars(two, c, e, f, rp, rd, fp, al, ac, pc, ws)
  +v2 = Turned(two, c, ws)
  +g = Bk.Again(two, a, r, m)
  +hv = {home.vars(two, c, e, f, rp, rd, fp, al, ac, pc, ws, rv, hu) : K.P2(Le.Room(vm), K.P2(Le.Has.all(Tq.Four(Gr.U(e), f, rp, rd), vm), Le.Has.all(Back.vars(two, e, f, rp, rd, fp, al, ac, pc), vm)))}
  +h2 = {K.p2.snd(Le.Room(vm), K.P2(Le.Has.all(Tq.Four(Gr.U(e), f, rp, rd), vm), Le.Has.all(Back.vars(two, e, f, rp, rd, fp, al, ac, pc), vm)), hv) : K.P2(Le.Has.all(Tq.Four(Gr.U(e), f, rp, rd), vm), Le.Has.all(Back.vars(two, e, f, rp, rd, fp, al, ac, pc), vm))}
  +h4 = {K.p2.fst(Le.Has.all(Tq.Four(Gr.U(e), f, rp, rd), vm), Le.Has.all(Back.vars(two, e, f, rp, rd, fp, al, ac, pc), vm), h2) : Le.Has.all(Tq.Four(Gr.U(e), f, rp, rd), vm)}
  +hb = {K.p2.snd(Le.Has.all(Tq.Four(Gr.U(e), f, rp, rd), vm), Le.Has.all(Back.vars(two, e, f, rp, rd, fp, al, ac, pc), vm), h2) : Le.Has.all(Back.vars(two, e, f, rp, rd, fp, al, ac, pc), vm)}
  +hm = {ground.memory(two, a, b, r, m, gm) : Pk.Memory(two, a, r, m)}
  +tt = {ground.tops(two, a, b, r, m, gm) : K.P2(Tq.Tops(two, b, r, m), {Me.Read(m, 3, 4) == Some{Gr.U(two)} : MU()})}
  +tm = {K.p2.fst(Tq.Tops(two, b, r, m), {Me.Read(m, 3, 4) == Some{Gr.U(two)} : MU()}, tt) : Tq.Tops(two, b, r, m)}
  +tp = {Tq.tops.move(two, b, r, m, g, tm, again.size(two, a, r, m, hm, 1), again.base(two, a, r, m, hm)) : Tq.Tops(two, b, r, g)}
  +na = {ground.note(two, a, b, r, m, gm) : K.P2({Pw.Note0(b) == Nat.add(r, 1918n) : Nat}, Pk.Away(two, a, r))}
  +hs = {(({==}, K.p2.fst(Le.Room(vm), K.P2(Le.Has.all(Tq.Four(Gr.U(e), f, rp, rd), vm), Le.Has.all(Back.vars(two, e, f, rp, rd, fp, al, ac, pc), vm)), hv)), ((Unit{}, (rel.back(two, e, f, rp, rd, fp, al, ac, pc, vm, hb), Unit{})),
    (Am.room.kin(m, g, 0, Sl.Slice.size(two), again.size(two, a, r, m, hm, 0), Pk.slice.of(two, a, r, m, hm)), Equal.trans(MU(), Me.Read(g, 3, 4), Me.Read(m, 3, 4), Some{Gr.U(two)}, again.table(two, a, r, m, hm), K.p2.snd(Tq.Tops(two, b, r, m), {Me.Read(m, 3, 4) == Some{Gr.U(two)} : MU()}, tt))))) : Sw.Slice(two, vm, g)}
  come.of(n, two, a, b, r0, r, e, f, rp, rd, fp, al, ac, pc, u, ws, w, xs, vm, m, hm, na, rt, hs, tp, hb,
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Park.pass(), n, 0, 0, ws, w), Me.Code.run(Tu.Back(), n, 0, 0, v2, m), Me.Code.run(Bk.Last(), n, 0, 0, vm, g), run,
      Bk.back(v2, n, m, two, a, b, r, e, f, rp, rd, fp, al, ac, pc, ground.nums(two, a, b, r, m, gm), (turned.two(two, c, ws, hu), (lk, tops.base(two, b, r, m, tm))), hm, away.of(two, a, b, r, na), says.of(two, a, r0, xs, u, m, rt))),
    hw, Tq.last(n, two, b, r, e, f, rp, rd, vm, g, K.le.trans(e, 8n, 24n, le, {==}), hs, h4, tp, fw))

# LEMMA: the last pass, whatever the others wrote before it. v: the buffers that the first pass of the way back found
def come(+q: Nat, +n: U32, +two: Nat, +a: Nat, +b: Nat, +r0: Nat, +r: Nat, +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +v: Mm.Buffers, +c1: Nat, +ws: Vals(), +w: Mm.Buffers, +gd: Ground(two, a, b, r, v), +pl: Aw.Place(two, a, r0, Eight(e, f, rp, rd, fp, al, ac, pc), u, v), +lk: {Me.Read(v, 0, Gr.U(Po.L(two, 119n))) == Some{Gr.U(Nat.mul(8n, a))} : MU()},
  +fi: Ro.Fine(two, a), +en: Ro.Ends(q, two), +le: Li.Le(e, 8n), +fw: Tq.Few(e, f, rp), t: Am.At(q, False{}, two, a, Turning(two), 0n, v, v, c1, ws, w)) -> Come(n, two, b, r0, r, e, f, rp, rd, fp, al, ac, pc, u, ws, w):
  (+lt, +ed) = en
  (+ec, (+go, ((+ne, +kw), (+hu, +rv)))) = t
  +xs = Eight(e, f, rp, rd, fp, al, ac, pc)
  +c = Ro.Words(q)
  +e1 = {Equal.trans(Nat, c1, Nat.add(c, 0n), c, ec, K.add.zero(c)) : {c1 == c : Nat}}
  +gc = {(%e1 : Ro.Goes(False{}, ws, two, a, _, w); go) : Ro.Goes(False{}, ws, two, a, c, w)}
  +rw = {Am.rooms.goes(False{}, ws, two, a, c, w, gc) : Pp.Rooms(w, two, a)}
  +rs = {Aw.rooms.of(two, a, r, v, ground.memory(two, a, b, r, v, gd)) : Pp.Rooms(v, two, a)}
  +m = Pp.Moved(8n, False{}, two, a, c, w)
  +y = Ro.All(q, False{}, two, a, v)
  +z = Pp.Moved(c, False{}, two, a, 0n, v)
  +nm = {(%Ro.all.is(q, False{}, two, a, v) : Am.Near(two, a, m, _); Am.near.moved(8n, False{}, two, a, c, w, z, rw, Am.rooms.moved(c, False{}, two, a, 0n, v, rs), ne)) : Am.Near(two, a, m, y)}
  +fs = {fine.size(two, a, fi) : Pc.Fits(Sl.Slice.size(two))}
  +km = {Am.kin.trans(v, w, m, kw, Am.kin.moved(8n, False{}, two, a, c, w, rw)) : Am.Kin(v, m)}
  +l54 = {all.word(q, two, a, v, m, rs, fs, nm, 54n, Po.low.in(two, 54n, {==}), Inl{K.le.trans(55n, 128n, Nat.add(Pw.Frame0(two), 0n), {==}, Aw.frame.from(two, 0n))}) : {Me.Read(m, 0, 54) == Me.Read(v, 0, 54) : MU()}}
  +l119 = {all.word(q, two, a, v, m, rs, fs, nm, Po.L(two, 119n), Po.link.lt(two, 119n, {==}), Inr{links.after(two)}) : {Me.Read(m, 0, Gr.U(Po.L(two, 119n))) == Me.Read(v, 0, Gr.U(Po.L(two, 119n))) : MU()}}
  come.home(n, two, a, b, r0, r, e, f, rp, rd, fp, al, ac, pc, u, c, ws, w, m, ground.kin(two, a, b, r, v, m, km, gd, l54, kin.table(v, m, km)), returned(q, two, a, r0, xs, u, v, m, Pk.eight.fill(e, f, rp, rd, fp, al, ac, pc), rs, fs, (lt, ed), pl, nm),
    Equal.trans(MU(), Me.Read(m, 0, Gr.U(Po.L(two, 119n))), Me.Read(v, 0, Gr.U(Po.L(two, 119n))), Some{Gr.U(Nat.mul(8n, a))}, l119, lk), le, fw, rv, hu, run.home(n, two, a, c, ws, w, gc, fi, lt, ed), +x => Pt.buffer(8n, False{}, two, a, c, w, rw, 1, Gr.U(x), {==}))

# The whole way back
# ------------------

# what the first pass of the way back finds, after Park.look. u: the buffers before Park
def Returning(+q: Nat, +two: Nat, +a: Nat, +b: Nat, +r0: Nat, +r: Nat, +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers) -> Data:
  K.P2(K.P2(Le.Has.all([Le.Known{G.Stage(), 11}, Le.Known{G.CH(), 0}, Le.Known{Ma.Run(), 1}, Le.Known{Ma.Two(), Gr.U(two)}, Le.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}], vs), Le.Room(vs)),
    K.P2(K.P2(Aw.Place(two, a, r0, Eight(e, f, rp, rd, fp, al, ac, pc), u, v), {Me.Read(v, 0, Gr.U(Po.L(two, 119n))) == Some{Gr.U(Nat.mul(8n, a))} : MU()}), K.P2(Ground(two, a, b, r, v), K.P2(K.P2(Li.Le(e, 8n), Tq.Few(e, f, rp)), Ro.Ends(q, two)))))

# LEMMA home: the lane takes its place back
def home(+q: Nat, +n: U32, +two: Nat, +a: Nat, +b: Nat, +r0: Nat, +r: Nat, +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers, h: Returning(q, two, a, b, r0, r, e, f, rp, rd, fp, al, ac, pc, u, vs, v)) ->
  Am.Passes(q, False{}, n, two, a, v1 => u1 => Come(n, two, b, r0, r, e, f, rp, rd, fp, al, ac, pc, u, v1, u1), vs, v):
  (((+s1, (+s2, (+s3, (+s4, (+s5, _))))), +rv), ((+pl, +lk), (+gd, ((+le, +fw), +en)))) = h
  +rs = {Aw.rooms.of(two, a, r, v, ground.memory(two, a, b, r, v, gd)) : Pp.Rooms(v, two, a)}
  +fi = {Aw.fine.of(two, a, b, r, ground.nums(two, a, b, r, v, gd)) : Ro.Fine(two, a)}
  +go = {((11, (s1, {==})), (rs, ((s4, s5), (s2, lk)))) : Ro.Goes(False{}, vs, two, a, 0n, v)}
  Am.passes(q, False{}, n, two, a, v1 => u1 => Come(n, two, b, r0, r, e, f, rp, rd, fp, al, ac, pc, u, v1, u1), Turning(two), 0n, vs, v, v, go, fi, Am.near.refl(two, a, v), rs, frames.fit(two, fine.size(two, a, fi)), Aw.middle(q, two, en), (s3, (s4, (s5, Unit{}))), rv, {==},
    +c1 => +v1 => +u1 => t => come(q, n, two, a, b, r0, r, e, f, rp, rd, fp, al, ac, pc, u, v, c1, v1, u1, gd, pl, lk, fi, en, le, fw, t))
