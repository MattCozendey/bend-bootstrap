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
