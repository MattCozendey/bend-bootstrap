# The zones of ./lanes_done_gzones.bend are words that the first lane may touch while the others have no work
# =========================================================================================================
#
# As ./lanes_turn_puts.bend, for ../../Machine/proofs/first_may.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/control.bend as C
import ../../Machine/proofs/control_own.bend as Co
import ../../Machine/proofs/control_sites.bend as Cs
import ../../Machine/proofs/first_known.bend as Fk
import ../../Machine/proofs/first_may.bend as Fm
import ../../Machine/proofs/first_zones.bend as Fz
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_apart.bend as Ka
import ../../Machine/proofs/known_control.bend as Kc
import ../../Machine/proofs/known_mine.bend as Km
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/touched_there.bend as Th
import ../../Machine/proofs/turn_must.bend as Mu
import ../../Machine/proofs/turn_state.bend as St
import ../../Machine/proofs/turn_zones.bend as Tz
import ../../Machine/proofs/idle_zones.bend as Iz
import ../../Machine/proofs/known_law.bend as Kl
import ./lanes_boots_zones.bend as Bz
import ./lanes_turn_reads.bend as Tr2

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vs() -> Data:
  List<&2, U32>

def May(+w: Bool, +two: Nat, +i: U32) -> Data:
  Yes(Fm.Word.may(w, two, U32.to_nat(i)))

# the words 2 * fp + 0 to 83 are between the words of the machine and the links
def Frame(+two: Nat, +fp: U32) -> Data:
  Sigma<&2, &2, Nat, f => K.P2({fp == Gr.U(f) : U32}, K.P2(Yes(Nat.is_le(64n, f)), Yes(Nat.is_le(Nat.add(Nat.add(f, f), 84n), Co.Rel(two)))))>

def common(j: Nat, +h: Yes(Nat.is_le(128n, j))) -> Yes(Bool.not(C.Common(j))):
  %K.le.sub(128n, j, h) : Yes(Bool.not(C.Common(_)))
  {==}

def room(+j: Nat, +two: Nat, +hi: Yes(Nat.is_le(1n+j, Co.Rel(two)))) -> Li.Le(j, Nat.add(Nat.mul(64n, C.Size(two)), 64n)):
  Li.lin([j, two], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{1n}}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{256n}, Li.Ex.mul{32n, Li.Ex.v{1n}}}}, Li.Ex.k{64n}}, {==}, (hi, {==}))

# a word behind those of the machine and before the links
def near(+two: Nat, +j: Nat, +i: U32, +f: Cs.Fits(two), +e: {i == Gr.U(j) : U32}, +lo: Yes(Nat.is_le(128n, j)), +hi: Yes(Nat.is_le(1n+j, Co.Rel(two)))) -> May(True{}, two, i):
  %Equal.sym(U32, i, Gr.U(j), e) : May(True{}, two, _)
  ((%Equal.sym(Nat, U32.to_nat(Gr.U(j)), j, Pc.to.u(j, Ka.fits.less(j, Nat.add(Nat.mul(64n, C.Size(two)), 64n), f,
      room(j, two, hi)))) : Yes(Fm.Word.may(True{}, two, _));
    Bo.or.l(Nat.is_lt(j, Co.Rel(two)) && Bool.not(C.Common(j)), Nat.is_le(Co.Rel(two), j) && Fm.Link.free(Nat.sub(j, Co.Rel(two))), K.and.i(Nat.is_lt(j, Co.Rel(two)), Bool.not(C.Common(j)), K.le.lt(j, Co.Rel(two), hi), common(j, lo)))))

def frame.at(+two: Nat, +S: U32, +f: Nat, +q: Nat, +d: U32, +i: U32, +ft: Cs.Fits(two), +es: {S == U32.add(U32.add(Gr.U(f), Gr.U(f)), 0) : U32}, +lo: Yes(Nat.is_le(64n, f)), +hi: Yes(Nat.is_le(Nat.add(Nat.add(f, f), 84n), Co.Rel(two))), +eq: {Gr.U(q) == d : U32}, +l: Yes(Nat.is_le(1n+q, 84n)), +e: {i == U32.add(S, d) : U32}) -> May(True{}, two, i):
  near(two, Nat.add(Nat.add(f, f), q), i, ft, Equal.trans(U32, i, U32.add(S, d), Gr.U(Nat.add(Nat.add(f, f), q)), e, (%Equal.sym(U32, S, U32.add(U32.add(Gr.U(f), Gr.U(f)), 0), es) : {U32.add(_, d) == Gr.U(Nat.add(Nat.add(f, f), q)) : U32}; %eq : {U32.add(U32.add(U32.add(Gr.U(f), Gr.U(f)), 0), _) == Gr.U(Nat.add(Nat.add(f, f), q)) : U32};
      Gr.eq([f, q], Nil{}, Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{0}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.n{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{1n}}}, {==}))),
    Li.lin([f, q], [Li.Hy{2n, Li.Ex.k{64n}, Li.Ex.v{0n}}], Li.Ex.k{128n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, (lo, {==})),
    Li.le([f, q, Co.Rel(two)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{84n}}, Li.Two{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.k{84n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{1n}}}, Li.E.v{2n}, (l, (hi, Unit{})), {==}))

def twice(+fp: U32, +f: U32, +e: {fp == f : U32}) -> {U32.add(U32.add(fp, fp), 0) == U32.add(U32.add(f, f), 0) : U32}:
  Equal.cong(U32, U32, x => U32.add(U32.add(x, x), 0), fp, f, e)

def frame(+two: Nat, +fp: U32, +d: U32, +i: U32, +ft: Cs.Fits(two), +l: Yes(U32.is_lt(U32.sub(d, 0), 84)), +e: {i == U32.add(U32.add(U32.add(fp, fp), 0), d) : U32}, h: Frame(two, fp)) -> May(True{}, two, i):
  match h:
    case Tuple{+f, Tuple{+ef, Tuple{+lo, +hi}}}:
      frame.at(two, U32.add(U32.add(fp, fp), 0), f, U32.to_nat(d), d, i, ft, twice(fp, Gr.U(f), ef), lo, hi, Cs.is.u(d), K.lt.le(U32.to_nat(d), 84n, Fz.less(d, 84, l)), e)

# the first words of the frames
def first.at(+two: Nat, +q: Nat, +d: U32, +i: U32, +ft: Cs.Fits(two), +one: Yes(Nat.is_le(1n, two)), +eq: {U32.add(Gr.U(q), 128) == d : U32}, +l: Yes(Nat.is_le(1n+q, 4n)), +e: {i == U32.add(U32.add(Gr.U(two), U32.add(Gr.U(two), 0)), d) : U32}) -> May(True{}, two, i):
  +j = {Nat.add(Nat.add(two, two), Nat.add(q, 128n)) : Nat}
  near(two, j, i, ft, Equal.trans(U32, i, U32.add(U32.add(Gr.U(two), U32.add(Gr.U(two), 0)), d), Gr.U(j), e, (%eq : {U32.add(U32.add(Gr.U(two), U32.add(Gr.U(two), 0)), _) == Gr.U(j) : U32};
      Gr.eq([two, q], Nil{}, Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{0}}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.k{128}}}, Gr.G.n{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.k{128n}}}}, {==}))),
    Li.le([two, q], [], Li.E.k{128n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.k{128n}}}, Unit{}, {==}),
    Li.lin([two, q], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{4n}}, Li.Hy{30n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{128n}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, {==}, (l, (one, {==}))))

def first(+two: Nat, +d: U32, +i: U32, +ft: Cs.Fits(two), +one: Yes(Nat.is_le(1n, two)), +l: Yes(U32.is_lt(U32.sub(d, 128), 4)), +e: {i == U32.add(U32.add(Gr.U(two), U32.add(Gr.U(two), 0)), d) : U32}) -> May(True{}, two, i):
  first.at(two, U32.to_nat(U32.sub(d, 128)), d, i, ft, one, (%Equal.sym(U32, Gr.U(U32.to_nat(U32.sub(d, 128))), U32.sub(d, 128), Cs.is.u(U32.sub(d, 128))) : {U32.add(_, 128) == d : U32}; Gr.back(d, 128)), K.lt.le(U32.to_nat(U32.sub(d, 128)), 4n, Q.lt.nat(U32.sub(d, 128), 4, l)), e)

def spot(+two: Nat, +j: U32, +v: U32, +d: U32, +i: U32, +f: Tr2.Fits(two), +ed: {v == d : U32}, +e: {i == U32.add(U32.add(j, 0), d) : U32}, +h: Yes(Ls.Writes(Gr.U(two), U32.add(j, v)))) -> May(True{}, two, i):
  %Equal.sym(U32, i, U32.add(j, v), Equal.trans(U32, i, U32.add(U32.add(j, 0), d), U32.add(j, v), e, (%ed : {U32.add(U32.add(j, 0), _) == U32.add(j, v) : U32}; Gr.eq(Nil{}, [j, v], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{0}}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, {==})))) : May(True{}, two, _)
  Bz.loose.write(two, U32.add(j, v), f, h)

def start(+two: Nat, +j: U32, +h: Yes(Ls.Writes(Gr.U(two), j))) -> Yes(Ls.Writes(Gr.U(two), U32.add(j, 0))):
  %(Gr.eq(Nil{}, [j], Gr.G.v{0n}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{0}}, {==}) : {j == U32.add(j, 0) : U32}) : Yes(Ls.Writes(Gr.U(two), _))
  h

def pair.at(q: Nat, +two: Nat, +j: U32, +d: U32, +i: U32, +f: Tr2.Fits(two), +ed: {Gr.U(q) == d : U32}, +l: Yes(Nat.is_lt(q, 2n)), +e: {i == U32.add(U32.add(j, 0), d) : U32}, h: Mu.Two(Gr.U(two), j)) -> May(True{}, two, i):
  match q h:
    case 0n Tuple{a, _}:
      spot(two, j, 0, d, i, f, ed, e, start(two, j, a))
    case 1n Tuple{_, a}:
      spot(two, j, 1, d, i, f, ed, e, a)
    case 1n+(1n+p) _:
      K.lt.zero(May(True{}, two, i), p, l)

def quad.at(q: Nat, +two: Nat, +j: U32, +d: U32, +i: U32, +f: Tr2.Fits(two), +ed: {Gr.U(q) == d : U32}, +l: Yes(Nat.is_lt(q, 4n)), +e: {i == U32.add(U32.add(j, 0), d) : U32}, h: Mu.Gives(Gr.U(two), j, 2)) -> May(True{}, two, i):
  match q h:
    case 0n Tuple{Tuple{a, _}, _}:
      spot(two, j, 0, d, i, f, ed, e, start(two, j, a))
    case 1n Tuple{Tuple{_, a}, _}:
      spot(two, j, 1, d, i, f, ed, e, a)
    case 2n Tuple{_, Tuple{a, _}}:
      spot(two, j, 2, d, i, f, ed, e, a)
    case 3n Tuple{_, Tuple{_, a}}:
      spot(two, j, 3, d, i, f, ed, e, a)
    case 1n+(1n+(1n+(1n+p))) _:
      K.lt.zero(May(True{}, two, i), p, l)

# The words of the machine and the links
# --------------------------------------

def reg(+two: Nat, +j: Nat, +h: Yes(Nat.is_lt(j, 128n)), +g: Yes(Bool.not(C.Common(j)))) -> Yes(Fm.Word.may(True{}, two, j)):
  Bo.or.l(Nat.is_lt(j, Co.Rel(two)) && Bool.not(C.Common(j)), Nat.is_le(Co.Rel(two), j) && Fm.Link.free(Nat.sub(j, Co.Rel(two))),
    K.and.i(Nat.is_lt(j, Co.Rel(two)), Bool.not(C.Common(j)), K.lt.le.lt(j, 128n, Co.Rel(two), h, K.le.add(128n, Nat.mul(32n, two))), g))

def link(+two: Nat, +q: Nat, +h: Yes(Fm.Link.free(q))) -> Yes(Fm.Word.may(True{}, two, Nat.add(Co.Rel(two), q))):
  Bo.or.r(Nat.is_lt(Nat.add(Co.Rel(two), q), Co.Rel(two)) && Bool.not(C.Common(Nat.add(Co.Rel(two), q))), Nat.is_le(Co.Rel(two), Nat.add(Co.Rel(two), q)) && Fm.Link.free(Nat.sub(Nat.add(Co.Rel(two), q), Co.Rel(two))),
    K.and.i(Nat.is_le(Co.Rel(two), Nat.add(Co.Rel(two), q)), Fm.Link.free(Nat.sub(Nat.add(Co.Rel(two), q), Co.Rel(two))), K.le.add(Co.Rel(two), q),
      (%Equal.sym(Nat, Nat.sub(Nat.add(Co.Rel(two), q), Co.Rel(two)), q, K.sub.add(Co.Rel(two), q)) : Yes(Fm.Link.free(_)); h)))

# a link that the lane writes is one of the 128
def free.low(+d: Nat, +h: Yes(Fm.Link.free(d))) -> Yes(Nat.is_lt(d, 128n)):
  Bo.or.case(Nat.is_lt(d, 50n), (Nat.is_le(96n, d) && Nat.is_lt(d, 100n)) || Nat.is_eq(d, 123n), Yes(Nat.is_lt(d, 128n)), h,
    e => K.lt.le.lt(d, 50n, 128n, e, {==}),
    q => Bo.or.case(Nat.is_le(96n, d) && Nat.is_lt(d, 100n), Nat.is_eq(d, 123n), Yes(Nat.is_lt(d, 128n)), q,
      +g => K.lt.le.lt(d, 100n, 128n, K.and.r(Nat.is_le(96n, d), Nat.is_lt(d, 100n), g), {==}),
      e => (%Equal.sym(Nat, d, 123n, K.eq.nat(d, 123n, e)) : Yes(Nat.is_lt(_, 128n)); {==})))

# a word that the lane writes it may also read
def weak(+two: Nat, +j: Nat, +h: Yes(Fm.Word.may(True{}, two, j))) -> Yes(Fm.Word.may(False{}, two, j)):
  Bo.or.case(Nat.is_lt(j, Co.Rel(two)) && Bool.not(C.Common(j)), Nat.is_le(Co.Rel(two), j) && Fm.Link.free(Nat.sub(j, Co.Rel(two))), Yes(Nat.is_lt(j, Nat.add(Co.Rel(two), 128n))), h,
    a => K.lt.le.lt(j, Co.Rel(two), Nat.add(Co.Rel(two), 128n), K.and.l(Nat.is_lt(j, Co.Rel(two)), Bool.not(C.Common(j)), a), K.le.add(Co.Rel(two), 128n)),
    +a => (+e = {K.le.sub(Co.Rel(two), j, K.and.l(Nat.is_le(Co.Rel(two), j), Fm.Link.free(Nat.sub(j, Co.Rel(two))), a)) : {Nat.add(Co.Rel(two), Nat.sub(j, Co.Rel(two))) == j : Nat}};
      +l = {K.lt.le(Nat.sub(j, Co.Rel(two)), 128n, free.low(Nat.sub(j, Co.Rel(two)), K.and.r(Nat.is_le(Co.Rel(two), j), Fm.Link.free(Nat.sub(j, Co.Rel(two))), a))) : Yes(Nat.is_le(1n+Nat.sub(j, Co.Rel(two)), 128n))};
      %e : Yes(Nat.is_lt(_, Nat.add(Co.Rel(two), 128n)));
      K.le.lt(Nat.add(Co.Rel(two), Nat.sub(j, Co.Rel(two))), Nat.add(Co.Rel(two), 128n), Li.le([Co.Rel(two), Nat.sub(j, Co.Rel(two))], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{128n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{0n}, Li.E.k{128n}}, (l, Unit{}), {==}))))

# Each number of a range
# ----------------------

def Free(n: Nat, +lo: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(Fm.Link.free(Nat.add(lo, p)), Free(p, lo))

def free.or(+p: Nat, +lo: Nat, +j: Nat, o: Either<&2, &2, {j == p : Nat}, Yes(Nat.is_lt(j, p))>, +a: Yes(Fm.Link.free(Nat.add(lo, p))), go: @+g: Yes(Nat.is_lt(j, p)) -> Yes(Fm.Link.free(Nat.add(lo, j)))) -> Yes(Fm.Link.free(Nat.add(lo, j))):
  match o:
    case Inl{e}:
      %Equal.sym(Nat, j, p, e) : Yes(Fm.Link.free(Nat.add(lo, _)))
      a
    case Inr{+l}:
      go(l)

def free.at(n: Nat, +lo: Nat, +j: Nat, +h: Yes(Free(n, lo)), +l: Yes(Nat.is_lt(j, n))) -> Yes(Fm.Link.free(Nat.add(lo, j))):
  match n:
    case 0n:
      K.lt.zero(Yes(Fm.Link.free(Nat.add(lo, j))), j, l)
    case 1n+(+p):
      free.or(p, lo, j, Kl.nat.lt.or(j, p, l), K.and.l(Fm.Link.free(Nat.add(lo, p)), Free(p, lo), h), g => free.at(p, lo, j, K.and.r(Fm.Link.free(Nat.add(lo, p)), Free(p, lo), h), g))

# The places
# ----------

def link.room(+q: Nat, +two: Nat, +hi: Yes(Nat.is_le(1n+q, 128n))) -> Li.Le(Nat.add(Co.Rel(two), q), Nat.add(Nat.mul(64n, C.Size(two)), 64n)):
  Li.lin([q, two], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{128n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{1n}}}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{256n}, Li.Ex.mul{32n, Li.Ex.v{1n}}}}, Li.Ex.k{64n}}, {==}, (hi, {==}))

# the word q of the links
def link.nat(+two: Nat, +q: Nat, +d: U32, +i: U32, +f: Cs.Fits(two), +ed: {Gr.U(q) == d : U32}, +hi: Yes(Nat.is_lt(q, 128n)), +e: {i == U32.add(U32.add(Gr.U(Co.Rel(two)), 0), d) : U32}) -> {U32.to_nat(i) == Nat.add(Co.Rel(two), q) : Nat}:
  +n = {Nat.add(Co.Rel(two), q) : Nat}
  %Equal.sym(U32, i, Gr.U(n), Equal.trans(U32, i, U32.add(U32.add(Gr.U(Co.Rel(two)), 0), d), Gr.U(n), e, (%ed : {U32.add(U32.add(Gr.U(Co.Rel(two)), 0), _) == Gr.U(n) : U32}; Gr.eq([Co.Rel(two), q], Nil{}, Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{0}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, {==})))) : {U32.to_nat(_) == n : Nat}
  Pc.to.u(n, Ka.fits.less(n, Nat.add(Nat.mul(64n, C.Size(two)), 64n), f, link.room(q, two, K.lt.le(q, 128n, hi))))

def Row(+two: Nat, +w: Bool, +S: U32, +lo: U32, +n: U32) -> Type:
  @+d: U32 -> @+i: U32 -> @+l: Yes(U32.is_lt(U32.sub(d, lo), n)) -> @+e: {i == U32.add(S, d) : U32} -> May(w, two, i)

def links.at(+two: Nat, +q: Nat, +d: U32, +i: U32, +f: Cs.Fits(two), +ed: {Gr.U(q) == d : U32}, +h: Yes(Fm.Link.free(q)), +e: {i == U32.add(U32.add(Gr.U(Co.Rel(two)), 0), d) : U32}) -> May(True{}, two, i):
  %Equal.sym(Nat, U32.to_nat(i), Nat.add(Co.Rel(two), q), link.nat(two, q, d, i, f, ed, free.low(q, h), e)) : Yes(Fm.Word.may(True{}, two, _))
  link(two, q, h)

# q: where the word is in the zone
def links.of(+two: Nat, +lo: Nat, +n: U32, +q: Nat, +d: U32, +i: U32, +f: Cs.Fits(two), +a: Yes(Free(U32.to_nat(n), lo)), +eq: {Gr.U(q) == U32.sub(d, Gr.U(lo)) : U32}, +l: Yes(Nat.is_lt(q, U32.to_nat(n))), +e: {i == U32.add(U32.add(Gr.U(Co.Rel(two)), 0), d) : U32}) -> May(True{}, two, i):
  links.at(two, Nat.add(lo, q), d, i, f, Equal.trans(U32, Gr.U(Nat.add(lo, q)), U32.add(Gr.U(q), Gr.U(lo)), d, Gr.eq([lo, q], Nil{}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.n{Li.E.v{0n}}}, {==}),
    (%Equal.sym(U32, Gr.U(q), U32.sub(d, Gr.U(lo)), eq) : {U32.add(_, Gr.U(lo)) == d : U32}; Gr.back(d, Gr.U(lo)))), free.at(U32.to_nat(n), lo, q, a, l), e)

def links(+two: Nat, +lo: Nat, +n: U32, +f: Cs.Fits(two), +a: Yes(Free(U32.to_nat(n), lo))) -> Row(two, True{}, U32.add(Gr.U(Co.Rel(two)), 0), Gr.U(lo), n):
  +d => +i => +l => +e => links.of(two, lo, n, U32.to_nat(U32.sub(d, Gr.U(lo))), d, i, f, a, Cs.is.u(U32.sub(d, Gr.U(lo))), Q.lt.nat(U32.sub(d, Gr.U(lo)), n, l), e)

def links.look(+two: Nat, +f: Cs.Fits(two)) -> Row(two, False{}, U32.add(Gr.U(Co.Rel(two)), 0), 0, 128):
  +d => +i => +l => +e => (+hd = {Fz.less(d, 128, l) : Yes(Nat.is_lt(U32.to_nat(d), 128n))};
    %Equal.sym(Nat, U32.to_nat(i), Nat.add(Co.Rel(two), U32.to_nat(d)), link.nat(two, U32.to_nat(d), d, i, f, Cs.is.u(d), hd, e)) : Yes(Nat.is_lt(_, Nat.add(Co.Rel(two), 128n)));
    K.le.lt(Nat.add(Co.Rel(two), U32.to_nat(d)), Nat.add(Co.Rel(two), 128n), Li.le([Co.Rel(two), U32.to_nat(d)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{128n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{0n}, Li.E.k{128n}}, (K.lt.le(U32.to_nat(d), 128n, hd), Unit{}), {==})))

def regs.look(+two: Nat) -> Row(two, False{}, 0, 0, 128):
  +d => +i => +l => +e => (%Equal.sym(U32, i, d, Fz.at.reg(two, d, i, e)) : May(False{}, two, _);
    K.lt.le.lt(U32.to_nat(d), 128n, Nat.add(Co.Rel(two), 128n), Fz.less(d, 128, l), K.le.trans(128n, Co.Rel(two), Nat.add(Co.Rel(two), 128n), K.le.add(128n, Nat.mul(32n, two)), K.le.add(Co.Rel(two), 128n))))

def reg.zero(+two: Nat) -> Row(two, True{}, 0, 0, 1):
  +d => +i => +l => +e => (%Equal.sym(U32, i, d, Fz.at.reg(two, d, i, e)) : May(True{}, two, _); %Equal.sym(U32, d, 0, Q.eq.of(d, 0, Iz.of(1, 0, Iz.Ask.is{0}, d, {==}, l))) : May(True{}, two, _); reg(two, 0n, {==}, {==}))

def regs.at(+two: Nat, +q: Nat, +d: U32, +i: U32, +eq: {Gr.U(q) == U32.sub(d, 3) : U32}, +l: Yes(Nat.is_lt(q, 125n)), +e: {i == U32.add(0, d) : U32}) -> May(True{}, two, i):
  +ed = {Equal.trans(U32, Gr.U(3n+q), U32.add(Gr.U(q), 3), d, Gr.eq([q], Nil{}, Gr.G.n{Li.E.a{Li.E.k{3n}, Li.E.v{0n}}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{3}}, {==}), (%Equal.sym(U32, Gr.U(q), U32.sub(d, 3), eq) : {U32.add(_, 3) == d : U32}; Gr.back(d, 3))) : {Gr.U(3n+q) == d : U32}}
  %Equal.sym(U32, i, d, Fz.at.reg(two, d, i, e)) : May(True{}, two, _)
  %ed : May(True{}, two, _)
  %Equal.sym(Nat, U32.to_nat(Gr.U(3n+q)), 3n+q, Pc.to.u(3n+q, Ka.fits.less(3n+q, 128n, {==}, Li.le([q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{125n}}], Li.E.a{Li.E.k{3n}, Li.E.v{0n}}, Li.E.k{128n}, (K.lt.le(q, 125n, l), Unit{}), {==})))) : Yes(Fm.Word.may(True{}, two, _))
  reg(two, 3n+q, l, {==})

def regs(+two: Nat) -> Row(two, True{}, 0, 3, 125):
  +d => +i => +l => +e => regs.at(two, U32.to_nat(U32.sub(d, 3)), d, i, Cs.is.u(U32.sub(d, 3)), Q.lt.nat(U32.sub(d, 3), 125, l), e)
