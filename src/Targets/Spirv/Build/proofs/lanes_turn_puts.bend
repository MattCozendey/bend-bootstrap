# The words of control that a turn of the first lane writes
# =========================================================
#
# Puts: each of them is one that the deal gives the first lane (Good of ../../Machine/proofs/first_zones.bend). What a turn reads is free: the first lane may read all words of its slice. So every gives the zones from Puts.
# own, pair, quad and frame: the zones of ../../Machine/proofs/turn_zones.bend are good.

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
import ./lanes_boots_zones.bend as Bz
import ./lanes_turn_reads.bend as Tr2

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vs() -> Data:
  List<&2, U32>

def Put(+two: Nat, +b: Bool, +k: Nat, t: T.Touch) -> Data:
  match t:
    case T.Touch{True{}, +c, +i}:
      Either<&2, &2, {U32.is_eq(c, 0) == False{} : Bool}, K.P2({c == 0 : U32}, Fz.Good(two, b, k, True{}, i))>
    case T.Touch{False{}, _, _}:
      Unit

def Puts(ts: T.Touches(), +two: Nat, +b: Bool, +k: Nat) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      K.P2(Put(two, b, k, t), Puts(rest, two, b, k))

def puts.both(xs: T.Touches(), +ys: T.Touches(), +two: Nat, +b: Bool, +k: Nat, h: Puts(xs, two, b, k), g: Puts(ys, two, b, k)) -> Puts(T.Both(xs, ys), two, b, k):
  match xs h:
    case Nil{} _:
      g
    case Con{+t, +rest} Tuple{a, more}:
      (a, puts.both(rest, ys, two, b, k, more, g))

# Words that the turn of the machine may write
# --------------------------------------------

def good(+two: Nat, +b: Bool, +k: Nat, +i: U32, +f: Tr2.Fits(two), +h: Yes(Ls.Writes(Gr.U(two), i))) -> Fz.Good(two, b, k, True{}, i):
  Fm.word(True{}, two, b, Fz.W(k), i, Bz.loose.write(two, i, f, h))

def loose.if(z: Bool, +two: Nat, +b: Bool, +k: Nat, +c: U32, +i: U32, +f: Tr2.Fits(two), +e: {U32.is_eq(c, 0) == z : Bool}, h: Yes(Bool.not(z) || Ls.Writes(Gr.U(two), i))) -> Put(two, b, k, T.Touch{True{}, c, i}):
  match z:
    case True{}:
      Inr{(Q.eq.of(c, 0, e), good(two, b, k, i, f, h))}
    case False{}:
      Inl{e}

def loose.one(t: T.Touch, +two: Nat, +b: Bool, +k: Nat, +f: Tr2.Fits(two), h: Yes(Ls.Touch.may(Gr.U(two), t))) -> Put(two, b, k, t):
  match t h:
    case T.Touch{True{}, +c, +i} h:
      loose.if(U32.is_eq(c, 0), two, b, k, c, i, f, {==}, h)
    case T.Touch{False{}, _, _} _:
      Unit{}

# LEMMA
def loose(ts: T.Touches(), +two: Nat, +b: Bool, +k: Nat, +f: Tr2.Fits(two), h: Yes(Ls.Touches.may(Gr.U(two), ts))) -> Puts(ts, two, b, k):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      +h0 = h
      (loose.one(t, two, b, k, f, K.and.l(Ls.Touch.may(Gr.U(two), t), Ls.Touches.may(Gr.U(two), rest), h0)), loose(rest, two, b, k, f, K.and.r(Ls.Touch.may(Gr.U(two), t), Ls.Touches.may(Gr.U(two), rest), h0)))

# Zones
# -----

# S: where the zone starts
def Row(+two: Nat, +b: Bool, +k: Nat, +S: U32, +lo: U32, +n: U32) -> Type:
  @+d: U32 -> @+i: U32 -> @+l: Yes(U32.is_lt(U32.sub(d, lo), n)) -> @+e: {i == U32.add(S, d) : U32} -> Fz.Good(two, b, k, True{}, i)

def Ok(+two: Nat, +b: Bool, +k: Nat, +ss: Vs(), z: Km.Zone) -> Type:
  match z:
    case Km.Zone{True{}, +ks, +lo, +n}:
      Row(two, b, k, Kn.Sum(ks, ss), lo, n)
    case Km.Zone{False{}, _, _, _}:
      Unit

def Oks(+two: Nat, +b: Bool, +k: Nat, +ss: Vs(), zs: Km.Zones()) -> Type:
  match zs:
    case Nil{}:
      Unit
    case Con{z, rest}:
      Ok(two, b, k, ss, z) & Oks(two, b, k, ss, rest)

def placed(zs: Km.Zones(), +two: Nat, +b: Bool, +k: Nat, +ss: Vs(), +i: U32, oks: Oks(two, b, k, ss, zs), p: Km.Placed(zs, True{}, ss, i)) -> Fz.Good(two, b, k, True{}, i):
  match zs oks p:
    case Nil{} _ no:
      Empty.absurd(Fz.Good(two, b, k, True{}, i), no)
    case Con{Km.Zone{True{}, +ks, +lo, +n}, +rest} Tuple{f, _} Inl{Tuple{_, Tuple{+d, Tuple{+l, +e}}}}:
      f(d)(i)(l)(e)
    case Con{Km.Zone{False{}, +ks, +lo, +n}, +rest} Tuple{f, _} Inl{Tuple{no, _}}:
      K.ff(Fz.Good(two, b, k, True{}, i), no)
    case Con{Km.Zone{+w, +ks, +lo, +n}, +rest} Tuple{_, g} Inr{q}:
      placed(rest, two, b, k, ss, i, g, q)

# Each kind of zone
# -----------------

# the words 2 * fp + 0 to 83 are between the words of the machine and the links
def Frame(+two: Nat, +fp: U32) -> Data:
  Sigma<&2, &2, Nat, f => K.P2({fp == Gr.U(f) : U32}, K.P2(Yes(Nat.is_le(64n, f)), Yes(Nat.is_le(Nat.add(Nat.add(f, f), 84n), Co.Rel(two)))))>

def common(j: Nat, +h: Yes(Nat.is_le(128n, j))) -> Yes(Bool.not(C.Common(j))):
  %K.le.sub(128n, j, h) : Yes(Bool.not(C.Common(_)))
  {==}

def room(+j: Nat, +two: Nat, +hi: Yes(Nat.is_le(1n+j, Co.Rel(two)))) -> Li.Le(j, Nat.add(Nat.mul(64n, C.Size(two)), 64n)):
  Li.lin([j, two], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{1n}}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{256n}, Li.Ex.mul{32n, Li.Ex.v{1n}}}}, Li.Ex.k{64n}}, {==}, (hi, {==}))

# a word behind those of the machine and before the links
def near(+two: Nat, +b: Bool, +k: Nat, +j: Nat, +i: U32, +f: Cs.Fits(two), +e: {i == Gr.U(j) : U32}, +lo: Yes(Nat.is_le(128n, j)), +hi: Yes(Nat.is_le(1n+j, Co.Rel(two)))) -> Fz.Good(two, b, k, True{}, i):
  %Equal.sym(U32, i, Gr.U(j), e) : Fz.Good(two, b, k, True{}, _)
  Fm.word(True{}, two, b, Fz.W(k), Gr.U(j), (%Equal.sym(Nat, U32.to_nat(Gr.U(j)), j, Pc.to.u(j, Ka.fits.less(j, Nat.add(Nat.mul(64n, C.Size(two)), 64n), f,
      room(j, two, hi)))) : Yes(Fm.Word.may(True{}, two, _));
    Bo.or.l(Nat.is_lt(j, Co.Rel(two)) && Bool.not(C.Common(j)), Nat.is_le(Co.Rel(two), j) && Fm.Link.free(Nat.sub(j, Co.Rel(two))), K.and.i(Nat.is_lt(j, Co.Rel(two)), Bool.not(C.Common(j)), K.le.lt(j, Co.Rel(two), hi), common(j, lo)))))

def frame.at(+two: Nat, +b: Bool, +k: Nat, +S: U32, +f: Nat, +q: Nat, +d: U32, +i: U32, +ft: Cs.Fits(two), +es: {S == U32.add(U32.add(Gr.U(f), Gr.U(f)), 0) : U32}, +lo: Yes(Nat.is_le(64n, f)), +hi: Yes(Nat.is_le(Nat.add(Nat.add(f, f), 84n), Co.Rel(two))), +eq: {Gr.U(q) == d : U32}, +l: Yes(Nat.is_le(1n+q, 84n)), +e: {i == U32.add(S, d) : U32}) -> Fz.Good(two, b, k, True{}, i):
  near(two, b, k, Nat.add(Nat.add(f, f), q), i, ft, Equal.trans(U32, i, U32.add(S, d), Gr.U(Nat.add(Nat.add(f, f), q)), e, (%Equal.sym(U32, S, U32.add(U32.add(Gr.U(f), Gr.U(f)), 0), es) : {U32.add(_, d) == Gr.U(Nat.add(Nat.add(f, f), q)) : U32}; %eq : {U32.add(U32.add(U32.add(Gr.U(f), Gr.U(f)), 0), _) == Gr.U(Nat.add(Nat.add(f, f), q)) : U32};
      Gr.eq([f, q], Nil{}, Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{0}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.n{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{1n}}}, {==}))),
    Li.lin([f, q], [Li.Hy{2n, Li.Ex.k{64n}, Li.Ex.v{0n}}], Li.Ex.k{128n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, (lo, {==})),
    Li.le([f, q, Co.Rel(two)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{84n}}, Li.Two{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.k{84n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{1n}}}, Li.E.v{2n}, (l, (hi, Unit{})), {==}))

def twice(+fp: U32, +f: U32, +e: {fp == f : U32}) -> {U32.add(U32.add(fp, fp), 0) == U32.add(U32.add(f, f), 0) : U32}:
  Equal.cong(U32, U32, x => U32.add(U32.add(x, x), 0), fp, f, e)

def frame(+two: Nat, +b: Bool, +k: Nat, +fp: U32, +d: U32, +i: U32, +ft: Cs.Fits(two), +l: Yes(U32.is_lt(U32.sub(d, 0), 84)), +e: {i == U32.add(U32.add(U32.add(fp, fp), 0), d) : U32}, h: Frame(two, fp)) -> Fz.Good(two, b, k, True{}, i):
  match h:
    case Tuple{+f, Tuple{+ef, Tuple{+lo, +hi}}}:
      frame.at(two, b, k, U32.add(U32.add(fp, fp), 0), f, U32.to_nat(d), d, i, ft, twice(fp, Gr.U(f), ef), lo, hi, Cs.is.u(d), K.lt.le(U32.to_nat(d), 84n, Fz.less(d, 84, l)), e)

# the first words of the frames
def first.at(+two: Nat, +b: Bool, +k: Nat, +q: Nat, +d: U32, +i: U32, +ft: Cs.Fits(two), +one: Yes(Nat.is_le(1n, two)), +eq: {U32.add(Gr.U(q), 128) == d : U32}, +l: Yes(Nat.is_le(1n+q, 4n)), +e: {i == U32.add(U32.add(Gr.U(two), U32.add(Gr.U(two), 0)), d) : U32}) -> Fz.Good(two, b, k, True{}, i):
  +j = {Nat.add(Nat.add(two, two), Nat.add(q, 128n)) : Nat}
  near(two, b, k, j, i, ft, Equal.trans(U32, i, U32.add(U32.add(Gr.U(two), U32.add(Gr.U(two), 0)), d), Gr.U(j), e, (%eq : {U32.add(U32.add(Gr.U(two), U32.add(Gr.U(two), 0)), _) == Gr.U(j) : U32};
      Gr.eq([two, q], Nil{}, Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{0}}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.k{128}}}, Gr.G.n{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.k{128n}}}}, {==}))),
    Li.le([two, q], [], Li.E.k{128n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.k{128n}}}, Unit{}, {==}),
    Li.lin([two, q], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{4n}}, Li.Hy{30n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{128n}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, {==}, (l, (one, {==}))))

def first(+two: Nat, +b: Bool, +k: Nat, +d: U32, +i: U32, +ft: Cs.Fits(two), +one: Yes(Nat.is_le(1n, two)), +l: Yes(U32.is_lt(U32.sub(d, 128), 4)), +e: {i == U32.add(U32.add(Gr.U(two), U32.add(Gr.U(two), 0)), d) : U32}) -> Fz.Good(two, b, k, True{}, i):
  first.at(two, b, k, U32.to_nat(U32.sub(d, 128)), d, i, ft, one, (%Equal.sym(U32, Gr.U(U32.to_nat(U32.sub(d, 128))), U32.sub(d, 128), Cs.is.u(U32.sub(d, 128))) : {U32.add(_, 128) == d : U32}; Gr.back(d, 128)), K.lt.le(U32.to_nat(U32.sub(d, 128)), 4n, Q.lt.nat(U32.sub(d, 128), 4, l)), e)

# The place of a value: what the turn of the machine writes there
# ---------------------------------------------------------------

def spot(+two: Nat, +b: Bool, +k: Nat, +j: U32, +v: U32, +d: U32, +i: U32, +f: Tr2.Fits(two), +ed: {v == d : U32}, +e: {i == U32.add(U32.add(j, 0), d) : U32}, +h: Yes(Ls.Writes(Gr.U(two), U32.add(j, v)))) -> Fz.Good(two, b, k, True{}, i):
  %Equal.sym(U32, i, U32.add(j, v), Equal.trans(U32, i, U32.add(U32.add(j, 0), d), U32.add(j, v), e, (%ed : {U32.add(U32.add(j, 0), _) == U32.add(j, v) : U32}; Gr.eq(Nil{}, [j, v], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{0}}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, {==})))) : Fz.Good(two, b, k, True{}, _)
  good(two, b, k, U32.add(j, v), f, h)

def start(+two: Nat, +j: U32, +h: Yes(Ls.Writes(Gr.U(two), j))) -> Yes(Ls.Writes(Gr.U(two), U32.add(j, 0))):
  %(Gr.eq(Nil{}, [j], Gr.G.v{0n}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{0}}, {==}) : {j == U32.add(j, 0) : U32}) : Yes(Ls.Writes(Gr.U(two), _))
  h

def pair.at(q: Nat, +two: Nat, +b: Bool, +k: Nat, +j: U32, +d: U32, +i: U32, +f: Tr2.Fits(two), +ed: {Gr.U(q) == d : U32}, +l: Yes(Nat.is_lt(q, 2n)), +e: {i == U32.add(U32.add(j, 0), d) : U32}, h: Mu.Two(Gr.U(two), j)) -> Fz.Good(two, b, k, True{}, i):
  match q h:
    case 0n Tuple{a, _}:
      spot(two, b, k, j, 0, d, i, f, ed, e, start(two, j, a))
    case 1n Tuple{_, a}:
      spot(two, b, k, j, 1, d, i, f, ed, e, a)
    case 1n+(1n+p) _:
      K.lt.zero(Fz.Good(two, b, k, True{}, i), p, l)

def quad.at(q: Nat, +two: Nat, +b: Bool, +k: Nat, +j: U32, +d: U32, +i: U32, +f: Tr2.Fits(two), +ed: {Gr.U(q) == d : U32}, +l: Yes(Nat.is_lt(q, 4n)), +e: {i == U32.add(U32.add(j, 0), d) : U32}, h: Mu.Gives(Gr.U(two), j, 2)) -> Fz.Good(two, b, k, True{}, i):
  match q h:
    case 0n Tuple{Tuple{a, _}, _}:
      spot(two, b, k, j, 0, d, i, f, ed, e, start(two, j, a))
    case 1n Tuple{Tuple{_, a}, _}:
      spot(two, b, k, j, 1, d, i, f, ed, e, a)
    case 2n Tuple{_, Tuple{a, _}}:
      spot(two, b, k, j, 2, d, i, f, ed, e, a)
    case 3n Tuple{_, Tuple{_, a}}:
      spot(two, b, k, j, 3, d, i, f, ed, e, a)
    case 1n+(1n+(1n+(1n+p))) _:
      K.lt.zero(Fz.Good(two, b, k, True{}, i), p, l)

# The words of the lane itself
# ----------------------------

def up(+two: Nat, +b: Bool, +k: Nat, +ss: Vs(), +ks: Vs(), +lo: U32, +n: U32, +es: {Kn.Sum(ks, Fz.Syms(two)) == Kn.Sum(ks, ss) : U32}, f: Fz.Ok(two, b, k, Km.Zone{True{}, ks, lo, n})) -> Ok(two, b, k, ss, Tz.W(ks, lo, n)):
  +d => +i => +l => +e => f(True{})(d)(i)({==})(l)((%Equal.sym(U32, Kn.Sum(ks, Fz.Syms(two)), Kn.Sum(ks, ss), es) : {i == U32.add(_, d) : U32}; e))

# at: the symbols start as those of ../../Machine/proofs/first_zones.bend
def Same.sums(+two: Nat, +ss: Vs()) -> Data:
  K.P2({Kn.Sum([2], Fz.Syms(two)) == Kn.Sum([2], ss) : U32}, {Kn.Sum([8], Fz.Syms(two)) == Kn.Sum([8], ss) : U32})

def own.yes(+two: Nat, +k: Nat, +ss: Vs(), +e2: {Kn.Sum([2], Fz.Syms(two)) == Kn.Sum([2], ss) : U32}, +e8: {Kn.Sum([8], Fz.Syms(two)) == Kn.Sum([8], ss) : U32}, h: Fz.Oks(two, True{}, k, Fk.Zones(True{}, k))) -> Oks(two, True{}, k, ss, Tz.Own(True{})):
  match h:
    case Tuple{f0, Tuple{f1, Tuple{_, Tuple{f3, Tuple{_, Tuple{f5, Tuple{f6, Tuple{f7, Tuple{f8, Tuple{f9, Tuple{_, Tuple{f11, Tuple{f12, Tuple{f13, Tuple{f14, Tuple{f15, _}}}}}}}}}}}}}}}}:
      (up(two, True{}, k, ss, Nil{}, 0, 1, {==}, f0), (up(two, True{}, k, ss, Nil{}, 3, 125, {==}, f1), (up(two, True{}, k, ss, [8], 0, 1, e8, f3), (up(two, True{}, k, ss, [2], 0, 50, e2, f5), (up(two, True{}, k, ss, [2], 54, 28, e2, f6), (up(two, True{}, k, ss, [2], 84, 6, e2, f7), (up(two, True{}, k, ss, [2], 96, 11, e2, f8), (up(two, True{}, k, ss, [2], 119, 9, e2, f9), (up(two, True{}, k, ss, [2], 50, 1, e2, f11), (up(two, True{}, k, ss, [2], 52, 1, e2, f12), (up(two, True{}, k, ss, [2], 82, 1, e2, f13), (up(two, True{}, k, ss, [2], 107, 1, e2, f14), (up(two, True{}, k, ss, [2], 109, 5, e2, f15), Unit{})))))))))))))

def own.no(+two: Nat, +k: Nat, +ss: Vs(), +e2: {Kn.Sum([2], Fz.Syms(two)) == Kn.Sum([2], ss) : U32}, +e8: {Kn.Sum([8], Fz.Syms(two)) == Kn.Sum([8], ss) : U32}, h: Fz.Oks(two, False{}, k, Fk.Zones(False{}, k))) -> Oks(two, False{}, k, ss, Tz.Own(False{})):
  match h:
    case Tuple{f0, Tuple{f1, Tuple{_, Tuple{f3, Tuple{_, Tuple{f5, Tuple{f6, Tuple{f7, Tuple{f8, Tuple{f9, Tuple{_, Tuple{f11, Tuple{f12, Tuple{f13, Tuple{f14, Tuple{f15, _}}}}}}}}}}}}}}}}:
      (up(two, False{}, k, ss, Nil{}, 0, 1, {==}, f0), (up(two, False{}, k, ss, Nil{}, 3, 125, {==}, f1), (up(two, False{}, k, ss, [8], 0, 1, e8, f3), (up(two, False{}, k, ss, [2], 0, 50, e2, f5), (up(two, False{}, k, ss, [2], 54, 28, e2, f6), (up(two, False{}, k, ss, [2], 84, 6, e2, f7), (up(two, False{}, k, ss, [2], 96, 11, e2, f8), (up(two, False{}, k, ss, [2], 119, 9, e2, f9), (up(two, False{}, k, ss, [2], 51, 1, e2, f11), (up(two, False{}, k, ss, [2], 53, 1, e2, f12), (up(two, False{}, k, ss, [2], 83, 1, e2, f13), (up(two, False{}, k, ss, [2], 108, 1, e2, f14), (up(two, False{}, k, ss, [2], 114, 5, e2, f15), Unit{})))))))))))))

# LEMMA
def own(b: Bool, +two: Nat, +k: Nat, +ss: Vs(), +f: Cs.Fits(two), +h: Yes(Nat.is_lt(k, 7n)), +e: Same.sums(two, ss)) -> Oks(two, b, k, ss, Tz.Own(b)):
  match b e:
    case True{} Tuple{+e2, +e8}:
      own.yes(two, k, ss, e2, e8, Fz.oks(True{}, two, k, f, h))
    case False{} Tuple{+e2, +e8}:
      own.no(two, k, ss, e2, e8, Fz.oks(False{}, two, k, f, h))

# The zones of a turn
# -------------------

# where the value of an operation goes
type More is Data:
  More.none{}
  # two words in the frame of the lane
  More.here{}
  # two or four words in the other one
  More.there{}
  More.both{}

def More.zones(w: More) -> Km.Zones():
  match w:
    case More.none{}:
      Nil{}
    case More.here{}:
      [Tz.W([13], 0, 2)]
    case More.there{}:
      [Tz.W([14], 0, 2)]
    case More.both{}:
      [Tz.W([14], 0, 4)]

def More.may(w: More, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32) -> Data:
  match w:
    case More.none{}:
      Unit
    case More.here{}:
      Mu.Gives(Gr.U(two), Mu.Spot(fp, pd), 1)
    case More.there{}:
      Mu.Gives(Gr.U(two), Mu.Spot(alt, pe), 1)
    case More.both{}:
      Mu.Gives(Gr.U(two), Mu.Spot(alt, pe), 2)

def Numbers(+two: Nat, +k: Nat, +fp: U32, +alt: U32) -> Data:
  K.P2(Cs.Fits(two), K.P2(Tr2.Fits(two), K.P2(Yes(Nat.is_lt(k, 7n)), K.P2(Frame(two, fp), Frame(two, alt)))))

def big(+f: Nat, +lo: Yes(Nat.is_le(64n, f))) -> Li.Le(212n, Nat.add(Nat.add(f, f), 84n)):
  Li.lin([f], [Li.Hy{2n, Li.Ex.k{64n}, Li.Ex.v{0n}}], Li.Ex.k{212n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.k{84n}}, {==}, (lo, {==}))

def none.room(+f: Nat, +h: Yes(Nat.is_le(Nat.add(Nat.add(f, f), 84n), 128n)), +lo: Yes(Nat.is_le(64n, f))) -> {False{} == True{} : Bool}:
  K.le.trans(212n, Nat.add(Nat.add(f, f), 84n), 128n, big(f, lo), h)

def one.of(two: Nat, +f: Nat, h: Yes(Nat.is_le(Nat.add(Nat.add(f, f), 84n), Co.Rel(two))), +lo: Yes(Nat.is_le(64n, f))) -> Yes(Nat.is_le(1n, two)):
  match two h:
    case 0n h:
      none.room(f, h, lo)
    case 1n+(+p) _:
      K.le.add(1n, p)

def one(+two: Nat, +fp: U32, h: Frame(two, fp)) -> Yes(Nat.is_le(1n, two)):
  match h:
    case Tuple{+f, Tuple{_, Tuple{+lo, +hi}}}:
      one.of(two, f, hi, lo)

def base(+two: Nat, +b: Bool, +k: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +w: U32, +x: U32, h: Numbers(two, k, fp, alt)) -> Oks(two, b, k, St.Syms(two, fp, alt, pd, pe, w, x), Fk.Cat(Tz.Frames(), Tz.Own(b))):
  match h:
    case Tuple{+f, Tuple{_, Tuple{+hk, Tuple{+a, +c}}}}:
      (+d => +i => +l => +e => frame(two, b, k, fp, d, i, f, l, e, a), (+d => +i => +l => +e => frame(two, b, k, alt, d, i, f, l, e, c), (+d => +i => +l => +e => first(two, b, k, d, i, f, one(two, fp, a), l, e), own(b, two, k, St.Syms(two, fp, alt, pd, pe, w, x), f, hk, ({==}, {==})))))

def small(+two: Nat, +k: Nat, +fp: U32, +alt: U32, h: Numbers(two, k, fp, alt)) -> Tr2.Fits(two):
  match h:
    case Tuple{_, Tuple{f, _}}:
      f

# LEMMA
def oks(w: More, +two: Nat, +b: Bool, +k: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +w0: U32, +x: U32, +h: Numbers(two, k, fp, alt), +g: More.may(w, two, fp, alt, pd, pe)) -> Oks(two, b, k, St.Syms(two, fp, alt, pd, pe, w0, x), Tz.Zones(b, More.zones(w))):
  match w g:
    case More.none{} _:
      base(two, b, k, fp, alt, pd, pe, w0, x, h)
    case More.here{} Tuple{+g, _}:
      (+d => +i => +l => +e => pair.at(U32.to_nat(d), two, b, k, Mu.Spot(fp, pd), d, i, small(two, k, fp, alt, h), Cs.is.u(d), Fz.less(d, 2, l), e, g), base(two, b, k, fp, alt, pd, pe, w0, x, h))
    case More.there{} Tuple{+g, _}:
      (+d => +i => +l => +e => pair.at(U32.to_nat(d), two, b, k, Mu.Spot(alt, pe), d, i, small(two, k, fp, alt, h), Cs.is.u(d), Fz.less(d, 2, l), e, g), base(two, b, k, fp, alt, pd, pe, w0, x, h))
    case More.both{} +g:
      (+d => +i => +l => +e => quad.at(U32.to_nat(d), two, b, k, Mu.Spot(alt, pe), d, i, small(two, k, fp, alt, h), Cs.is.u(d), Fz.less(d, 4, l), e, g), base(two, b, k, fp, alt, pd, pe, w0, x, h))

def in.zone(+w: More, +c: U32, +i: U32, +two: Nat, +b: Bool, +k: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +w0: U32, +x: U32, +h: Numbers(two, k, fp, alt), +g: More.may(w, two, fp, alt, pd, pe), a: Kc.Touch.fair(Tz.Zones(b, More.zones(w)), St.Syms(two, fp, alt, pd, pe, w0, x), T.Touch{True{}, c, i})) -> Put(two, b, k, T.Touch{True{}, c, i}):
  match a:
    case Inl{q}:
      Inl{q}
    case Inr{Tuple{e, p}}:
      Inr{(e, placed(Tz.Zones(b, More.zones(w)), two, b, k, St.Syms(two, fp, alt, pd, pe, w0, x), i, oks(w, two, b, k, fp, alt, pd, pe, w0, x, h, g), p))}

# LEMMA
def zones(ts: T.Touches(), +w: More, +two: Nat, +b: Bool, +k: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +w0: U32, +x: U32, +h: Numbers(two, k, fp, alt), +g: More.may(w, two, fp, alt, pd, pe), a: Kc.All(ts, Tz.Zones(b, More.zones(w)), St.Syms(two, fp, alt, pd, pe, w0, x))) -> Puts(ts, two, b, k):
  match ts a:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{True{}, +c, +i}, +rest} Tuple{p, more}:
      (in.zone(w, c, i, two, b, k, fp, alt, pd, pe, w0, x, h, g, p), zones(rest, w, two, b, k, fp, alt, pd, pe, w0, x, h, g, more))
    case Con{T.Touch{False{}, +c, +i}, +rest} Tuple{_, more}:
      (Unit{}, zones(rest, w, two, b, k, fp, alt, pd, pe, w0, x, h, g, more))

# nothing is written
def none(ts: T.Touches(), +two: Nat, +b: Bool, +k: Nat, a: Kc.All(ts, Nil{}, Nil{})) -> Puts(ts, two, b, k):
  match ts a:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{True{}, +c, +i}, +rest} Tuple{Inl{q}, more}:
      (Inl{q}, none(rest, two, b, k, more))
    case Con{T.Touch{True{}, +c, +i}, +rest} Tuple{Inr{Tuple{_, no}}, _}:
      Empty.absurd(Puts(Con{T.Touch{True{}, c, i}, rest}, two, b, k), no)
    case Con{T.Touch{False{}, +c, +i}, +rest} Tuple{_, more}:
      (Unit{}, none(rest, two, b, k, more))

# The zones of the deal
# ---------------------

def read.in(m: Maybe<&2, U32>, +i: U32, +n: Nat, +e: {m == Some{Gr.U(n)} : Maybe<&2, U32>}, +f: {U32.to_nat(Gr.U(n)) == n : Nat}, h: Yes(Th.Before(m, i))) -> Yes(Nat.is_lt(U32.to_nat(i), n)):
  %f : Yes(Nat.is_lt(U32.to_nat(i), _))
  Bz.less(m, i, Gr.U(n), e, h)

def every.if(z: Bool, +c: U32, +i: U32, +two: Nat, +b: Bool, +k: Nat, +z3: Tr.Tree<U32>, +e0: {Tr.Tree.get(U32, z3, 0) == Some{Gr.U(Nat.add(Co.Rel(two), 128n))} : Maybe<&2, U32>}, +f: {U32.to_nat(Gr.U(Nat.add(Co.Rel(two), 128n))) == Nat.add(Co.Rel(two), 128n) : Nat}, +e: {U32.is_eq(c, 0) == z : Bool}, a: Yes(Th.There(T.Touch{False{}, c, i}, z3))) -> Fz.Zoned(two, b, k, T.Touch{False{}, c, i}):
  match z:
    case False{}:
      Inl{e}
    case True{}:
      +ec = Q.eq.of(c, 0, e)
      Inr{(ec, Fm.word(False{}, two, b, Fz.W(k), i, read.in(Tr.Tree.get(U32, z3, 0), i, Nat.add(Co.Rel(two), 128n), e0, f, (%ec : Yes(Th.Before(Tr.Tree.get(U32, z3, _), i)); a))))}

# LEMMA
def every(ts: T.Touches(), +two: Nat, +b: Bool, +k: Nat, +z: Tr.Tree<U32>, +e0: {Tr.Tree.get(U32, z, 0) == Some{Gr.U(Nat.add(Co.Rel(two), 128n))} : Maybe<&2, U32>}, +f: {U32.to_nat(Gr.U(Nat.add(Co.Rel(two), 128n))) == Nat.add(Co.Rel(two), 128n) : Nat}, a: Th.All.there(ts, z), h: Puts(ts, two, b, k)) -> Fz.Every(ts, two, b, k):
  match ts a h:
    case Nil{} _ _:
      Unit{}
    case Con{T.Touch{True{}, +c, +i}, +rest} Tuple{_, more} Tuple{p, q}:
      (p, every(rest, two, b, k, z, e0, f, more, q))
    case Con{T.Touch{False{}, +c, +i}, +rest} Tuple{p, more} Tuple{_, q}:
      (every.if(U32.is_eq(c, 0), c, i, two, b, k, z, e0, f, {==}, p), every(rest, two, b, k, z, e0, f, more, q))
