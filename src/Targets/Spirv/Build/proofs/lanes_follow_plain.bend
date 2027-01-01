# The model makes a plain turn where the lane does
# ================================================
#
# For Turn.law of ./lanes_follow_way.bend. The lane made a turn of Ma.Turn, so it was at no mark, or no cell is half moved (N.Turn.may). LEMMA no.mark: then the model makes no step with the cells, when the round has no flag.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../shared/proofs/word.bend as Wp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/mark.bend as Mk
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_walk_more.bend as Wm
import ./lanes_walk_reads.bend as Wr
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_host.bend as Lh
import ./lanes_inside_phase.bend as Ip
import ./lanes_follow_far.bend as Ff
import ./lanes_follow_blind.bend as Fb

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Nle(+a: Nat, +b: Nat) -> Data:
  Yes(Nat.is_le(a, b))

# A word of the links
# -------------------

def At(+two: Nat, +i: U32) -> U32:
  U32.add(Gr.U(Sl.Slice.links(two)), i)

# c words are from there to the end of the slice
def end(+two: Nat, +i: U32, +c: U32, +e: {U32.add(i, c) == 128 : U32}) -> {U32.add(At(two, i), c) == Gr.U(Sl.Slice.size(two)) : U32}:
  +l = {Gr.U(Sl.Slice.links(two)) : U32}
  Equal.trans(U32, U32.add(At(two, i), c), U32.add(l, 128), Gr.U(Sl.Slice.size(two)), (%e : {U32.add(U32.add(l, i), c) == U32.add(l, _) : U32}; Gr.assoc(l, i, c)),
    Equal.trans(U32, U32.add(l, 128), U32.add(128, l), Gr.U(Sl.Slice.size(two)), Gr.comm(l, 128), Equal.sym(U32, Gr.U(Sl.Slice.size(two)), U32.add(128, l), Gr.nat(128n, Sl.Slice.links(two)))))

def at.is(+two: Nat, +i: U32, +c: U32, +e: {U32.add(i, c) == 128 : U32}) -> {At(two, i) == U32.sub(Gr.U(Sl.Slice.size(two)), c) : U32}:
  (%end(two, i, c, e) : {At(two, i) == U32.sub(_, c) : U32}; Equal.sym(U32, U32.sub(U32.add(At(two, i), c), c), At(two, i), Gr.forth(At(two, i), c)))

def below(+p: Nat, +a: Nat, +s: Nat, +e: {Nat.add(1n+p, a) == s : Nat}) -> Yes(Nat.is_lt(a, s)):
  K.le.lt(a, s, (%e : Nle(1n+a, _); K.le.right(p, a)))

# with the size s of the slice, more than 127
def Fits(+s: U32, +j: U32) -> Data:
  K.P2(Yes(U32.is_le(64, j)), Yes(U32.is_lt(j, s)))

def fits(+s: U32, +c: U32, +p: Nat, +ec: {U32.to_nat(c) == 1n+p : Nat}, +m: Nle(Nat.add(U32.to_nat(c), 64n), 128n), +l: Yes(U32.is_lt(127, s))) -> Fits(s, U32.sub(s, c)):
  +ls = {K.lt.le(127n, U32.to_nat(s), Q.lt.nat(127, s, l)) : Nle(128n, U32.to_nat(s))}
  +lm = {K.le.trans(Nat.add(U32.to_nat(c), 64n), 128n, U32.to_nat(s), m, ls) : Nle(Nat.add(U32.to_nat(c), 64n), U32.to_nat(s))}
  +lc = {K.le.trans(U32.to_nat(c), Nat.add(U32.to_nat(c), 64n), U32.to_nat(s), K.le.add(U32.to_nat(c), 64n), lm) : Nle(U32.to_nat(c), U32.to_nat(s))}
  +es = {Wp.u32.sub.to_nat(s, c, Lh.le.of.nat(c, s, lc)) : {U32.to_nat(U32.sub(s, c)) == Nat.sub(U32.to_nat(s), U32.to_nat(c)) : Nat}}
  (Lh.le.of.nat(64, U32.sub(s, c), (%Equal.sym(Nat, U32.to_nat(U32.sub(s, c)), Nat.sub(U32.to_nat(s), U32.to_nat(c)), es) : Nle(64n, _); Wr.down(U32.to_nat(c), 64n, U32.to_nat(s), lm))),
    Lh.lt.of.nat(U32.sub(s, c), s, (%Equal.sym(Nat, U32.to_nat(U32.sub(s, c)), Nat.sub(U32.to_nat(s), U32.to_nat(c)), es) : Yes(Nat.is_lt(_, U32.to_nat(s))); below(p, Nat.sub(U32.to_nat(s), U32.to_nat(c)), U32.to_nat(s), (%ec : {Nat.add(_, Nat.sub(U32.to_nat(s), U32.to_nat(c))) == U32.to_nat(s) : Nat}; K.le.sub(U32.to_nat(c), U32.to_nat(s), lc))))))

def big.size(+m: Mm.Buffers, +s: U32, b: Lo.Big(m), +e: {W.Size(m, 0) == Some{s} : Mu()}) -> Yes(U32.is_lt(127, s)):
  (+n, b1) = b
  (en, l) = b1
  (%K.some.inj(U32, n, s, Equal.trans(Mu(), Some{n}, W.Size(m, 0), Some{s}, Equal.sym(Mu(), W.Size(m, 0), Some{n}, en), e)) : Yes(U32.is_lt(127, _)); l)

def small(+v: Mm.Buffers, +j: U32, h: W.In(v, 0, j)) -> Yes(U32.is_lt(j, 1073741824)):
  (+n, h1) = h
  (_, l) = h1
  K.and.l(U32.is_lt(j, 1073741824), U32.is_lt(j, n), l)

def link.at(+two: Nat, +a: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +j: U32, +x: U32, ws: L.Words(two, a, waits, m, v), +e: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, f: Fits(Gr.U(Sl.Slice.size(two)), j), +h: {Me.Read(v, 0, j) == Some{x} : Mu()}) -> {Me.Read(m, 0, j) == Some{x} : Mu()}:
  (g, l) = f
  Equal.trans(Mu(), Me.Read(m, 0, j), Me.Read(v, 0, j), Some{x}, L.word.is(two, a, waits, m, v, j, ws, e, (Gr.U(Sl.Slice.size(two)), (e, K.and.i(U32.is_lt(j, 1073741824), U32.is_lt(j, Gr.U(Sl.Slice.size(two))), small(v, j, Ip.in.read(v, j, x, h)), l))), Ff.far(j, a, waits, g)), h)

# LEMMA
def link(+two: Nat, +a: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +i: U32, +c: U32, +p: Nat, +x: U32, +e: {U32.add(i, c) == 128 : U32}, +ec: {U32.to_nat(c) == 1n+p : Nat}, +le: Nle(Nat.add(U32.to_nat(c), 64n), 128n), ws: L.Words(two, a, waits, m, v), +es: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, b: Lo.Big(m), h: S.Link.is(v, two, i, x)) ->
  {Mk.Link(m, two, i) == Some{x} : Mu()}:
  link.at(two, a, waits, m, v, At(two, i), x, ws, es, (%Equal.sym(U32, At(two, i), U32.sub(Gr.U(Sl.Slice.size(two)), c), at.is(two, i, c, e)) : Fits(Gr.U(Sl.Slice.size(two)), _); fits(Gr.U(Sl.Slice.size(two)), c, p, ec, le, big.size(m, Gr.U(Sl.Slice.size(two)), b, es))), h)

# No cell is half moved
# ---------------------

# LEMMA
def whole(+two: Nat, +a: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +ws: L.Words(two, a, waits, m, v), +es: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +b: Lo.Big(m), h: N.Scan.none(v, two)) -> Yes(Mk.Whole(m, two)):
  (+h1, +h2) = h
  %Equal.sym(Mu(), Mk.Link(m, two, 96), Some{0}, link(two, a, waits, m, v, 96, 32, 31n, 0, {==}, {==}, {==}, ws, es, b, h1)) : Yes(Mk.Nought(_) && Mk.Nought(Mk.Link(m, two, 97)))
  %Equal.sym(Mu(), Mk.Link(m, two, 97), Some{0}, link(two, a, waits, m, v, 97, 31, 30n, 0, {==}, {==}, {==}, ws, es, b, h2)) : Yes(Mk.Nought(Some{0}) && Mk.Nought(_))
  {==}

# The place
# ---------

def code.same(+m: Mm.Buffers, +v: Mm.Buffers, +i: U32, e: {Mm.Buffers.at(m, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}) -> {Me.Read(m, 3, i) == Me.Read(v, 3, i) : Mu()}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), x => Maybe.bind(&2, Mm.Buffer, U32, x, c => Me.Read.of(c, i)), Mm.Buffers.at(m, 3), Mm.Buffers.at(v, 3), e)

def bare(+us: Tr.Vs(), +m: Mm.Buffers, +v: Mm.Buffers, +e: {Mm.Buffers.at(m, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}, h: N.Unmarked(us, v)) -> Off(Mk.Vars.mark(us, m)):
  (+pc, h1) = h
  (+k, h2) = h1
  (a, h3) = h2
  (b, c) = h3
  %Equal.sym(Mu(), Me.At(U32, us, Ma.Pc(), 0), Some{pc}, a) : Off(Mk.At.of(m, _))
  Mk.other(m, pc, k, U32.and(k, 255), Equal.trans(Mu(), Me.Read(m, 3, pc), Me.Read(v, 3, pc), Some{k}, code.same(m, v, pc, e), b), {==}, (%Equal.sym(Bool, U32.is_eq(U32.and(k, 255), 189), False{}, c) : Yes(Bool.not(_)); {==}))

def unmarked.move(+vs: Tr.Vs(), +us: Tr.Vs(), +v: Mm.Buffers, +q: {Ts.Only(vs, Ts.Kept()) == Ts.Only(us, Ts.Kept()) : Tr.Vs()}, h: N.Unmarked(vs, v)) -> N.Unmarked(us, v):
  (+pc, h1) = h
  (+k, h2) = h1
  (a, h3) = h2
  (pc, (k, (Wm.same.at(vs, us, Ma.Pc(), pc, q, {==}, a), h3)))

# LEMMA
def may.move(+two: Nat, +vs: Tr.Vs(), +us: Tr.Vs(), +v: Mm.Buffers, +q: {Ts.Only(vs, Ts.Kept()) == Ts.Only(us, Ts.Kept()) : Tr.Vs()}, h: N.Turn.may(two, vs, v)) -> N.Turn.may(two, us, v):
  match h:
    case Inl{a}:
      Inl{unmarked.move(vs, us, v, q, a)}
    case Inr{b}:
      Inr{b}

def run.no.if(b: Bool) -> Off(Bool.pick(Bool, b, False{}, False{})):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def not.true(b: Bool, h: Yes(Bool.not(b))) -> Off(b):
  match b:
    case True{}:
      K.ff(Off(True{}), h)
    case False{}:
      {==}

def run.no(x: Mu()) -> Off(Mk.Run.mark(x, False{})):
  match x:
    case None{}:
      {==}
    case Some{+y}:
      run.no.if(U32.is_eq(y, 0))

def two.is(+two: Nat, +us: Tr.Vs(), +f: {U32.to_nat(Gr.U(two)) == two : Nat}, h: S.Vars.has(us, Ma.Two(), Gr.U(two))) -> {Mk.Two.of(us) == two : Nat}:
  %Equal.sym(Mu(), Me.At(U32, us, Ma.Two(), 0), Some{Gr.U(two)}, h) : {U32.to_nat(Maybe.default(&2, U32, _, 0)) == two : Nat}
  f

def mark.if(+two: Nat, +a: Bool, +waits: Bool, +us: Tr.Vs(), +m: Mm.Buffers, +v: Mm.Buffers, +r: Md.Rest, +ws: L.Words(two, a, waits, m, v), +es: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +b: Lo.Big(m), +e3: {Mm.Buffers.at(m, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}, +fl: Off(Mk.Flag(r)), +tw: {Mk.Two.of(us) == two : Nat}, h: N.Turn.may(two, us, v)) -> Off(Mk.Vars.mark(us, m) && Mk.Chosen(us, m, r)):
  match h:
    case Inl{x}:
      Mk.not.and(Mk.Vars.mark(us, m), Mk.Chosen(us, m, r), bare(us, m, v, e3, x))
    case Inr{y}:
      Mk.and.no(Mk.Vars.mark(us, m), Mk.Chosen(us, m, r), (%Equal.sym(Bool, Mk.Flag(r), False{}, fl) : Off(_ || Bool.not(Mk.Whole(m, Mk.Two.of(us)))); (%Equal.sym(Nat, Mk.Two.of(us), two, tw) : Off(Bool.not(Mk.Whole(m, _))); (%Equal.sym(Bool, Mk.Whole(m, two), True{}, whole(two, a, waits, m, v, ws, es, b, y)) : Off(Bool.not(_)); {==}))))

# LEMMA
def no.mark(+two: Nat, +a: Bool, +waits: Bool, +us: Tr.Vs(), +m: Mm.Buffers, +v: Mm.Buffers, +b: Nat, +r: Md.Rest, +ws: L.Words(two, a, waits, m, v), +es: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +bg: Lo.Big(m), +e3: {Mm.Buffers.at(m, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}, +fl: Off(Mk.Flag(r)), +tw: {Mk.Two.of(us) == two : Nat}, +h: N.Turn.may(two, us, v)) -> Off(Mk.Cfg.mark(Md.Cfg.on{us, m, b, r})):
  %Equal.sym(Bool, Mk.Vars.mark(us, m) && Mk.Chosen(us, m, r), False{}, mark.if(two, a, waits, us, m, v, r, ws, es, bg, e3, fl, tw, h)) : Off(Mk.Run.mark(Me.At(U32, us, 0, 0), _))
  run.no(Me.At(U32, us, 0, 0))

# What the rule says of the turn itself
# -------------------------------------

def sure.bare(+us: Tr.Vs(), +z: Mm.Buffers, +pc: U32, +ep: S.Vars.has(us, Ma.Pc(), pc), x: Mu(), +ex: {Me.Read(z, 3, pc) == x : Mu()}, h: Yes(Mk.Bare(x))) -> N.Unmarked(us, z):
  match x:
    case None{}:
      K.ff(N.Unmarked(us, z), h)
    case Some{+k}:
      (pc, (k, (ep, (ex, not.true(U32.is_eq(U32.and(k, 255), 189), h)))))

def nought(x: Mu(), h: Yes(Mk.Nought(x))) -> {x == Some{0} : Mu()}:
  match x:
    case None{}:
      K.ff({None{} == Some{0} : Mu()}, h)
    case Some{+y}:
      (%Q.eq.of(y, 0, h) : {Some{y} == Some{_} : Mu()}; {==})

def sure.if(b: Bool, +two: Nat, +us: Tr.Vs(), +z: Mm.Buffers, +pc: U32, +ep: S.Vars.has(us, Ma.Pc(), pc), +eb: {Mk.Bare(Me.Read(z, 3, pc)) == b : Bool}, +h: Yes(b || Mk.Whole(z, two))) -> N.Turn.may(two, us, z):
  match b:
    case True{}:
      Inl{sure.bare(us, z, pc, ep, Me.Read(z, 3, pc), {==}, eb)}
    case False{}:
      Inr{(nought(Mk.Link(z, two, 96), K.and.l(Mk.Nought(Mk.Link(z, two, 96)), Mk.Nought(Mk.Link(z, two, 97)), h)), nought(Mk.Link(z, two, 97), K.and.r(Mk.Nought(Mk.Link(z, two, 96)), Mk.Nought(Mk.Link(z, two, 97)), h)))}

def sure.at(x: Mu(), +two: Nat, +us: Tr.Vs(), +z: Mm.Buffers, +ex: {Me.At(U32, us, Ma.Pc(), 0) == x : Mu()}, h: Yes(Mk.Sure.of(z, two, x))) -> N.Turn.may(two, us, z):
  match x:
    case None{}:
      K.ff(N.Turn.may(two, us, z), h)
    case Some{+pc}:
      sure.if(Mk.Bare(Me.Read(z, 3, pc)), two, us, z, pc, ex, {==}, h)

# LEMMA
def may.of(+two: Nat, +us: Tr.Vs(), +z: Mm.Buffers, +tw: {Mk.Two.of(us) == two : Nat}, h: Yes(Mk.Sure.of(z, Mk.Two.of(us), Me.At(U32, us, Ma.Pc(), 0)))) -> N.Turn.may(two, us, z):
  sure.at(Me.At(U32, us, Ma.Pc(), 0), two, us, z, {==}, (%tw : Yes(Mk.Sure.of(z, _, Me.At(U32, us, Ma.Pc(), 0))); h))
