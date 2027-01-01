# A pass of a walk of the first lane stays in its part of the deal
# ================================================================
#
# LEMMA walked: what a pass touches of control at the stages 10, 11 and 12 is in the zones of the first lane (Every of ../../Machine/proofs/first_zones.bend), when the place of the walk is in the frames (Begun of ../../Machine/proofs/walks_begin.bend),
# and when the lane knows at the end of the pass how many of its entries it offers, or goes on with the walk. Here the buffers are those that all lanes see.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/control.bend as C
import ../../Machine/proofs/control_own.bend as Co
import ../../Machine/proofs/control_sites.bend as Cs
import ../../Machine/proofs/first_known.bend as Fk
import ../../Machine/proofs/first_may.bend as Fm
import ../../Machine/proofs/first_zones.bend as Fz
import ../../Machine/proofs/idle_known.bend as Ik
import ../../Machine/proofs/idle_loops.bend as Ip
import ../../Machine/proofs/idle_symbols.bend as Is
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_apart.bend as Ka
import ../../Machine/proofs/known_control.bend as Kc
import ../../Machine/proofs/known_mine.bend as Km
import ../../Machine/proofs/known_reads.bend as Rd
import ../../Machine/proofs/lane_union.bend as Lu
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/turn_state.bend as St
import ../../Machine/proofs/turn_walks.bend as Tw
import ../../Machine/proofs/turn_zones.bend as Tz
import ../../Machine/proofs/walks_begin.bend as Wb
import ../../Machine/proofs/width.bend as Wd
import ./lanes_turn_puts.bend as P
import ../../Machine/proofs/end_drops.bend as Ed
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc


def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Of(+c: Sh.Code, +vs: Vs(), +v: Mm.Buffers) -> T.Touches():
  T.Code.touches(c, 0, 0, 0, vs, v)

# the symbol 9 is the place of the walk
def Syms(+two: Nat, +ch: U32) -> Vs():
  St.Syms(two, ch, 0, 0, 0, 0, 0)

# From the zones to the deal
# --------------------------

def write.in(+zs: Km.Zones(), +ss: Vs(), +c: U32, +i: U32, +two: Nat, +b: Bool, +k: Nat, o: P.Oks(two, b, k, ss, zs), a: Kc.Touch.fair(zs, ss, T.Touch{True{}, c, i})) -> Fz.Zoned(two, b, k, T.Touch{True{}, c, i}):
  match a:
    case Inl{q}:
      Inl{q}
    case Inr{Tuple{e, p}}:
      Inr{(e, P.placed(zs, two, b, k, ss, i, o, p))}

# a word that may be read
def Look(+two: Nat, +b: Bool, +k: Nat, +ss: Vs(), z: Km.Zone) -> Type:
  match z:
    case Km.Zone{_, +ks, +lo, +n}:
      @+d: U32 -> @+i: U32 -> @+l: Yes(U32.is_lt(U32.sub(d, lo), n)) -> @+e: {i == U32.add(Kn.Sum(ks, ss), d) : U32} -> Fz.Good(two, b, k, False{}, i)

def Looks(+two: Nat, +b: Bool, +k: Nat, +ss: Vs(), zs: Km.Zones()) -> Type:
  match zs:
    case Nil{}:
      Unit
    case Con{z, rest}:
      Look(two, b, k, ss, z) & Looks(two, b, k, ss, rest)

def looked(zs: Km.Zones(), +two: Nat, +b: Bool, +k: Nat, +ss: Vs(), +i: U32, oks: Looks(two, b, k, ss, zs), p: Km.Placed(zs, False{}, ss, i)) -> Fz.Good(two, b, k, False{}, i):
  match zs oks p:
    case Nil{} _ no:
      Empty.absurd(Fz.Good(two, b, k, False{}, i), no)
    case Con{Km.Zone{_, +ks, +lo, +n}, +rest} Tuple{f, _} Inl{Tuple{_, Tuple{+d, Tuple{+l, +e}}}}:
      f(d)(i)(l)(e)
    case Con{Km.Zone{_, +ks, +lo, +n}, +rest} Tuple{_, g} Inr{q}:
      looked(rest, two, b, k, ss, i, g, q)

def read.in(+zs: Km.Zones(), +ss: Vs(), +c: U32, +i: U32, +two: Nat, +b: Bool, +k: Nat, o: Looks(two, b, k, ss, zs), a: Km.Touch.fair(zs, ss, T.Touch{False{}, c, i})) -> Fz.Zoned(two, b, k, T.Touch{False{}, c, i}):
  match a:
    case Inl{q}:
      Inl{q}
    case Inr{Tuple{e, p}}:
      Inr{(e, looked(zs, two, b, k, ss, i, o, p))}

# The place in the frames
# -----------------------

# how many of the next 8 words from m on are among the first w
def Cut(+w: Nat, +m: Nat, +c: Nat) -> Data:
  Either<&2, &2, {w == Nat.add(m, c) : Nat}, K.P2({c == 8n : Nat}, Yes(Nat.is_le(Nat.add(m, 8n), w)))>

def Cuts(+w: Nat, +m: Nat) -> Data:
  Sigma<&2, &2, Nat, c => K.P2(Yes(Nat.is_lt(c, 9n)), K.P2(Yes(Nat.is_le(Nat.add(m, c), w)), Cut(w, m, c)))>

def cut.by(b: Bool, +r: Nat, +w: Nat, +m: Nat, +e: {w == Nat.add(m, r) : Nat}, +q: {Nat.is_lt(r, 9n) == b : Bool}) -> Cuts(w, m):
  match b:
    case True{}:
      (r, (q, ((%Equal.sym(Nat, w, Nat.add(m, r), e) : Yes(Nat.is_le(Nat.add(m, r), _)); K.le.refl(Nat.add(m, r))), Inl{e})))
    case False{}:
      +l = {(%Equal.sym(Nat, w, Nat.add(m, r), e) : Yes(Nat.is_le(Nat.add(m, 8n), _)); Li.lin([m, r], [Li.Hy{1n, Li.Ex.k{9n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, (K.lt.not(r, 9n, q), {==}))) : Yes(Nat.is_le(Nat.add(m, 8n), w))}
      (8n, ({==}, (l, Inr{({==}, l)})))

def cut(+w: Nat, +m: Nat, +h: Yes(Nat.is_le(m, w))) -> Cuts(w, m):
  cut.by(Nat.is_lt(Nat.sub(w, m), 9n), Nat.sub(w, m), w, m, Equal.sym(Nat, Nat.add(m, Nat.sub(w, m)), w, K.le.sub(m, w, h)), {==})

def lt.add(m: Nat, +q: Nat, +c: Nat) -> {Nat.is_lt(Nat.add(m, q), Nat.add(m, c)) == Nat.is_lt(q, c) : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      lt.add(p, q, c)

def before(+w: Nat, +m: Nat, +c: Nat, +q: Nat, +l: Yes(Nat.is_lt(q, 8n)), h: Cut(w, m, c)) -> {Nat.is_lt(Nat.add(m, q), w) == Nat.is_lt(q, c) : Bool}:
  match h:
    case Inl{+e}:
      %Equal.sym(Nat, w, Nat.add(m, c), e) : {Nat.is_lt(Nat.add(m, q), _) == Nat.is_lt(q, c) : Bool}
      lt.add(m, q, c)
    case Inr{Tuple{+e, +f}}:
      %Equal.sym(Nat, c, 8n, e) : {Nat.is_lt(Nat.add(m, q), w) == Nat.is_lt(q, _) : Bool}
      Equal.trans(Bool, Nat.is_lt(Nat.add(m, q), w), True{}, Nat.is_lt(q, 8n), K.le.lt(Nat.add(m, q), w, Li.lin([m, q, w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{8n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (K.lt.le(q, 8n, l), (f, {==})))),
        Equal.sym(Bool, Nat.is_lt(q, 8n), True{}, l))

def Fit(+n: Nat) -> Data:
  Yes(N.fits(Nu.n32(), n))

def fit(+two: Nat, +j: Nat, +f: Cs.Fits(two), +h: Yes(Nat.is_le(1n+j, Co.Rel(two)))) -> Fit(j):
  Ka.fits.less(j, Nat.add(Nat.mul(64n, C.Size(two)), 64n), f, P.room(j, two, h))

def fit.near(+two: Nat, +q: Nat, +j: Nat, +f: Cs.Fits(two), +l: Yes(Nat.is_lt(q, 9n)), +h: Yes(Nat.is_le(j, Nat.add(two, two)))) -> Fit(Nat.add(j, q)):
  fit(two, Nat.add(j, q), f, Li.lin([two, q, j], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{9n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, {==}, (K.lt.le(q, 9n, l), (h, {==}))))

def add.none(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, add.none(p))

def fit.two(+two: Nat, +f: Cs.Fits(two)) -> Fit(Nat.add(two, two)):
  %add.none(Nat.add(two, two)) : Fit(_)
  fit.near(two, 0n, Nat.add(two, two), f, {==}, K.le.refl(Nat.add(two, two)))

# One rule of the walk
# --------------------

def bit(b: Bool) -> {Me.Bit(b) == U32.add(0, Fk.Bit(b)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Ruled(+two: Nat, +ch: U32, +q: U32, +c: U32) -> Data:
  {Me.Bin.eval(Sh.Bin.lt{}, U32.add(Kn.Sum([9], Syms(two, ch)), q), U32.add(Kn.Sum([5, 5], Syms(two, ch)), 0)) == Some{U32.add(0, Fk.Bit(U32.is_lt(q, c)))} : Mu()}

def nine(+q: Nat, +l: Yes(Nat.is_lt(q, 8n))) -> Yes(Nat.is_lt(q, 9n)):
  K.le.lt(q, 9n, K.le.trans(1n+q, 8n, 9n, K.lt.le(q, 8n, l), {==}))

def weak(+q: Nat, +n: Nat, +l: Yes(Nat.is_lt(q, n))) -> Yes(Nat.is_le(q, n)):
  Li.lin([q, n], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, (K.lt.le(q, n, l), {==}))

def less(+two: Nat, +m: Nat, +c: Nat, +q: Nat, +f: Cs.Fits(two), +l: Yes(Nat.is_lt(q, 8n)), +lc: Yes(Nat.is_lt(c, 9n)), +lm: Yes(Nat.is_le(m, Nat.add(two, two))), h: Cut(Nat.add(two, two), m, c)) -> {U32.is_lt(Gr.U(Nat.add(m, q)), Gr.U(Nat.add(two, two))) == U32.is_lt(Gr.U(q), Gr.U(c)) : Bool}:
  Equal.trans(Bool, U32.is_lt(Gr.U(Nat.add(m, q)), Gr.U(Nat.add(two, two))), Nat.is_lt(Nat.add(m, q), Nat.add(two, two)), U32.is_lt(Gr.U(q), Gr.U(c)),
    Wd.lt.word(Nat.add(m, q), Nat.add(two, two), fit.near(two, q, m, f, nine(q, l), lm), fit.two(two, f)),
    Equal.trans(Bool, Nat.is_lt(Nat.add(m, q), Nat.add(two, two)), Nat.is_lt(q, c), U32.is_lt(Gr.U(q), Gr.U(c)), before(Nat.add(two, two), m, c, q, l, h),
      Equal.sym(Bool, U32.is_lt(Gr.U(q), Gr.U(c)), Nat.is_lt(q, c), Wd.lt.word(q, c, N.fits.le(Nu.n32(), q, 8n, weak(q, 8n, l), {==}), N.fits.le(Nu.n32(), c, 9n, weak(c, 9n, lc), {==})))))

def ruled(+two: Nat, +m: Nat, +c: Nat, +q: Nat, +f: Cs.Fits(two), +l: Yes(Nat.is_lt(q, 8n)), +lc: Yes(Nat.is_lt(c, 9n)), +lm: Yes(Nat.is_le(m, Nat.add(two, two))), h: Cut(Nat.add(two, two), m, c)) -> Ruled(two, Gr.U(m), Gr.U(q), Gr.U(c)):
  %(Gr.eq([m, q], Nil{}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{0}}, Gr.G.n{Li.E.v{1n}}}, {==}) : {Gr.U(Nat.add(m, q)) == U32.add(U32.add(Gr.U(m), 0), Gr.U(q)) : U32}) : {Some{Me.Bit(U32.is_lt(_, U32.add(U32.add(Gr.U(two), U32.add(Gr.U(two), 0)), 0)))} == Some{U32.add(0, Fk.Bit(U32.is_lt(Gr.U(q), Gr.U(c))))} : Mu()}
  %(Gr.eq([two], Nil{}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{0}}}, Gr.G.k{0}}, {==}) : {Gr.U(Nat.add(two, two)) == U32.add(U32.add(Gr.U(two), U32.add(Gr.U(two), 0)), 0) : U32}) : {Some{Me.Bit(U32.is_lt(Gr.U(Nat.add(m, q)), _))} == Some{U32.add(0, Fk.Bit(U32.is_lt(Gr.U(q), Gr.U(c))))} : Mu()}
  %Equal.sym(Bool, U32.is_lt(Gr.U(Nat.add(m, q)), Gr.U(Nat.add(two, two))), U32.is_lt(Gr.U(q), Gr.U(c)), less(two, m, c, q, f, l, lc, lm, h)) : {Some{Me.Bit(_)} == Some{U32.add(0, Fk.Bit(U32.is_lt(Gr.U(q), Gr.U(c))))} : Mu()}
  Equal.cong(U32, Mu(), x => Some{x}, Me.Bit(U32.is_lt(Gr.U(q), Gr.U(c))), U32.add(0, Fk.Bit(U32.is_lt(Gr.U(q), Gr.U(c)))), bit(U32.is_lt(Gr.U(q), Gr.U(c))))

def rules(+two: Nat, +m: Nat, +c: Nat, +f: Cs.Fits(two), +lc: Yes(Nat.is_lt(c, 9n)), +lm: Yes(Nat.is_le(m, Nat.add(two, two))), +h: Cut(Nat.add(two, two), m, c)) -> Kn.Rules.hold(Tw.Back.rules(Gr.U(c)), Syms(two, Gr.U(m))):
  (ruled(two, m, c, 0n, f, {==}, lc, lm, h), (ruled(two, m, c, 1n, f, {==}, lc, lm, h), (ruled(two, m, c, 2n, f, {==}, lc, lm, h), (ruled(two, m, c, 3n, f, {==}, lc, lm, h), (ruled(two, m, c, 4n, f, {==}, lc, lm, h), (ruled(two, m, c, 5n, f, {==}, lc, lm, h), (ruled(two, m, c, 6n, f, {==}, lc, lm, h), (ruled(two, m, c, 7n, f, {==}, lc, lm, h), Unit{}))))))))

def Parked() -> Kn.Rule:
  Kn.Rule{8, [5], 64, [], 1, [5, 5], 128}

def parked(+two: Nat, +ch: U32) -> Kn.Rules.hold([Parked()], Syms(two, ch)):
  (St.double(U32.add(U32.add(Gr.U(two), 0), 64), U32.add(U32.add(Gr.U(two), U32.add(Gr.U(two), 0)), 128), Gr.eq([two], Nil{}, Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{0}}, Gr.G.k{64}}, Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{0}}, Gr.G.k{64}}}, Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{0}}}, Gr.G.k{128}}, {==})), Unit{})

def Parked.holds(+two: Nat, +ch: U32) -> Data:
  St.Gives(U32.add(U32.add(Gr.U(two), 0), 64), U32.add(0, 1), U32.add(U32.add(Gr.U(two), U32.add(Gr.U(two), 0)), 128))

def side(+more: List<&2, Kn.Rule>, +two: Nat, +ch: U32, +v: Mm.Buffers, +g: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Mu()}, +h: Kn.Rules.hold(more, Syms(two, ch))) -> Kn.Side.holds(Tz.Side(more, Nil{}), v, Syms(two, ch)):
  (Unit{}, (St.frames(two, ch, 0, 0, 0, 0, 0, more, h), St.words(two, ch, 0, 0, 0, 0, 0, v, g)))

# The zones
# ---------

def Back(+t: Bool, +c: Nat) -> Km.Zone:
  Km.Zone{t, [5, 5, 9], 128, Gr.U(c)}

def Own.zones(+b: Bool, +back: Bool, +c: Nat) -> Km.Zones():
  Bool.pick(Km.Zones(), back, Con{Back(True{}, c), Tz.Own(b)}, Tz.Own(b))

def Look.zones(+back: Bool, +c: Nat) -> Km.Zones():
  Bool.pick(Km.Zones(), back, Con{Back(False{}, c), Tw.Look()}, Tw.Look())

# the word of the frames, as a number
def place(+two: Nat, +m: Nat, +c: Nat, +d: U32, +i: U32, +l: Yes(U32.is_lt(U32.sub(d, 128), Gr.U(c))), +lc: Yes(Nat.is_lt(c, 9n)), +lm: Yes(Nat.is_le(Nat.add(m, c), Nat.add(two, two))), +e: {i == U32.add(Kn.Sum([5, 5, 9], Syms(two, Gr.U(m))), d) : U32}) ->
  Sigma<&2, &2, Nat, j => K.P2({i == Gr.U(j) : U32}, K.P2(Yes(Nat.is_le(128n, j)), Yes(Nat.is_le(1n+j, Co.Rel(two)))))>:
  +q = {U32.to_nat(U32.sub(d, 128)) : Nat}
  +lq = {(%Pc.to.u(c, N.fits.le(Nu.n32(), c, 9n, weak(c, 9n, lc), {==})) : Yes(Nat.is_lt(q, _)); Q.lt.nat(U32.sub(d, 128), Gr.U(c), l)) : Yes(Nat.is_lt(q, c))}
  +ed = {(%Equal.sym(U32, Gr.U(q), U32.sub(d, 128), Cs.is.u(U32.sub(d, 128))) : {U32.add(_, 128) == d : U32}; Gr.back(d, 128)) : {U32.add(Gr.U(q), 128) == d : U32}}
  (Nat.add(Nat.add(Nat.add(two, two), m), Nat.add(q, 128n)), (Equal.trans(U32, i, U32.add(Kn.Sum([5, 5, 9], Syms(two, Gr.U(m))), d), Gr.U(Nat.add(Nat.add(Nat.add(two, two), m), Nat.add(q, 128n))), e,
      (%ed : {U32.add(Kn.Sum([5, 5, 9], Syms(two, Gr.U(m))), _) == Gr.U(Nat.add(Nat.add(Nat.add(two, two), m), Nat.add(q, 128n))) : U32};
        Gr.eq([two, m, q], Nil{}, Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.k{0}}}}, Gr.G.a{Gr.G.n{Li.E.v{2n}}, Gr.G.k{128}}}, Gr.G.n{Li.E.a{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.k{128n}}}}, {==}))),
    (Li.le([two, m, q], [], Li.E.k{128n}, Li.E.a{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.k{128n}}}, Unit{}, {==}),
      Li.lin([two, m, q, c], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{128n}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, {==}, (K.lt.le(q, c, lq), (lm, {==}))))))

def At.place(+two: Nat, +i: U32) -> Data:
  Sigma<&2, &2, Nat, j => K.P2({i == Gr.U(j) : U32}, K.P2(Yes(Nat.is_le(128n, j)), Yes(Nat.is_le(1n+j, Co.Rel(two)))))>

def put.at(+two: Nat, +b: Bool, +k: Nat, +i: U32, +f: Cs.Fits(two), h: At.place(two, i)) -> Fz.Good(two, b, k, True{}, i):
  match h:
    case Tuple{+j, Tuple{+e, Tuple{+lo, +hi}}}:
      P.near(two, b, k, j, i, f, e, lo, hi)

def look.at(+two: Nat, +b: Bool, +k: Nat, +i: U32, +f: Cs.Fits(two), h: At.place(two, i)) -> Fz.Good(two, b, k, False{}, i):
  match h:
    case Tuple{+j, Tuple{+e, Tuple{+lo, +hi}}}:
      %Equal.sym(U32, i, Gr.U(j), e) : Fz.Good(two, b, k, False{}, _)
      Fm.word(False{}, two, b, Fz.W(k), Gr.U(j), (%Equal.sym(Nat, U32.to_nat(Gr.U(j)), j, Pc.to.u(j, fit(two, j, f, hi))) : Yes(Nat.is_lt(_, Nat.add(Co.Rel(two), 128n)));
        K.le.lt(j, Nat.add(Co.Rel(two), 128n), K.le.trans(1n+j, Co.Rel(two), Nat.add(Co.Rel(two), 128n), hi, K.le.add(Co.Rel(two), 128n)))))

def back.put(+two: Nat, +b: Bool, +k: Nat, +m: Nat, +c: Nat, +f: Cs.Fits(two), +lc: Yes(Nat.is_lt(c, 9n)), +lm: Yes(Nat.is_le(Nat.add(m, c), Nat.add(two, two)))) -> P.Ok(two, b, k, Syms(two, Gr.U(m)), Back(True{}, c)):
  +d => +i => +l => +e => put.at(two, b, k, i, f, place(two, m, c, d, i, l, lc, lm, e))

def back.look(+two: Nat, +b: Bool, +k: Nat, +m: Nat, +c: Nat, +f: Cs.Fits(two), +lc: Yes(Nat.is_lt(c, 9n)), +lm: Yes(Nat.is_le(Nat.add(m, c), Nat.add(two, two)))) -> Look(two, b, k, Syms(two, Gr.U(m)), Back(False{}, c)):
  +d => +i => +l => +e => look.at(two, b, k, i, f, place(two, m, c, d, i, l, lc, lm, e))

def own.oks(back: Bool, +b: Bool, +two: Nat, +k: Nat, +m: Nat, +c: Nat, +f: Cs.Fits(two), +h: Yes(Nat.is_lt(k, 7n)), +lc: Yes(Nat.is_lt(c, 9n)), +lm: Yes(Nat.is_le(Nat.add(m, c), Nat.add(two, two)))) -> P.Oks(two, b, k, Syms(two, Gr.U(m)), Own.zones(b, back, c)):
  match back:
    case True{}:
      (back.put(two, b, k, m, c, f, lc, lm), P.own(b, two, k, Syms(two, Gr.U(m)), f, h, ({==}, {==})))
    case False{}:
      P.own(b, two, k, Syms(two, Gr.U(m)), f, h, ({==}, {==}))

def look.own(+b: Bool, +two: Nat, +k: Nat, +m: Nat, +f: Cs.Fits(two)) -> Looks(two, b, k, Syms(two, Gr.U(m)), Tw.Look()):
  (+d => +i => +l => +e => Fz.regs.read(two, b, k)(False{})(d)(i)({==})(l)(e), (+d => +i => +l => +e => Fz.links.read(two, b, k, f)(False{})(d)(i)({==})(l)(e), Unit{}))

def look.oks(back: Bool, +b: Bool, +two: Nat, +k: Nat, +m: Nat, +c: Nat, +f: Cs.Fits(two), +lc: Yes(Nat.is_lt(c, 9n)), +lm: Yes(Nat.is_le(Nat.add(m, c), Nat.add(two, two)))) -> Looks(two, b, k, Syms(two, Gr.U(m)), Look.zones(back, c)):
  match back:
    case True{}:
      (back.look(two, b, k, m, c, f, lc, lm), look.own(b, two, k, m, f))
    case False{}:
      look.own(b, two, k, m, f)

def every(ts: T.Touches(), +w: Bool, +r: Bool, +two: Nat, +b: Bool, +k: Nat, +m: Nat, +c: Nat, +f: Cs.Fits(two), +h: Yes(Nat.is_lt(k, 7n)), +lc: Yes(Nat.is_lt(c, 9n)), +lm: Yes(Nat.is_le(Nat.add(m, c), Nat.add(two, two))), x: Kc.All(ts, Own.zones(b, w, c), Syms(two, Gr.U(m))), y: Rd.All(ts, Look.zones(r, c), Syms(two, Gr.U(m)))) -> Fz.Every(ts, two, b, k):
  match ts x y:
    case Nil{} _ _:
      Unit{}
    case Con{T.Touch{True{}, +q, +i}, +rest} Tuple{a, x1} Tuple{_, y1}:
      (write.in(Own.zones(b, w, c), Syms(two, Gr.U(m)), q, i, two, b, k, own.oks(w, b, two, k, m, c, f, h, lc, lm), a), every(rest, w, r, two, b, k, m, c, f, h, lc, lm, x1, y1))
    case Con{T.Touch{False{}, +q, +i}, +rest} Tuple{_, x1} Tuple{a, y1}:
      (read.in(Look.zones(r, c), Syms(two, Gr.U(m)), q, i, two, b, k, look.oks(r, b, two, k, m, c, f, lc, lm), a), every(rest, w, r, two, b, k, m, c, f, h, lc, lm, x1, y1))

# What the lane knows
# -------------------

def Own(+b: Bool, +two: Nat, +k: Nat, +vs: Vs()) -> Data:
  K.P2(St.Has(vs, G.On(), 1), K.P2(St.Has(vs, G.Base(), 0), K.P2(St.Has(vs, G.Me(), 0), K.P2(St.Has(vs, G.Bank(), Fk.Bit(b)), K.P2(St.Has(vs, G.Rel(), Is.Rel(two)), K.P2(St.Has(vs, Ma.Two(), Gr.U(two)), St.Has(vs, G.Vars(), Fz.W(k))))))))

def vars(+b: Bool, +two: Nat, +k: Nat, +ch: U32, +s: Kn.Fact, +cf: Kn.Fact, +xs: Vs(), +r: L.Room(xs), h: Own(b, two, k, xs), +hs: Ip.At(xs, Syms(two, ch), G.Stage(), s), +hc: Ip.At(xs, Syms(two, ch), G.CH(), cf)) -> Kn.Vars.hold(Tw.Vars(b, s, cf), xs, Syms(two, ch)):
  match h:
    case Tuple{+h0, Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, _}}}}}}:
      +ss = {Syms(two, ch) : Vs()}
      (Ip.num(xs, ss, G.On(), 1, h0), (Ip.num(xs, ss, G.Base(), 0, h1), (Ip.num(xs, ss, G.Me(), 0, h2), (Ip.num(xs, ss, G.Bank(), Fk.Bit(b), h3), (Ip.sym(xs, ss, G.Rel(), 2, Is.Rel(two), h4, {==}), (Ip.sym(xs, ss, Ma.Two(), 5, Gr.U(two), h5, {==}), (hs, (hc, (Ip.free(xs, ss, G.T(), r, {==}), (Ip.free(xs, ss, G.T2(), r, {==}), (Ip.free(xs, ss, G.J(), r, {==}), (Ip.free(xs, ss, G.U0(), r, {==}), (Ip.free(xs, ss, G.Ent(), r, {==}), (Ip.free(xs, ss, G.Fc(), r, {==}), (Ip.free(xs, ss, G.Ripe(), r, {==}), (Ip.free(xs, ss, G.Ready(), r, {==}), (Ip.free(xs, ss, G.Spec(), r, {==}), (Ip.free(xs, ss, G.Aged(), r, {==}), (Ip.free(xs, ss, G.Watch(), r, {==}), (Ip.free(xs, ss, G.Phase(), r, {==}), (Ip.free(xs, ss, G.Mode(), r, {==}), (Ip.free(xs, ss, G.KF(), r, {==}), (Ip.free(xs, ss, G.CL(), r, {==}), (Ip.free(xs, ss, G.KL(), r, {==}), (Ip.free(xs, ss, G.KH(), r, {==}), (Ip.free(xs, ss, G.Aside(), r, {==}), (Ip.free(xs, ss, G.Join(), r, {==}), (Ip.free(xs, ss, Ma.Run(), r, {==}), (Ip.free(xs, ss, Ma.Left(), r, {==}), (Ip.free(xs, ss, Ma.Sp(), r, {==}), (Ip.free(xs, ss, Ma.Fp(), r, {==}), (Ip.free(xs, ss, Ma.Alt(), r, {==}), (Ip.free(xs, ss, Ma.Acc(), r, {==}), (Ip.free(xs, ss, Ma.Pc(), r, {==}), (Ip.free(xs, ss, G.Late.var(), r, {==}), (Ip.free(xs, ss, G.Wish(), r, {==}), (Ip.free(xs, ss, G.Flat(), r, {==}), (Ip.free(xs, ss, G.Taken(), r, {==}), (Ip.free(xs, ss, G.Turns(), r, {==}), Unit{})))))))))))))))))))))))))))))))))))))))

def Near(+c: Sh.Code, +two: Nat, +b: Bool, +k: Nat, +vs: Vs(), +v: Mm.Buffers) -> Data:
  Fz.Every(Of(c, vs, v), two, b, k)

def Walk.side(+c: Nat) -> Kn.Side:
  Tz.Side(Con{Parked(), Tw.Back.rules(Gr.U(c))}, Nil{})

def Puts.back(+b: Bool, +c: Nat) -> Data:
  Tw.Fair(G.Park.pass(), Kn.Env{Tw.Vars(b, Fk.Num(11), Ik.Sym(9)), Nil{}}, Walk.side(c), Own.zones(b, True{}, c))

def Reads.out(+b: Bool, +c: Nat) -> Data:
  Tw.Reads.any(G.Park.pass(), Tw.Vars(b, Fk.Num(10), Ik.Sym(9)), Walk.side(c), Look.zones(True{}, c))

def Reads.at(+st: U32, +b: Bool, +c: Nat) -> Data:
  Tw.Reads(G.Park.pass(), Tw.Vars(b, Fk.Num(st), Ik.Sym(9)), Walk.side(c), Look.zones(True{}, c))

def puts.back(c: Nat, +b: Bool, +h: Yes(Nat.is_lt(c, 9n))) -> Puts.back(b, c):
  match c:
    case 0n:
      Tw.at.back0(b)
    case 1n:
      Tw.at.back1(b)
    case 2n:
      Tw.at.back2(b)
    case 3n:
      Tw.at.back3(b)
    case 4n:
      Tw.at.back4(b)
    case 5n:
      Tw.at.back5(b)
    case 6n:
      Tw.at.back6(b)
    case 7n:
      Tw.at.back7(b)
    case 8n:
      Tw.at.back8(b)
    case 1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+p)))))))):
      K.lt.zero(Puts.back(b, 9n+p), p, h)

def reads.back(c: Nat, +b: Bool, +h: Yes(Nat.is_lt(c, 9n))) -> Reads.at(11, b, c):
  match c:
    case 0n:
      Tw.read.back0(b)
    case 1n:
      Tw.read.back1(b)
    case 2n:
      Tw.read.back2(b)
    case 3n:
      Tw.read.back3(b)
    case 4n:
      Tw.read.back4(b)
    case 5n:
      Tw.read.back5(b)
    case 6n:
      Tw.read.back6(b)
    case 7n:
      Tw.read.back7(b)
    case 8n:
      Tw.read.back8(b)
    case 1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+p)))))))):
      K.lt.zero(Reads.at(11, b, 9n+p), p, h)

def reads.there(c: Nat, +b: Bool, +h: Yes(Nat.is_lt(c, 9n))) -> Reads.out(b, c):
  match c:
    case 0n:
      Tw.read.there0(b)
    case 1n:
      Tw.read.there1(b)
    case 2n:
      Tw.read.there2(b)
    case 3n:
      Tw.read.there3(b)
    case 4n:
      Tw.read.there4(b)
    case 5n:
      Tw.read.there5(b)
    case 6n:
      Tw.read.there6(b)
    case 7n:
      Tw.read.there7(b)
    case 8n:
      Tw.read.there8(b)
    case 1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+p)))))))):
      K.lt.zero(Reads.out(b, 9n+p), p, h)

def fars(+two: Nat, +ch: U32, +f: Cs.Fits(two)) -> Kn.Fars.hold(Fk.Fars(), Syms(two, ch)):
  Fz.fars(two, f)

def zero.le(+two: Nat) -> Yes(Nat.is_le(0n, Nat.add(two, two))):
  Li.le([two], [], Li.E.k{0n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Unit{}, {==})

def Done(+ws: Vs()) -> Data:
  Rd.Ends(True{}, G.Fc(), Tw.Few(), ws, Nil{})

def learn(+b: Bool, +two: Nat, +k: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +f: Cs.Fits(two), +h: Yes(Nat.is_lt(k, 7n)), +r: L.Room(vs), +o: Own(b, two, k, vs), +g: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Mu()}, +hs: St.Has(vs, G.Stage(), 12), +run: {Me.Code.run(G.Learn.pass(), 0, 0, 0, vs, v) == Some{Me.St{ws, u}} : Mst()}, +e: Done(ws)) -> Near(G.Learn.pass(), two, b, k, vs, v):
  +ss = {Syms(two, Gr.U(0n)) : Vs()}
  +hv = {vars(b, two, k, Gr.U(0n), Fk.Num(12), Tz.No(), vs, r, o, Ip.num(vs, ss, G.Stage(), 12, hs), Ip.free(vs, ss, G.CH(), r, {==})) : Kn.Vars.hold(Tw.Vars(b, Fk.Num(12), Tz.No()), vs, ss)}
  +sd = {side(Nil{}, two, Gr.U(0n), v, g, Unit{}) : Kn.Side.holds(Tz.Side(Nil{}, Nil{}), v, ss)}
  every(Of(G.Learn.pass(), vs, v), False{}, False{}, two, b, k, 0n, 0n, f, h, {==}, zero.le(two),
    Kc.code(G.Learn.pass(), Tw.Vars(b, Fk.Num(12), Tz.No()), Nil{}, Fk.Fars(), Tz.Side(Nil{}, Nil{}), Tz.Own(b), 0, 0, 0, vs, v, ss, Tw.at.twelve(b), hv, Unit{}, fars(two, Gr.U(0n), f), sd),
    Rd.code(G.Learn.pass(), True{}, G.Fc(), Tw.Few(), Tw.Vars(b, Fk.Num(12), Tz.No()), Nil{}, Fk.Fars(), Tz.Side(Nil{}, Nil{}), Tw.Look(), 0, 0, vs, v, ss, ws, u, Tw.read.ten(b), hv, Unit{}, fars(two, Gr.U(0n), f), sd, run, e))

# what the lane knows at the end of the pass, when the walk is not the one to the parked place
def Ends(out: Bool, +ws: Vs()) -> Data:
  match out:
    case True{}:
      Unit
    case False{}:
      Done(ws)

# the stage is 10 (out) or 11
def Way.stage(out: Bool) -> U32:
  match out:
    case True{}:
      10
    case False{}:
      11

def park.by(out: Bool, +b: Bool, +two: Nat, +k: Nat, +m: Nat, +c: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +f: Cs.Fits(two), +h: Yes(Nat.is_lt(k, 7n)), +lc: Yes(Nat.is_lt(c, 9n)), +lm: Yes(Nat.is_le(Nat.add(m, c), Nat.add(two, two))), +q: Cut(Nat.add(two, two), m, c), +r: L.Room(vs), +o: Own(b, two, k, vs),
  +g: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Mu()}, +hs: St.Has(vs, G.Stage(), Way.stage(out)), +hc: St.Has(vs, G.CH(), Gr.U(m)), +run: {Me.Code.run(G.Park.pass(), 0, 0, 0, vs, v) == Some{Me.St{ws, u}} : Mst()}, +e: Ends(out, ws)) -> Near(G.Park.pass(), two, b, k, vs, v):
  match out hs e:
    case True{} +hs _:
      +ss = {Syms(two, Gr.U(m)) : Vs()}
      +cs = {Ip.sym(vs, ss, G.CH(), 9, Gr.U(m), hc, {==}) : Ip.At(vs, ss, G.CH(), Ik.Sym(9))}
      +hm = {Li.le([m, c], [], Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Unit{}, {==}) : Yes(Nat.is_le(m, Nat.add(m, c)))}
      +rs = {rules(two, m, c, f, lc, K.le.trans(m, Nat.add(m, c), Nat.add(two, two), hm, lm), q) : Kn.Rules.hold(Tw.Back.rules(Gr.U(c)), ss)}
      +sd = {side(Con{Parked(), Tw.Back.rules(Gr.U(c))}, two, Gr.U(m), v, g, (K.p2.fst(Parked.holds(two, Gr.U(m)), Unit, parked(two, Gr.U(m))), rs)) : Kn.Side.holds(Walk.side(c), v, ss)}
      +hv = {vars(b, two, k, Gr.U(m), Fk.Num(10), Ik.Sym(9), vs, r, o, Ip.num(vs, ss, G.Stage(), 10, hs), cs) : Kn.Vars.hold(Tw.Vars(b, Fk.Num(10), Ik.Sym(9)), vs, ss)}
      +hw = {vars(b, two, k, Gr.U(m), Fk.Num(10), Tz.No(), vs, r, o, Ip.num(vs, ss, G.Stage(), 10, hs), Ip.free(vs, ss, G.CH(), r, {==})) : Kn.Vars.hold(Tw.Vars(b, Fk.Num(10), Tz.No()), vs, ss)}
      every(Of(G.Park.pass(), vs, v), False{}, True{}, two, b, k, m, c, f, h, lc, lm,
        Kc.code(G.Park.pass(), Tw.Vars(b, Fk.Num(10), Tz.No()), Nil{}, Fk.Fars(), Tz.Side(Nil{}, Nil{}), Tz.Own(b), 0, 0, 0, vs, v, ss, Tw.at.ten(b), hw, Unit{}, fars(two, Gr.U(m), f), side(Nil{}, two, Gr.U(m), v, g, Unit{})),
        Rd.code(G.Park.pass(), False{}, G.Fc(), Tw.Few(), Tw.Vars(b, Fk.Num(10), Ik.Sym(9)), Nil{}, Fk.Fars(), Walk.side(c), Look.zones(True{}, c), 0, 0, vs, v, ss, ws, u, reads.there(c, b, lc), hv, Unit{}, fars(two, Gr.U(m), f), sd, run, Inl{{==}}))
    case False{} +hs +e:
      +ss = {Syms(two, Gr.U(m)) : Vs()}
      +cs = {Ip.sym(vs, ss, G.CH(), 9, Gr.U(m), hc, {==}) : Ip.At(vs, ss, G.CH(), Ik.Sym(9))}
      +hm = {Li.le([m, c], [], Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Unit{}, {==}) : Yes(Nat.is_le(m, Nat.add(m, c)))}
      +rs = {rules(two, m, c, f, lc, K.le.trans(m, Nat.add(m, c), Nat.add(two, two), hm, lm), q) : Kn.Rules.hold(Tw.Back.rules(Gr.U(c)), ss)}
      +sd = {side(Con{Parked(), Tw.Back.rules(Gr.U(c))}, two, Gr.U(m), v, g, (K.p2.fst(Parked.holds(two, Gr.U(m)), Unit, parked(two, Gr.U(m))), rs)) : Kn.Side.holds(Walk.side(c), v, ss)}
      +hv = {vars(b, two, k, Gr.U(m), Fk.Num(11), Ik.Sym(9), vs, r, o, Ip.num(vs, ss, G.Stage(), 11, hs), cs) : Kn.Vars.hold(Tw.Vars(b, Fk.Num(11), Ik.Sym(9)), vs, ss)}
      every(Of(G.Park.pass(), vs, v), True{}, True{}, two, b, k, m, c, f, h, lc, lm,
        Kc.code(G.Park.pass(), Tw.Vars(b, Fk.Num(11), Ik.Sym(9)), Nil{}, Fk.Fars(), Walk.side(c), Own.zones(b, True{}, c), 0, 0, 0, vs, v, ss, puts.back(c, b, lc), hv, Unit{}, fars(two, Gr.U(m), f), sd),
        Rd.code(G.Park.pass(), True{}, G.Fc(), Tw.Few(), Tw.Vars(b, Fk.Num(11), Ik.Sym(9)), Nil{}, Fk.Fars(), Walk.side(c), Look.zones(True{}, c), 0, 0, vs, v, ss, ws, u, reads.back(c, b, lc), hv, Unit{}, fars(two, Gr.U(m), f), sd, run, e))

def park.cut(+out: Bool, +b: Bool, +two: Nat, +k: Nat, +m: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +f: Cs.Fits(two), +h: Yes(Nat.is_lt(k, 7n)), +r: L.Room(vs), +o: Own(b, two, k, vs),
  +g: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Mu()}, +hs: St.Has(vs, G.Stage(), Way.stage(out)), +hc: St.Has(vs, G.CH(), Gr.U(m)), +run: {Me.Code.run(G.Park.pass(), 0, 0, 0, vs, v) == Some{Me.St{ws, u}} : Mst()}, +e: Ends(out, ws), q: Cuts(Nat.add(two, two), m)) -> Near(G.Park.pass(), two, b, k, vs, v):
  match q:
    case Tuple{+c, Tuple{+lc, Tuple{+lm, +q}}}:
      park.by(out, b, two, k, m, c, vs, v, ws, u, f, h, lc, lm, q, r, o, g, hs, hc, run, e)

def less.nat(+two: Nat, +ch: U32, +f: Cs.Fits(two), h: Either<&2, &2, {ch == 0 : U32}, Yes(U32.is_lt(ch, Gr.U(Nat.add(two, two))))>) -> Yes(Nat.is_le(U32.to_nat(ch), Nat.add(two, two))):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, ch, 0, e) : Yes(Nat.is_le(U32.to_nat(_), Nat.add(two, two)))
      zero.le(two)
    case Inr{+l}:
      weak(U32.to_nat(ch), Nat.add(two, two), (%Pc.to.u(Nat.add(two, two), fit.two(two, f)) : Yes(Nat.is_lt(U32.to_nat(ch), _)); Q.lt.nat(ch, Gr.U(Nat.add(two, two)), l)))

def park.st(out: Bool, +st: U32, +e: {Way.stage(out) == st : U32}, +o: Yes(Wb.Ok(st))) -> Empty:
  match out e:
    case True{} +e:
      K.ff(Empty, (%Equal.sym(U32, 10, st, e) : Yes(Wb.Ok(_)); o))
    case False{} +e:
      K.ff(Empty, (%Equal.sym(U32, 11, st, e) : Yes(Wb.Ok(_)); o))

# LEMMA
def park(+out: Bool, +b: Bool, +two: Nat, +k: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +f: Cs.Fits(two), +h: Yes(Nat.is_lt(k, 7n)), +r: L.Room(vs), +o: Own(b, two, k, vs),
  +g: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Mu()}, +hs: St.Has(vs, G.Stage(), Way.stage(out)), +run: {Me.Code.run(G.Park.pass(), 0, 0, 0, vs, v) == Some{Me.St{ws, u}} : Mst()}, +e: Ends(out, ws), q: Wb.Begun(Gr.U(Nat.add(two, two)), vs)) -> Near(G.Park.pass(), two, b, k, vs, v):
  match q:
    case Tuple{+st, Tuple{+ch, Tuple{+hs2, Tuple{_, Inl{+no}}}}}:
      Empty.absurd(Near(G.Park.pass(), two, b, k, vs, v), park.st(out, st, K.some.inj(U32, Way.stage(out), st, Equal.trans(Mu(), Some{Way.stage(out)}, Me.At(U32, vs, G.Stage(), 0), Some{st}, Equal.sym(Mu(), Me.At(U32, vs, G.Stage(), 0), Some{Way.stage(out)}, hs), hs2)), no))
    case Tuple{+st, Tuple{+ch, Tuple{_, Tuple{+hc, Inr{+x}}}}}:
      park.cut(out, b, two, k, U32.to_nat(ch), vs, v, ws, u, f, h, r, o, g, hs, (%Equal.sym(U32, Gr.U(U32.to_nat(ch)), ch, Cs.is.u(ch)) : St.Has(vs, G.CH(), _); hc), run, e, cut(Nat.add(two, two), U32.to_nat(ch), less.nat(two, ch, f, x)))

# The last code
# -------------

def end.put(b: Bool, +two: Nat, +k: Nat, +c: U32, +i: U32, +f: Cs.Fits(two), +h: Yes(Nat.is_lt(k, 7n)), a: Kc.Touch.fair(Fk.Zones(b, k), Fz.Syms(two), T.Touch{True{}, c, i})) -> Fz.Zoned(two, b, k, T.Touch{True{}, c, i}):
  Fz.zoned(True{}, c, i, two, b, k, f, h, a)

def end.every(ts: T.Touches(), +two: Nat, +b: Bool, +k: Nat, +f: Cs.Fits(two), +h: Yes(Nat.is_lt(k, 7n)), x: Kc.All(ts, Fk.Zones(b, k), Fz.Syms(two)), y: Rd.All(ts, Tw.Look(), Fz.Syms(two))) -> Fz.Every(ts, two, b, k):
  match ts x y:
    case Nil{} _ _:
      Unit{}
    case Con{T.Touch{True{}, +q, +i}, +rest} Tuple{a, x1} Tuple{_, y1}:
      (end.put(b, two, k, q, i, f, h, a), end.every(rest, two, b, k, f, h, x1, y1))
    case Con{T.Touch{False{}, +q, +i}, +rest} Tuple{_, x1} Tuple{a, y1}:
      (read.in(Tw.Look(), Syms(two, Gr.U(0n)), q, i, two, b, k, look.own(b, two, k, 0n, f), a), end.every(rest, two, b, k, f, h, x1, y1))

def own.vars(+b: Bool, +two: Nat, +k: Nat, +vs: Vs(), h: Own(b, two, k, vs)) -> St.Has(vs, G.Vars(), Fz.W(k)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +v}}}}}}:
      v

# LEMMA. The last code of the first lane
def end(+b: Bool, +two: Nat, +k: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +f: Cs.Fits(two), +h: Yes(Nat.is_lt(k, 7n)), +r: L.Room(vs), +o: Own(b, two, k, vs), +g: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Mu()}, +fc: Ip.At(vs, Nil{}, G.Fc(), Tw.Few()), +run: {Me.Code.run(Lu.End(), 0, 0, 0, vs, v) == Some{Me.St{ws, u}} : Mst()}) -> Near(Lu.End(), two, b, k, vs, v):
  +ss = {Syms(two, Gr.U(0n)) : Vs()}
  +hv = {vars(b, two, k, Gr.U(0n), Tz.No(), Tz.No(), vs, r, o, Ip.free(vs, ss, G.Stage(), r, {==}), Ip.free(vs, ss, G.CH(), r, {==})) : Kn.Vars.hold(Tw.Vars(b, Tz.No(), Tz.No()), vs, ss)}
  +sd = {side(Nil{}, two, Gr.U(0n), v, g, Unit{}) : Kn.Side.holds(Tz.Side(Nil{}, Nil{}), v, ss)}
  end.every(Of(Lu.End(), vs, v), two, b, k, f, h,
    Kc.code(Lu.End(), Con{Kn.Var{G.Vars(), Fk.Num(Fz.W(k))}, Tw.Vars(b, Tz.No(), Tz.No())}, Nil{}, Fk.Fars(), Tz.Side(Nil{}, Nil{}), Fk.Zones(b, k), 0, 0, 0, vs, v, Fz.Syms(two), Tw.at.end(b, k, h), (Ip.num(vs, Fz.Syms(two), G.Vars(), Fz.W(k), own.vars(b, two, k, vs, o)), hv), Unit{}, Fz.fars(two, f), sd),
    Rd.code(Lu.End(), False{}, G.Fc(), Tw.Few(), Con{Kn.Var{G.Fc(), Tw.Few()}, Tw.Vars(b, Tz.No(), Tz.No())}, Nil{}, Fk.Fars(), Tz.Side(Nil{}, Nil{}), Tw.Look(), 0, 0, vs, v, Fz.Syms(two), ws, u, Tw.read.any(b), (fc, hv), Unit{}, Fz.fars(two, f), sd, run, Inl{{==}}))

# what the lane knows when its loop is over: how many of its entries it offers, or that its work has no result
def Lasts(+vs: Vs(), +v: Mm.Buffers) -> Data:
  Gc.Alt(Ip.At(vs, Nil{}, G.Fc(), Tw.Few()), Ed.Dropped(vs, v))

def end.drops(+b: Bool, +two: Nat, +k: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +f: Cs.Fits(two), +h: Yes(Nat.is_lt(k, 7n)), +r: L.Room(vs), +o: Own(b, two, k, vs), +g: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Mu()}, l: Ed.Like(Lu.End(), G.When(Ed.Test(), Ed.Short()), vs, v), +run: {Me.Code.run(Lu.End(), 0, 0, 0, vs, v) == Some{Me.St{ws, u}} : Mst()}) -> Near(Lu.End(), two, b, k, vs, v):
  match l:
    case Tuple{+e, +q}:
      +ss = {Syms(two, Gr.U(0n)) : Vs()}
      +hv = {vars(b, two, k, Gr.U(0n), Tz.No(), Tz.No(), vs, r, o, Ip.free(vs, ss, G.Stage(), r, {==}), Ip.free(vs, ss, G.CH(), r, {==})) : Kn.Vars.hold(Tw.Vars(b, Tz.No(), Tz.No()), vs, ss)}
      +sd = {side(Nil{}, two, Gr.U(0n), v, g, Unit{}) : Kn.Side.holds(Tz.Side(Nil{}, Nil{}), v, ss)}
      end.every(Of(Lu.End(), vs, v), two, b, k, f, h,
        Kc.code(Lu.End(), Con{Kn.Var{G.Vars(), Fk.Num(Fz.W(k))}, Tw.Vars(b, Tz.No(), Tz.No())}, Nil{}, Fk.Fars(), Tz.Side(Nil{}, Nil{}), Fk.Zones(b, k), 0, 0, 0, vs, v, Fz.Syms(two), Tw.at.end(b, k, h), (Ip.num(vs, Fz.Syms(two), G.Vars(), Fz.W(k), own.vars(b, two, k, vs, o)), hv), Unit{}, Fz.fars(two, f), sd),
        (%Equal.sym(T.Touches(), Of(Lu.End(), vs, v), Of(G.When(Ed.Test(), Ed.Short()), vs, v), q) : Rd.All(_, Tw.Look(), Fz.Syms(two));
          Rd.code(G.When(Ed.Test(), Ed.Short()), False{}, G.Fc(), Tw.Few(), Tw.Vars(b, Tz.No(), Tz.No()), Nil{}, Fk.Fars(), Tz.Side(Nil{}, Nil{}), Tw.Look(), 0, 0, vs, v, Fz.Syms(two), ws, u, Ed.read.short(b), hv, Unit{}, Fz.fars(two, f), sd, (%e : {_ == Some{Me.St{ws, u}} : Mst()}; run), Inl{{==}})))

# LEMMA
def last(+b: Bool, +two: Nat, +k: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +f: Cs.Fits(two), +h: Yes(Nat.is_lt(k, 7n)), +r: L.Room(vs), +o: Own(b, two, k, vs), +g: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Mu()}, l: Lasts(vs, v), +run: {Me.Code.run(Lu.End(), 0, 0, 0, vs, v) == Some{Me.St{ws, u}} : Mst()}) -> Near(Lu.End(), two, b, k, vs, v):
  match l:
    case Inl{+fc}:
      end(b, two, k, vs, v, ws, u, f, h, r, o, g, fc, run)
    case Inr{+d}:
      end.drops(b, two, k, vs, v, ws, u, f, h, r, o, g, Ed.dropped(vs, v, d), run)
