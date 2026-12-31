import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../impl.bend as Ma
import ../group.bend as G
import ./touched.bend as To
import ./lets.bend as L
import ./passes_code.bend as P
import ./passes_step.bend as S
import ./passes_count.bend as Pc
import ./took.bend as Tk
import ./took_cost.bend as Tc

# What each kind of a pass costs
# ==============================
#
# The parts of a pass are those of ./passes_step.bend. A lane takes the steps of the part that its stage names, and a few for the tests before it.

def T(+c: Sh.Code, +n: U32, +vs: S.Vals(), +m: Mm.Buffers, +r: Nat) -> Nat:
  Tk.Code.took(c, n, 0, 0, vs, m, r)

# a pass on the board, or behind it
def early(+vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +st: U32, +b: Bool, +r: Nat, +hs: S.Held(vs, G.Stage(), st), +o: {U32.is_ne(st, 0) == True{} : Bool}, +e: {U32.is_lt(st, 9) == b : Bool}, +h: P.Ran(S.Pass(), n, 0, 0, vs, m, z)) ->
  {T(S.Pass(), n, vs, m, r) == 8n+T(S.Arm(b, S.Boards(), S.Late()), n, vs, m, 2n+r) : Nat}:
  +h1 = {S.arm(G.V(G.Stage()), S.Early(), S.Turns(), n, vs, m, z, st, True{}, hs, o, h) : P.Ran(S.Early(), n, 0, 0, vs, m, z)}
  +t2 = {S.test(Sh.Bin.lt{}, G.Stage(), 9, n, vs, m, st, Me.Bit(U32.is_lt(st, 9)), hs, {==}) : {Me.Exp.eval(Ma.Lt(G.V(G.Stage()), G.K(9)), n, vs, m) == Some{Me.Bit(U32.is_lt(st, 9))} : Maybe<&2, U32>}}
  +b2 = {Equal.trans(Bool, U32.is_ne(Me.Bit(U32.is_lt(st, 9)), 0), U32.is_lt(st, 9), b, L.bit.ne(U32.is_lt(st, 9)), e) : {U32.is_ne(Me.Bit(U32.is_lt(st, 9)), 0) == b : Bool}}
  +h2 = {S.arm(Ma.Lt(G.V(G.Stage()), G.K(9)), S.Boards(), S.Late(), n, vs, m, z, Me.Bit(U32.is_lt(st, 9)), b, t2, b2, h1) : P.Ran(S.Arm(b, S.Boards(), S.Late()), n, 0, 0, vs, m, z)}
  Equal.trans(Nat, T(S.Pass(), n, vs, m, r), 3n+T(S.Early(), n, vs, m, 1n+r), 8n+T(S.Arm(b, S.Boards(), S.Late()), n, vs, m, 2n+r), Tc.arm(G.V(G.Stage()), S.Early(), S.Turns(), n, vs, m, z, st, True{}, r, hs, o, h1),
    Equal.cong(Nat, Nat, x => 3n+x, T(S.Early(), n, vs, m, 1n+r), 5n+T(S.Arm(b, S.Boards(), S.Late()), n, vs, m, 2n+r), Tc.arm(Ma.Lt(G.V(G.Stage()), G.K(9)), S.Boards(), S.Late(), n, vs, m, z, Me.Bit(U32.is_lt(st, 9)), b, 1n+r, t2, b2, h2)))

def late(+vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +st: U32, +b: Bool, +r: Nat, +hs: S.Held(vs, G.Stage(), st), +e: {U32.is_eq(st, 9) == b : Bool}, +h: P.Ran(S.Late(), n, 0, 0, vs, m, z)) ->
  {T(S.Late(), n, vs, m, r) == 5n+T(S.Arm(b, S.Decides(), S.Rests()), n, vs, m, 1n+r) : Nat}:
  +t2 = {S.test(Sh.Bin.eq{}, G.Stage(), 9, n, vs, m, st, Me.Bit(U32.is_eq(st, 9)), hs, {==}) : {Me.Exp.eval(Ma.Eq(G.V(G.Stage()), G.K(9)), n, vs, m) == Some{Me.Bit(U32.is_eq(st, 9))} : Maybe<&2, U32>}}
  +b2 = {Equal.trans(Bool, U32.is_ne(Me.Bit(U32.is_eq(st, 9)), 0), U32.is_eq(st, 9), b, L.bit.ne(U32.is_eq(st, 9)), e) : {U32.is_ne(Me.Bit(U32.is_eq(st, 9)), 0) == b : Bool}}
  Tc.arm(Ma.Eq(G.V(G.Stage()), G.K(9)), S.Decides(), S.Rests(), n, vs, m, z, Me.Bit(U32.is_eq(st, 9)), b, r, t2, b2, S.arm(Ma.Eq(G.V(G.Stage()), G.K(9)), S.Decides(), S.Rests(), n, vs, m, z, Me.Bit(U32.is_eq(st, 9)), b, t2, b2, h))

def rests(+vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +st: U32, +b: Bool, +r: Nat, +hs: S.Held(vs, G.Stage(), st), +e: {U32.is_eq(st, 12) == b : Bool}, +h: P.Ran(S.Rests(), n, 0, 0, vs, m, z)) ->
  {T(S.Rests(), n, vs, m, r) == 5n+T(S.Arm(b, S.Learns(), S.Parks()), n, vs, m, 1n+r) : Nat}:
  +t2 = {S.test(Sh.Bin.eq{}, G.Stage(), 12, n, vs, m, st, Me.Bit(U32.is_eq(st, 12)), hs, {==}) : {Me.Exp.eval(Ma.Eq(G.V(G.Stage()), G.K(12)), n, vs, m) == Some{Me.Bit(U32.is_eq(st, 12))} : Maybe<&2, U32>}}
  +b2 = {Equal.trans(Bool, U32.is_ne(Me.Bit(U32.is_eq(st, 12)), 0), U32.is_eq(st, 12), b, L.bit.ne(U32.is_eq(st, 12)), e) : {U32.is_ne(Me.Bit(U32.is_eq(st, 12)), 0) == b : Bool}}
  Tc.arm(Ma.Eq(G.V(G.Stage()), G.K(12)), S.Learns(), S.Parks(), n, vs, m, z, Me.Bit(U32.is_eq(st, 12)), b, r, t2, b2, S.arm(Ma.Eq(G.V(G.Stage()), G.K(12)), S.Learns(), S.Parks(), n, vs, m, z, Me.Bit(U32.is_eq(st, 12)), b, t2, b2, h))

# LEMMA: the tests before a pass that walks, or moves words
def far(+vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +st: U32, +b: Bool, +r: Nat, +hs: S.Held(vs, G.Stage(), st), +o: {U32.is_ne(st, 0) == True{} : Bool}, +e1: {U32.is_lt(st, 9) == False{} : Bool}, +e2: {U32.is_eq(st, 9) == False{} : Bool}, +e3: {U32.is_eq(st, 12) == b : Bool},
  +h: P.Ran(S.Pass(), n, 0, 0, vs, m, z), +h1: P.Ran(S.Late(), n, 0, 0, vs, m, z), +h2: P.Ran(S.Rests(), n, 0, 0, vs, m, z)) -> {5n+T(S.Pass(), n, vs, m, r) == 23n+T(S.Arm(b, S.Learns(), S.Parks()), n, vs, m, 4n+r) : Nat}:
  Equal.cong(Nat, Nat, x => 5n+x, T(S.Pass(), n, vs, m, r), 18n+T(S.Arm(b, S.Learns(), S.Parks()), n, vs, m, 4n+r), Equal.trans(Nat, T(S.Pass(), n, vs, m, r), 8n+T(S.Late(), n, vs, m, 2n+r), 18n+T(S.Arm(b, S.Learns(), S.Parks()), n, vs, m, 4n+r), early(vs, m, n, z, st, False{}, r, hs, o, e1, h),
    Equal.cong(Nat, Nat, x => 8n+x, T(S.Late(), n, vs, m, 2n+r), 10n+T(S.Arm(b, S.Learns(), S.Parks()), n, vs, m, 4n+r), Equal.trans(Nat, T(S.Late(), n, vs, m, 2n+r), 5n+T(S.Rests(), n, vs, m, 3n+r), 10n+T(S.Arm(b, S.Learns(), S.Parks()), n, vs, m, 4n+r), late(vs, m, n, z, st, False{}, 2n+r, hs, e2, h1),
      Equal.cong(Nat, Nat, x => 5n+x, T(S.Rests(), n, vs, m, 3n+r), 5n+T(S.Arm(b, S.Learns(), S.Parks()), n, vs, m, 4n+r), rests(vs, m, n, z, st, b, 3n+r, hs, e3, h2))))))

def le.eq(+x: Nat, +y: Nat, +b: Nat, e: {x == y : Nat}, h: Li.Le(y, b)) -> Li.Le(x, b):
  %Equal.sym(Nat, x, y, e) : Li.Le(_, b)
  h

# The counts
# ----------

def Wb() -> Nat:
  15n+Tc.Bd(S.Boards())

def Wd() -> Nat:
  21n+Tc.Bd(S.Decides())

def Wt() -> Nat:
  9n+Tc.Bd(S.Turns())

def Wl() -> Nat:
  27n+Tc.Bd(S.Learns())

# what the last pass that moves words does more
def Wr() -> Nat:
  Tc.Bd(S.Ready())

# LEMMA: a pass on the board
def board(+vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +st: U32, +r: Nat, +hs: S.Held(vs, G.Stage(), st), +o: {U32.is_ne(st, 0) == True{} : Bool}, +e: {U32.is_lt(st, 9) == True{} : Bool}, +h: P.Ran(S.Pass(), n, 0, 0, vs, m, z)) -> Li.Le(5n+T(S.Pass(), n, vs, m, r), Nat.add(Wb(), r)):
  +b = Tc.Bd(S.Boards())
  le.eq(5n+T(S.Pass(), n, vs, m, r), 13n+T(S.Boards(), n, vs, m, 2n+r), Nat.add(Wb(), r), Equal.cong(Nat, Nat, x => 5n+x, T(S.Pass(), n, vs, m, r), 8n+T(S.Boards(), n, vs, m, 2n+r), early(vs, m, n, z, st, True{}, r, hs, o, e, h)),
    Li.le([T(S.Boards(), n, vs, m, 2n+r), b, r], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{2n}, Li.E.v{2n}}}}], Li.E.a{Li.E.k{13n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{15n}, Li.E.v{1n}}, Li.E.v{2n}}, (Tc.bd(S.Boards(), n, vs, m, 2n+r), Unit{}), {==}))

# LEMMA: the pass that decides
def decide(+vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +r: Nat, +hs: S.Held(vs, G.Stage(), 9), +h: P.Ran(S.Pass(), n, 0, 0, vs, m, z), +h1: P.Ran(S.Late(), n, 0, 0, vs, m, z)) -> Li.Le(5n+T(S.Pass(), n, vs, m, r), Nat.add(Wd(), r)):
  +b = Tc.Bd(S.Decides())
  le.eq(5n+T(S.Pass(), n, vs, m, r), 18n+T(S.Decides(), n, vs, m, 3n+r), Nat.add(Wd(), r),
    Equal.cong(Nat, Nat, x => 5n+x, T(S.Pass(), n, vs, m, r), 13n+T(S.Decides(), n, vs, m, 3n+r), Equal.trans(Nat, T(S.Pass(), n, vs, m, r), 8n+T(S.Late(), n, vs, m, 2n+r), 13n+T(S.Decides(), n, vs, m, 3n+r), early(vs, m, n, z, 9, False{}, r, hs, {==}, {==}, h),
      Equal.cong(Nat, Nat, x => 8n+x, T(S.Late(), n, vs, m, 2n+r), 5n+T(S.Decides(), n, vs, m, 3n+r), late(vs, m, n, z, 9, True{}, 2n+r, hs, {==}, h1)))),
    Li.le([T(S.Decides(), n, vs, m, 3n+r), b, r], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{3n}, Li.E.v{2n}}}}], Li.E.a{Li.E.k{18n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{21n}, Li.E.v{1n}}, Li.E.v{2n}}, (Tc.bd(S.Decides(), n, vs, m, 3n+r), Unit{}), {==}))

# LEMMA: a pass that is a turn
def turn(+vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +r: Nat, +hs: S.Held(vs, G.Stage(), 0), +h: P.Ran(S.Turns(), n, 0, 0, vs, m, z)) -> Li.Le(5n+T(S.Pass(), n, vs, m, r), Nat.add(Wt(), r)):
  +b = Tc.Bd(S.Turns())
  le.eq(5n+T(S.Pass(), n, vs, m, r), 8n+T(S.Turns(), n, vs, m, 1n+r), Nat.add(Wt(), r), Equal.cong(Nat, Nat, x => 5n+x, T(S.Pass(), n, vs, m, r), 3n+T(S.Turns(), n, vs, m, 1n+r), Tc.arm(G.V(G.Stage()), S.Early(), S.Turns(), n, vs, m, z, 0, False{}, r, hs, {==}, h)),
    Li.le([T(S.Turns(), n, vs, m, 1n+r), b, r], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}}], Li.E.a{Li.E.k{8n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{9n}, Li.E.v{1n}}, Li.E.v{2n}}, (Tc.bd(S.Turns(), n, vs, m, 1n+r), Unit{}), {==}))

# LEMMA: a pass of the walk down the stack
def learn(+vs: S.Vals(), +m: Mm.Buffers, +n: U32, +z: Me.St, +r: Nat, +hs: S.Held(vs, G.Stage(), 12), +h: P.Ran(S.Pass(), n, 0, 0, vs, m, z), +h1: P.Ran(S.Late(), n, 0, 0, vs, m, z), +h2: P.Ran(S.Rests(), n, 0, 0, vs, m, z)) -> Li.Le(5n+T(S.Pass(), n, vs, m, r), Nat.add(Wl(), r)):
  +b = Tc.Bd(S.Learns())
  le.eq(5n+T(S.Pass(), n, vs, m, r), 23n+T(S.Learns(), n, vs, m, 4n+r), Nat.add(Wl(), r), far(vs, m, n, z, 12, True{}, r, hs, {==}, {==}, {==}, {==}, h, h1, h2),
    Li.le([T(S.Learns(), n, vs, m, 4n+r), b, r], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{4n}, Li.E.v{2n}}}}], Li.E.a{Li.E.k{23n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{27n}, Li.E.v{1n}}, Li.E.v{2n}}, (Tc.bd(S.Learns(), n, vs, m, 4n+r), Unit{}), {==}))
