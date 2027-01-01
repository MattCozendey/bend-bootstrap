# The pages of the model and of the lane behind the last round
# ============================================================
#
# For Tail.law of ./lanes_follow_way.bend. Behind its last round the model has two numbers of pages and no more (Goal.in of ../../Machine/proofs/host/sure.bend): x for a turn that reads the word 34, and q0 for one that asks. Keeps says
# when they are the right ones for each later turn of the lane. LEMMA after: a turn keeps it. LEMMA first: it holds behind the first turn.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/order.bend as Od
import ../../Model/shared/shared/tree.bend as Tt
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_marks.bend as Mz
import ../../Machine/proofs/touched_there.bend as Th
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/may_pages.bend as Pg
import ../../Machine/proofs/may_arrays.bend as Ar
import ../../Machine/proofs/may_counted.bend as Ac
import ../../Machine/proofs/may_start.bend as Bo
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/rule.bend as Qr
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_like_host.bend as Lh
import ./lanes_like_rest.bend as Lr
import ./lanes_follow_blind.bend as Fb

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# The greater one
# ---------------

def cmp.or(c: Cmp, h: {Cmp.is_le(c) == False{} : Bool}) -> {Cmp.is_le(Od.flip(c)) == True{} : Bool}:
  match c:
    case LT{}:
      K.ft({Cmp.is_le(Od.flip(LT{})) == True{} : Bool}, h)
    case EQ{}:
      {==}
    case GT{}:
      {==}

def le.or(+a: U32, +b: U32, h: Off(U32.is_le(a, b))) -> Yes(U32.is_le(b, a)):
  %Equal.sym(Cmp, U32.cmp(b, a), Od.flip(U32.cmp(a, b)), Od.u32.flip(a, b)) : {Cmp.is_le(_) == True{} : Bool}
  cmp.or(U32.cmp(a, b), h)

def cmp.both(c: Cmp, h: {Cmp.is_le(c) == True{} : Bool}, g: {Cmp.is_le(Od.flip(c)) == True{} : Bool}) -> {c == EQ{} : Cmp}:
  match c:
    case EQ{}:
      {==}
    case LT{}:
      K.ff({LT{} == EQ{} : Cmp}, g)
    case GT{}:
      K.ff({GT{} == EQ{} : Cmp}, h)

def antisym(+a: U32, +b: U32, h: Yes(U32.is_le(a, b)), g: Yes(U32.is_le(b, a))) -> {a == b : U32}:
  Od.u32.eq(a, b, cmp.both(U32.cmp(a, b), h, (%Od.u32.flip(a, b) : {Cmp.is_le(_) == True{} : Bool}; g)))

def Max(+p: U32, +x: U32) -> U32:
  Bool.pick(U32, U32.is_le(p, x), x, p)

def max.if(b: Bool, +p: U32, +x: U32, +e: {U32.is_le(p, x) == b : Bool}, +q: U32, +h: Yes(U32.is_le(p, q)), +g: Yes(U32.is_le(x, q))) -> Yes(U32.is_le(Bool.pick(U32, b, x, p), q)):
  match b:
    case True{}:
      g
    case False{}:
      h

# LEMMA
def max.le(+p: U32, +x: U32, +q: U32, +h: Yes(U32.is_le(p, q)), +g: Yes(U32.is_le(x, q))) -> Yes(U32.is_le(Max(p, x), q)):
  max.if(U32.is_le(p, x), p, x, {==}, q, h, g)

def max.up(b: Bool, +p: U32, +x: U32, +e: {U32.is_le(p, x) == b : Bool}) -> Yes(U32.is_le(p, Bool.pick(U32, b, x, p))):
  match b:
    case True{}:
      e
    case False{}:
      Lr.le.same(p)

# LEMMA
def max.ge(+p: U32, +x: U32) -> Yes(U32.is_le(p, Max(p, x))):
  max.up(U32.is_le(p, x), p, x, {==})

def max.right(+p: U32, +x: U32, h: Yes(U32.is_le(p, x))) -> {Max(p, x) == x : U32}:
  %Equal.sym(Bool, U32.is_le(p, x), True{}, h) : {Bool.pick(U32, _, x, p) == x : U32}
  {==}

def le.back(b: Bool, +p: U32, +x: U32, +e: {U32.is_le(p, x) == b : Bool}, +h: Yes(U32.is_le(x, p))) -> {Bool.pick(U32, b, x, p) == p : U32}:
  match b:
    case True{}:
      antisym(x, p, h, e)
    case False{}:
      {==}

# LEMMA
def max.left(+p: U32, +x: U32, +h: Yes(U32.is_le(x, p))) -> {Max(p, x) == p : U32}:
  le.back(U32.is_le(p, x), p, x, {==}, h)

def max.ab(b: Bool, +p: U32, +x: U32, +e: {U32.is_le(p, x) == b : Bool}) -> Yes(U32.is_le(x, Bool.pick(U32, b, x, p))):
  match b:
    case True{}:
      Lr.le.same(x)
    case False{}:
      le.or(p, x, e)

def max.ge2(+p: U32, +x: U32) -> Yes(U32.is_le(x, Max(p, x))):
  max.ab(U32.is_le(p, x), p, x, {==})

# LEMMA
def max.again(+p: U32, +x: U32) -> {Max(Max(p, x), x) == Max(p, x) : U32}:
  max.left(Max(p, x), x, max.ge2(p, x))

# The word 34
# -----------

# p: the pages of the model. When its word 34 says them, the word of the lane is the number of pages that the model has in a turn that reads it
def Said(+p: U32, +x: U32, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Sa.Alt(F.Wants(v), Sa.Alt(Off(U32.is_eq(Sv.Spirv.control(m, 34), p)), S.Control.is(v, 34, Max(p, x))))

def Late(waits: Bool, +p: U32, +q: U32, +m: Mm.Buffers) -> Data:
  match waits:
    case False{}:
      Unit
    case True{}:
      Sa.Alt({p == q : U32}, F.Untold(m, 38))

# q0: the pages of the lane when its steps behind the way start
def Keeps(+q0: U32, +x: U32, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, p => Sigma<&2, &2, U32, q => K.P2(K.P2(F.Pages(m, 1, p), F.Pages(v, 1, q)), K.P2(K.P2(Yes(U32.is_le(p, q)), Yes(U32.is_le(q0, q))), K.P2(Sa.Alt({q == q0 : U32}, {p == q : U32}), K.P2(Late(waits, p, q, m), Said(p, x, m, v)))))>>

# No write of it
# --------------

def no.in(a: Bool, b: Bool, -c: Bool, -d: Bool, h: Yes(Bool.not(a || (b || c)) && d)) -> Yes(Bool.not(b)):
  match a b:
    case True{} _:
      K.ff(Yes(Bool.not(b)), h)
    case False{} True{}:
      K.ff(Yes(False{}), h)
    case False{} False{}:
      {==}

def no.write(a: Bool, +b: Bool, c: Bool, -d: Bool, -e: Bool, h: Yes(a || (Bool.not(c || (b || d)) && e))) -> Yes(Bool.or(a, Bool.not(b))):
  match a:
    case True{}:
      {==}
    case False{}:
      no.in(c, b, d, e, h)

def swap(+b: U32, -g: Bool, h: Yes(Bool.or(Bool.not(U32.is_eq(b, 0)), g))) -> Yes(Bool.or(Bool.not(U32.is_eq(0, b)), g)):
  %Equal.sym(Bool, U32.is_eq(0, b), U32.is_eq(b, 0), Q.eq.sym(b, 0, U32.is_eq(b, 0), {==})) : Yes(Bool.or(Bool.not(_), g))
  h

def pg.one(t: T.Touch, +two: U32, h: Yes(Pg.Touch.may(two, t))) -> Yes(Sp.Touch.spares(t, 0, 34)):
  match t h:
    case T.Touch{False{}, _, _} _:
      {==}
    case T.Touch{True{}, +b, +i} h0:
      swap(b, Bool.not(U32.is_eq(34, i)), no.write(Bool.not(U32.is_eq(b, 0)), U32.is_eq(34, i), U32.is_eq(1, i), Pg.Among([46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], i), Pg.Under(two, i), h0))

def ar.one(t: T.Touch, +two: U32, h: Yes(Ar.Touch.may(two, t))) -> Yes(Sp.Touch.spares(t, 0, 34)):
  match t h:
    case T.Touch{False{}, _, _} _:
      {==}
    case T.Touch{True{}, +b, +i} h0:
      swap(b, Bool.not(U32.is_eq(34, i)), no.write(Bool.not(U32.is_eq(b, 0)), U32.is_eq(34, i), U32.is_eq(1, i), Ar.Among([46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], i), Ar.Under(two, i), h0))

def ac.one(t: T.Touch, +two: U32, h: Yes(Ac.Touch.may(two, t))) -> Yes(Sp.Touch.spares(t, 0, 34)):
  match t h:
    case T.Touch{False{}, _, _} _:
      {==}
    case T.Touch{True{}, +b, +i} h0:
      swap(b, Bool.not(U32.is_eq(34, i)), no.write(Bool.not(U32.is_eq(b, 0)), U32.is_eq(34, i), U32.is_eq(1, i), Ac.Among([46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], i), Ac.Under(two, i), h0))

def pg.all(ts: T.Touches(), +two: U32, +h: Yes(Pg.Touches.may(two, ts))) -> Yes(Sp.Spares(ts, 0, 34)):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      K.and.i(Sp.Touch.spares(t, 0, 34), Sp.Spares(rest, 0, 34), pg.one(t, two, K.and.l(Pg.Touch.may(two, t), Pg.Touches.may(two, rest), h)), pg.all(rest, two, K.and.r(Pg.Touch.may(two, t), Pg.Touches.may(two, rest), h)))

def ar.all(ts: T.Touches(), +two: U32, +h: Yes(Ar.Touches.may(two, ts))) -> Yes(Sp.Spares(ts, 0, 34)):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      K.and.i(Sp.Touch.spares(t, 0, 34), Sp.Spares(rest, 0, 34), ar.one(t, two, K.and.l(Ar.Touch.may(two, t), Ar.Touches.may(two, rest), h)), ar.all(rest, two, K.and.r(Ar.Touch.may(two, t), Ar.Touches.may(two, rest), h)))

def ac.all(ts: T.Touches(), +two: U32, +h: Yes(Ac.Touches.may(two, ts))) -> Yes(Sp.Spares(ts, 0, 34)):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      K.and.i(Sp.Touch.spares(t, 0, 34), Sp.Spares(rest, 0, 34), ac.one(t, two, K.and.l(Ac.Touch.may(two, t), Ac.Touches.may(two, rest), h)), ac.all(rest, two, K.and.r(Ac.Touch.may(two, t), Ac.Touches.may(two, rest), h)))

def bo.one(t: T.Touch, +two: U32, h: Yes(Bo.Touch.may(two, t))) -> Yes(Sp.Touch.spares(t, 0, 34)):
  match t h:
    case T.Touch{False{}, _, _} _:
      {==}
    case T.Touch{True{}, +b, +i} h0:
      swap(b, Bool.not(U32.is_eq(34, i)), no.write(Bool.not(U32.is_eq(b, 0)), U32.is_eq(34, i), U32.is_eq(1, i), Bo.Among([46, 47, 48, 49, 2, 6, 7, 8, 9, 10], i), Bo.Under(two, i), h0))

def bo.all(ts: T.Touches(), +two: U32, +h: Yes(Bo.Touches.may(two, ts))) -> Yes(Sp.Spares(ts, 0, 34)):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      K.and.i(Sp.Touch.spares(t, 0, 34), Sp.Spares(rest, 0, 34), bo.one(t, two, K.and.l(Bo.Touch.may(two, t), Bo.Touches.may(two, rest), h)), bo.all(rest, two, K.and.r(Bo.Touch.may(two, t), Bo.Touches.may(two, rest), h)))

# LEMMA. Without an answer no turn writes it
def still(a: Bool, b: Bool, +two: U32, +ts: T.Touches(), +ea: {Pg.Touches.may(two, ts) == a : Bool}, +eb: {Ar.Touches.may(two, ts) == b : Bool}, h: Yes(a || (b || (False{} || Bo.Touches.may(two, ts))))) -> Yes(Sp.Spares(ts, 0, 34)):
  match a b:
    case True{} _:
      pg.all(ts, two, ea)
    case False{} True{}:
      ar.all(ts, two, eb)
    case False{} False{}:
      bo.all(ts, two, h)

def counts.if(a: Bool, b: Bool, c: Bool, +two: U32, +ts: T.Touches(), +ea: {Pg.Touches.may(two, ts) == a : Bool}, +eb: {Ar.Touches.may(two, ts) == b : Bool}, +ec: {Ac.Touches.may(two, ts) == c : Bool}, h: Yes(a || (b || (c || False{})))) -> Yes(Sp.Spares(ts, 0, 34)):
  match a b c:
    case True{} _ _:
      pg.all(ts, two, ea)
    case False{} True{} _:
      ar.all(ts, two, eb)
    case False{} False{} True{}:
      ac.all(ts, two, ec)
    case False{} False{} False{}:
      K.ff(Yes(Sp.Spares(ts, 0, 34)), h)

# LEMMA. Nor does one behind a question for arrays
def untold(+us: Tr.Vs(), +z: Mm.Buffers, +u8: F.Untold(z, 38), h: Yes(Qr.Counts(us, z))) -> Yes(Sp.Spares(F.Turn.touches(us, z), 0, 34)):
  +two = Su.Turn.two(us)
  +ts = F.Turn.touches(us, z)
  counts.if(Pg.Touches.may(two, ts), Ar.Touches.may(two, ts), Ac.Touches.may(two, ts), two, ts, {==}, {==}, {==}, (%Lo.control(z, 38, 65536, u8) : Yes(Pg.Touches.may(two, ts) || (Ar.Touches.may(two, ts) || (Ac.Touches.may(two, ts) || U32.is_lt(_, 65536)))); h))

# what the rule says of the turn: it writes the word only with an answer
def May(waits: Bool, +us: Tr.Vs(), +z: Mm.Buffers) -> Data:
  match waits:
    case False{}:
      Yes(Sp.Spares(F.Turn.touches(us, z), 0, 34))
    case True{}:
      Yes(Qr.Counts(us, z))

def write.at(+us: Tr.Vs(), +z: Mm.Buffers, +p: U32, +q: U32, a: Sa.Alt({p == q : U32}, F.Untold(z, 38)), h: Yes(Qr.Counts(us, z))) -> Sa.Alt({p == q : U32}, Yes(Sp.Spares(F.Turn.touches(us, z), 0, 34))):
  match a:
    case Inl{e}:
      Inl{e}
    case Inr{+u}:
      Inr{untold(us, z, u, h)}

def write(waits: Bool, +us: Tr.Vs(), +z: Mm.Buffers, +p: U32, +q: U32, a: Late(waits, p, q, z), h: May(waits, us, z)) -> Sa.Alt({p == q : U32}, Yes(Sp.Spares(F.Turn.touches(us, z), 0, 34))):
  match waits:
    case False{}:
      Inr{h}
    case True{}:
      write.at(us, z, p, q, a, h)

# Behind a turn
# -------------

def spare.of(+us: Tr.Vs(), +z: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +run: Fb.Turned(us, z, ws, m2), +o: Yes(Sp.Spares(F.Turn.touches(us, z), 0, 34))) -> {Me.Read(m2, 0, 34) == Me.Read(z, 0, 34) : Mu()}:
  K.p2.fst({Me.Read(m2, 0, 34) == Me.Read(z, 0, 34) : Mu()}, {W.Size(m2, 0) == W.Size(z, 0) : Mu()}, Sp.code(Ma.Turn(), 0, 0, 0, us, z, Me.St{ws, m2}, 0, 34, run, o))

def control.same(+m: Mm.Buffers, +z: Mm.Buffers, +b: Lo.Big(z), +e: {Me.Read(m, 0, 34) == Me.Read(z, 0, 34) : Mu()}) -> {Sv.Spirv.control(z, 34) == Sv.Spirv.control(m, 34) : U32}:
  Equal.sym(U32, Sv.Spirv.control(m, 34), Sv.Spirv.control(z, 34), Lo.control(m, 34, Sv.Spirv.control(z, 34), Equal.trans(Mu(), Me.Read(m, 0, 34), Me.Read(z, 0, 34), Some{Sv.Spirv.control(z, 34)}, e, Fb.told(z, 34, b, {==}))))

def word.stays(+p: U32, +x: U32, +z: Mm.Buffers, +v: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +bz: Lo.Big(z), +v0: S.Control.is(v, 0, 0), +a: {Me.Read(m2, 0, 34) == Me.Read(z, 0, 34) : Mu()}, +b: {Me.Read(u, 0, 34) == Me.Read(v, 0, 34) : Mu()}, h: Said(p, x, z, v)) -> Said(p, x, m2, u):
  match h:
    case Inl{w}:
      Fb.wants.not(Said(p, x, m2, u), v, v0, w)
    case Inr{Inl{e}}:
      Inr{Inl{(%control.same(m2, z, bz, a) : Off(U32.is_eq(_, p)); e)}}
    case Inr{Inr{e}}:
      Inr{Inr{Equal.trans(Mu(), Me.Read(u, 0, 34), Me.Read(v, 0, 34), Some{Max(p, x)}, b, e)}}

# both have as many pages
def word.like(b: Bool, +p: U32, +x: U32, +m: Mm.Buffers, +u: Mm.Buffers, +eb: {U32.is_eq(Sv.Spirv.control(m, 34), p) == b : Bool}, +bg: Lo.Big(m), +lt: Yes(U32.is_lt(p, 65536)), +l: Yes(U32.is_le(x, p)), h: Fb.Rel34(p, p, m, u)) -> Said(p, x, m, u):
  match b h:
    case False{} _:
      Inr{Inl{eb}}
    case True{} Inl{s}:
      Inr{Inr{(%Equal.sym(U32, Max(p, x), p, max.left(p, x, l)) : S.Control.is(u, 34, _); Equal.trans(Mu(), Me.Read(u, 0, 34), Me.Read(m, 0, 34), Some{p}, s, (%Q.eq.of(Sv.Spirv.control(m, 34), p, eb) : S.Control.is(m, 34, _); Fb.told(m, 34, bg, {==}))))}}
    case True{} Inr{Inl{w}}:
      Inl{w}
    case True{} Inr{Inr{Inl{Tuple{+y, Tuple{+e, Tuple{+a, +c}}}}}}:
      Inr{Inr{(%Equal.sym(U32, Max(p, x), p, max.left(p, x, l)) : S.Control.is(u, 34, _); (%antisym(y, p, c, a) : S.Control.is(u, 34, _); e))}}
    case True{} Inr{Inr{Inr{+e}}}:
      Inr{Inl{(%Equal.sym(U32, Sv.Spirv.control(m, 34), 65536, Lo.control(m, 34, 65536, e)) : Off(U32.is_eq(_, p)); Q.eq.sym(p, 65536, False{}, Q.lt.ne(p, 65536, lt)))}}

# a run changes no size
def run.size(+us: Tr.Vs(), +z: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +run: Fb.Turned(us, z, ws, m2), +b: U32) -> {W.Size(m2, b) == W.Size(z, b) : Mu()}:
  K.trans3(Mu(), W.Size(m2, b), Tt.Tree.get(U32, Mz.Sizes(m2), b), Tt.Tree.get(U32, Mz.Sizes(z), b), W.Size(z, b), Equal.sym(Mu(), Tt.Tree.get(U32, Mz.Sizes(m2), b), W.Size(m2, b), Mz.size.at(m2, b)),
    Equal.cong(Tt.Tree<U32>, Mu(), y => Tt.Tree.get(U32, y, b), Mz.Sizes(m2), Mz.Sizes(z), Th.sizes(Ma.Turn(), 0, 0, 0, us, z, Mz.Sizes(z), Me.St{ws, m2}, run, {==})), Mz.size.at(z, b))

# what a turn needs in front of it. p, q: the pages of the model in the turn, and of the lane
def Ahead(+q0: U32, +x: U32, +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +p: U32, +q: U32) -> Data:
  K.P2(K.P2(F.Pages(z, 1, p), F.Pages(v, 1, q)), K.P2(K.P2(Yes(U32.is_le(p, q)), Yes(U32.is_le(q0, q))), K.P2(Sa.Alt({q == q0 : U32}, {p == q : U32}), Sa.Alt({p == q : U32}, K.P2(Said(p, x, z, v), Yes(Sp.Spares(F.Turn.touches(us, z), 0, 34)))))))

def lt.of(+m: Mm.Buffers, +b: U32, +p: U32, h: F.Pages(m, b, p)) -> Yes(U32.is_lt(p, 65536)):
  (l, _) = h
  l

def rel.at(+p: U32, +q: U32, +m: Mm.Buffers, +u: Mm.Buffers, +pm: F.Pages(m, 1, p), +pu: F.Pages(u, 1, q), h: F.Pages.like(True{}, m, u)) -> Fb.Rel34(p, q, m, u):
  (_, h1) = h
  (+p2, h2) = h1
  (+q2, h3) = h2
  (_, h4) = h3
  (h5, t) = h4
  (qm, qu) = h5
  %Lr.pages.same(m, 1, p2, p, qm, pm) : Fb.Rel34(_, q, m, u)
  %Lr.pages.same(u, 1, q2, q, qu, pu) : Fb.Rel34(p2, _, m, u)
  t

def said.after(+q0: U32, +p: U32, +q: U32, +x: U32, +lx: Yes(U32.is_le(x, q0)), +lq: Yes(U32.is_le(q0, q)), +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, +bz: Lo.Big(z), +v0: S.Control.is(v, 0, 0), +rz: Fb.Turned(us, z, ws, m2), +rv: Fb.Turned(us, v, ws, u), +te: {F.Turn.touches(us, v) == F.Turn.touches(us, z) : T.Touches()}, +lt: Yes(U32.is_lt(p, 65536)), +r: Fb.Rel34(p, q, m2, u),
  o: Sa.Alt({p == q : U32}, K.P2(Said(p, x, z, v), Yes(Sp.Spares(F.Turn.touches(us, z), 0, 34))))) -> Said(p, x, m2, u):
  match o:
    case Inl{+e}:
      word.like(U32.is_eq(Sv.Spirv.control(m2, 34), p), p, x, m2, u, {==}, Lo.big.move(z, m2, bz, run.size(us, z, ws, m2, rz, 0)), lt, (%Equal.sym(U32, p, q, e) : Yes(U32.is_le(x, _)); Od.le.trans(x, q0, q, lx, lq)), (%Equal.sym(U32, p, q, e) : Fb.Rel34(p, _, m2, u); r))
    case Inr{Tuple{h, +s}}:
      word.stays(p, x, z, v, m2, u, bz, v0, spare.of(us, z, ws, m2, rz, s), spare.of(us, v, ws, u, rv, (%Equal.sym(T.Touches(), F.Turn.touches(us, v), F.Turn.touches(us, z), te) : Yes(Sp.Spares(_, 0, 34)); s)), h)

# LEMMA
def after(+q0: U32, +x: U32, +lx: Yes(U32.is_le(x, q0)), +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, +bz: Lo.Big(z), +v0: S.Control.is(v, 0, 0), +rz: Fb.Turned(us, z, ws, m2), +rv: Fb.Turned(us, v, ws, u), +te: {F.Turn.touches(us, v) == F.Turn.touches(us, z) : T.Touches()}, +pl: F.Pages.like(True{}, m2, u), +p: U32, +q: U32, h: Ahead(q0, x, us, z, v, p, q)) -> Keeps(q0, x, False{}, m2, u):
  (pp, h1) = h
  (+pz, +pv) = pp
  (ll, h2) = h1
  (+lp, +lq) = ll
  (e, o) = h2
  +pm = {Lr.pages.move(z, m2, 1, p, pz, run.size(us, z, ws, m2, rz, 1)) : F.Pages(m2, 1, p)}
  +pu = {Lr.pages.move(v, u, 1, q, pv, run.size(us, v, ws, u, rv, 1)) : F.Pages(u, 1, q)}
  (p, (q, ((pm, pu), ((lp, lq), (e, (Unit{}, said.after(q0, p, q, x, lx, lq, us, z, v, ws, m2, u, bz, v0, rz, rv, te, lt.of(z, 1, p, pz), rel.at(p, q, m2, u, pm, pu, pl), o)))))))

# Behind the first one
# --------------------

# no more than q0
def Cap(+q0: U32, +x: U32) -> U32:
  Bool.pick(U32, U32.is_le(x, q0), x, 0)

def le.zero(n: Nat) -> {Nat.is_le(0n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def cap.if(b: Bool, +q0: U32, +x: U32, +e: {U32.is_le(x, q0) == b : Bool}) -> Yes(U32.is_le(Bool.pick(U32, b, x, 0), q0)):
  match b:
    case True{}:
      e
    case False{}:
      Lh.le.of.nat(0, q0, le.zero(U32.to_nat(q0)))

# LEMMA
def cap.le(+q0: U32, +x: U32) -> Yes(U32.is_le(Cap(q0, x), q0)):
  cap.if(U32.is_le(x, q0), q0, x, {==})

def cap.is(+q0: U32, +x: U32, h: Yes(U32.is_le(x, q0))) -> {Cap(q0, x) == x : U32}:
  %Equal.sym(Bool, U32.is_le(x, q0), True{}, h) : {Bool.pick(U32, _, x, 0) == x : U32}
  {==}

def first.is(+q0: U32, +p: U32, +y: U32, +m: Mm.Buffers, +u: Mm.Buffers, +u4: S.Control.is(u, 34, y), +a: Yes(U32.is_le(p, y)), +b: Yes(U32.is_le(y, q0))) -> Said(p, Cap(q0, Sv.Spirv.control(u, 34)), m, u):
  %Equal.sym(U32, Sv.Spirv.control(u, 34), y, Lo.control(u, 34, y, u4)) : Said(p, Cap(q0, _), m, u)
  %Equal.sym(U32, Cap(q0, y), y, cap.is(q0, y, b)) : Said(p, _, m, u)
  Inr{Inr{(%Equal.sym(U32, Max(p, y), y, max.right(p, y, a)) : S.Control.is(u, 34, _); u4)}}

def first.same(b: Bool, +q0: U32, +p: U32, +m: Mm.Buffers, +u: Mm.Buffers, +eb: {U32.is_eq(Sv.Spirv.control(m, 34), p) == b : Bool}, +bg: Lo.Big(m), +l: Yes(U32.is_le(p, q0)), +s: F.Word.same(m, u, 34)) -> Said(p, Cap(q0, Sv.Spirv.control(u, 34)), m, u):
  match b:
    case False{}:
      Inr{Inl{eb}}
    case True{}:
      first.is(q0, p, p, m, u, Equal.trans(Mu(), Me.Read(u, 0, 34), Me.Read(m, 0, 34), Some{p}, s, (%Q.eq.of(Sv.Spirv.control(m, 34), p, eb) : S.Control.is(m, 34, _); Fb.told(m, 34, bg, {==}))), Lr.le.same(p), l)

def first.word(+q0: U32, +p: U32, +m: Mm.Buffers, +u: Mm.Buffers, +bg: Lo.Big(m), +lt: Yes(U32.is_lt(p, 65536)), +l: Yes(U32.is_le(p, q0)), h: Fb.Rel34(p, q0, m, u)) -> Said(p, Cap(q0, Sv.Spirv.control(u, 34)), m, u):
  match h:
    case Inl{+s}:
      first.same(U32.is_eq(Sv.Spirv.control(m, 34), p), q0, p, m, u, {==}, bg, l, s)
    case Inr{Inl{w}}:
      Inl{w}
    case Inr{Inr{Inl{Tuple{+y, Tuple{+e, Tuple{+a, +b}}}}}}:
      first.is(q0, p, y, m, u, e, a, b)
    case Inr{Inr{Inr{+e}}}:
      Inr{Inl{(%Equal.sym(U32, Sv.Spirv.control(m, 34), 65536, Lo.control(m, 34, 65536, e)) : Off(U32.is_eq(_, p)); Q.eq.sym(p, 65536, False{}, Q.lt.ne(p, 65536, lt)))}}

# LEMMA
def first(+q0: U32, +m: Mm.Buffers, +u: Mm.Buffers, +bg: Lo.Big(m), +pu: F.Pages(u, 1, q0), h: F.Pages.like(True{}, m, u)) -> Keeps(q0, Cap(q0, Sv.Spirv.control(u, 34)), False{}, m, u):
  (_, h1) = h
  (+p, h2) = h1
  (+q, h3) = h2
  (+l, h4) = h3
  (h5, t) = h4
  (+pm, +pv) = h5
  +e = {Lr.pages.same(u, 1, q, q0, pv, pu) : {q == q0 : U32}}
  +l0 = {(%e : Yes(U32.is_le(p, _)); l) : Yes(U32.is_le(p, q0))}
  (p, (q0, ((pm, pu), ((l0, Lr.le.same(q0)), (Inl{{==}}, (Unit{}, first.word(q0, p, m, u, bg, lt.of(m, 1, p, pm), l0, (%e : Fb.Rel34(p, _, m, u); t))))))))
