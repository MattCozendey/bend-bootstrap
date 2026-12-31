# Each turn of a lane is the turn of the plain machine
# ====================================================
#
# As lanes_scan_view.bend, for each kind of turn: what a turn touches is not said by the kind, but by the rules that the way of the walk brings with it. A read of control is one of a register, of a word of a frame or of the answer
# (Reads of ../../Machine/proofs/may_early.bend, and below the end of the frames), a write is any one in the slice, and the turn touches no word of the list of watched frames that the lane has written since its call (Barred).
# LEMMA turn: the turn has an end on what the lane sees, v, with the same variables, when it has one on the buffers w of the walk; and the same notes on the end of the one are what the lane sees at the end of the other.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as Uw
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/state.bend as Ls
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sv
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_step.bend as St
import ../../Machine/proofs/together_same.bend as Sm
import ../../Machine/proofs/together_law.bend as Tl
import ../../Machine/proofs/like_code.bend as Lc
import ../../Machine/proofs/note_code.bend as Nc
import ../../Machine/proofs/cut.bend as Cu
import ../../Machine/proofs/may_early.bend as Ea
import ../../Machine/proofs/may_memory.bend as Mo
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_view.bend as O
import ./lanes_own_notes.bend as On
import ./lanes_scan_view.bend as V

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# What a turn may touch
# ---------------------

def Is.first(l: Nat) -> Bool:
  match l:
    case 0n:
      True{}
    case 1n+_:
      False{}

# the memory and the program, and for the first lane the arrays
def Shared(+l: Nat, +b: U32) -> Bool:
  U32.is_eq(b, 1) || (U32.is_eq(b, 3) || (U32.is_eq(b, 2) && Is.first(l)))

def Room(+two: Nat, +i: U32) -> Bool:
  Bool.and(U32.is_lt(i, 1073741824), U32.is_lt(i, Gr.U(Sl.Slice.size(two))))

def Touch.fit(+l: Nat, +two: Nat, t: T.Touch) -> Bool:
  match t:
    case T.Touch{False{}, +b, +i}:
      Shared(l, b) || (U32.is_eq(b, 0) && (Ea.Reads(i) && U32.is_lt(i, Gr.U(Sl.Slice.links(two)))))
    case T.Touch{True{}, +b, +i}:
      Shared(l, b) || (U32.is_eq(b, 0) && Room(two, i))

def Fit(+l: Nat, +two: Nat, ts: T.Touches()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Touch.fit(l, two, t) && Fit(l, two, rest)

def touch.at(+t: T.Touch, +x: T.Touch, +l: Nat, +two: Nat, +e: {t == x : T.Touch}, h: Yes(Touch.fit(l, two, x))) -> Yes(Touch.fit(l, two, t)):
  %Equal.sym(T.Touch, t, x, e) : Yes(Touch.fit(l, two, _))
  h

def fit.at(ts: T.Touches(), +l: Nat, +two: Nat, +t: T.Touch, +h: Yes(Fit(l, two, ts)), g: St.In(t, ts)) -> Yes(Touch.fit(l, two, t)):
  match ts g:
    case Nil{} z:
      Empty.absurd(Yes(Touch.fit(l, two, t)), z)
    case Con{+x, rest} Inl{+e}:
      touch.at(t, x, l, two, e, K.and.l(Touch.fit(l, two, x), Fit(l, two, rest), h))
    case Con{+x, rest} Inr{z}:
      fit.at(rest, l, two, t, K.and.r(Touch.fit(l, two, x), Fit(l, two, rest), h), z)

# Reads
# -----

def Ends(+l: Nat, +two: Nat, +v: Mm.Buffers) -> Data:
  {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}

# b: whether the buffer is one that both sides have the same
def reads.shared(p: Bool, q: Bool, r: Bool, l: Nat, +two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +b: U32, +j: U32, +e1: {U32.is_eq(b, 1) == p : Bool}, +e3: {U32.is_eq(b, 3) == q : Bool}, +e2: {U32.is_eq(b, 2) == r : Bool}, h: Yes(p || (q || (r && Is.first(l)))), a: S.View.same(l, u, v, two)) ->
  {Me.Read(u, b, j) == Me.Read(v, b, j) : O.Mu()}:
  match p q r l a:
    case True{} _ _ 0n Tuple{Tuple{x, _}, _}:
      %Equal.sym(U32, b, 1, Uw.u32.eq(b, 1, e1)) : {Me.Read(u, _, j) == Me.Read(v, _, j) : O.Mu()}
      O.buffer.read(u, v, 1, j, x)
    case True{} _ _ 1n+_ Tuple{x, _}:
      %Equal.sym(U32, b, 1, Uw.u32.eq(b, 1, e1)) : {Me.Read(u, _, j) == Me.Read(v, _, j) : O.Mu()}
      O.buffer.read(u, v, 1, j, x)
    case False{} True{} _ 0n Tuple{Tuple{_, Tuple{_, x}}, _}:
      %Equal.sym(U32, b, 3, Uw.u32.eq(b, 3, e3)) : {Me.Read(u, _, j) == Me.Read(v, _, j) : O.Mu()}
      O.buffer.read(u, v, 3, j, x)
    case False{} True{} _ 1n+_ Tuple{_, Tuple{x, _}}:
      %Equal.sym(U32, b, 3, Uw.u32.eq(b, 3, e3)) : {Me.Read(u, _, j) == Me.Read(v, _, j) : O.Mu()}
      O.buffer.read(u, v, 3, j, x)
    case False{} False{} True{} 0n Tuple{Tuple{_, Tuple{x, _}}, _}:
      %Equal.sym(U32, b, 2, Uw.u32.eq(b, 2, e2)) : {Me.Read(u, _, j) == Me.Read(v, _, j) : O.Mu()}
      O.buffer.read(u, v, 2, j, x)
    case False{} False{} True{} 1n+_ _:
      K.ff({Me.Read(u, b, j) == Me.Read(v, b, j) : O.Mu()}, h)
    case False{} False{} False{} _ _:
      K.ff({Me.Read(u, b, j) == Me.Read(v, b, j) : O.Mu()}, h)

# a word of control that a turn reads is a register, one of a frame, or one of the answer
def Own(+two: Nat, +i: U32) -> Data:
  Gc.Alt(V.In(V.Room(two), 16n, i), Gc.Alt(V.In(4n, V.Scans(two), i), V.In(2n, 4n, i)))

def own.to(k: Nat, +two: Nat, r: Yes(Ea.Reads(Gr.U(k))), l: Gc.Le(1n+k, Sl.Slice.links(two))) -> Own(two, Gr.U(k)):
  match k r:
    case 0n +h:
      K.ff(Own(two, 0), h)
    case 1n +h:
      K.ff(Own(two, 1), h)
    case 2n +h:
      K.ff(Own(two, 2), h)
    case 3n +h:
      K.ff(Own(two, 3), h)
    case 4n _:
      Inr{Inr{(0n, ({==}, {==}))}}
    case 5n _:
      Inr{Inr{(1n, ({==}, {==}))}}
    case 6n +h:
      K.ff(Own(two, 6), h)
    case 7n +h:
      K.ff(Own(two, 7), h)
    case 8n +h:
      K.ff(Own(two, 8), h)
    case 9n +h:
      K.ff(Own(two, 9), h)
    case 10n +h:
      K.ff(Own(two, 10), h)
    case 11n +h:
      K.ff(Own(two, 11), h)
    case 12n +h:
      K.ff(Own(two, 12), h)
    case 13n +h:
      K.ff(Own(two, 13), h)
    case 14n +h:
      K.ff(Own(two, 14), h)
    case 15n +h:
      K.ff(Own(two, 15), h)
    case 16n++p _:
      Inl{(p, (l, {==}))}

def own.of(+two: Nat, +i: U32, +f: {Nm.fits(Nu.n32(), Sl.Slice.links(two)) == True{} : Bool}, +r: Yes(Ea.Reads(i)), +h: Yes(U32.is_lt(i, Gr.U(Sl.Slice.links(two))))) -> Own(two, i):
  +k = U32.to_nat(i)
  +e = Fn.of(i)
  %Equal.sym(U32, i, Gr.U(k), e) : Own(two, _)
  own.to(k, two, (%e : Yes(Ea.Reads(_)); r), K.lt.le(k, Sl.Slice.links(two), (%Fn.to(Sl.Slice.links(two), f) : {Nat.is_lt(k, _) == True{} : Bool}; Q.lt.nat(i, Gr.U(Sl.Slice.links(two)), h))))

def reads.zero(+l: Nat, +two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +b: U32, +j: U32, +f: {Nm.fits(Nu.n32(), Sl.Slice.links(two)) == True{} : Bool}, +h: Yes(U32.is_eq(b, 0) && (Ea.Reads(j) && U32.is_lt(j, Gr.U(Sl.Slice.links(two))))), a: V.Like(l, two, u, v)) ->
  {Me.Read(u, b, j) == Me.Read(v, b, j) : O.Mu()}:
  +g = K.and.r(U32.is_eq(b, 0), Ea.Reads(j) && U32.is_lt(j, Gr.U(Sl.Slice.links(two))), h)
  V.like.reads(l, two, u, v, False{}, b, j, a, Inr{Inr{(Uw.u32.eq(b, 0, K.and.l(U32.is_eq(b, 0), Ea.Reads(j) && U32.is_lt(j, Gr.U(Sl.Slice.links(two))), h)),
    own.of(two, j, f, K.and.l(Ea.Reads(j), U32.is_lt(j, Gr.U(Sl.Slice.links(two))), g), K.and.r(Ea.Reads(j), U32.is_lt(j, Gr.U(Sl.Slice.links(two))), g)))}})

def reads.of(s: Bool, +l: Nat, +two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +b: U32, +j: U32, +f: {Nm.fits(Nu.n32(), Sl.Slice.links(two)) == True{} : Bool}, +e: {Shared(l, b) == s : Bool}, h: Yes(s || (U32.is_eq(b, 0) && (Ea.Reads(j) && U32.is_lt(j, Gr.U(Sl.Slice.links(two)))))), a: V.Like(l, two, u, v)) ->
  {Me.Read(u, b, j) == Me.Read(v, b, j) : O.Mu()}:
  match s a:
    case True{} Tuple{Tuple{g, _}, _}:
      reads.shared(U32.is_eq(b, 1), U32.is_eq(b, 3), U32.is_eq(b, 2), l, two, u, v, b, j, {==}, {==}, {==}, e, g)
    case False{} +a0:
      reads.zero(l, two, u, v, b, j, f, h, a0)

# Writes
# ------

def is.some(m: O.Mu(), h: Sigma<&2, &2, U32, x => {m == Some{x} : O.Mu()}>) -> Yes(Maybe.is_some(&2, U32, m)):
  match h:
    case Tuple{+x, +e}:
      %Equal.sym(O.Mu(), m, Some{x}, e) : Yes(Maybe.is_some(&2, U32, _))
      {==}

def write.zero(+l: Nat, +two: Nat, +v: Mm.Buffers, +b: U32, +j: U32, +s: Ends(l, two, v), +h: Yes(U32.is_eq(b, 0) && Room(two, j))) -> Yes(Maybe.is_some(&2, U32, Me.Read(v, b, j))):
  %Equal.sym(U32, b, 0, Uw.u32.eq(b, 0, K.and.l(U32.is_eq(b, 0), Room(two, j), h))) : Yes(Maybe.is_some(&2, U32, Me.Read(v, _, j)))
  is.some(Me.Read(v, 0, j), Sv.has.there(Mm.Buffers.at(v, 0), j, Gr.U(Sl.Slice.size(two)), s, K.and.r(U32.is_eq(b, 0), Room(two, j), h)))

def writes.of(s: Bool, +l: Nat, +two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +b: U32, +j: U32, +z: Ends(l, two, v), +e: {Shared(l, b) == s : Bool}, h: Yes(s || (U32.is_eq(b, 0) && Room(two, j))), a: V.Like(l, two, u, v), w: Yes(Maybe.is_some(&2, U32, Me.Read(u, b, j)))) ->
  Yes(Maybe.is_some(&2, U32, Me.Read(v, b, j))):
  match s a:
    case True{} Tuple{Tuple{g, _}, _}:
      Sm.some.yes(Me.Read(u, b, j), Me.Read(v, b, j), reads.shared(U32.is_eq(b, 1), U32.is_eq(b, 3), U32.is_eq(b, 2), l, two, u, v, b, j, {==}, {==}, {==}, e, g), w)
    case False{} _:
      write.zero(l, two, v, b, j, z, h)

# With the notes
# --------------

type Way is Data:
  Way{l: Nat, two: Nat, ps: O.Ps()}

def Fits(+two: Nat) -> Data:
  {Nm.fits(Nu.n32(), Sl.Slice.links(two)) == True{} : Bool}

def Mid(+l: Nat, +two: Nat, +ps: O.Ps(), +w: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, t => K.P2({O.Puts(ps, w) == Some{t} : O.Ms()}, K.P2(V.Like(l, two, t, v), Ends(l, two, v)))>

def Seen(q: Way, ts: T.Touches(), w: Mm.Buffers, v: Mm.Buffers) -> Data:
  match q:
    case Way{+l, +two, +ps}:
      K.P2(K.P2(O.Frees(ps, ts), K.P2(Yes(Fit(l, two, ts)), Fits(two))), Mid(l, two, ps, w, v))

def seen.reads(+q: Way, +ts: T.Touches(), +c: U32, +j: U32, +w: Mm.Buffers, +v: Mm.Buffers, +a: Seen(q, ts, w, v), +g: St.In(T.Touch{False{}, c, j}, ts)) -> {Me.Read(w, c, j) == Me.Read(v, c, j) : O.Mu()}:
  match q a:
    case Way{+l, +two, +ps} Tuple{Tuple{+f, Tuple{+o, +y}}, Tuple{+t, Tuple{+e, Tuple{+k, _}}}}:
      Equal.trans(O.Mu(), Me.Read(w, c, j), Me.Read(t, c, j), Me.Read(v, c, j), O.puts.reads(ps, ts, c, j, w, t, f, e, g), reads.of(Shared(l, c), l, two, t, v, c, j, y, {==}, fit.at(ts, l, two, T.Touch{False{}, c, j}, o, g), k))

def Goal(+q: Way, +ts: T.Touches(), +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +z: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, v2 => K.P2({Me.Write(v, c, j, y) == Some{v2} : O.Ms()}, Seen(q, ts, z, v2))>

def seen.join(+l: Nat, +two: Nat, +ps: O.Ps(), +ts: T.Touches(), +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +z: Mm.Buffers, +t2: Mm.Buffers, f: O.Frees(ps, ts), o: K.P2(Yes(Fit(l, two, ts)), Fits(two)), e: {O.Puts(ps, z) == Some{t2} : O.Ms()}, +s: Ends(l, two, v), h: V.Wrote3(l, two, v, c, j, y, t2)) ->
  Goal(Way{l, two, ps}, ts, v, c, j, y, z):
  match h:
    case Tuple{+v2, Tuple{+r, k}}:
      (v2, (r, ((f, o), (t2, (e, (k, Equal.trans(O.Mu(), W.Size(v2, 0), W.Size(v, 0), Some{Gr.U(Sl.Slice.size(two))}, W.size(v, c, j, y, v2, 0, r), s)))))))

def seen.put(+l: Nat, +two: Nat, +ps: O.Ps(), +ts: T.Touches(), +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +z: Mm.Buffers, +t: Mm.Buffers, +f: O.Frees(ps, ts), +o: Yes(Fit(l, two, ts)), +x: Fits(two), +k: V.Like(l, two, t, v), +s: Ends(l, two, v), +g: St.In(T.Touch{True{}, c, j}, ts), h: O.Wrote2(ps, t, c, j, y, z)) ->
  Goal(Way{l, two, ps}, ts, v, c, j, y, z):
  match h:
    case Tuple{+t2, Tuple{+r, e}}:
      +w = Nc.wrote.of(t, c, j, y, t2, r)
      seen.join(l, two, ps, ts, v, c, j, y, z, t2, f, (o, x), e, s, V.like.write(l, two, t, v, c, j, y, t2, k, K.p2.fst(Sm.Wrote(t, c, j, y, t2), Yes(Maybe.is_some(&2, U32, Me.Read(t, c, j))), w),
        Sm.writes(Mm.Buffers.at(v, c), v, c, j, y, {==}, writes.of(Shared(l, c), l, two, t, v, c, j, s, {==}, fit.at(ts, l, two, T.Touch{True{}, c, j}, o, g), k, K.p2.snd(Sm.Wrote(t, c, j, y, t2), Yes(Maybe.is_some(&2, U32, Me.Read(t, c, j))), w)))))

def seen.writes(+q: Way, +ts: T.Touches(), +c: U32, +j: U32, +y: U32, +w: Mm.Buffers, +v: Mm.Buffers, +z: Mm.Buffers, +a: Seen(q, ts, w, v), +g: St.In(T.Touch{True{}, c, j}, ts), +p: {Me.Write(w, c, j, y) == Some{z} : O.Ms()}) -> Goal(q, ts, v, c, j, y, z):
  match q a:
    case Way{+l, +two, +ps} Tuple{Tuple{+f, Tuple{+o, +x}}, Tuple{+t, Tuple{+e, Tuple{+k, +s}}}}:
      seen.put(l, two, ps, ts, v, c, j, y, z, t, f, o, x, k, s, g, O.puts.writes(ps, ts, c, j, y, w, t, z, f, e, g, p))

# The words that the lane noted
# -----------------------------

# the rule q lets nobody load or store the word a
def Bar(+q: Ck.Rule, +a: Nat) -> Data:
  Gc.And(Gc.And({Ck.Ok(q, a) == False{} : Bool}, {Ck.Put.ok(q, a) == False{} : Bool}), {Nm.fits(Nu.n32(), Nat.add(Nat.double(a), 1n)) == True{} : Bool})

def Bars(ys: N.Halfs(), +q: Ck.Rule, +a: Nat) -> Data:
  match ys:
    case Nil{}:
      Unit
    case Con{_, rest}:
      Gc.And(Bar(q, a), Bars(rest, q, 1n+a))

# none of the words that Notes.put writes
def Barred(ys: N.Halfs(), +n: Nat, +s: S.Space, +q: Ck.Rule) -> Data:
  match ys:
    case Nil{}:
      Unit
    case Con{+h, +rest}:
      Gc.And(Bars(Con{h, rest}, q, S.Space.watch(s, n)), Bar(q, Nat.sub(S.Space.watch(s, 0n), 1n)))

def half.zero(a: Nat) -> {Q.half(Nat.add(Nat.double(a), 0n)) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, x => 1n+x, Q.half(Nat.add(Nat.double(p), 0n)), p, half.zero(p))

def half.one(a: Nat) -> {Q.half(Nat.add(Nat.double(a), 1n)) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, x => 1n+x, Q.half(Nat.add(Nat.double(p), 1n)), p, half.one(p))

def le.zero(a: Nat) -> {Nat.is_le(Nat.add(a, 0n), Nat.add(a, 1n)) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      le.zero(p)

def le.self(a: Nat) -> {Nat.is_le(a, Nat.add(Nat.double(a), 1n)) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      K.le.succ(p, Nat.add(Nat.double(p), 1n), le.self(p))

def shifted(+m: Nat, +f: {Nm.fits(Nu.n32(), m) == True{} : Bool}) -> {U32.shrn(Gr.U(m), 1n) == Gr.U(Q.half(m)) : U32}:
  %Nm.u32.from(m) : {U32.shrn(_, 1n) == Gr.U(Q.half(m)) : U32}
  %Nm.u32.from(Q.half(m)) : {U32.shrn(U32.from_nat(m), 1n) == _ : U32}
  Uw.shrn(1n, m, f)

def halved(+m: Nat, +a: Nat, +x: U32, +e: {Gr.U(m) == x : U32}, +f: {Nm.fits(Nu.n32(), m) == True{} : Bool}, +g: {Nm.fits(Nu.n32(), a) == True{} : Bool}, +h: {Q.half(m) == a : Nat}) -> {Mo.Word.of(x) == a : Nat}:
  %e : {Mo.Word.of(_) == a : Nat}
  %Equal.sym(U32, U32.shrn(Gr.U(m), 1n), Gr.U(Q.half(m)), shifted(m, f)) : {U32.to_nat(_) == a : Nat}
  %Equal.sym(Nat, Q.half(m), a, h) : {U32.to_nat(Gr.U(_)) == a : Nat}
  Fn.to(a, g)

def add.at(+a: Nat, +p: Nat) -> {Gr.U(Nat.add(Nat.double(a), p)) == U32.add(Ls.At(a), Gr.U(p)) : U32}:
  %Equal.sym(U32, Ls.At(a), Gr.U(Nat.double(a)), Ls.at.u(a)) : {Gr.U(Nat.add(Nat.double(a), p)) == U32.add(_, Gr.U(p)) : U32}
  Gr.nat(Nat.double(a), p)

def word.of(+a: Nat, +p: Nat, +f: {Nm.fits(Nu.n32(), Nat.add(Nat.double(a), p)) == True{} : Bool}, +g: {Nm.fits(Nu.n32(), a) == True{} : Bool}, +h: {Q.half(Nat.add(Nat.double(a), p)) == a : Nat}) -> {Mo.Word.of(U32.add(Ls.At(a), Gr.U(p))) == a : Nat}:
  halved(Nat.add(Nat.double(a), p), a, U32.add(Ls.At(a), Gr.U(p)), add.at(a, p), f, g, h)

def word.lo(+a: Nat, +f: {Nm.fits(Nu.n32(), Nat.add(Nat.double(a), 1n)) == True{} : Bool}) -> {Mo.Word.of(U32.add(Ls.At(a), 0)) == a : Nat}:
  word.of(a, 0n, Nm.fits.le(Nu.n32(), Nat.add(Nat.double(a), 0n), Nat.add(Nat.double(a), 1n), le.zero(Nat.double(a)), f), Nm.fits.le(Nu.n32(), a, Nat.add(Nat.double(a), 1n), le.self(a), f), half.zero(a))

def word.hi(+a: Nat, +f: {Nm.fits(Nu.n32(), Nat.add(Nat.double(a), 1n)) == True{} : Bool}) -> {Mo.Word.of(U32.add(Ls.At(a), 1)) == a : Nat}:
  word.of(a, 1n, f, Nm.fits.le(Nu.n32(), a, Nat.add(Nat.double(a), 1n), le.self(a), f), half.one(a))

def clash(+q: Ck.Rule, w: Bool, +c: U32, +j: U32, +i: U32, +a: Nat, +ew: {Mo.Word.of(i) == a : Nat}, +e1: {c == 1 : U32}, +e2: {j == i : U32}, +no: {Ck.Ok(q, a) == False{} : Bool}, +np: {Ck.Put.ok(q, a) == False{} : Bool}, h: Yes(Mo.Touch.may(q, T.Touch{w, c, j}))) -> Empty:
  match w:
    case True{}:
      +h1 : Yes(Ck.Put.ok(q, Mo.Word.of(j))) = (%e1 : Yes(Bool.not(U32.is_eq(_, 1)) || Ck.Put.ok(q, Mo.Word.of(j))); h)
      +h2 : Yes(Ck.Put.ok(q, Mo.Word.of(i))) = (%e2 : Yes(Ck.Put.ok(q, Mo.Word.of(_))); h1)
      +h3 : Yes(Ck.Put.ok(q, a)) = (%ew : Yes(Ck.Put.ok(q, _)); h2)
      K.ff(Empty, (%np : Yes(_); h3))
    case False{}:
      +h1 : Yes(Ck.Ok(q, Mo.Word.of(j))) = (%e1 : Yes(Bool.not(U32.is_eq(_, 1)) || Ck.Ok(q, Mo.Word.of(j))); h)
      +h2 : Yes(Ck.Ok(q, Mo.Word.of(i))) = (%e2 : Yes(Ck.Ok(q, Mo.Word.of(_))); h1)
      +h3 : Yes(Ck.Ok(q, a)) = (%ew : Yes(Ck.Ok(q, _)); h2)
      K.ff(Empty, (%no : Yes(_); h3))

def apart.if(b: Bool, +q: Ck.Rule, +w: Bool, +c: U32, +j: U32, +i: U32, +a: Nat, +ew: {Mo.Word.of(i) == a : Nat}, +e: {Nc.Is.at(c, j, 1, i) == b : Bool}, +no: {Ck.Ok(q, a) == False{} : Bool}, +np: {Ck.Put.ok(q, a) == False{} : Bool}, h: Yes(Mo.Touch.may(q, T.Touch{w, c, j}))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, clash(q, w, c, j, i, a, ew, Uw.u32.eq(c, 1, K.and.l(U32.is_eq(c, 1), U32.is_eq(j, i), e)), Uw.u32.eq(j, i, K.and.r(U32.is_eq(c, 1), U32.is_eq(j, i), e)), no, np, h))
    case False{}:
      {==}

# no touch is a half of the word a
def free.one(ts: T.Touches(), +q: Ck.Rule, +i: U32, +a: Nat, +ew: {Mo.Word.of(i) == a : Nat}, +no: {Ck.Ok(q, a) == False{} : Bool}, +np: {Ck.Put.ok(q, a) == False{} : Bool}, +h: Yes(Mo.Touches.may(q, ts))) -> Nc.Free(ts, 1, i):
  match ts:
    case Nil{}:
      Unit{}
    case Con{T.Touch{+w, +c, +j}, +rest}:
      (apart.if(Nc.Is.at(c, j, 1, i), q, w, c, j, i, a, ew, {==}, no, np, K.and.l(Mo.Touch.may(q, T.Touch{w, c, j}), Mo.Touches.may(q, rest), h)), free.one(rest, q, i, a, ew, no, np, K.and.r(Mo.Touch.may(q, T.Touch{w, c, j}), Mo.Touches.may(q, rest), h)))

def frees.last(+a: Nat, +x: U32, +ts: T.Touches(), +q: Ck.Rule, b: Bar(q, a), +h: Yes(Mo.Touches.may(q, ts))) -> O.Frees([On.Cell(a, 0, x)], ts):
  match b:
    case Tuple{Tuple{+no, +np}, +f}:
      (free.one(ts, q, U32.add(Ls.At(a), 0), a, word.lo(a, f), no, np, h), Unit{})

def frees.halves(ys: N.Halfs(), +a: Nat, +ts: T.Touches(), +q: Ck.Rule, +last: O.Ps(), b: Bars(ys, q, a), +h: Yes(Mo.Touches.may(q, ts)), g: O.Frees(last, ts)) -> O.Frees(List.append(&2, Nc.Note, On.Halves(ys, a), last), ts):
  match ys b:
    case Nil{} _:
      g
    case Con{N.Half{+lo, +hi}, rest} Tuple{Tuple{Tuple{+no, +np}, +f}, r}:
      (free.one(ts, q, U32.add(Ls.At(a), 0), a, word.lo(a, f), no, np, h), (free.one(ts, q, U32.add(Ls.At(a), 1), a, word.hi(a, f), no, np, h), frees.halves(rest, 1n+a, ts, q, last, r, h, g)))

# LEMMA: a turn that keeps the rule touches none of the words that the lane noted
def frees(ys: N.Halfs(), +n: Nat, +s: S.Space, +ts: T.Touches(), +q: Ck.Rule, b: Barred(ys, n, s, q), +h: Yes(Mo.Touches.may(q, ts))) -> O.Frees(On.Notes(ys, n, s), ts):
  match ys b:
    case Nil{} _:
      Unit{}
    case Con{+y, +rest} Tuple{b1, b2}:
      +a = Nat.sub(S.Space.watch(s, 0n), 1n)
      +x = Gr.U(Nat.add(n, 1n+List.length(&2, N.Half, rest)))
      frees.halves(Con{y, rest}, S.Space.watch(s, n), ts, q, [On.Cell(a, 0, x)], b1, h, frees.last(a, x, ts, q, b2, h))

# One code on both sides
# ----------------------

# the lane l sees v where the walk is at w, with ys noted behind n others, as Sees of lanes_scan_view.bend, and v is as long as a slice
def Sees(+l: Nat, +two: Nat, +ys: N.Halfs(), +n: Nat, +s: S.Space, +w: Mm.Buffers, +v: Mm.Buffers) -> Data:
  K.P2(V.Sees(l, two, ys, n, s, w, v), Ends(l, two, v))

def After(+l: Nat, +two: Nat, +ys: N.Halfs(), +n: Nat, +s: S.Space, +ws: List<&2, U32>, +w2: Mm.Buffers, r: Maybe<&2, Me.St>) -> Data:
  Sigma<&2, &2, Mm.Buffers, v2 => K.P2({r == Some{Me.St{ws, v2}} : Maybe<&2, Me.St>}, Sees(l, two, ys, n, s, w2, v2))>

def seen.to(+l: Nat, +two: Nat, +ys: N.Halfs(), +n: Nat, +s: S.Space, +ts: T.Touches(), +w: Mm.Buffers, +v: Mm.Buffers, f: O.Frees(On.Notes(ys, n, s), ts), o: Yes(Fit(l, two, ts)), x: Fits(two), h: Sees(l, two, ys, n, s, w, v)) -> Seen(Way{l, two, On.Notes(ys, n, s)}, ts, w, v):
  match h:
    case Tuple{Tuple{+t, Tuple{e, a}}, z}:
      ((f, (o, x)), (t, (Equal.trans(O.Ms(), O.Puts(On.Notes(ys, n, s), w), N.Notes.put(ys, n, s, w), Some{t}, Equal.sym(O.Ms(), N.Notes.put(ys, n, s, w), O.Puts(On.Notes(ys, n, s), w), On.notes(ys, n, s, w)), e), (a, z))))

def turn.of(+l: Nat, +two: Nat, +ys: N.Halfs(), +n: Nat, +s: S.Space, +ts: T.Touches(), +ws: List<&2, U32>, +w2: Mm.Buffers, +r: Maybe<&2, Me.St>, h: Lc.Res(~Way, ~Seen, Way{l, two, On.Notes(ys, n, s)}, ts, r, Me.St{ws, w2})) -> After(l, two, ys, n, s, ws, w2, r):
  match h:
    case Tuple{+v2, Tuple{e, Tuple{_, Tuple{+t, Tuple{+p, Tuple{a, z}}}}}}:
      (v2, (e, ((t, (Equal.trans(O.Ms(), N.Notes.put(ys, n, s, w2), O.Puts(On.Notes(ys, n, s), w2), Some{t}, On.notes(ys, n, s, w2), p), a)), z)))

# LEMMA, for any code: it touches only words that fit, and keeps a rule that bars the notes
def code(+l: Nat, +two: Nat, +ys: N.Halfs(), +n: Nat, +s: S.Space, +c: Sh.Code, +vs: List<&2, U32>, +ws: List<&2, U32>, +w: Mm.Buffers, +v: Mm.Buffers, +w2: Mm.Buffers, +q: Ck.Rule, h: Sees(l, two, ys, n, s, w, v), +run: {Me.Code.run(c, 0, 0, 0, vs, w) == Some{Me.St{ws, w2}} : Maybe<&2, Me.St>}, +x: Fits(two),
  +f: Yes(Fit(l, two, T.Code.touches(c, 0, 0, 0, vs, w))), +m: Yes(Mo.Touches.may(q, T.Code.touches(c, 0, 0, 0, vs, w))), b: Barred(ys, n, s, q)) -> After(l, two, ys, n, s, ws, w2, Me.Code.run(c, 0, 0, 0, vs, v)):
  +ts = T.Code.touches(c, 0, 0, 0, vs, w)
  turn.of(l, two, ys, n, s, ts, ws, w2, Me.Code.run(c, 0, 0, 0, vs, v), Lc.code(~Way, ~Seen, ~seen.reads, ~seen.writes, Way{l, two, On.Notes(ys, n, s)}, c, 0, 0, 0, vs, ts, w, v, Me.St{ws, w2}, run, Tl.subs.all(ts), seen.to(l, two, ys, n, s, ts, w, v, frees(ys, n, s, ts, q, b, m), f, x, h)))
