# What one turn of a lane touches
# ===============================
#
# ONE TYPE for all kinds of turns. Touches(n, x, zs): the pass of the loop that the lane n does from x reads and writes only in the zones zs (./zones.bend; a zone says whether it may be written). The owner of a kind of turn
# gives it once, with zones from the premises of that turn: the words of its slice, its frame, its nursery, a record, a cell that its words name. It has two uses:
#   Stay    no two lanes meet in one dispatch. LEMMA wider: zs is in the zones that one deal of the state gives the lane
#   Saved   the state holds again after the turn. LEMMA stays: each word that no zone lets the turn write is as before
# LEMMA slice: a turn is often known on the view of the lane, where control is its slice. Then the pass touches the same zones, those of control moved to the slice.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../group.bend as G
import ./together.bend as T
import ./zones.bend as Zo
import ./slice.bend as Sc
import ./slice_touched.bend as Sl
import ./slice_zones.bend as Zn
import ./group_turn.bend as Gt
import ./passes.bend as Pa
import ./passes_count.bend as Pc
import ./spared.bend as Sp

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the touches of the pass from x on, reads and writes
def Of(+n: U32, +x: Me.St) -> T.Touches():
  T.Code.touches(Pa.Pass(), n, 0, 0, C.St.vs(x), C.St.bs(x))

# THE TYPE
def Touches(+n: U32, +x: Me.St, +zs: Zo.Zones()) -> Data:
  Zo.Inside(Of(n, x), zs)

# Words that stay
# ---------------

# whether the turn may write the word j of the buffer b
def Writes(+zs: Zo.Zones(), +b: U32, +j: U32) -> Bool:
  Zo.Zones.have(zs, T.Touch{True{}, b, j})

def apart.if(q: Bool, p: Bool, +c: U32, +i: U32, +b: U32, +j: U32, +zs: Zo.Zones(), +e: {U32.is_eq(b, c) == q : Bool}, +f: {U32.is_eq(j, i) == p : Bool}, +h: Yes(Zo.Zones.have(zs, T.Touch{True{}, c, i})), +n: {Writes(zs, b, j) == False{} : Bool}) -> Yes(Bool.or(Bool.not(q), Bool.not(p))):
  match q p:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      Equal.trans(Bool, False{}, Writes(zs, b, j), True{}, Equal.sym(Bool, Writes(zs, b, j), False{}, n),
        (%Equal.sym(U32, b, c, Q.eq.of(b, c, e)) : Yes(Zo.Zones.have(zs, T.Touch{True{}, _, j})); (%Equal.sym(U32, j, i, Q.eq.of(j, i, f)) : Yes(Zo.Zones.have(zs, T.Touch{True{}, c, _})); h)))

def touch.spares(w: Bool, +c: U32, +i: U32, +b: U32, +j: U32, +zs: Zo.Zones(), +h: Yes(Zo.Zones.have(zs, T.Touch{w, c, i})), +n: {Writes(zs, b, j) == False{} : Bool}) -> Yes(Sp.Touch.spares(T.Touch{w, c, i}, b, j)):
  match w:
    case False{}:
      {==}
    case True{}:
      apart.if(U32.is_eq(b, c), U32.is_eq(j, i), c, i, b, j, zs, {==}, {==}, h, n)

def spares(ts: T.Touches(), +zs: Zo.Zones(), +b: U32, +j: U32, +n: {Writes(zs, b, j) == False{} : Bool}, h: Zo.Inside(ts, zs)) -> Yes(Sp.Spares(ts, b, j)):
  match ts h:
    case Nil{} _:
      {==}
    case Con{T.Touch{+w, +c, +i}, +rest} Tuple{+a, r}:
      K.and.i(Sp.Touch.spares(T.Touch{w, c, i}, b, j), Sp.Spares(rest, b, j), touch.spares(w, c, i, b, j, zs, a, n), spares(rest, zs, b, j, n, r))

# LEMMA: a word that the turn may not write is as before, and its buffer has the same size
def stays(+n: U32, +x: Me.St, +y: Me.St, +zs: Zo.Zones(), +b: U32, +j: U32, +run: {Me.Code.run(Pa.Pass(), n, 0, 0, C.St.vs(x), C.St.bs(x)) == Some{y} : Maybe<&2, Me.St>}, h: Touches(n, x, zs), +o: {Writes(zs, b, j) == False{} : Bool}) -> Sp.Same(C.St.bs(x), C.St.bs(y), b, j):
  Sp.code(Pa.Pass(), n, 0, 0, C.St.vs(x), C.St.bs(x), y, b, j, run, spares(Of(n, x), zs, b, j, o, h))

# More zones
# ----------

# all words of z are in y, and y lets them be written when z does
def Zone.within(z: Zo.Zone, y: Zo.Zone) -> Bool:
  match z y:
    case Zo.Zone{v, b, +a, n} Zo.Zone{w, c, +d, m}:
      U32.is_eq(b, c) && ((Bool.not(v) || w) && (Nat.is_le(d, a) && Nat.is_le(Nat.add(a, n), Nat.add(d, m))))

def Zone.in(+z: Zo.Zone, ys: Zo.Zones()) -> Bool:
  match ys:
    case Nil{}:
      False{}
    case Con{y, rest}:
      Zone.within(z, y) || Zone.in(z, rest)

def Zones.within(zs: Zo.Zones(), +ys: Zo.Zones()) -> Bool:
  match zs:
    case Nil{}:
      True{}
    case Con{z, rest}:
      Zone.in(z, ys) && Zones.within(rest, ys)

def may(t: Bool, v: Bool, w: Bool, a: Yes(Bool.not(t) || v), b: Yes(Bool.not(v) || w)) -> Yes(Bool.not(t) || w):
  match t v:
    case False{} _:
      {==}
    case True{} True{}:
      b
    case True{} False{}:
      K.ff(Yes(w), a)

def has.within(z: Zo.Zone, y: Zo.Zone, t: T.Touch, +h: Yes(Zone.within(z, y)), +g: Yes(Zo.Zone.has(z, t))) -> Yes(Zo.Zone.has(y, t)):
  match z y t:
    case Zo.Zone{+v, +b, +a, +n} Zo.Zone{+w, +c, +d, +m} T.Touch{+u, +e, +i}:
      +k = U32.to_nat(i)
      +H2 = (Bool.not(v) || w) && (Nat.is_le(d, a) && Nat.is_le(Nat.add(a, n), Nat.add(d, m)))
      +G2 = (Bool.not(u) || v) && (Nat.is_le(a, k) && Nat.is_lt(k, Nat.add(a, n)))
      +h2 = K.and.r(U32.is_eq(b, c), H2, h)
      +g2 = K.and.r(U32.is_eq(e, b), G2, g)
      +h3 = K.and.r(Bool.not(v) || w, Nat.is_le(d, a) && Nat.is_le(Nat.add(a, n), Nat.add(d, m)), h2)
      +g3 = K.and.r(Bool.not(u) || v, Nat.is_le(a, k) && Nat.is_lt(k, Nat.add(a, n)), g2)
      K.and.i(U32.is_eq(e, c), (Bool.not(u) || w) && (Nat.is_le(d, k) && Nat.is_lt(k, Nat.add(d, m))), (%Q.eq.of(b, c, K.and.l(U32.is_eq(b, c), H2, h)) : Yes(U32.is_eq(e, _)); K.and.l(U32.is_eq(e, b), G2, g)),
        K.and.i(Bool.not(u) || w, Nat.is_le(d, k) && Nat.is_lt(k, Nat.add(d, m)), may(u, v, w, K.and.l(Bool.not(u) || v, Nat.is_le(a, k) && Nat.is_lt(k, Nat.add(a, n)), g2), K.and.l(Bool.not(v) || w, Nat.is_le(d, a) && Nat.is_le(Nat.add(a, n), Nat.add(d, m)), h2)),
          K.and.i(Nat.is_le(d, k), Nat.is_lt(k, Nat.add(d, m)), K.le.trans(d, a, k, K.and.l(Nat.is_le(d, a), Nat.is_le(Nat.add(a, n), Nat.add(d, m)), h3), K.and.l(Nat.is_le(a, k), Nat.is_lt(k, Nat.add(a, n)), g3)),
            K.le.lt(k, Nat.add(d, m), K.le.trans(1n+k, Nat.add(a, n), Nat.add(d, m), K.lt.le(k, Nat.add(a, n), K.and.r(Nat.is_le(a, k), Nat.is_lt(k, Nat.add(a, n)), g3)), K.and.r(Nat.is_le(d, a), Nat.is_le(Nat.add(a, n), Nat.add(d, m)), h3))))))

def or.left(s: Bool, +S: Bool, h: Yes(s)) -> Yes(s || S):
  match s:
    case True{}:
      {==}
    case False{}:
      K.ff(Yes(S), h)

def or.right(s: Bool, +S: Bool, h: Yes(S)) -> Yes(s || S):
  match s:
    case True{}:
      {==}
    case False{}:
      h

def zone.or(q: Bool, +r: Bool, +s: Bool, +S: Bool, h: Yes(q || r), f: Yes(q) -> Yes(s), g: Yes(r) -> Yes(S)) -> Yes(s || S):
  match q:
    case True{}:
      or.left(s, S, f({==}))
    case False{}:
      or.right(s, S, g(h))

def zone.in(ys: Zo.Zones(), +z: Zo.Zone, +t: T.Touch, h: Yes(Zone.in(z, ys)), +g: Yes(Zo.Zone.has(z, t))) -> Yes(Zo.Zones.have(ys, t)):
  match ys:
    case Nil{}:
      K.ff(Yes(Zo.Zones.have(Nil{}, t)), h)
    case Con{+y, +rest}:
      zone.or(Zone.within(z, y), Zone.in(z, rest), Zo.Zone.has(y, t), Zo.Zones.have(rest, t), h, +a => has.within(z, y, t, a, g), a => zone.in(rest, z, t, a, g))

def or.case(q: Bool, +r: Bool, -P: Data, h: Yes(q || r), f: Yes(q) -> P, g: Yes(r) -> P) -> P:
  match q:
    case True{}:
      f({==})
    case False{}:
      g(h)

def have.within(zs: Zo.Zones(), +ys: Zo.Zones(), +t: T.Touch, +h: Yes(Zones.within(zs, ys)), g: Yes(Zo.Zones.have(zs, t))) -> Yes(Zo.Zones.have(ys, t)):
  match zs:
    case Nil{}:
      K.ff(Yes(Zo.Zones.have(ys, t)), g)
    case Con{+z, +rest}:
      or.case(Zo.Zone.has(z, t), Zo.Zones.have(rest, t), Yes(Zo.Zones.have(ys, t)), g, +a => zone.in(ys, z, t, K.and.l(Zone.in(z, ys), Zones.within(rest, ys), h), a), a => have.within(rest, ys, t, K.and.r(Zone.in(z, ys), Zones.within(rest, ys), h), a))

def inside.within(ts: T.Touches(), +zs: Zo.Zones(), +ys: Zo.Zones(), +h: Yes(Zones.within(zs, ys)), g: Zo.Inside(ts, zs)) -> Zo.Inside(ts, ys):
  match ts g:
    case Nil{} _:
      Unit{}
    case Con{+t, +rest} Tuple{a, r}:
      (have.within(zs, ys, t, h, a), inside.within(rest, zs, ys, h, r))

# LEMMA: the zones of the turn are in others, as those that a deal gives the lane
def wider(+n: U32, +x: Me.St, +zs: Zo.Zones(), +ys: Zo.Zones(), +h: Yes(Zones.within(zs, ys)), g: Touches(n, x, zs)) -> Touches(n, x, ys):
  inside.within(Of(n, x), zs, ys, h, g)

# From the view of the lane
# -------------------------

# the zones on the view, where the slice starts at the word start of control
def Shift(zs: Zo.Zones(), +start: Nat) -> Zo.Zones():
  match zs:
    case Nil{}:
      Nil{}
    case Con{Zo.Zone{w, +b, +a, n}, rest}:
      Con{Zo.Zone{w, b, Bool.pick(Nat, U32.is_eq(b, 0), Nat.add(start, a), a), n}, Shift(rest, start)}

# they are of the buffers that there are, and those of control are in the slice, which has size words
def Zone.fits(+b: U32, +a: Nat, +n: Nat, +size: Nat) -> Bool:
  Sc.Buffer.is_known(b) && (Bool.not(U32.is_eq(b, 0)) || Nat.is_le(Nat.add(a, n), size))

def In.slice(zs: Zo.Zones(), +size: Nat) -> Bool:
  match zs:
    case Nil{}:
      True{}
    case Con{Zo.Zone{_, +b, +a, +n}, rest}:
      Zone.fits(b, a, n, size) && In.slice(rest, size)

def slot.is(+c: U32, +d: U32, +start: U32, +i: U32, e: Yes(U32.is_eq(c, d)), h: {Sc.Slot(d, start, i) == i : U32}) -> {Sc.Slot(c, start, i) == i : U32}:
  %Equal.sym(U32, c, d, Q.eq.of(c, d, e)) : {Sc.Slot(_, start, i) == i : U32}
  h

def slot.other(+c: U32, +start: U32, +i: U32, k: Yes(Sc.Buffer.is_known(c)), h: {U32.is_eq(c, 0) == False{} : Bool}) -> {Sc.Slot(c, start, i) == i : U32}:
  or.case(U32.is_eq(c, 0), U32.is_eq(c, 1) || (U32.is_eq(c, 2) || U32.is_eq(c, 3)), {Sc.Slot(c, start, i) == i : U32}, k, e => K.ff({Sc.Slot(c, start, i) == i : U32}, Equal.trans(Bool, False{}, U32.is_eq(c, 0), True{}, Equal.sym(Bool, U32.is_eq(c, 0), False{}, h), e)),
    k1 => or.case(U32.is_eq(c, 1), U32.is_eq(c, 2) || U32.is_eq(c, 3), {Sc.Slot(c, start, i) == i : U32}, k1, e => slot.is(c, 1, start, i, e, {==}),
      k2 => or.case(U32.is_eq(c, 2), U32.is_eq(c, 3), {Sc.Slot(c, start, i) == i : U32}, k2, e => slot.is(c, 2, start, i, e, {==}), e => slot.is(c, 3, start, i, e, {==}))))

# the word i of the slice, as a number
def place(+start: Nat, +size: Nat, +i: U32, +f: Pc.Fits(Nat.add(start, size)), +l: Yes(Nat.is_le(U32.to_nat(i), size))) -> {U32.to_nat(U32.add(Gr.U(start), i)) == Nat.add(start, U32.to_nat(i)) : Nat}:
  +k = U32.to_nat(i)
  +e = Pc.to.u(start, N.fits.add(Nu.n32(), start, size, f))
  Equal.trans(Nat, U32.to_nat(U32.add(Gr.U(start), i)), Nat.add(U32.to_nat(Gr.U(start)), k), Nat.add(start, k),
    Zn.add.nat(Gr.U(start), i, (%Equal.sym(Nat, U32.to_nat(Gr.U(start)), start, e) : Yes(N.fits(Nu.n32(), Nat.add(_, k))); N.fits.le(Nu.n32(), Nat.add(start, k), Nat.add(start, size), K.le.mono(start, k, size, l), f))),
    Equal.cong(Nat, Nat, z => Nat.add(z, k), U32.to_nat(Gr.U(start)), start, e))

def le.next(n: Nat) -> Yes(Nat.is_le(n, 1n+n)):
  match n:
    case 0n:
      {==}
    case 1n+p:
      le.next(p)

def fits.size(+start: Nat, +size: Nat, f: Pc.Fits(Nat.add(start, size))) -> Pc.Fits(size):
  N.fits.part(start, Nu.n32(), size, f)

def moved.if(q: Bool, +w: Bool, +b: U32, +a: Nat, +n: Nat, +v: Bool, +c: U32, +i: U32, +start: Nat, +size: Nat, +f: Pc.Fits(Nat.add(start, size)), +kn: Yes(Sc.Buffer.is_known(b)), +e: {U32.is_eq(b, 0) == q : Bool}, +o: Yes(Bool.not(q) || Nat.is_le(Nat.add(a, n), size)), +h: Yes(Zo.Zone.has(Zo.Zone{w, b, a, n}, T.Touch{v, c, i}))) ->
  Yes(Zo.Zone.has(Zo.Zone{w, b, Bool.pick(Nat, q, Nat.add(start, a), a), n}, T.Touch{v, c, Sc.Slot(c, Gr.U(start), i)})):
  match q:
    case False{}:
      +R = (Bool.not(v) || w) && (Nat.is_le(a, U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), Nat.add(a, n)))
      %Equal.sym(U32, Sc.Slot(c, Gr.U(start), i), i, slot.other(c, Gr.U(start), i, (%Equal.sym(U32, c, b, Q.eq.of(c, b, K.and.l(U32.is_eq(c, b), R, h))) : Yes(Sc.Buffer.is_known(_)); kn), (%Equal.sym(U32, c, b, Q.eq.of(c, b, K.and.l(U32.is_eq(c, b), R, h))) : {U32.is_eq(_, 0) == False{} : Bool}; e))) : Yes(Zo.Zone.has(Zo.Zone{w, b, a, n}, T.Touch{v, c, _}))
      h
    case True{}:
      +k = U32.to_nat(i)
      +R = (Bool.not(v) || w) && (Nat.is_le(a, k) && Nat.is_lt(k, Nat.add(a, n)))
      +h2 = K.and.r(U32.is_eq(c, b), R, h)
      +h3 = K.and.r(Bool.not(v) || w, Nat.is_le(a, k) && Nat.is_lt(k, Nat.add(a, n)), h2)
      +lt = K.lt.le(k, Nat.add(a, n), K.and.r(Nat.is_le(a, k), Nat.is_lt(k, Nat.add(a, n)), h3))
      +c0 = Equal.trans(U32, c, b, 0, Q.eq.of(c, b, K.and.l(U32.is_eq(c, b), R, h)), Q.eq.of(b, 0, e))
      %Equal.sym(U32, c, 0, c0) : Yes(Zo.Zone.has(Zo.Zone{w, b, Nat.add(start, a), n}, T.Touch{v, _, Sc.Slot(_, Gr.U(start), i)}))
      %Equal.sym(U32, b, 0, Q.eq.of(b, 0, e)) : Yes(Zo.Zone.has(Zo.Zone{w, _, Nat.add(start, a), n}, T.Touch{v, 0, U32.add(Gr.U(start), i)}))
      %Equal.sym(Nat, U32.to_nat(U32.add(Gr.U(start), i)), Nat.add(start, k), place(start, size, i, f, K.le.trans(k, 1n+k, size, le.next(k), K.le.trans(1n+k, Nat.add(a, n), size, lt, o)))) :
        Yes((Bool.not(v) || w) && (Nat.is_le(Nat.add(start, a), _) && Nat.is_lt(_, Nat.add(Nat.add(start, a), n))))
      K.and.i(Bool.not(v) || w, Nat.is_le(Nat.add(start, a), Nat.add(start, k)) && Nat.is_lt(Nat.add(start, k), Nat.add(Nat.add(start, a), n)), K.and.l(Bool.not(v) || w, Nat.is_le(a, k) && Nat.is_lt(k, Nat.add(a, n)), h2),
        K.and.i(Nat.is_le(Nat.add(start, a), Nat.add(start, k)), Nat.is_lt(Nat.add(start, k), Nat.add(Nat.add(start, a), n)), K.le.mono(start, a, k, K.and.l(Nat.is_le(a, k), Nat.is_lt(k, Nat.add(a, n)), h3)),
          (%Equal.sym(Nat, Nat.add(Nat.add(start, a), n), Nat.add(start, Nat.add(a, n)), K.add.assoc(start, a, n)) : Yes(Nat.is_lt(Nat.add(start, k), _));
            K.le.lt(Nat.add(start, k), Nat.add(start, Nat.add(a, n)), (%K.add.succ(start, k) : Yes(Nat.is_le(_, Nat.add(start, Nat.add(a, n)))); K.le.mono(start, 1n+k, Nat.add(a, n), lt))))))

def moved.have(zs: Zo.Zones(), +v: Bool, +c: U32, +i: U32, +start: Nat, +size: Nat, +f: Pc.Fits(Nat.add(start, size)), +o: Yes(In.slice(zs, size)), h: Yes(Zo.Zones.have(zs, T.Touch{v, c, i}))) -> Yes(Zo.Zones.have(Shift(zs, start), T.Touch{v, c, Sc.Slot(c, Gr.U(start), i)})):
  match zs:
    case Nil{}:
      K.ff(Yes(Zo.Zones.have(Shift(Nil{}, start), T.Touch{v, c, Sc.Slot(c, Gr.U(start), i)})), h)
    case Con{Zo.Zone{+w, +b, +a, +n}, +rest}:
      +t2 = {T.Touch{v, c, Sc.Slot(c, Gr.U(start), i)} : T.Touch}
      +z2 = {Zo.Zone{w, b, Bool.pick(Nat, U32.is_eq(b, 0), Nat.add(start, a), a), n} : Zo.Zone}
      +O = Bool.not(U32.is_eq(b, 0)) || Nat.is_le(Nat.add(a, n), size)
      +o1 = K.and.l(Zone.fits(b, a, n, size), In.slice(rest, size), o)
      zone.or(Zo.Zone.has(Zo.Zone{w, b, a, n}, T.Touch{v, c, i}), Zo.Zones.have(rest, T.Touch{v, c, i}), Zo.Zone.has(z2, t2), Zo.Zones.have(Shift(rest, start), t2), h,
        +g => moved.if(U32.is_eq(b, 0), w, b, a, n, v, c, i, start, size, f, K.and.l(Sc.Buffer.is_known(b), O, o1), {==}, K.and.r(Sc.Buffer.is_known(b), O, o1), g),
        g => moved.have(rest, v, c, i, start, size, f, K.and.r(Zone.fits(b, a, n, size), In.slice(rest, size), o), g))

def moved(ts: T.Touches(), +zs: Zo.Zones(), +start: Nat, +size: Nat, +f: Pc.Fits(Nat.add(start, size)), +o: Yes(In.slice(zs, size)), h: Zo.Inside(ts, zs)) -> Zo.Inside(Sl.Moved(ts, Gr.U(start)), Shift(zs, start)):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{+v, +c, +i}, +rest} Tuple{a, r}:
      (moved.have(zs, v, c, i, start, size, f, o, a), moved(rest, zs, start, size, f, o, r))

# LEMMA: v is what the lane sees of the buffers of x. The pass on the view touches only zs, and ends. Then the turn touches these zones, with those of control in the slice
def slice(+n: U32, +x: Me.St, +v: Mm.Buffers, +start: Nat, +size: Nat, +zs: Zo.Zones(), +ws: List<&2, U32>, +u: Mm.Buffers, +f: Pc.Fits(Nat.add(start, size)), +base: Sc.Based(C.St.vs(x), Gr.U(start)), +view: Sc.View(v, C.St.bs(x), Gr.U(start), size),
  +run: {Me.Code.run(G.Group.pass(), 0, 0, 0, C.St.vs(x), v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}, +o: Yes(In.slice(zs, size)), h: Zo.Inside(T.Code.touches(G.Group.pass(), 0, 0, 0, C.St.vs(x), v), zs)) -> Touches(n, x, Shift(zs, start)):
  +ts = T.Code.touches(G.Group.pass(), 0, 0, 0, C.St.vs(x), v)
  %Equal.sym(T.Touches(), Of(n, x), Sl.Moved(ts, Gr.U(start)), Sl.code(G.Group.pass(), n, 0, 0, 0, C.St.vs(x), v, C.St.bs(x), Gr.U(start), size, ws, u, fits.size(start, size, f), Gt.pass.local(), base, view, run)) : Zo.Inside(_, Shift(zs, start))
  moved(ts, zs, start, size, f, o, h)
