# A value for the watched frame, on the view
# ==========================================
#
# From the kind of a turn, pops or joins, to what ./lanes_pops_turn.bend and ./lanes_joins_turn.bend ask before the jump. The kind (./lanes_value_deed.bend) speaks of the states of the slice. LEMMA met: so the instruction is the
# return of a value to the frame that the lane watches, its mark is there, and after the operation nothing else comes in the turn.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/names.bend as Nm
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_lane.bend as L
import ./lanes_kinds.bend as Kd
import ./lanes_turn_last.bend as Tl
import ./lanes_turn_marked.bend as Tm
import ./lanes_asks_plain.bend as As
import ./lanes_on_view.bend as V
import ./lanes_value_deed.bend as Vd
import ./lanes_joins.bend as Jo
import ./lanes_pops_turn.bend as Pt
import ./lanes_pops_quiet.bend as Qu

# A mark with a 1 in it
# ---------------------

def absorb.x(n: Nat, a: Word(n), b: Word(n)) -> {Word.and(n, a, Word.or(n, a, b)) == a : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{False{}, +t} WCon{+y, +u}:
      Wd.con.eq(p, False{}, Word.and(p, t, Word.or(p, t, u)), t, absorb.x(p, t, u))
    case 1n++p WCon{True{}, +t} WCon{+y, +u}:
      Wd.con.eq(p, True{}, Word.and(p, t, Word.or(p, t, u)), t, absorb.x(p, t, u))

def absorb.y(n: Nat, a: Word(n), b: Word(n)) -> {Word.and(n, b, Word.or(n, a, b)) == b : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{False{}, +u}:
      Wd.con.eq(p, False{}, Word.and(p, u, Word.or(p, t, u)), u, absorb.y(p, t, u))
    case 1n++p WCon{False{}, +t} WCon{True{}, +u}:
      Wd.con.eq(p, True{}, Word.and(p, u, Word.or(p, t, u)), u, absorb.y(p, t, u))
    case 1n++p WCon{True{}, +t} WCon{True{}, +u}:
      Wd.con.eq(p, True{}, Word.and(p, u, Word.or(p, t, u)), u, absorb.y(p, t, u))

def in.x(a: U32, b: U32) -> {U32.and(a, U32.or(a, b)) == a : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.and(Nu.n32(), x, Word.or(Nu.n32(), x, y)), x, absorb.x(Nu.n32(), x, y))

def in.y(a: U32, b: U32) -> {U32.and(b, U32.or(a, b)) == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.and(Nu.n32(), y, Word.or(Nu.n32(), x, y)), y, absorb.y(Nu.n32(), x, y))

def some.if(b: Bool, +o: U32, +c: U32, +e: {U32.is_eq(o, 0) == b : Bool}, i: {U32.and(c, o) == c : U32}, no: {U32.is_eq(c, 0) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      +z = {Equal.trans(U32, c, U32.and(c, o), 0, Equal.sym(U32, U32.and(c, o), c, i), (%Equal.sym(U32, o, 0, Q.eq.of(o, 0, e)) : {U32.and(c, _) == 0 : U32}; Hf.u32.and.zero(c))) : {c == 0 : U32}}
      Equal.trans(Bool, True{}, U32.is_eq(c, 0), False{}, (%Equal.sym(U32, c, 0, z) : {True{} == U32.is_eq(_, 0) : Bool}; {==}), no)
    case False{}:
      {==}

def some.x(+a: U32, +b: U32, no: {U32.is_eq(a, 0) == False{} : Bool}) -> {U32.is_eq(U32.or(a, b), 0) == False{} : Bool}:
  some.if(U32.is_eq(U32.or(a, b), 0), U32.or(a, b), a, {==}, in.x(a, b), no)

def some.y(+a: U32, +b: U32, no: {U32.is_eq(b, 0) == False{} : Bool}) -> {U32.is_eq(U32.or(a, b), 0) == False{} : Bool}:
  some.if(U32.is_eq(U32.or(a, b), 0), U32.or(a, b), b, {==}, in.y(a, b), no)

# the mark when the frame is the one that the lane watches
# --------------------------------------------------------

def More() -> Sh.Exp:
  Ma.Join(G.V(G.Join()), Ma.Join(G.V(G.Late.var()), Ma.Join(G.Due(), G.Soon())))

def Marks(+xs: List<&2, U32>, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, g => Gc.And(R.Is(Pt.Mark(), xs, v, g), {U32.is_eq(g, 0) == False{} : Bool}))

def marks.of(+xs: List<&2, U32>, +v: Mm.Buffers, +xh: U32, +yl: U32, h1: S.Vars.has(xs, Ma.XHi(), xh), +h2: S.Vars.has(xs, Ma.YL(), yl), h3: S.Vars.has(xs, G.Watch(), yl), c: Hp.Ex(U32, z => R.Is(More(), xs, v, z))) -> Marks(xs, v):
  (+z, hz) = c
  +a = {Me.Bit(U32.is_eq(xh, 1920)) : U32}
  +b = {Me.Bit(U32.is_eq(yl, G.Bottom.bytes())) : U32}
  +m = {U32.or(1, b) : U32}
  +k = {U32.or(a, m) : U32}
  (U32.or(k, z), (
    R.bin(Sh.Bin.or{}, Ma.Join(Ma.Eq(Ma.XH(), G.K(1920)), Ma.Join(Ma.Eq(Ma.Y(), G.V(G.Watch())), Ma.Eq(Ma.Y(), G.K(G.Bottom.bytes())))), More(), xs, v, k, z, U32.or(k, z),
      R.bin(Sh.Bin.or{}, Ma.Eq(Ma.XH(), G.K(1920)), Ma.Join(Ma.Eq(Ma.Y(), G.V(G.Watch())), Ma.Eq(Ma.Y(), G.K(G.Bottom.bytes()))), xs, v, a, m, k, R.bin(Sh.Bin.eq{}, Ma.XH(), G.K(1920), xs, v, xh, 1920, a, h1, {==}, {==}),
        R.bin(Sh.Bin.or{}, Ma.Eq(Ma.Y(), G.V(G.Watch())), Ma.Eq(Ma.Y(), G.K(G.Bottom.bytes())), xs, v, 1, b, m, R.bin(Sh.Bin.eq{}, Ma.Y(), G.V(G.Watch()), xs, v, yl, yl, 1, h2, h3, Equal.cong(Bool, Maybe<&2, U32>, q => Some{Me.Bit(q)}, U32.is_eq(yl, yl), True{}, Q.eq.same(yl))),
          R.bin(Sh.Bin.eq{}, Ma.Y(), G.K(G.Bottom.bytes()), xs, v, yl, G.Bottom.bytes(), b, h2, {==}, {==}), {==}), {==}), hz, {==}),
    some.x(k, z, some.y(a, m, some.x(1, b, {==})))))

def viewed(+e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, h: As.Value(e, n, vs, bs, v)) -> Hp.Ex(U32, z => R.Is(e, vs, v, z)):
  (+z, (_, b)) = h
  (z, b)

def marked(+xs: List<&2, U32>, +v: Mm.Buffers, +g: U32, +yh: U32, +r: Le.Room(xs), +h: S.Vars.has(xs, Ma.YHi(), yh), +m: R.Is(Pt.Mark(), xs, v, g), +no: {U32.is_eq(g, 0) == False{} : Bool}) -> J.Runs(G.Group.op(Vd.To()), xs, v, Pt.On(xs, g), v):
  +also = {Ma.Join(Ma.Eq(Ma.XH(), G.K(1920)), Ma.Join(Ma.Eq(Ma.Y(), G.V(G.Watch())), Ma.Eq(Ma.Y(), G.K(G.Bottom.bytes())))) : Sh.Exp}
  Tm.marked(Vd.To(), Ma.Y(), Ma.YH(), also, 0, 0, xs, v, g, Me.Bit(J.Jump.is_frame(yh)), Le.there(xs, G.Goes(), r, {==}), m, Pt.frame(Pt.On(xs, g), v, yh, T.sets.stay(xs, Pt.On(xs, g), [G.Goes()], Ma.YHi(), yh, r, {==}, Pt.on(xs, g), h)), no)

# What the kind gives
# -------------------

# xs: after the head. g: the mark
def Met(+kd: Nat, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Jo.Returns(xs, v, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), 0, T.D(xs, Ma.Left())), {T.D(xs, Ma.YL()) == T.D(xs, G.Watch()) : U32}), Gc.And(Vd.Phases(kd, T.D(xs, G.Phase())),
    Gc.And(Hp.Ex(U32, g => Gc.And(Gc.And(R.Is(Pt.Mark(), xs, v, g), {U32.is_eq(g, 0) == False{} : Bool}), J.Runs(G.Group.op(Vd.To()), xs, v, Pt.On(xs, g), v))), Qu.Said(n, Kd.Op(Vd.To(), n, Kd.Fetched(n, Me.St{vs, bs}))))))

def shared(+vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, s: V.Sees(vs, v, bs, start, size)) -> Sc.Buffer.same(v, bs, 1):
  (_, (_, (_, (_, (a, _))))) = s
  a

# the word of the frame, which the kind reads after the mark
def word(+n: U32, +xs: List<&2, U32>, +b1: Mm.Buffers, +v: Mm.Buffers, +ys: List<&2, U32>, +start: U32, +size: Nat, +i: U32, +x: U32, e: V.Ended(G.Group.op(Vd.To()), n, xs, b1, ys, v, start, size), h: {Me.Read(C.St.bs(Kd.Op(Vd.To(), n, Me.St{xs, b1})), 1, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(v, 1, i) == Some{x} : Maybe<&2, U32>}:
  match e:
    case Tuple{+b2, Tuple{+a, +s}}:
      +e2 = {V.from(G.Group.op(Vd.To()), n, Me.St{xs, b1}, Me.St{ys, b2}, Me.St{xs, b1}, a) : {Kd.Op(Vd.To(), n, Me.St{xs, b1}) == Me.St{ys, b2} : Me.St}}
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 1), Mm.Buffers.at(b2, 1), shared(ys, v, b2, start, size, s)) : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, i)) == Some{x} : Maybe<&2, U32>}
      (%e2 : {Me.Read(C.St.bs(_), 1, i) == Some{x} : Maybe<&2, U32>}; h)

# no call of the machine is open
def safe(+n: U32, +x: Me.St, +l: Tl.Long(x), h: {L.Is(G.Safe(), n, Kd.Op(Vd.To(), n, x)) == True{} : Bool}) -> L.Var(x, Ma.Sp(), 1):
  +y = Kd.Op(Vd.To(), n, x)
  +e = {Equal.trans(U32, Tl.D(x, Ma.Sp()), Tl.D(y, Ma.Sp()), 1, Equal.sym(U32, Tl.D(y, Ma.Sp()), Tl.D(x, Ma.Sp()), Vd.stay(G.Group.op(Vd.To()), n, x, Ma.Sp(), {==})), Q.eq.of(Tl.D(y, Ma.Sp()), 1, Vd.is.eq(Ma.Sp(), 1, n, y, Vd.len.op(Vd.To(), n, x, l), {==}, True{}, h))) : {Tl.D(x, Ma.Sp()) == 1 : U32}}
  %e : S.Vars.has(C.St.vs(x), Ma.Sp(), _)
  Tl.has(x, Ma.Sp(), l, {==})

def closed(+kd: Nat, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +b1: Mm.Buffers, +start: U32, +size: Nat, +l: Pt.Long(xs), +s: V.Sees(xs, v, b1, start, size), +r: Le.Room(xs), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +h2: S.Vars.has(xs, Ma.YL(), T.D(xs, Ma.YL())), +h3: S.Vars.has(xs, Ma.YHi(), T.D(xs, Ma.YHi())),
  +fl: S.Vars.has(xs, G.Fail(), 0), +la: S.Vars.has(xs, G.Late.var(), 0), +sp: S.Vars.has(xs, Ma.Sp(), 1), +fr: {J.Jump.is_frame(T.D(xs, Ma.YHi())) == True{} : Bool}, +wa: {T.D(xs, Ma.YL()) == T.D(xs, G.Watch()) : U32}, +no: {U32.is_eq(T.D(xs, Ma.XHi()), 1920) == False{} : Bool}, +nb: {U32.is_eq(T.D(xs, Ma.YL()), G.Bottom.bytes()) == False{} : Bool},
  +rd: {Me.Read(C.St.bs(Kd.Op(Vd.To(), n, Me.St{xs, b1})), 1, U32.shrn(T.D(xs, Ma.YL()), 2n)) == Some{T.D(xs, Ma.XL())} : Maybe<&2, U32>}, ph: Vd.Phases(kd, T.D(xs, G.Phase())), q: Qu.Said(n, Kd.Op(Vd.To(), n, Kd.Fetched(n, Me.St{vs, bs}))), mk: Marks(xs, v)) -> Met(kd, n, vs, v, xs, bs):
  match mk:
    case Tuple{+g, Tuple{+hm, +gn}}:
      +run = {marked(xs, v, g, T.D(xs, Ma.YHi()), r, h3, hm, gn) : J.Runs(G.Group.op(Vd.To()), xs, v, Pt.On(xs, g), v)}
      +rv = {word(n, xs, b1, v, Pt.On(xs, g), start, size, U32.shrn(T.D(xs, Ma.YL()), 2n), T.D(xs, Ma.XL()), V.does(G.Group.op(Vd.To()), n, xs, v, b1, Pt.On(xs, g), v, start, size, {==}, s, run), rd) : {Me.Read(v, 1, U32.shrn(T.D(xs, Ma.YL()), 2n)) == Some{T.D(xs, Ma.XL())} : Maybe<&2, U32>}}
      ((((hc, (T.held(xs, Ma.XL(), r, {==}), (T.held(xs, Ma.XHi(), r, {==}), (h2, h3)))), ((la, (T.held(xs, Ma.Left(), r, {==}), (sp, fl))), ((no, (nb, fr)), (rv, ({==}, {==}))))), wa), (ph, ((g, ((hm, gn), run)), q)))

def met.of(+kd: Nat, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +b1: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +l: Pt.Long(xs), +hw: S.Vars.has(xs, G.Vars(), w), +fl: S.Vars.has(xs, G.Fail(), 0), +la: S.Vars.has(xs, G.Late.var(), 0), +s: V.Sees(xs, v, b1, start, size),
  q: Qu.Said(n, Kd.Op(Vd.To(), n, Kd.Fetched(n, Me.St{vs, bs}))), h: Vd.Value(kd, n, Me.St{xs, b1})) -> Met(kd, n, vs, v, xs, bs):
  match h:
    case Tuple{Tuple{+hc, Tuple{+fr, Tuple{+wa, Tuple{+rd, Tuple{+no, +nb}}}}}, Tuple{ph, Tuple{_, Tuple{+sa, _}}}}:
      +r = {T.room(xs, l) : Le.Room(xs)}
      +x = {Me.St{xs, b1} : Me.St}
      +h2 = {T.held(xs, Ma.YL(), r, {==}) : S.Vars.has(xs, Ma.YL(), T.D(xs, Ma.YL()))}
      +h3 = {T.held(xs, Ma.YHi(), r, {==}) : S.Vars.has(xs, Ma.YHi(), T.D(xs, Ma.YHi()))}
      +mk = {marks.of(xs, v, T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.held(xs, Ma.XHi(), r, {==}), h2, (%Equal.sym(U32, T.D(xs, Ma.YL()), T.D(xs, G.Watch()), wa) : S.Vars.has(xs, G.Watch(), _); T.held(xs, G.Watch(), r, {==})), viewed(More(), n, xs, b1, v, As.value(More(), n, xs, b1, v, w, r, hw, {==}))) : Marks(xs, v)}
      closed(kd, n, vs, v, xs, bs, b1, start, size, l, s, r, (%hc : S.Vars.has(xs, Ma.Code(), _); T.held(xs, Ma.Code(), r, {==})), h2, h3, fl, la, safe(n, x, l, sa), fr, wa, no, nb, rd, ph, q, mk)

'''
def quiet.of(+kd: Nat, +n: U32, +x: Me.St, h: Vd.Value(kd, n, x)) -> Qu.Said(n, Kd.Op(Vd.To(), n, x)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, q}}}}:
      q

def met.head(+kd: Nat, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +l: Pt.Long(xs), +hw: S.Vars.has(xs, G.Vars(), w), +fl: S.Vars.has(xs, G.Fail(), 0), +la: S.Vars.has(xs, G.Late.var(), 0), e: V.Ended(L.Fetch.code(), n, vs, bs, xs, v, start, size),
  +h: Vd.Value(kd, n, Kd.Fetched(n, Me.St{vs, bs}))) -> Met(kd, n, vs, v, xs, bs):
  match e:
    case Tuple{+b1, Tuple{+a, +s}}:
      met.of(kd, n, vs, v, xs, bs, b1, start, size, w, l, hw, fl, la, s, quiet.of(kd, n, Kd.Fetched(n, Me.St{vs, bs}), h), (%V.from(L.Fetch.code(), n, Me.St{vs, bs}, Me.St{xs, b1}, Me.St{vs, bs}, a) : Vd.Value(kd, n, _); h))

# LEMMA. la: no late value is there
def met(+kd: Nat, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +l: Pt.Long(vs), +hw: S.Vars.has(vs, G.Vars(), w), +fl: S.Vars.has(vs, G.Fail(), 0), +la: S.Vars.has(vs, G.Late.var(), 0), s: V.Sees(vs, v, bs, start, size), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +jx: J.Sets(vs, xs, Pt.Head.vars()),
  h: Vd.Deeds(kd, n, Me.St{vs, bs})) -> Met(kd, n, vs, v, xs, bs):
  +r = {T.room(vs, l) : Le.Room(vs)}
  +hv = Pt.Head.vars()
  met.head(kd, n, vs, v, xs, bs, start, size, w, Jo.long.sets(vs, xs, hv, l, jx), T.sets.stay(vs, xs, hv, G.Vars(), w, r, {==}, jx, hw), T.sets.stay(vs, xs, hv, G.Fail(), 0, r, {==}, jx, fl), T.sets.stay(vs, xs, hv, G.Late.var(), 0, r, {==}, jx, la),
    V.does(L.Fetch.code(), n, vs, v, bs, xs, v, start, size, {==}, s, head), K.p2.snd({Kd.Fails(n, Me.St{vs, bs}) == False{} : Bool}, Vd.Value(kd, n, Kd.Fetched(n, Me.St{vs, bs})), h))
