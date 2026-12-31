# When the first lane begins to look which forks are there
# ========================================================
#
# Before of ../../Machine/group.bend comes to the stage 12 only in Learn. LEMMA inv: a lane that is at the stage 12 after Before was at a jump with a frame that is no jump of a collection, had to look, and had a turn left.
# This is the way back of J.Before.learns.law and Bottom.learns.law, by the text of the other branches alone: they never set the stage to 12.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../../shared/word.bend as Wt
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/rows.bend as Ro
import ../../Machine/proofs/touched.bend as To
import ../../Machine/proofs/passes_code.bend as P
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_note_run.bend as Nr
import ./lanes_before.bend as Be

def Vals() -> Data:
  List<&2, U32>

# The stage
# ---------

def Ys() -> Vals():
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

# the code never begins the walk
def Never(c: Sh.Code) -> Data:
  P.Yes(P.Stays(c, G.Stage(), Ys()))

def Low(+vs: Vals()) -> Data:
  P.Yes(P.Among(Ys(), Me.At(U32, vs, G.Stage(), 0)))

def At12(+vs: Vals()) -> Data:
  S.Vars.has(vs, G.Stage(), 12)

def not.both(-Q: Data, +vs: Vals(), h: At12(vs), g: Low(vs)) -> Q:
  K.ff(Q, (%h : P.Yes(P.Among(Ys(), _)); g))

# Steps
# -----

def ev(+o: Sh.Bin, +a: Sh.Exp, +b: Sh.Exp, +n: U32, +vs: Vals(), +m: Mm.Buffers, +x: U32, +y: U32, +z: U32, ha: {Me.Exp.eval(a, n, vs, m) == Some{x} : Maybe<&2, U32>}, hb: {Me.Exp.eval(b, n, vs, m) == Some{y} : Maybe<&2, U32>}, hz: {Me.Bin.eval(o, x, y) == Some{z} : Maybe<&2, U32>}) ->
  {Me.Exp.eval(Sh.Exp.op{o, a, b}, n, vs, m) == Some{z} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(a, n, vs, m), Some{x}, ha) : {Maybe.bind(&2, U32, U32, _, +c => Maybe.bind(&2, U32, U32, Me.Exp.eval(b, n, vs, m), d => Me.Bin.eval(o, c, d))) == Some{z} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(b, n, vs, m), Some{y}, hb) : {Maybe.bind(&2, U32, U32, _, d => Me.Bin.eval(o, x, d)) == Some{z} : Maybe<&2, U32>}
  hz

def stays(+c: Sh.Code, +n: U32, +ws: Vals(), +m: Mm.Buffers, +s: Me.St, o: Never(c), g: Low(ws), h: P.Ran(c, n, 0, 0, ws, m, s)) -> Low(C.St.vs(s)):
  P.stays(c, n, 0, 0, G.Stage(), Ys(), ws, m, s, h, o, g)

# the test says no: nothing begins the walk when neither the other branch nor the rest does
def skip(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +ws: Vals(), +m: Mm.Buffers, +s: Me.St, +x: U32, ht: {Me.Exp.eval(t, n, ws, m) == Some{x} : Maybe<&2, U32>}, +no: {U32.is_ne(x, 0) == False{} : Bool}, +ob: Never(b), +od: Never(d), +g: Low(ws), h: P.Ran(Sh.Code.if{t, a, b, d}, n, 0, 0, ws, m, s)) -> Low(C.St.vs(s)):
  C.ran(Low(C.St.vs(s)), Me.Code.run(b, n, 0, 0, ws, m), us => cs => Me.Code.run(d, n, 0, 0, us, cs), s,
    (%no : {Me.St.then(Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(a, n, 0, 0, ws, m), Me.Code.run(b, n, 0, 0, ws, m)), us => cs => Me.Code.run(d, n, 0, 0, us, cs)) == Some{s} : Maybe<&2, Me.St>};
      %ht : {Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), Me.Code.run(a, n, 0, 0, ws, m), Me.Code.run(b, n, 0, 0, ws, m)), us => cs => Me.Code.run(d, n, 0, 0, us, cs))) == Some{s} : Maybe<&2, Me.St>}; h),
    +us => +cs => p => q => stays(d, n, us, cs, s, od, stays(b, n, ws, m, Me.St{us, cs}, ob, g, p), q))

# it says yes, and there is no rest
def take(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +n: U32, +ws: Vals(), +m: Mm.Buffers, +s: Me.St, +x: U32, ht: {Me.Exp.eval(t, n, ws, m) == Some{x} : Maybe<&2, U32>}, +yes: {U32.is_ne(x, 0) == True{} : Bool}, h: P.Ran(Sh.Code.if{t, a, b, Sh.Code.end{}}, n, 0, 0, ws, m, s)) -> P.Ran(a, n, 0, 0, ws, m, s):
  C.ran(P.Ran(a, n, 0, 0, ws, m, s), Me.Code.run(a, n, 0, 0, ws, m), us => cs => Some{Me.St{us, cs}}, s,
    (%yes : {Me.St.then(Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(a, n, 0, 0, ws, m), Me.Code.run(b, n, 0, 0, ws, m)), us => cs => Some{Me.St{us, cs}}) == Some{s} : Maybe<&2, Me.St>};
      %ht : {Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), Me.Code.run(a, n, 0, 0, ws, m), Me.Code.run(b, n, 0, 0, ws, m)), us => cs => Some{Me.St{us, cs}})) == Some{s} : Maybe<&2, Me.St>}; h),
    us => cs => p => q => Equal.trans(Maybe<&2, Me.St>, Me.Code.run(a, n, 0, 0, ws, m), Some{Me.St{us, cs}}, Some{s}, p, q))

# it says no, and there is no rest
def other(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +n: U32, +ws: Vals(), +m: Mm.Buffers, +s: Me.St, +x: U32, ht: {Me.Exp.eval(t, n, ws, m) == Some{x} : Maybe<&2, U32>}, +no: {U32.is_ne(x, 0) == False{} : Bool}, h: P.Ran(Sh.Code.if{t, a, b, Sh.Code.end{}}, n, 0, 0, ws, m, s)) -> P.Ran(b, n, 0, 0, ws, m, s):
  C.ran(P.Ran(b, n, 0, 0, ws, m, s), Me.Code.run(b, n, 0, 0, ws, m), us => cs => Some{Me.St{us, cs}}, s,
    (%no : {Me.St.then(Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(a, n, 0, 0, ws, m), Me.Code.run(b, n, 0, 0, ws, m)), us => cs => Some{Me.St{us, cs}}) == Some{s} : Maybe<&2, Me.St>};
      %ht : {Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), Me.Code.run(a, n, 0, 0, ws, m), Me.Code.run(b, n, 0, 0, ws, m)), us => cs => Some{Me.St{us, cs}})) == Some{s} : Maybe<&2, Me.St>}; h),
    us => cs => p => q => Equal.trans(Maybe<&2, Me.St>, Me.Code.run(b, n, 0, 0, ws, m), Some{Me.St{us, cs}}, Some{s}, p, q))

# The jump with a frame
# ---------------------

# what the way to the walk looks at
def Has(+ws: Vals(), +h: U32, +q: U32, +k: U32) -> Data:
  K.P2(S.Vars.has(ws, G.KH(), h), K.P2(S.Vars.has(ws, G.Late.var(), q), S.Vars.has(ws, Ma.Left(), k)))

def framed(+n: U32, +ws: Vals(), +m: Mm.Buffers, +s: Me.St, +h: U32, +q: U32, +k: U32, x: Has(ws, h, q, k), +g: Low(ws), +no: {J.Jump.learns(q, k) == False{} : Bool}, r: P.Ran(G.Group.slice(Be.Framed()), n, 0, 0, ws, m, s)) -> Low(C.St.vs(s)):
  (_, (hq, hk)) = x
  +a = U32.shrn(q, 1n)
  +b = U32.is_ne(k, 0)
  skip(Be.Learns(), G.Group.slice(G.Learn()), G.Group.slice(Be.Ways()), Ma.End(), n, ws, m, s, U32.and(a, Me.Bit(b)),
    ev(Sh.Bin.and{}, Ma.Shr(G.V(G.Late.var()), 1), Ma.Ne(G.V(Ma.Left()), G.K(0)), n, ws, m, a, Me.Bit(b), U32.and(a, Me.Bit(b)), ev(Sh.Bin.shr{}, G.V(G.Late.var()), G.K(1), n, ws, m, q, 1, a, hq, {==}, Be.shr1(q)),
      ev(Sh.Bin.ne{}, G.V(Ma.Left()), G.K(0), n, ws, m, k, 0, Me.Bit(b), hk, {==}, {==}), {==}), Be.not.both(b, a, no), {==}, {==}, g, r)

def isframe(+n: U32, +ws: Vals(), +m: Mm.Buffers, +h: U32, hh: S.Vars.has(ws, G.KH(), h)) -> {Me.Exp.eval(G.IsFrame(G.V(G.KH())), n, ws, m) == Some{Me.Bit(J.Jump.is_frame(h))} : Maybe<&2, U32>}:
  ev(Sh.Bin.eq{}, Ma.Shr(G.V(G.KH()), 7), G.K(Wt.Kind.frame()), n, ws, m, U32.shrn(h, 7n), Wt.Kind.frame(), Me.Bit(J.Jump.is_frame(h)), ev(Sh.Bin.shr{}, G.V(G.KH()), G.K(7), n, ws, m, h, 7, U32.shrn(h, 7n), hh, {==}, T.shr7(h)), {==}, {==})

def Two(+h: U32, +q: U32, +k: U32) -> Data:
  K.P2({J.Jump.is_frame(h) == True{} : Bool}, {J.Jump.learns(q, k) == True{} : Bool})

# either the jump has what the walk asks, or nothing begins
def goes(a: Bool, b: Bool, +n: U32, +ws: Vals(), +m: Mm.Buffers, +s: Me.St, +h: U32, +q: U32, +k: U32, +ea: {J.Jump.is_frame(h) == a : Bool}, +eb: {J.Jump.learns(q, k) == b : Bool}, +x: Has(ws, h, q, k), +g: Low(ws), r: P.Ran(G.Group.slice(Be.Goes()), n, 0, 0, ws, m, s)) -> Gc.Alt(Two(h, q, k), Low(C.St.vs(s))):
  match a b:
    case True{} True{}:
      Inl{(ea, eb)}
    case True{} False{}:
      Inr{framed(n, ws, m, s, h, q, k, x, g, eb, take(G.IsFrame(G.V(G.KH())), G.Group.slice(Be.Framed()), Ma.End(), n, ws, m, s, Me.Bit(J.Jump.is_frame(h)), isframe(n, ws, m, h, K.p2.fst(S.Vars.has(ws, G.KH(), h), K.P2(S.Vars.has(ws, G.Late.var(), q), S.Vars.has(ws, Ma.Left(), k)), x)), Wo.bit.yes(J.Jump.is_frame(h), ea), r))}
    case False{} _:
      Inr{skip(G.IsFrame(G.V(G.KH())), G.Group.slice(Be.Framed()), Ma.End(), Ma.End(), n, ws, m, s, Me.Bit(J.Jump.is_frame(h)), isframe(n, ws, m, h, K.p2.fst(S.Vars.has(ws, G.KH(), h), K.P2(S.Vars.has(ws, G.Late.var(), q), S.Vars.has(ws, Ma.Left(), k)), x)), Wo.bit.no(J.Jump.is_frame(h), ea), {==}, {==}, g, r)}

# Before
# ------

def Seen(+ws: Vals(), +us: Vals()) -> Data:
  To.Kept([G.KH(), G.Late.var(), Ma.Left()], ws, us)

def has.kept(+ws: Vals(), +us: Vals(), +h: U32, +q: U32, +k: U32, x: Has(ws, h, q, k), y: Seen(ws, us)) -> Has(us, h, q, k):
  (a1, (a2, a3)) = x
  (b1, (b2, (b3, _))) = y
  ((%b1 : {_ == Some{h} : Maybe<&2, U32>}; a1), ((%b2 : {_ == Some{q} : Maybe<&2, U32>}; a2), (%b3 : {_ == Some{k} : Maybe<&2, U32>}; a3)))

def lates(+n: U32, +ws: Vals(), +m: Mm.Buffers, +s: Me.St, +h: U32, +q: U32, +k: U32, x: Gc.Alt(Two(h, q, k), Low(ws)), r: P.Ran(G.Group.slice(G.When(Be.Lates(), G.Late())), n, 0, 0, ws, m, s)) -> Gc.Alt(Two(h, q, k), Low(C.St.vs(s))):
  match x:
    case Inl{a}:
      Inl{a}
    case Inr{b}:
      Inr{stays(G.Group.slice(G.When(Be.Lates(), G.Late())), n, ws, m, s, {==}, b, r)}

# a, and then d
def seq(-Q: Type, +a: Sh.Code, +d: Sh.Code, +n: U32, +ws: Vals(), +m: Mm.Buffers, +s: Me.St, h: P.Ran(Sh.Code.if{Sh.Exp.k{1}, a, Ma.End(), d}, n, 0, 0, ws, m, s), k: @+us: Vals() -> @+cs: Mm.Buffers -> @+p: P.Ran(a, n, 0, 0, ws, m, Me.St{us, cs}) -> @+q: P.Ran(d, n, 0, 0, us, cs, s) -> Q) -> Q:
  C.ran(Q, Me.Code.run(a, n, 0, 0, ws, m), us => cs => Me.Code.run(d, n, 0, 0, us, cs), s, h, k)

def rest(+n: U32, +ws: Vals(), +m: Mm.Buffers, +s: Me.St, +h: U32, +q: U32, +k: U32, +x: Has(ws, h, q, k), +g: Low(ws), r: P.Ran(G.Group.slice(Be.Rest()), n, 0, 0, ws, m, s)) -> Gc.Alt(Two(h, q, k), Low(C.St.vs(s))):
  seq(Gc.Alt(Two(h, q, k), Low(C.St.vs(s))), G.Group.slice(Be.Ends()), G.Group.slice(G.Seq(Be.Goes(), G.When(Be.Lates(), G.Late()))), n, ws, m, s, r, +us => +cs => +p1 => r1 =>
    seq(Gc.Alt(Two(h, q, k), Low(C.St.vs(s))), G.Group.slice(Be.Goes()), G.Group.slice(G.When(Be.Lates(), G.Late())), n, us, cs, s, r1, +ys => +ds => p2 => r2 =>
      lates(n, ys, ds, s, h, q, k,
        goes(J.Jump.is_frame(h), J.Jump.learns(q, k), n, us, cs, Me.St{ys, ds}, h, q, k, {==}, {==},
          has.kept(ws, us, h, q, k, x, To.kept(G.Group.slice(Be.Ends()), n, 0, 0, [G.KH(), G.Late.var(), Ma.Left()], ws, ws, m, Me.St{us, cs}, p1, {==}, To.kept.all([G.KH(), G.Late.var(), Ma.Left()], ws))),
          stays(G.Group.slice(Be.Ends()), n, ws, m, Me.St{us, cs}, {==}, g, p1), p2), r2)))

# from the first test on. f: whether it is a jump of a collection
def Three(+f: Bool, +h: U32, +q: U32, +k: U32) -> Data:
  K.P2({f == False{} : Bool}, Two(h, q, k))

def three(+f: Bool, +e: {f == False{} : Bool}, +h: U32, +q: U32, +k: U32, +vs: Vals(), t: At12(vs), x: Gc.Alt(Two(h, q, k), Low(vs))) -> Three(f, h, q, k):
  match x:
    case Inl{a}:
      (e, a)
    case Inr{b}:
      not.both(Three(f, h, q, k), vs, t, b)

def Fifth() -> Sh.Code:
  Sh.Code.if{Be.First(), Ma.Let(G.Goes(), G.K(0), G.Collected()), Be.Rest(), Ma.End()}

def fifth(b: Bool, +n: U32, +ws: Vals(), +m: Mm.Buffers, +s: Me.St, +f: Bool, +h: U32, +q: U32, +k: U32, +eb: {f == b : Bool}, +e: {Me.Exp.eval(Be.First(), n, ws, m) == Some{Me.Bit(f)} : Maybe<&2, U32>}, +x: Has(ws, h, q, k), +g: Low(ws), +t: At12(C.St.vs(s)), r: P.Ran(G.Group.slice(Fifth()), n, 0, 0, ws, m, s)) -> Three(f, h, q, k):
  match b:
    case True{}:
      not.both(Three(f, h, q, k), C.St.vs(s), t, stays(G.Group.slice(Ma.Let(G.Goes(), G.K(0), G.Collected())), n, ws, m, s, {==}, g, take(Be.First(), G.Group.slice(Ma.Let(G.Goes(), G.K(0), G.Collected())), G.Group.slice(Be.Rest()), n, ws, m, s, Me.Bit(f), e, Wo.bit.yes(f, eb), r)))
    case False{}:
      three(f, eb, h, q, k, C.St.vs(s), t, rest(n, ws, m, s, h, q, k, x, g, other(Be.First(), G.Group.slice(Ma.Let(G.Goes(), G.K(0), G.Collected())), G.Group.slice(Be.Rest()), n, ws, m, s, Me.Bit(f), e, Wo.bit.no(f, eb), r)))

# The keys
# --------

# the run of Before is that of its first test on, with the keys. u0 is what is known of the variables, and they have it
def lead(+n: U32, +vs: Vals(), +m: Mm.Buffers, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +q: U32, +k: U32, +r: Le.Room(vs)) ->
  {Me.Code.run(G.Group.slice(G.Before()), n, 0, 0, Le.Puts(Be.Us0(vs, c, xl, xh, yl, yh, d, q, k), vs), m) == Me.Code.run(G.Group.slice(Fifth()), n, 0, 0, Le.Puts(Be.Us4(vs, c, xl, xh, yl, yh, d, q, k), vs), m) : Maybe<&2, Me.St>}:
  +l = J.Jump.word(c, xl, yl)
  +h = J.Jump.word(c, xh, yh)
  +one = U32.is_eq(U32.and(c, 127), Ma.Op.number(Ma.Op.jump_one{}))
  +to = J.Jump.is_goto(c)
  +kf = Bool.pick(U32, to, xl, d)
  +go = U32.or(J.Bit(to), U32.shrn(c, 7n))
  +u0 = {Be.Us0(vs, c, xl, xh, yl, yh, d, q, k) : Le.Sets()}
  +u1 = {Con{Le.Known{G.KL(), l}, u0} : Le.Sets()}
  +u2 = {Con{Le.Known{G.KH(), h}, u1} : Le.Sets()}
  +u3 = {Con{Le.Known{G.KF(), kf}, u2} : Le.Sets()}
  +u4 = {Con{Le.Known{G.Goes(), go}, u3} : Le.Sets()}
  +c5 = {G.Group.slice(Fifth()) : Sh.Code}
  +c4 = {Ma.Let(G.Goes(), Ma.Join(Be.To(), Ma.Shr(G.V(Ma.Code()), 7)), c5) : Sh.Code}
  +c3 = {Ma.Let(G.KF(), G.Pick(Be.To(), Ma.X(), G.V(Ma.PD())), c4) : Sh.Code}
  +c2 = {Ma.Let(G.KH(), G.Pick(Be.One(), Ma.XH(), Ma.YH()), c3) : Sh.Code}
  +fin = {Me.Code.run(c5, n, 0, 0, Le.Puts(u4, vs), m) : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Ma.Let(G.KL(), G.Pick(Be.One(), Ma.X(), Ma.Y()), c2), n, 0, 0, Le.Puts(u0, vs), m), Me.Code.run(c2, n, 0, 0, Le.Puts(u1, vs), m), fin,
    Ro.set(G.KL(), G.Pick(Be.One(), Ma.X(), Ma.Y()), c2, n, u0, vs, Nil{}, m, l, r, {==}, Unit{}, Be.picked(one, xl, yl)),
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c2, n, 0, 0, Le.Puts(u1, vs), m), Me.Code.run(c3, n, 0, 0, Le.Puts(u2, vs), m), fin,
    Ro.set(G.KH(), G.Pick(Be.One(), Ma.XH(), Ma.YH()), c3, n, u1, vs, Nil{}, m, h, r, {==}, Unit{}, Be.picked(one, xh, yh)),
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c3, n, 0, 0, Le.Puts(u2, vs), m), Me.Code.run(c4, n, 0, 0, Le.Puts(u3, vs), m), fin,
    Ro.set(G.KF(), G.Pick(Be.To(), Ma.X(), G.V(Ma.PD())), c4, n, u2, vs, Nil{}, m, kf, r, {==}, Unit{}, Be.picked(to, xl, d)),
    Ro.set(G.Goes(), Ma.Join(Be.To(), Ma.Shr(G.V(Ma.Code()), 7)), c5, n, u3, vs, Nil{}, m, go, r, {==}, Unit{},
      T.ev.op(Sh.Bin.or{}, Be.To(), Ma.Shr(G.V(Ma.Code()), 7), u3, vs, Nil{}, m, Me.Bit(to), U32.shrn(c, 7n), go, Be.goes.to(u3, vs, m, c, {==}), T.ev.op(Sh.Bin.shr{}, G.V(Ma.Code()), G.K(7), u3, vs, Nil{}, m, c, 7, U32.shrn(c, 7n), {==}, {==}, T.shr7(c)), {==})))))

def first(+n: U32, +vs: Vals(), +m: Mm.Buffers, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +q: U32, +k: U32, +r: Le.Room(vs)) ->
  {Me.Exp.eval(Be.First(), n, Le.Puts(Be.Us4(vs, c, xl, xh, yl, yh, d, q, k), vs), m) == Some{Me.Bit(Bool.and(J.Jump.is_goto(c), U32.is_eq(xh, 1920)))} : Maybe<&2, U32>}:
  +u4 = {Be.Us4(vs, c, xl, xh, yl, yh, d, q, k) : Le.Sets()}
  +to = J.Jump.is_goto(c)
  +f = Bool.and(to, U32.is_eq(xh, 1920))
  Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Be.First(), n, Le.Puts(u4, vs), m), Ro.Ev(Be.First(), n, u4, vs, Nil{}, m), Some{Me.Bit(f)}, Ro.ev(Be.First(), n, u4, vs, Nil{}, m, r, {==}, Unit{}),
    T.ev.op(Sh.Bin.and{}, Be.To(), Ma.Eq(Ma.XH(), G.K(1920)), u4, vs, Nil{}, m, Me.Bit(to), Me.Bit(U32.is_eq(xh, 1920)), Me.Bit(f), Be.goes.to(u4, vs, m, c, {==}), {==}, Nr.both(to, U32.is_eq(xh, 1920))))

# what the lane has when Before begins
def Ready(+vs: Vals(), +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +q: U32, +k: U32) -> Data:
  K.P2(K.P2(S.Vars.has(vs, Ma.Code(), c), K.P2(S.Vars.has(vs, Ma.XL(), xl), K.P2(S.Vars.has(vs, Ma.XHi(), xh), K.P2(S.Vars.has(vs, Ma.YL(), yl), S.Vars.has(vs, Ma.YHi(), yh))))),
    K.P2(S.Vars.has(vs, Ma.PD(), d), K.P2(S.Vars.has(vs, G.Late.var(), q), K.P2(S.Vars.has(vs, Ma.Left(), k), S.Vars.has(vs, G.Stage(), 0)))))

# LEMMA
def inv(+n: U32, +vs: Vals(), +m: Mm.Buffers, +s: Me.St, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +q: U32, +k: U32, +r: Le.Room(vs), h: Ready(vs, c, xl, xh, yl, yh, d, q, k), run: P.Ran(G.Group.slice(G.Before()), n, 0, 0, vs, m, s), +t: At12(C.St.vs(s))) ->
  Three(Bool.and(J.Jump.is_goto(c), U32.is_eq(xh, 1920)), J.Jump.word(c, xh, yh), q, k):
  ((hc, (hx, (hxh, (hy, hyh)))), (hd, (hq, (hk, hs)))) = h
  +u0 = {Be.Us0(vs, c, xl, xh, yl, yh, d, q, k) : Le.Sets()}
  +u4 = {Be.Us4(vs, c, xl, xh, yl, yh, d, q, k) : Le.Sets()}
  +hw = J.Jump.word(c, xh, yh)
  +self = {Le.selfs(u0, vs, (hc, (hx, (hxh, (hy, (hyh, (hd, (T.held(vs, G.On(), r, {==}), (hq, (hk, Unit{})))))))))) : {Le.Puts(u0, vs) == vs : Vals()}}
  fifth(Bool.and(J.Jump.is_goto(c), U32.is_eq(xh, 1920)), n, Le.Puts(u4, vs), m, s, Bool.and(J.Jump.is_goto(c), U32.is_eq(xh, 1920)), hw, q, k, {==}, first(n, vs, m, c, xl, xh, yl, yh, d, q, k, r),
    (Le.knows(u4, vs, G.KH(), hw, r, {==}, {==}), (Le.knows(u4, vs, G.Late.var(), q, r, {==}, {==}), Le.knows(u4, vs, Ma.Left(), k, r, {==}, {==}))),
    (%Equal.sym(Maybe<&2, U32>, Me.At(U32, Le.Puts(u4, vs), G.Stage(), 0), Some{0}, Le.knows(u4, vs, G.Stage(), 0, r, {==}, hs)) : P.Yes(P.Among(Ys(), _)); {==}), t,
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Group.slice(Fifth()), n, 0, 0, Le.Puts(u4, vs), m), Me.Code.run(G.Group.slice(G.Before()), n, 0, 0, Le.Puts(u0, vs), m), Some{s},
      Equal.sym(Maybe<&2, Me.St>, Me.Code.run(G.Group.slice(G.Before()), n, 0, 0, Le.Puts(u0, vs), m), Me.Code.run(G.Group.slice(Fifth()), n, 0, 0, Le.Puts(u4, vs), m), lead(n, vs, m, c, xl, xh, yl, yh, d, q, k, r)),
      (%Equal.sym(Vals(), Le.Puts(u0, vs), vs, self) : P.Ran(G.Group.slice(G.Before()), n, 0, 0, _, m, s); run)))
