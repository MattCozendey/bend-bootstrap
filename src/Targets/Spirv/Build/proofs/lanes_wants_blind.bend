# The end of a pass, and what the lane saves, do not see the words that Pieces.want writes
# =======================================================================================
#
# Pieces.want of ../../Machine/group.bend writes how many pieces there may be, where they start and the mode, and it may ask the host. No step of the rest of the pass, and none of the save, touches one of these words. So the pass
# ends as without it (../../Machine/proofs/blind.bend, goes and words).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/marks.bend as Mx
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_then.bend as At
import ../../Machine/proofs/touched.bend as Td
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/blind.bend as Bl
import ../../Machine/proofs/blind_text.bend as Bt
import ../../Machine/proofs/blind_given.bend as Gv
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc

# The code
# --------

def Clear.code() -> Sh.Code:
  Ma.Let(G.Goes(), G.K(0), Ma.End())

def Late.code() -> Sh.Code:
  G.Top.late()

# the value of the operation goes to its place
def Give.code() -> Sh.Code:
  Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(6)), Sh.Code.if{Ma.Eq(Ma.V(Ma.Ok()), Ma.Shr(Ma.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End()},
    Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()}, Ma.End()}

def Last.code() -> Sh.Code:
  Ma.Let(Ma.Pc(), G.V(Ma.Next()), Sh.Code.if{G.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(G.V(Ma.Left()), G.K(1)), Ma.End()), Ma.Let(Ma.Run(), G.K(0), Ma.End()), Ma.End()})

# which words
# -----------

type Spot is Data:
  Spot{r: Nat, w: U32}

def Spots() -> List<&2, Spot>:
  [Spot{0n, 0}, Spot{0n, 3}, Spot{0n, 4}, Spot{1n, G.At.mode()}, Spot{1n, G.At.base()}, Spot{1n, G.At.many()}]

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Clean(+c: Sh.Code, +ks: Bt.Facts(), +links: Nat, +r: Nat, +w: U32) -> Bool:
  Td.Code.leaves(G.Group.slice(c), Con{G.Base(), Con{G.Rel(), Bt.Vars(ks)}}) && Bt.Clear(Td.Code.sites(c, Nil{}), ks, links, r, w)

# for all values under n of the variable i
def Under(n: Nat, +i: U32, +c: Sh.Code, +links: Nat, +r: Nat, +w: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      Clean(c, [Bt.Fact{i, Gr.U(p)}], links, r, w) && Under(p, i, c, links, r, w)

def Skips.code() -> Sh.Code:
  Ma.Let(G.T(), Ma.Eq(G.Entry.rec(G.V(G.Fc())), G.K(0)), Ma.End())

def Good.at(+links: Nat, +r: Nat, +w: U32) -> Bool:
  Clean(Clear.code(), Nil{}, links, r, w) && (Under(25n, G.Ent(), Late.code(), links, r, w) && (Clean(Ma.Floats(), Nil{}, links, r, w) && (Clean(Last.code(), Nil{}, links, r, w) && (Clean(Ma.Machine.save(), Nil{}, links, r, w) && (Under(8n, G.Fc(), Skips.code(), links, r, w) && Clean(L.Kept.code(), Nil{}, links, r, w))))))

def Good(ws: List<&2, Spot>, +links: Nat) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{Spot{+r, +w}, rest}:
      Good.at(links, r, w) && Good(rest, links)

def good(+links: Nat) -> Yes(Good(Spots(), links)):
  {==}

# One piece of code
# -----------------

def Vs() -> Data:
  List<&2, U32>

def Fs(+ks: Bt.Facts()) -> Vs():
  Con{G.Base(), Con{G.Rel(), Bt.Vars(ks)}}

# the word: its number in control
def Place.of(+links: Nat, +s: U32, +r: Nat, +w: U32) -> U32:
  A.Addr(Bt.Rs(links), s, r, w)

def Miss(+c: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers, +links: Nat, +s: U32, +r: Nat, +w: U32) -> Data:
  Bl.Miss(Bl.Of(c, n, vs, m), 0, Place.of(links, s, r, w))

# what holds of the word for all pieces
def Fine(+links: Nat, +r: Nat, +w: U32) -> Data:
  Gc.And(A.Areas.fine(Bt.Rs(links)), Gc.And({A.Has(Bt.Rs(links), r, w) == True{} : Bool}, {A.Buf(Bt.Rs(links), r) == 0 : U32}))

def clean(+c: Sh.Code, +ks: Bt.Facts(), +links: Nat, +s: U32, +r: Nat, +w: U32, +n: U32, +vs: Vs(), +m: Mm.Buffers, +cu: {Td.Code.sites(G.Group.slice(c), Nil{}) == Bt.Cut(Td.Code.sites(c, Nil{})) : Td.Sites()}, f: Fine(links, r, w), +kn: Bt.Knows(ks, links, s, vs), +h: Yes(Clean(c, ks, links, r, w))) -> Miss(c, n, vs, m, links, s, r, w):
  match f:
    case (+fi, (+hr, +br)):
      Bt.text(c, ks, links, s, r, w, n, vs, m, kn, fi, hr, br, cu, K.and.l(Td.Code.leaves(G.Group.slice(c), Fs(ks)), Bt.Clear(Td.Code.sites(c, Nil{}), ks, links, r, w), h), K.and.r(Td.Code.leaves(G.Group.slice(c), Fs(ks)), Bt.Clear(Td.Code.sites(c, Nil{}), ks, links, r, w), h))

def under.if(q: Bool, +p: Nat, +i: U32, +c: Sh.Code, +links: Nat, +r: Nat, +w: U32, +e: Nat, +o: {Nat.is_eq(e, p) == q : Bool}, +l: {Nat.is_lt(e, 1n+p) == True{} : Bool}, h: Yes(Clean(c, [Bt.Fact{i, Gr.U(p)}], links, r, w)), k: @+g: {Nat.is_lt(e, p) == True{} : Bool} -> Yes(Clean(c, [Bt.Fact{i, Gr.U(e)}], links, r, w))) -> Yes(Clean(c, [Bt.Fact{i, Gr.U(e)}], links, r, w)):
  match q:
    case True{}:
      %Equal.sym(Nat, e, p, K.eq.nat(e, p, o)) : Yes(Clean(c, [Bt.Fact{i, Gr.U(_)}], links, r, w))
      h
    case False{}:
      k(K.lt.before(e, p, l, o))

def under(n: Nat, +i: U32, +c: Sh.Code, +links: Nat, +r: Nat, +w: U32, +e: Nat, +l: {Nat.is_lt(e, n) == True{} : Bool}, +h: Yes(Under(n, i, c, links, r, w))) -> Yes(Clean(c, [Bt.Fact{i, Gr.U(e)}], links, r, w)):
  match n:
    case 0n:
      K.lt.zero(Yes(Clean(c, [Bt.Fact{i, Gr.U(e)}], links, r, w)), e, l)
    case 1n++p:
      under.if(Nat.is_eq(e, p), p, i, c, links, r, w, e, {==}, l, K.and.l(Clean(c, [Bt.Fact{i, Gr.U(p)}], links, r, w), Under(p, i, c, links, r, w), h), g => under(p, i, c, links, r, w, e, g, K.and.r(Clean(c, [Bt.Fact{i, Gr.U(p)}], links, r, w), Under(p, i, c, links, r, w), h)))

# in the row of a pass
def Row(+a: Sh.Code) -> Sh.Code:
  Sh.Code.if{G.K(1), a, Ma.End(), Ma.End()}

def row(+a: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers, +b: U32, +j: U32, h: Bl.Miss(Bl.Of(a, n, vs, m), b, j)) -> Bl.Miss(Bl.Of(Row(a), n, vs, m), b, j):
  Bl.part(G.K(1), a, Ma.End(), n, vs, m, b, j, Unit{}, x => p => Bl.pick(U32.is_ne(x, 0), Bl.Of(a, n, vs, m), Bl.Of(Ma.End(), n, vs, m), b, j, q => h, q => Unit{}))

# the variables stay
def carry(+c: Sh.Code, +ks: Bt.Facts(), +links: Nat, +s: U32, +n: U32, +vs: Vs(), +m: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +o: Yes(Td.Code.leaves(G.Group.slice(c), Fs(ks))), e: {At.Code(c, n, vs, m) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, k: Bt.Knows(ks, links, s, vs)) -> Bt.Knows(ks, links, s, ws):
  Bt.kept(ks, links, s, vs, ws, Td.kept(G.Group.slice(c), n, 0, 0, Fs(ks), vs, vs, m, Me.St{ws, cs}, e, o, Td.kept.all(Fs(ks), vs)), k)

# The value of the operation
# --------------------------

def Has(+vs: Vs(), +i: U32, +x: U32) -> Data:
  {Me.At(U32, vs, i, 0) == Some{x} : Maybe<&2, U32>}

# the place of the word, as a number: it is not in the frames, which end at the word t
def Out(+links: Nat, +s: U32, +r: Nat, +w: U32, +t: Nat) -> Data:
  Hp.Ex(Nat, p => Gc.And({Place.of(links, s, r, w) == U32.add(s, Gr.U(p)) : U32}, Gc.And(Gv.Out(p, t), {Nu.fits(Nms.n32(), t) == True{} : Bool})))

# U holds the place of the value, i, when it holds something
def there(+vs: Vs(), +i: Nat, +y: U32, +h: Has(Me.With(U32, vs, Ma.U(), 0, Gr.U(i)), Ma.U(), y)) -> Has(Me.With(U32, vs, Ma.U(), 0, Gr.U(i)), Ma.U(), Gr.U(i)):
  %Equal.sym(U32, Gr.U(i), y, Gv.with.at(vs, Ma.U(), 0, Gr.U(i), y, h)) : Has(Me.With(U32, vs, Ma.U(), 0, Gr.U(i)), Ma.U(), _)
  h

def Aim(+e: Sh.Exp, +n: U32, +vs: Vs(), +m: Mm.Buffers, +v: U32) -> Data:
  {Me.Exp.eval(G.Group.index(0, Mx.X(e)), n, vs, m) == Some{v} : Maybe<&2, U32>}

def Val(+e: Sh.Exp, +n: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32) -> Data:
  {Me.Exp.eval(Mx.X(e), n, vs, m) == Some{x} : Maybe<&2, U32>}

def there.eq(+vs: Vs(), +i: Nat, +y: U32, +us: Vs(), +e: {us == Me.With(U32, vs, Ma.U(), 0, Gr.U(i)) : Vs()}, h: Has(us, Ma.U(), y)) -> Has(us, Ma.U(), Gr.U(i)):
  %Equal.sym(Vs(), us, Me.With(U32, vs, Ma.U(), 0, Gr.U(i)), e) : Has(_, Ma.U(), Gr.U(i))
  there(vs, i, y, (%e : Has(_, Ma.U(), y); h))

# the word at U, and the one c words behind it
def at.first(+vs: Vs(), +i: Nat, +n: U32, +m: Mm.Buffers, +v: U32, +us: Vs(), +e: {us == Me.With(U32, vs, Ma.U(), 0, Gr.U(i)) : Vs()}, h: Aim(Ma.V(Ma.U()), n, us, m, v)) -> Val(Ma.V(Ma.U()), n, us, m, Gr.U(i)):
  Bt.two(Sh.Bin.add{}, Me.At(U32, us, G.Base(), 0), Me.At(U32, us, Ma.U(), 0), v, Val(Ma.V(Ma.U()), n, us, m, Gr.U(i)), h, a => y => p => q => r => there.eq(vs, i, y, us, e, q))

def at.next(+c: U32, +cn: Nat, +ec: {Gr.U(cn) == c : U32}, +vs: Vs(), +i: Nat, +n: U32, +m: Mm.Buffers, +v: U32, +us: Vs(), +e: {us == Me.With(U32, vs, Ma.U(), 0, Gr.U(i)) : Vs()}, h: Aim(Ma.Add(Ma.V(Ma.U()), Ma.K(c)), n, us, m, v)) -> Val(Ma.Add(Ma.V(Ma.U()), Ma.K(c)), n, us, m, Gr.U(Nat.add(i, cn))):
  Bt.two(Sh.Bin.add{}, Me.At(U32, us, G.Base(), 0), Bt.Two(Sh.Bin.add{}, Me.At(U32, us, Ma.U(), 0), Some{c}), v, Val(Ma.Add(Ma.V(Ma.U()), Ma.K(c)), n, us, m, Gr.U(Nat.add(i, cn))), h, a => y => p => q => r =>
    Bt.two(Sh.Bin.add{}, Me.At(U32, us, Ma.U(), 0), Some{c}, y, Val(Ma.Add(Ma.V(Ma.U()), Ma.K(c)), n, us, m, Gr.U(Nat.add(i, cn))), q, a2 => y2 => p2 => q2 => r2 =>
      (%Equal.sym(Maybe<&2, U32>, Me.At(U32, us, Ma.U(), 0), Some{Gr.U(i)}, there.eq(vs, i, a2, us, e, p2)) : {Bt.Two(Sh.Bin.add{}, _, Some{c}) == Some{Gr.U(Nat.add(i, cn))} : Maybe<&2, U32>};
        %ec : {Some{U32.add(Gr.U(i), _)} == Some{Gr.U(Nat.add(i, cn))} : Maybe<&2, U32>};
        %Gr.nat(i, cn) : {Some{_} == Some{Gr.U(Nat.add(i, cn))} : Maybe<&2, U32>};
        {==})))

# such a place is not that of the word
def miss.at(+e: Sh.Exp, +c: Nat, +i: Nat, +n: U32, +us: Vs(), +m: Mm.Buffers, +v: U32, +links: Nat, +s: U32, +r: Nat, +w: U32, +t: Nat, +b: Has(us, G.Base(), s), +l: Gc.Le(64n, i), +hh: Gc.Le(Nat.add(1n+c, i), t), o: Out(links, s, r, w, t), +q: Aim(e, n, us, m, v), +u: Val(e, n, us, m, Gr.U(Nat.add(i, c)))) -> {W.Apart(0, v, 0, Place.of(links, s, r, w)) == True{} : Bool}:
  match o:
    case (+p, (+ep, (+op, +ft))):
      %Equal.sym(U32, Place.of(links, s, r, w), U32.add(s, Gr.U(p)), ep) : {W.Apart(0, v, 0, _) == True{} : Bool}
      Gv.spot(c, e, n, us, m, s, i, p, t, v, b, u, op, ft, K.le.trans(64n, i, Nat.add(i, c), l, K.le.add(i, c)), (%K.add.comm(c, i) : Gc.Le(1n+_, t); hh) , q)

def E0() -> Sh.Exp:
  Ma.V(Ma.U())

def Ec(+c: U32) -> Sh.Exp:
  Ma.Add(Ma.V(Ma.U()), Ma.K(c))

# what is so when the value is written. us: the variables, with the place i in U
def Aimed(+vs: Vs(), +us: Vs(), +i: Nat, +links: Nat, +s: U32, +r: Nat, +w: U32, +t: Nat) -> Data:
  Gc.And({us == Me.With(U32, vs, Ma.U(), 0, Gr.U(i)) : Vs()}, Gc.And(Has(us, G.Base(), s), Gc.And(Gc.Le(64n, i), Out(links, s, r, w, t))))

def first(+n: U32, +vs: Vs(), +us: Vs(), +i: Nat, +m: Mm.Buffers, +v: U32, +links: Nat, +s: U32, +r: Nat, +w: U32, +t: Nat, h: Aimed(vs, us, i, links, s, r, w, t), +l: Gc.Le(1n+i, t), +q: Aim(E0(), n, us, m, v)) -> {W.Apart(0, v, 0, Place.of(links, s, r, w)) == True{} : Bool}:
  match h:
    case (+e, (+b, (+l6, +o))):
      miss.at(E0(), 0n, i, n, us, m, v, links, s, r, w, t, b, l6, l, o, q, (%Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : Val(E0(), n, us, m, Gr.U(_)); at.first(vs, i, n, m, v, us, e, q)))

def next(+c: U32, +cn: Nat, +ec: {Gr.U(cn) == c : U32}, +n: U32, +vs: Vs(), +us: Vs(), +i: Nat, +m: Mm.Buffers, +v: U32, +links: Nat, +s: U32, +r: Nat, +w: U32, +t: Nat, h: Aimed(vs, us, i, links, s, r, w, t), +l: Gc.Le(Nat.add(1n+cn, i), t), +q: Aim(Ec(c), n, us, m, v)) -> {W.Apart(0, v, 0, Place.of(links, s, r, w)) == True{} : Bool}:
  match h:
    case (+e, (+b, (+l6, +o))):
      miss.at(Ec(c), cn, i, n, us, m, v, links, s, r, w, t, b, l6, l, o, q, at.next(c, cn, ec, vs, i, n, m, v, us, e, q))

# the two words of a second value, when there is one
def Second(+vs: Vs(), +i: Nat, +t: Nat) -> Data:
  Gc.Alt(Gc.And(Has(vs, Ma.Many.var(), 1), Gc.Le(2n+i, t)), Gc.And(Has(vs, Ma.Many.var(), 2), Gc.Le(4n+i, t)))

def pair(+n: U32, +vs: Vs(), +us: Vs(), +i: Nat, +m: Mm.Buffers, +links: Nat, +s: U32, +r: Nat, +w: U32, +t: Nat, +h: Aimed(vs, us, i, links, s, r, w, t), +l: Gc.Le(4n+i, t)) -> Miss(Gv.Two.code(), n, us, m, links, s, r, w):
  Bl.put(0, Ec(2), Ma.Y(), Ma.Put(0, Ec(3), Ma.YH(), Ma.End()), n, us, m, 0, Place.of(links, s, r, w), Unit{}, Unit{}, v => q => next(2, 2n, {==}, n, vs, us, i, m, v, links, s, r, w, t, h, K.le.trans(3n+i, 4n+i, t, K.le.right(1n, 3n+i), l), q),
    z => Bl.put(0, Ec(3), Ma.YH(), Ma.End(), n, us, z, 0, Place.of(links, s, r, w), Unit{}, Unit{}, v => q => next(3, 3n, {==}, n, vs, us, i, z, v, links, s, r, w, t, h, l, q), z2 => Unit{}))

def Ask() -> Sh.Exp:
  Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2))

def second(+n: U32, +vs: Vs(), +us: Vs(), +i: Nat, +m: Mm.Buffers, +links: Nat, +s: U32, +r: Nat, +w: U32, +t: Nat, +h: Aimed(vs, us, i, links, s, r, w, t), k: Second(us, i, t)) -> Miss(Sh.Code.if{Ask(), Gv.Two.code(), Ma.End(), Ma.End()}, n, us, m, links, s, r, w):
  match k:
    case Inl{(+a, +l)}:
      Bl.part(Ask(), Gv.Two.code(), Ma.End(), n, us, m, 0, Place.of(links, s, r, w), Unit{}, x => p => (%K.some.inj(U32, 0, x, (%p : {Some{0} == _ : Maybe<&2, U32>}; %Equal.sym(Maybe<&2, U32>, Me.At(U32, us, Ma.Many.var(), 0), Some{1}, a) : {Some{0} == Bt.Two(Sh.Bin.eq{}, _, Some{2}) : Maybe<&2, U32>}; {==})) :
        Bl.Miss(Bool.pick(T.Touches(), U32.is_ne(_, 0), Bl.Of(Gv.Two.code(), n, us, m), Bl.Of(Ma.End(), n, us, m)), 0, Place.of(links, s, r, w)); Unit{}))
    case Inr{(_, +l)}:
      Bl.part(Ask(), Gv.Two.code(), Ma.End(), n, us, m, 0, Place.of(links, s, r, w), Unit{}, x => p => Bl.pick(U32.is_ne(x, 0), Bl.Of(Gv.Two.code(), n, us, m), Bl.Of(Ma.End(), n, us, m), 0, Place.of(links, s, r, w), g => pair(n, vs, us, i, m, links, s, r, w, t, h, l), g => Unit{}))

def second.least(+us: Vs(), +i: Nat, +t: Nat, k: Second(us, i, t)) -> Gc.Le(2n+i, t):
  match k:
    case Inl{(_, l)}:
      l
    case Inr{(_, l)}:
      K.le.trans(2n+i, 4n+i, t, K.le.right(2n, 2n+i), l)

# LEMMA
def puts(+n: U32, +vs: Vs(), +us: Vs(), +i: Nat, +m: Mm.Buffers, +links: Nat, +s: U32, +r: Nat, +w: U32, +t: Nat, +h: Aimed(vs, us, i, links, s, r, w, t), +k: Second(us, i, t)) -> Miss(Gv.Puts.code(), n, us, m, links, s, r, w):
  +l = {second.least(us, i, t, k) : Gc.Le(2n+i, t)}
  +more = {Sh.Code.if{Ask(), Gv.Two.code(), Ma.End(), Ma.End()} : Sh.Code}
  Bl.put(0, E0(), Ma.V(Ma.RL()), Ma.Put(0, Ec(1), Ma.V(Ma.RH()), more), n, us, m, 0, Place.of(links, s, r, w), Unit{}, Unit{}, v => q => first(n, vs, us, i, m, v, links, s, r, w, t, h, K.le.trans(1n+i, 2n+i, t, K.le.right(1n, 1n+i), l), q),
    z => Bl.put(0, Ec(1), Ma.V(Ma.RH()), more, n, us, z, 0, Place.of(links, s, r, w), Unit{}, Unit{}, v => q => next(1, 1n, {==}, n, vs, us, i, z, v, links, s, r, w, t, h, l, q), z2 => second(n, vs, us, i, z2, links, s, r, w, t, h, k)))
