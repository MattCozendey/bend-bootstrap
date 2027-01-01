# The first lane is back at its place: Clean and Top
# ==================================================
#
# Last of ./park_back.bend. LEMMA last: it runs. Clean leaves the memory, the frames and the links that Clean.links does not name (clean.mem, clean.frame, clean.link); what it does to the registers says clean of
# ../../Build/proofs/lanes_clean_code.bend. Top writes two words before the memory of the lane (Topped), and the variables that say how many entries are offered stay when they are not more than the entries (few).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/order.bend as Or
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./floats/numbers.bend as Fn
import ./floats/mul.bend as Fm
import ./operand.bend as O
import ./words.bend as Wo
import ./writes.bend as W
import ./stores.bend as St
import ./lets.bend as Le
import ./passes_step.bend as Ps
import ./passes_count.bend as Pc
import ./park_words.bend as Pw
import ./park_pass.bend as Pp
import ./passes_code.bend as P
import ./park_kept.bend as Pt
import ./park_turn.bend as Tu
import ./park_twin.bend as Tw
import ./park_rows.bend as Pr
import ./park_regs.bend as Re
import ./park_out.bend as Po
import ./park_whole.bend as Pk
import ./park_back.bend as Bk
import ./park_round.bend as Ro
import ./sure.bend as Su
import ./rooms.bend as Rs
import ./touched.bend as To
import ./park_show.bend as Sw

def Vals() -> Data:
  List<&2, U32>

# Clean
# -----

def Stay() -> Vals():
  [Ma.Two(), G.Ent(), G.Fc(), G.Ripe(), G.Ready(), Ma.Fp(), Ma.Alt(), Ma.Acc(), Ma.Pc(), Ma.Sp(), G.Join(), G.Aside()]

def Cleaned(+w: Su.Mode, +n: U32, +two: Nat, +vs: Vals(), +v: Mm.Buffers) -> Data:
  Su.Runs(G.Clean(), n, Sw.E0(), 0n, two, w, Stay(), vs, v)

def cleaned.leaves(+w: Su.Mode, +n: U32, +two: Nat, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, e: {Me.Code.run(G.Clean(), n, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, r: Cleaned(w, n, two, vs, v)) -> Su.Wrote(w, two, v, ds):
  (+us, (+es, (+f, (_, (_, wr))))) = r
  %Sw.same.end(Me.Code.run(G.Clean(), n, 0, 0, vs, v), ws, ds, us, es, e, f) : Su.Wrote(w, two, v, _)
  wr

# LEMMA: it runs, and its variables stay
def clean(+n: U32, +two: Nat, +vs: Vals(), +v: Mm.Buffers, +h: Sw.Slice(two, vs, v)) -> Cleaned(Su.Sized{1}, n, two, vs, v):
  Su.calm(G.Clean(), n, Sw.E0(), 0n, two, Su.Sized{1}, Stay(), vs, v, h, Unit{}, {==})

def clean.mem(+n: U32, +two: Nat, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, e: {Me.Code.run(G.Clean(), n, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +h: Sw.Slice(two, vs, v), +i: U32) -> {Me.Read(ds, 1, i) == Me.Read(v, 1, i) : Maybe<&2, U32>}:
  cleaned.leaves(Su.Mem{i}, n, two, vs, v, ws, ds, e, Su.calm(G.Clean(), n, Sw.E0(), 0n, two, Su.Mem{i}, Stay(), vs, v, h, Unit{}, {==}))

def clean.frame(+n: U32, +two: Nat, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, e: {Me.Code.run(G.Clean(), n, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +h: Sw.Slice(two, vs, v), +y: Nat, +l1: Li.Le(128n, y), +l2: Li.Le(1n+y, Sl.Slice.links(two))) -> {Me.Read(ds, 0, Gr.U(y)) == Me.Read(v, 0, Gr.U(y)) : Maybe<&2, U32>}:
  cleaned.leaves(Su.Frame{y}, n, two, vs, v, ws, ds, e, Su.calm(G.Clean(), n, Sw.E0(), 0n, two, Su.Frame{y}, Stay(), vs, v, h, (l1, l2), {==}))

# whether Clean leaves the word j of the links: the entries, the word of the work, and the parked place
def Clean.links(+j: Nat) -> Bool:
  Su.Calm(G.Clean(), Sw.E0(), Su.Link{j}, Stay())

def clean.link(+n: U32, +two: Nat, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, e: {Me.Code.run(G.Clean(), n, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +h: Sw.Slice(two, vs, v), +j: Nat, +lj: Li.Le(1n+j, 128n), o: Su.Yes(Clean.links(j))) -> {Me.Read(ds, 0, Gr.U(Po.L(two, j))) == Me.Read(v, 0, Gr.U(Po.L(two, j))) : Maybe<&2, U32>}:
  cleaned.leaves(Su.Link{j}, n, two, vs, v, ws, ds, e, Su.calm(G.Clean(), n, Sw.E0(), 0n, two, Su.Link{j}, Stay(), vs, v, h, lj, o))

def Sixteen(k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+(+p):
      Clean.links(Nat.add(64n, p)) && Sixteen(p)

# the entries, the work, and the place
def some.links() -> K.P2(Su.Yes(Sixteen(16n)), K.P2(Su.Yes(Clean.links(17n)), Su.Yes(Clean.links(119n)))):
  ({==}, ({==}, {==}))

# Top: two words of the memory
# ----------------------------

# the first word of the memory of the lane, less k
def Before(+b: Nat, +k: U32) -> U32:
  U32.sub(Gr.U(Pw.Note0(b)), k)

def Place(+k: U32) -> Sh.Exp:
  Ma.Sub(Ma.Shr(G.Reg(54), 2), G.K(k))

def place.at(+n: U32, +vs: Vals(), +v: Mm.Buffers, +b: Nat, +k: U32, +fb: Pc.Fits(Nat.mul(8n, b)), +hb: {Me.Read(v, 0, 54) == Some{Gr.U(Nat.mul(8n, b))} : Maybe<&2, U32>}) -> {Me.Exp.eval(Place(k), n, vs, v) == Some{Before(b, k)} : Maybe<&2, U32>}:
  Pw.op(Sh.Bin.sub{}, Ma.Shr(G.Reg(54), 2), G.K(k), n, vs, v, Gr.U(Pw.Note0(b)), k, Before(b, k), Pw.op(Sh.Bin.shr{}, G.Reg(54), G.K(2), n, vs, v, Gr.U(Nat.mul(8n, b)), 2, Gr.U(Pw.Note0(b)), Pr.word(G.K(54), n, vs, v, 0, 54, Gr.U(Nat.mul(8n, b)), {==}, hb), {==}, Pw.quarter(b, fb)), {==}, {==})

# how many words the collector may keep
def Keeps() -> Sh.Exp:
  G.Pick(Ma.Join(G.V(G.Me()), Ma.Join(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.many())), Ma.Join(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.stop())), Ma.Eq(G.V(G.Mode()), G.K(G.Mode.new()))))), G.K(0), G.K(24))

def Seven() -> Sh.Code:
  P.Rest(2n, G.Top())

def Watches() -> Sh.Code:
  P.Rest(7n, Seven())

def top.is() -> {G.Top() == Ma.Put(1, Place(1920), G.V(G.Ent()), Ma.Put(1, Place(2), Keeps(), Seven())) : Sh.Code}:
  {==}

def Topped(+b: Nat, +e: Nat, +k: U32, +v: Mm.Buffers) -> Mm.Buffers:
  St.Do(St.Do(v, 1, Before(b, 1920), Gr.U(e)), 1, Before(b, 2), k)

# LEMMA: the other words of the memory stay
def topped.mem(+b: Nat, +e: Nat, +k: U32, +v: Mm.Buffers, +i: U32, +h1: W.In(v, 1, Before(b, 1920)), +h2: W.In(St.Do(v, 1, Before(b, 1920), Gr.U(e)), 1, Before(b, 2)), n1: {U32.is_eq(Before(b, 1920), i) == False{} : Bool}, n2: {U32.is_eq(Before(b, 2), i) == False{} : Bool}) -> {Me.Read(Topped(b, e, k, v), 1, i) == Me.Read(v, 1, i) : Maybe<&2, U32>}:
  +u = St.Do(v, 1, Before(b, 1920), Gr.U(e))
  Equal.trans(Maybe<&2, U32>, Me.Read(Topped(b, e, k, v), 1, i), Me.Read(u, 1, i), Me.Read(v, 1, i), Pp.stays(u, 1, Before(b, 2), k, 1, i, h2, n2), Pp.stays(v, 1, Before(b, 1920), Gr.U(e), 1, i, h1, n1))

# LEMMA: and the slice
def topped.slice(+b: Nat, +e: Nat, +k: U32, +v: Mm.Buffers, +c: U32, +i: U32, +h1: W.In(v, 1, Before(b, 1920)), +h2: W.In(St.Do(v, 1, Before(b, 1920), Gr.U(e)), 1, Before(b, 2)), +nc: {U32.is_eq(1, c) == False{} : Bool}) -> {Me.Read(Topped(b, e, k, v), c, i) == Me.Read(v, c, i) : Maybe<&2, U32>}:
  +u = St.Do(v, 1, Before(b, 1920), Gr.U(e))
  Equal.trans(Maybe<&2, U32>, Me.Read(Topped(b, e, k, v), c, i), Me.Read(u, c, i), Me.Read(v, c, i), Pp.stays(u, 1, Before(b, 2), k, c, i, h2, Pt.buf.no(1, c, U32.is_eq(Before(b, 2), i), nc)), Pp.stays(v, 1, Before(b, 1920), Gr.U(e), c, i, h1, Pt.buf.no(1, c, U32.is_eq(Before(b, 1920), i), nc)))

# Top: the variables
# ------------------

# e entries, of which fc are offered and rp can be; rd: which have a result
#
# no more are offered than there are
def Few(+e: Nat, +fc: U32, +rp: U32) -> Data:
  K.P2({U32.is_lt(Gr.U(e), fc) == False{} : Bool}, {U32.is_lt(Gr.U(e), rp) == False{} : Bool})

def Clip(+i: U32) -> Sh.Exp:
  G.Pick(Ma.Lt(G.V(G.Ent()), G.V(i)), G.V(G.Ent()), G.V(i))

def pick.of(+c: Sh.Exp, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Vals(), +v: Mm.Buffers, +k: U32, +a: U32, +d: U32, ec: {Me.Exp.eval(c, n, vs, v) == Some{k} : Maybe<&2, U32>}, ex: {Me.Exp.eval(x, n, vs, v) == Some{a} : Maybe<&2, U32>}, ey: {Me.Exp.eval(y, n, vs, v) == Some{d} : Maybe<&2, U32>}) -> {Me.Exp.eval(Sh.Exp.pick{c, x, y}, n, vs, v) == Some{Me.Pick(k, a, d)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(c, n, vs, v), Some{k}, ec) : {Maybe.bind(&2, U32, U32, _, +j => Maybe.bind(&2, U32, U32, Me.Exp.eval(x, n, vs, v), +u => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, v), w => Some{Me.Pick(j, u, w)}))) == Some{Me.Pick(k, a, d)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(x, n, vs, v), Some{a}, ex) : {Maybe.bind(&2, U32, U32, _, +u => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, v), w => Some{Me.Pick(k, u, w)})) == Some{Me.Pick(k, a, d)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(y, n, vs, v), Some{d}, ey) : {Maybe.bind(&2, U32, U32, _, w => Some{Me.Pick(k, a, w)}) == Some{Me.Pick(k, a, d)} : Maybe<&2, U32>}
  {==}

def clip.at(+n: U32, +vs: Vals(), +v: Mm.Buffers, +i: U32, +e: U32, +x: U32, +he: Ps.Held(vs, G.Ent(), e), +hx: Ps.Held(vs, i, x), lt: {U32.is_lt(e, x) == False{} : Bool}) -> {Me.Exp.eval(Clip(i), n, vs, v) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Clip(i), n, vs, v), Some{Me.Pick(Me.Bit(U32.is_lt(e, x)), e, x)}, Some{x}, pick.of(Ma.Lt(G.V(G.Ent()), G.V(i)), G.V(G.Ent()), G.V(i), n, vs, v, Me.Bit(U32.is_lt(e, x)), e, x, Pw.op(Sh.Bin.lt{}, G.V(G.Ent()), G.V(i), n, vs, v, e, x, Me.Bit(U32.is_lt(e, x)), he, hx, {==}), he, hx),
    (%Equal.sym(Bool, U32.is_lt(e, x), False{}, lt) : {Some{Me.Pick(Me.Bit(_), e, x)} == Some{x} : Maybe<&2, U32>}; {==}))

# the bits of the entries that there are, up to 8
def Mask(+e: U32) -> U32:
  U32.sub(O.Left(1, Wo.Bits(Me.Pick(Me.Bit(U32.is_lt(e, 8)), e, 8))), 1)

def MaskExp() -> Sh.Exp:
  Ma.Sub(Ma.Shift(Sh.Bin.shl{}, G.K(1), G.Pick(Ma.Lt(G.V(G.Ent()), G.K(8)), G.V(G.Ent()), G.K(8))), G.K(1))

def mask.at(+n: U32, +vs: Vals(), +v: Mm.Buffers, +e: U32, +he: Ps.Held(vs, G.Ent(), e)) -> {Me.Exp.eval(MaskExp(), n, vs, v) == Some{Mask(e)} : Maybe<&2, U32>}:
  +m = G.Pick(Ma.Lt(G.V(G.Ent()), G.K(8)), G.V(G.Ent()), G.K(8))
  +x = Me.Pick(Me.Bit(U32.is_lt(e, 8)), e, 8)
  Pw.op(Sh.Bin.sub{}, Ma.Shift(Sh.Bin.shl{}, G.K(1), m), G.K(1), n, vs, v, O.Left(1, Wo.Bits(x)), 1, Mask(e),
    Pw.op(Sh.Bin.shl{}, G.K(1), Ma.And(m, G.K(31)), n, vs, v, 1, U32.and(x, 31), O.Left(1, Wo.Bits(x)), {==}, Pw.op(Sh.Bin.and{}, m, G.K(31), n, vs, v, x, 31, U32.and(x, 31), pick.of(Ma.Lt(G.V(G.Ent()), G.K(8)), G.V(G.Ent()), G.K(8), n, vs, v, Me.Bit(U32.is_lt(e, 8)), e, 8, Pw.op(Sh.Bin.lt{}, G.V(G.Ent()), G.K(8), n, vs, v, e, 8, Me.Bit(U32.is_lt(e, 8)), he, {==}, {==}), he, {==}), {==}, {==}), Wo.shl(1, x)), {==}, {==})

def C6() -> Sh.Code:
  P.Rest(1n, Seven())

def C5() -> Sh.Code:
  P.Rest(1n, C6())

def C4() -> Sh.Code:
  P.Rest(1n, C5())

def C3() -> Sh.Code:
  P.Rest(1n, C4())

def C2() -> Sh.Code:
  P.Rest(1n, C3())

def Spec.exp() -> Sh.Exp:
  Ma.Or0(Ma.Ge(G.V(G.Ent()), G.V(G.Spec())), G.V(G.Spec()))

def seven.is() -> {Seven() == Ma.Let(G.Aged(), Clip(G.Aged()), Ma.Let(G.Fc(), Clip(G.Fc()), Ma.Let(G.Ripe(), Clip(G.Ripe()), Ma.Let(G.Spec(), Spec.exp(), Ma.Let(G.Ready(), Ma.And(G.V(G.Ready()), MaskExp()), Ma.Let(G.Watch(), G.None32(), Ma.Let(G.Phase(), G.K(0), Watches()))))))) : Sh.Code}:
  {==}

# what is held of the four
def Four(+e: U32, +fc: U32, +rp: U32, +rd: U32) -> Le.Sets():
  [Le.Known{G.Ent(), e}, Le.Known{G.Fc(), fc}, Le.Known{G.Ripe(), rp}, Le.Known{G.Ready(), rd}]

def Set.names(us: Le.Sets()) -> Vals():
  match us:
    case Nil{}:
      Nil{}
    case Con{Le.Known{i, _}, rest}:
      Con{i, Set.names(rest)}

def has.same(us: Le.Sets(), +vs: Vals(), +ws: Vals(), h: Le.Has.all(us, vs), s: Su.Same(Set.names(us), vs, ws)) -> Le.Has.all(us, ws):
  match us h s:
    case Nil{} _ _:
      Unit{}
    case Con{Le.Known{+i, +x}, +rest} Tuple{e, es} Tuple{+f, fs}:
      (Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, i, 0), Me.At(U32, vs, i, 0), Some{x}, f, e), has.same(rest, vs, ws, es, fs))

def Full(+two: Nat, +us: Le.Sets(), +vs: Vals(), +v: Mm.Buffers) -> Data:
  K.P2(Sw.Slice(two, vs, v), Le.Has.all(us, vs))

def full.set(+two: Nat, +us: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, +i: U32, +x: U32, k: Full(two, us, vs, v), n1: Su.Yes(Su.Nin([G.Base(), G.Rel()], i)), n2: Su.Yes(Su.Nin(Set.names(us), i))) -> Full(two, us, Me.With(U32, vs, i, 0, x), v):
  (h, hu) = k
  (Su.here.with(Sw.E0(), 0n, two, vs, v, i, x, h, n1, {==}), has.same(us, vs, Me.With(U32, vs, i, 0, x), hu, Su.same.with(Set.names(us), vs, i, x, n2)))

def room.full(+two: Nat, +us: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, k: Full(two, us, vs, v)) -> Le.Room(vs):
  (((_, r), _), _) = k
  r

def ent.full(+two: Nat, +e: U32, +fc: U32, +rp: U32, +rd: U32, +vs: Vals(), +v: Mm.Buffers, k: Full(two, Four(e, fc, rp, rd), vs, v)) -> K.P2(Ps.Held(vs, G.Ent(), e), K.P2(Ps.Held(vs, G.Fc(), fc), K.P2(Ps.Held(vs, G.Ripe(), rp), Ps.Held(vs, G.Ready(), rd)))):
  (_, (h1, (h2, (h3, (h4, _))))) = k
  (h1, (h2, (h3, h4)))

# a value that is set to what it is
def full.again(+two: Nat, +us: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, +i: U32, +x: U32, k: Full(two, us, vs, v), hx: Ps.Held(vs, i, x)) -> Full(two, us, Me.With(U32, vs, i, 0, x), v):
  %Equal.sym(Vals(), Me.With(U32, vs, i, 0, x), vs, Le.with.self(vs, i, 0, x, hx)) : Full(two, us, _, v)
  k

def three(+two: Nat, +e: U32, +fc: U32, +rp: U32, +rd: U32, +vs: Vals(), +v: Mm.Buffers, k: Full(two, Four(e, fc, rp, rd), vs, v)) -> Full(two, [Le.Known{G.Ent(), e}, Le.Known{G.Fc(), fc}, Le.Known{G.Ripe(), rp}], vs, v):
  (h, (h1, (h2, (h3, _)))) = k
  (h, (h1, (h2, (h3, Unit{}))))

def ready.join(+two: Nat, +e: U32, +fc: U32, +rp: U32, +vs: Vals(), +v: Mm.Buffers, +x: U32, +r: Le.Room(vs), k: Full(two, [Le.Known{G.Ent(), e}, Le.Known{G.Fc(), fc}, Le.Known{G.Ripe(), rp}], Me.With(U32, vs, G.Ready(), 0, x), v)) -> Full(two, Four(e, fc, rp, x), Me.With(U32, vs, G.Ready(), 0, x), v):
  (h, (h1, (h2, (h3, _)))) = k
  (h, (h1, (h2, (h3, (Le.with.same(vs, G.Ready(), 0, x, Le.there(vs, G.Ready(), r, {==})), Unit{})))))

def at.one(+e: U32, +fc: U32, +rp: U32, +rd: U32, +vs: Vals(), h: Le.Has.all(Four(e, fc, rp, rd), vs)) -> Ps.Held(vs, G.Ent(), e):
  (x, _) = h
  x

def at.two(+e: U32, +fc: U32, +rp: U32, +rd: U32, +vs: Vals(), h: Le.Has.all(Four(e, fc, rp, rd), vs)) -> Ps.Held(vs, G.Fc(), fc):
  (_, (x, _)) = h
  x

def at.three(+e: U32, +fc: U32, +rp: U32, +rd: U32, +vs: Vals(), h: Le.Has.all(Four(e, fc, rp, rd), vs)) -> Ps.Held(vs, G.Ripe(), rp):
  (_, (_, (x, _))) = h
  x

def at.four(+e: U32, +fc: U32, +rp: U32, +rd: U32, +vs: Vals(), h: Le.Has.all(Four(e, fc, rp, rd), vs)) -> Ps.Held(vs, G.Ready(), rd):
  (_, (_, (_, (x, _)))) = h
  x

# the last value: Ready
def full.ready(+two: Nat, +e: U32, +fc: U32, +rp: U32, +rd: U32, +vs: Vals(), +v: Mm.Buffers, +x: U32, +k: Full(two, Four(e, fc, rp, rd), vs, v)) -> Full(two, Four(e, fc, rp, x), Me.With(U32, vs, G.Ready(), 0, x), v):
  ready.join(two, e, fc, rp, vs, v, x, room.full(two, Four(e, fc, rp, rd), vs, v, k), full.set(two, [Le.Known{G.Ent(), e}, Le.Known{G.Fc(), fc}, Le.Known{G.Ripe(), rp}], vs, v, G.Ready(), x, three(two, e, fc, rp, rd, vs, v, k), {==}, {==}))

def sevens(+n: U32, +two: Nat, +e: U32, +fc: U32, +rp: U32, +rd: U32, +vs: Vals(), +v: Mm.Buffers, +k: Full(two, Four(e, fc, rp, rd), vs, v), sa: Su.Some.of(Me.Exp.eval(Clip(G.Aged()), n, vs, v)), +l1: {U32.is_lt(e, fc) == False{} : Bool}, +l2: {U32.is_lt(e, rp) == False{} : Bool}) ->
  Sigma<&2, &2, Vals(), ws => K.P2({Me.Code.run(Seven(), n, 0, 0, vs, v) == Me.Code.run(C4(), n, 0, 0, ws, v) : Maybe<&2, Me.St>}, Full(two, Four(e, fc, rp, rd), ws, v))>:
  (+a, +ea) = sa
  +us = Four(e, fc, rp, rd)
  +v1 = Me.With(U32, vs, G.Aged(), 0, a)
  +k1 = {full.set(two, us, vs, v, G.Aged(), a, k, {==}, {==}) : Full(two, us, v1, v)}
  +v2 = Me.With(U32, v1, G.Fc(), 0, fc)
  +h1 = {K.p2.snd(Sw.Slice(two, v1, v), Le.Has.all(us, v1), k1) : Le.Has.all(us, v1)}
  +k2 = {full.again(two, us, v1, v, G.Fc(), fc, k1, at.two(e, fc, rp, rd, v1, h1)) : Full(two, us, v2, v)}
  +h2 = {K.p2.snd(Sw.Slice(two, v2, v), Le.Has.all(us, v2), k2) : Le.Has.all(us, v2)}
  +v3 = Me.With(U32, v2, G.Ripe(), 0, rp)
  +end = Me.Code.run(C4(), n, 0, 0, v3, v)
  (v3, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Seven(), n, 0, 0, vs, v), Me.Code.run(C6(), n, 0, 0, v1, v), end, Tu.set.of(G.Aged(), Clip(G.Aged()), C6(), n, vs, v, a, ea),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(C6(), n, 0, 0, v1, v), Me.Code.run(C5(), n, 0, 0, v2, v), end, Tu.set.of(G.Fc(), Clip(G.Fc()), C5(), n, v1, v, fc, clip.at(n, v1, v, G.Fc(), e, fc, at.one(e, fc, rp, rd, v1, h1), at.two(e, fc, rp, rd, v1, h1), l1)),
      Tu.set.of(G.Ripe(), Clip(G.Ripe()), C4(), n, v2, v, rp, clip.at(n, v2, v, G.Ripe(), e, rp, at.one(e, fc, rp, rd, v2, h2), at.three(e, fc, rp, rd, v2, h2), l2)))),
    full.again(two, us, v2, v, G.Ripe(), rp, k2, at.three(e, fc, rp, rd, v2, h2))))

def fours(+n: U32, +two: Nat, +e: U32, +fc: U32, +rp: U32, +rd: U32, +vs: Vals(), +v: Mm.Buffers, +k: Full(two, Four(e, fc, rp, rd), vs, v), sa: Su.Some.of(Me.Exp.eval(Spec.exp(), n, vs, v))) ->
  Sigma<&2, &2, Vals(), ws => K.P2({Me.Code.run(C4(), n, 0, 0, vs, v) == Me.Code.run(Watches(), n, 0, 0, ws, v) : Maybe<&2, Me.St>}, Full(two, Four(e, fc, rp, U32.and(rd, Mask(e))), ws, v))>:
  (+a, +ea) = sa
  +us = Four(e, fc, rp, rd)
  +y = U32.and(rd, Mask(e))
  +ut = Four(e, fc, rp, y)
  +v1 = Me.With(U32, vs, G.Spec(), 0, a)
  +k1 = {full.set(two, us, vs, v, G.Spec(), a, k, {==}, {==}) : Full(two, us, v1, v)}
  +h1 = {K.p2.snd(Sw.Slice(two, v1, v), Le.Has.all(us, v1), k1) : Le.Has.all(us, v1)}
  +v2 = Me.With(U32, v1, G.Ready(), 0, y)
  +v3 = Me.With(U32, v2, G.Watch(), 0, 4294967295)
  +v4 = Me.With(U32, v3, G.Phase(), 0, 0)
  +end = Me.Code.run(Watches(), n, 0, 0, v4, v)
  (v4, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(C4(), n, 0, 0, vs, v), Me.Code.run(C3(), n, 0, 0, v1, v), end, Tu.set.of(G.Spec(), Spec.exp(), C3(), n, vs, v, a, ea),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(C3(), n, 0, 0, v1, v), Me.Code.run(C2(), n, 0, 0, v2, v), end, Tu.set.of(G.Ready(), Ma.And(G.V(G.Ready()), MaskExp()), C2(), n, v1, v, y, Pw.op(Sh.Bin.and{}, G.V(G.Ready()), MaskExp(), n, v1, v, rd, Mask(e), y, at.four(e, fc, rp, rd, v1, h1), mask.at(n, v1, v, e, at.one(e, fc, rp, rd, v1, h1)), {==})), {==})),
    full.set(two, ut, v3, v, G.Phase(), 0, full.set(two, ut, v2, v, G.Watch(), 4294967295, full.ready(two, e, fc, rp, rd, v1, v, y, k1), {==}, {==}), {==}, {==})))

# The last entry
# --------------

def Watch.exp() -> Sh.Exp:
  Sh.Exp.at{1, G.Root(Ma.Sub(G.V(G.Ent()), G.K(1)))}

def Phases() -> Sh.Code:
  G.When(Ma.Eq(G.V(G.Ent()), G.V(G.Fc())), Ma.Let(G.Phase(), G.M(G.Last(1)), Ma.End()))

def watches.is() -> {Watches() == G.When(G.V(G.Ent()), Ma.Let(G.Watch(), Watch.exp(), Phases())) : Sh.Code}:
  {==}

# a run that writes nothing
def Quiet(+c: Sh.Code, +n: U32, +vs: Vals(), +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Vals(), ws => {Me.Code.run(c, n, 0, 0, vs, v) == Some{Me.St{ws, v}} : Maybe<&2, Me.St>}>

def quiet.arm(q: Bool, +a: Sh.Code, +n: U32, +vs: Vals(), +v: Mm.Buffers, h: Quiet(a, n, vs, v)) -> Quiet(Ps.Arm(q, a, Ma.End()), n, vs, v):
  match q:
    case True{}:
      h
    case False{}:
      (vs, {==})

def quiet.eq(+c: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vals(), +ws: Vals(), +v: Mm.Buffers, e: {Me.Code.run(c, n, 0, 0, vs, v) == Me.Code.run(d, n, 0, 0, ws, v) : Maybe<&2, Me.St>}, h: Quiet(d, n, ws, v)) -> Quiet(c, n, vs, v):
  (+us, f) = h
  (us, Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c, n, 0, 0, vs, v), Me.Code.run(d, n, 0, 0, ws, v), Some{Me.St{us, v}}, e, f))

def quiet.when(+t: Sh.Exp, +a: Sh.Code, +n: U32, +vs: Vals(), +v: Mm.Buffers, s: Su.Some.of(Me.Exp.eval(t, n, vs, v)), h: Quiet(a, n, vs, v)) -> Quiet(G.When(t, a), n, vs, v):
  (+x, +ex) = s
  +q = U32.is_ne(x, 0)
  quiet.eq(G.When(t, a), Ps.Arm(q, a, Ma.End()), n, vs, vs, v, Pw.way(t, a, Ma.End(), n, vs, v, x, q, ex, {==}), quiet.arm(q, a, n, vs, v, h))

# a lane has up to 24 entries; only the first 8 of them can be offers
def ent.in(+two: Nat, +e: Nat, +le: Li.Le(e, 24n)) -> Li.Le(1n+Po.L(two, Nat.add(63n, Ps.Two(e))), Sl.Slice.size(two)):
  Po.link.lt(two, Nat.add(63n, Ps.Two(e)), Li.lin([e], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{24n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.k{63n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}}, Li.Ex.k{128n}, {==}, (le, {==})))

def last.word(+n: U32, +two: Nat, +e: Nat, +vs: Vals(), +v: Mm.Buffers, +le: Li.Le(e, 24n), +hr: Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +he: Ps.Held(vs, G.Ent(), Gr.U(e)), +r: Po.Slice(two, v)) -> Quiet(Ma.Let(G.Phase(), G.M(G.Last(1)), Ma.End()), n, vs, v):
  +y = Gr.U(Po.L(two, Nat.add(63n, Ps.Two(e))))
  +x = Pw.Val(Me.Read(v, 0, y))
  (Me.With(U32, vs, G.Phase(), 0, x), Tu.set.of(G.Phase(), G.M(G.Last(1)), Ma.End(), n, vs, v, x, Pr.word(Ma.Add(G.V(G.Rel()), G.Last(1)), n, vs, v, 0, y, x, Po.last.at(vs, v, n, two, e, 63n, hr, he), Pw.read.some(v, 0, y, Po.slice.in(two, v, r, Po.L(two, Nat.add(63n, Ps.Two(e))), ent.in(two, e, le))))))

def less.one(+p: Nat) -> {Me.Bin.eval(Sh.Bin.sub{}, Gr.U(1n+p), 1) == Some{Gr.U(p)} : Maybe<&2, U32>}:
  %K.add.comm(p, 1n) : {Some{U32.sub(Gr.U(_), 1)} == Some{Gr.U(p)} : Maybe<&2, U32>}
  %Gr.add.nat(p, 1n) : {Some{U32.sub(_, 1)} == Some{Gr.U(p)} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.sub(U32.add(Gr.U(p), 1), 1), Gr.U(p), Gr.forth(Gr.U(p), 1))

def root.nat(+r: Nat, +p: Nat) -> {Nat.add(Nat.add(r, 1918n), Ps.Two(p)) == Nat.add(Nat.add(r, Ps.Two(p)), 1918n) : Nat}:
  Li.lineq([r, p], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{1918n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.k{1918n}}, {==})

def root.sub(+b: Nat, +r: Nat, +p: Nat, e: {Pw.Note0(b) == Nat.add(r, 1918n) : Nat}) -> {Me.Bin.eval(Sh.Bin.sub{}, Gr.U(Nat.add(Pw.Note0(b), Ps.Two(p))), 1918) == Some{Gr.U(Nat.add(r, Ps.Two(p)))} : Maybe<&2, U32>}:
  +y = Nat.add(r, Ps.Two(p))
  %Equal.sym(Nat, Pw.Note0(b), Nat.add(r, 1918n), e) : {Some{U32.sub(Gr.U(Nat.add(_, Ps.Two(p))), 1918)} == Some{Gr.U(y)} : Maybe<&2, U32>}
  %Equal.sym(Nat, Nat.add(Nat.add(r, 1918n), Ps.Two(p)), Nat.add(y, 1918n), root.nat(r, p)) : {Some{U32.sub(Gr.U(_), 1918)} == Some{Gr.U(y)} : Maybe<&2, U32>}
  %Gr.add.nat(y, 1918n) : {Some{U32.sub(_, 1918)} == Some{Gr.U(y)} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.sub(U32.add(Gr.U(y), 1918), 1918), Gr.U(y), Gr.forth(Gr.U(y), 1918))

def root.lt(+r: Nat, +p: Nat, h: Li.Le(1n+p, 24n)) -> Li.Le(1n+Nat.add(r, Ps.Two(p)), Nat.add(r, 48n)):
  Li.lin([r, p], [Li.Hy{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{24n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{48n}}, {==}, (h, {==}))

def eq.some(+n: U32, +vs: Vals(), +v: Mm.Buffers, +e: U32, +he: Ps.Held(vs, G.Ent(), e), s: Su.Some.of(Me.At(U32, vs, G.Fc(), 0))) -> Su.Some.of(Me.Exp.eval(Ma.Eq(G.V(G.Ent()), G.V(G.Fc())), n, vs, v)):
  (+x, +hx) = s
  (Me.Bit(U32.is_eq(e, x)), Pw.op(Sh.Bin.eq{}, G.V(G.Ent()), G.V(G.Fc()), n, vs, v, e, x, Me.Bit(U32.is_eq(e, x)), he, hx, {==}))

# the root of the entry p is there
def root.word(+n: U32, +vs: Vals(), +v: Mm.Buffers, +b: Nat, +r: Nat, +p: Nat, +fb: Pc.Fits(Nat.mul(8n, b)), +hb: {Me.Read(v, 0, 54) == Some{Gr.U(Nat.mul(8n, b))} : Maybe<&2, U32>}, +er: {Pw.Note0(b) == Nat.add(r, 1918n) : Nat}, +he: Ps.Held(vs, G.Ent(), Gr.U(1n+p)), +ro: Pw.Room(v, 1, Nat.add(r, 48n)), +lt: Li.Le(1n+p, 24n)) -> Su.Some.of(Me.Exp.eval(Watch.exp(), n, vs, v)):
  +i = Ma.Sub(G.V(G.Ent()), G.K(1))
  +s = Ma.Shr(G.Reg(54), 2)
  +y = Nat.add(r, Ps.Two(p))
  +x = Pw.Val(Me.Read(v, 1, Gr.U(y)))
  +z = Nat.add(Pw.Note0(b), Ps.Two(p))
  (x, Pr.word(G.Root(i), n, vs, v, 1, Gr.U(y), x,
    Pw.op(Sh.Bin.sub{}, Ma.Add(s, Ma.Shl(i, 1)), G.K(1918), n, vs, v, Gr.U(z), 1918, Gr.U(y),
      Pw.op(Sh.Bin.add{}, s, Ma.Shl(i, 1), n, vs, v, Gr.U(Pw.Note0(b)), Gr.U(Ps.Two(p)), Gr.U(z), Pw.op(Sh.Bin.shr{}, G.Reg(54), G.K(2), n, vs, v, Gr.U(Nat.mul(8n, b)), 2, Gr.U(Pw.Note0(b)), Pr.word(G.K(54), n, vs, v, 0, 54, Gr.U(Nat.mul(8n, b)), {==}, hb), {==}, Pw.quarter(b, fb)),
        Pw.op(Sh.Bin.shl{}, i, G.K(1), n, vs, v, Gr.U(p), 1, Gr.U(Ps.Two(p)), Pw.op(Sh.Bin.sub{}, G.V(G.Ent()), G.K(1), n, vs, v, Gr.U(1n+p), 1, Gr.U(p), he, {==}, less.one(p)), {==}, Pw.twice(p)), Pw.sum(Pw.Note0(b), Ps.Two(p))), {==}, root.sub(b, r, p, er)),
    Pw.read.some(v, 1, Gr.U(y), Pw.room.in(v, 1, Nat.add(r, 48n), ro, y, root.lt(r, p, lt)))))

def watches.go(+n: U32, +vs: Vals(), +v: Mm.Buffers, s: Su.Some.of(Me.Exp.eval(Watch.exp(), n, vs, v)), h: @+x: U32 -> Quiet(Phases(), n, Me.With(U32, vs, G.Watch(), 0, x), v)) -> Quiet(Ma.Let(G.Watch(), Watch.exp(), Phases()), n, vs, v):
  (+x, +ex) = s
  quiet.eq(Ma.Let(G.Watch(), Watch.exp(), Phases()), Phases(), n, vs, Me.With(U32, vs, G.Watch(), 0, x), v, Tu.set.of(G.Watch(), Watch.exp(), Phases(), n, vs, v, x, ex), h(x))

def phases(+n: U32, +two: Nat, +e: Nat, +vs: Vals(), +v: Mm.Buffers, +le: Li.Le(e, 24n), +hr: Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +he: Ps.Held(vs, G.Ent(), Gr.U(e)), +rv: Le.Room(vs), +r: Po.Slice(two, v)) -> Quiet(Phases(), n, vs, v):
  quiet.when(Ma.Eq(G.V(G.Ent()), G.V(G.Fc())), Ma.Let(G.Phase(), G.M(G.Last(1)), Ma.End()), n, vs, v, eq.some(n, vs, v, Gr.U(e), he, Su.var.sure(Me.At(U32, vs, G.Fc(), 0), Le.there(vs, G.Fc(), rv, {==}))), last.word(n, two, e, vs, v, le, hr, he, r))

def watches(e: Nat, +n: U32, +two: Nat, +b: Nat, +r: Nat, +vs: Vals(), +v: Mm.Buffers, +le: Li.Le(e, 24n), +hr: Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +he: Ps.Held(vs, G.Ent(), Gr.U(e)), +rv: Le.Room(vs), +r0: Po.Slice(two, v), +fb: Pc.Fits(Nat.mul(8n, b)), +hb: {Me.Read(v, 0, 54) == Some{Gr.U(Nat.mul(8n, b))} : Maybe<&2, U32>}, +er: {Pw.Note0(b) == Nat.add(r, 1918n) : Nat}, +ro: Pw.Room(v, 1, Nat.add(r, 48n))) -> Quiet(Watches(), n, vs, v):
  match e:
    case 0n:
      (vs, Pw.way(G.V(G.Ent()), Ma.Let(G.Watch(), Watch.exp(), Phases()), Ma.End(), n, vs, v, 0, False{}, he, {==}))
    case 1n+(+p):
      quiet.when(G.V(G.Ent()), Ma.Let(G.Watch(), Watch.exp(), Phases()), n, vs, v, (Gr.U(1n+p), he),
        watches.go(n, vs, v, root.word(n, vs, v, b, r, p, fb, hb, er, he, ro, le), +x => phases(n, two, 1n+p, Me.With(U32, vs, G.Watch(), 0, x), v, le, Ps.held.other(vs, G.Watch(), G.Rel(), Gr.U(Sl.Slice.links(two)), x, {==}, hr), Ps.held.other(vs, G.Watch(), G.Ent(), Gr.U(1n+p), x, {==}, he), Sw.there.set(vs, G.Watch(), x, rv), r0)))

# Top
# ---

# where Top writes, and what it reads
def Tops(+two: Nat, +b: Nat, +r: Nat, +v: Mm.Buffers) -> Data:
  K.P2(K.P2(W.In(v, 1, Before(b, 1920)), W.In(v, 1, Before(b, 2))), K.P2(K.P2(Pc.Fits(Nat.mul(8n, b)), {Pw.Note0(b) == Nat.add(r, 1918n) : Nat}), K.P2(Pw.Room(v, 1, Nat.add(r, 48n)), {Me.Read(v, 0, 54) == Some{Gr.U(Nat.mul(8n, b))} : Maybe<&2, U32>})))

def full.put(+two: Nat, +us: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, +j: U32, +x: U32, k: Full(two, us, vs, v), +hi: W.In(v, 1, j)) -> Full(two, us, vs, St.Do(v, 1, j, x)):
  ((hv, (hk, (r, t))), hu) = k
  ((hv, (hk, (Pw.room.do(v, 1, j, x, 0, Sl.Slice.size(two), r, hi), Equal.trans(Maybe<&2, U32>, Me.Read(St.Do(v, 1, j, x), 3, 4), Me.Read(v, 3, 4), Some{Gr.U(two)}, Pp.stays(v, 1, j, x, 3, 4, hi, {==}), t)))), hu)

def tops.put(+two: Nat, +b: Nat, +r: Nat, +v: Mm.Buffers, +j: U32, +x: U32, h: Tops(two, b, r, v), +hi: W.In(v, 1, j)) -> Tops(two, b, r, St.Do(v, 1, j, x)):
  ((h1, h2), (hn, (ro, hb))) = h
  +u = St.Do(v, 1, j, x)
  +sz = St.do.size(v, 1, j, x, 1, hi)
  ((W.in.move(v, u, 1, Before(b, 1920), sz, h1), W.in.move(v, u, 1, Before(b, 2), sz, h2)), (hn, (Pw.room.do(v, 1, j, x, 1, Nat.add(r, 48n), ro, hi), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 54), Me.Read(v, 0, 54), Some{Gr.U(Nat.mul(8n, b))}, Pp.stays(v, 1, j, x, 0, 54, hi, {==}), hb))))

# Top ran: these are the variables, and only two words of the memory are new
def Topped.of(+n: U32, +b: Nat, +e: Nat, +us: Le.Sets(), +vs: Vals(), +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Vals(), zs => Sigma<&2, &2, U32, k => K.P2({Me.Code.run(G.Top(), n, 0, 0, vs, v) == Some{Me.St{zs, Topped(b, e, k, v)}} : Maybe<&2, Me.St>}, Le.Has.all(us, zs))>>

def kept.same(ks: Vals(), +vs: Vals(), +ws: Vals(), h: To.Kept(ks, vs, ws)) -> Su.Same(ks, vs, ws):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{+k, +rest} Tuple{e, es}:
      (Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, k, 0), Me.At(U32, ws, k, 0), e), kept.same(rest, vs, ws, es))

def top.join(+n: U32, +b: Nat, +e: Nat, +fc: U32, +rp: U32, +rd: U32, +vs: Vals(), +v: Mm.Buffers, +k: U32, +ws: Vals(), +hu: Le.Has.all(Four(Gr.U(e), fc, rp, rd), ws), +f: {Me.Code.run(G.Top(), n, 0, 0, vs, v) == Me.Code.run(Watches(), n, 0, 0, ws, Topped(b, e, k, v)) : Maybe<&2, Me.St>}, q: Quiet(Watches(), n, ws, Topped(b, e, k, v))) -> Topped.of(n, b, e, Four(Gr.U(e), fc, rp, rd), vs, v):
  (+zs, +g) = q
  +u = Topped(b, e, k, v)
  +ks = Set.names(Four(Gr.U(e), fc, rp, rd))
  (zs, (k, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Top(), n, 0, 0, vs, v), Me.Code.run(Watches(), n, 0, 0, ws, u), Some{Me.St{zs, u}}, f, g),
    has.same(Four(Gr.U(e), fc, rp, rd), ws, zs, hu, kept.same(ks, ws, zs, To.kept(Watches(), n, 0, 0, ks, ws, ws, u, Me.St{zs, u}, g, {==}, To.kept.all(ks, ws)))))))

def rel.full(+two: Nat, +us: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, k: Full(two, us, vs, v)) -> K.P2(Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), Po.Slice(two, v)):
  ((_, ((_, (hr, _)), (r, _))), _) = k
  (hr, r)

def top.watch(+n: U32, +two: Nat, +b: Nat, +r: Nat, +e: Nat, +vs: Vals(), +v: Mm.Buffers, +le: Li.Le(e, 24n), t: Tops(two, b, r, v), h: K.P2(Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), Po.Slice(two, v)), +he: Ps.Held(vs, G.Ent(), Gr.U(e)), +rv: Le.Room(vs)) -> Quiet(Watches(), n, vs, v):
  (_, ((+fb, +er), (+ro, +hb))) = t
  (+hr, +r0) = h
  watches(e, n, two, b, r, vs, v, le, hr, he, rv, r0, fb, hb, er, ro)

def top.four(+n: U32, +two: Nat, +b: Nat, +r: Nat, +e: Nat, +fc: U32, +rp: U32, +rd: U32, +vs: Vals(), +v: Mm.Buffers, +k: U32, +ws: Vals(), +le: Li.Le(e, 24n), +t: Tops(two, b, r, Topped(b, e, k, v)), +f: {Me.Code.run(G.Top(), n, 0, 0, vs, v) == Me.Code.run(C4(), n, 0, 0, ws, Topped(b, e, k, v)) : Maybe<&2, Me.St>},
  s: Sigma<&2, &2, Vals(), zs => K.P2({Me.Code.run(C4(), n, 0, 0, ws, Topped(b, e, k, v)) == Me.Code.run(Watches(), n, 0, 0, zs, Topped(b, e, k, v)) : Maybe<&2, Me.St>}, Full(two, Four(Gr.U(e), fc, rp, U32.and(rd, Mask(Gr.U(e)))), zs, Topped(b, e, k, v)))>) -> Topped.of(n, b, e, Four(Gr.U(e), fc, rp, U32.and(rd, Mask(Gr.U(e)))), vs, v):
  (+zs, (+g, +kz)) = s
  +u = Topped(b, e, k, v)
  +y = U32.and(rd, Mask(Gr.U(e)))
  +us = Four(Gr.U(e), fc, rp, y)
  +hu = {K.p2.snd(Sw.Slice(two, zs, u), Le.Has.all(us, zs), kz) : Le.Has.all(us, zs)}
  top.join(n, b, e, fc, rp, y, vs, v, k, zs, hu, Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Top(), n, 0, 0, vs, v), Me.Code.run(C4(), n, 0, 0, ws, u), Me.Code.run(Watches(), n, 0, 0, zs, u), f, g),
    top.watch(n, two, b, r, e, zs, u, le, t, rel.full(two, us, zs, u, kz), at.one(Gr.U(e), fc, rp, y, zs, hu), room.full(two, us, zs, u, kz)))

def sure.of(+two: Nat, +us: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, +n: U32, +x: Sh.Exp, k: Full(two, us, vs, v), +o: Su.Yes(Su.Sure(x, Sw.E0()))) -> Su.Some.of(Me.Exp.eval(x, n, vs, v)):
  (+h, _) = k
  Su.sure(x, n, vs, v, Sw.E0(), 0n, two, h, o)

def top.three(+n: U32, +two: Nat, +b: Nat, +r: Nat, +e: Nat, +fc: U32, +rp: U32, +rd: U32, +vs: Vals(), +v: Mm.Buffers, +k: U32, +le: Li.Le(e, 24n), +t: Tops(two, b, r, Topped(b, e, k, v)), +f: {Me.Code.run(G.Top(), n, 0, 0, vs, v) == Me.Code.run(Seven(), n, 0, 0, vs, Topped(b, e, k, v)) : Maybe<&2, Me.St>},
  s: Sigma<&2, &2, Vals(), ws => K.P2({Me.Code.run(Seven(), n, 0, 0, vs, Topped(b, e, k, v)) == Me.Code.run(C4(), n, 0, 0, ws, Topped(b, e, k, v)) : Maybe<&2, Me.St>}, Full(two, Four(Gr.U(e), fc, rp, rd), ws, Topped(b, e, k, v)))>) -> Topped.of(n, b, e, Four(Gr.U(e), fc, rp, U32.and(rd, Mask(Gr.U(e)))), vs, v):
  (+ws, (+g, +kw)) = s
  +u = Topped(b, e, k, v)
  top.four(n, two, b, r, e, fc, rp, rd, vs, v, k, ws, le, t, Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Top(), n, 0, 0, vs, v), Me.Code.run(Seven(), n, 0, 0, vs, u), Me.Code.run(C4(), n, 0, 0, ws, u), f, g),
    fours(n, two, Gr.U(e), fc, rp, rd, ws, u, kw, sure.of(two, Four(Gr.U(e), fc, rp, rd), ws, u, n, Spec.exp(), kw, {==})))

def top.puts(+n: U32, +two: Nat, +b: Nat, +r: Nat, +e: Nat, +fc: U32, +rp: U32, +rd: U32, +vs: Vals(), +v: Mm.Buffers, +le: Li.Le(e, 24n), +k0: Full(two, Four(Gr.U(e), fc, rp, rd), vs, v), +t0: Tops(two, b, r, v), +w1: W.In(v, 1, Before(b, 1920)), +w2: W.In(St.Do(v, 1, Before(b, 1920), Gr.U(e)), 1, Before(b, 2)), fw: Few(e, fc, rp), +fb: Pc.Fits(Nat.mul(8n, b)), +hb: {Me.Read(v, 0, 54) == Some{Gr.U(Nat.mul(8n, b))} : Maybe<&2, U32>}, s: Su.Some.of(Me.Exp.eval(Keeps(), n, vs, St.Do(v, 1, Before(b, 1920), Gr.U(e))))) -> Topped.of(n, b, e, Four(Gr.U(e), fc, rp, U32.and(rd, Mask(Gr.U(e)))), vs, v):
  (+l1, +l2) = fw
  (+k, +ek) = s
  +us = Four(Gr.U(e), fc, rp, rd)
  +u1 = St.Do(v, 1, Before(b, 1920), Gr.U(e))
  +u2 = Topped(b, e, k, v)
  +d = Ma.Put(1, Place(2), Keeps(), Seven())
  +ku = {full.put(two, us, vs, u1, Before(b, 2), k, full.put(two, us, vs, v, Before(b, 1920), Gr.U(e), k0, w1), w2) : Full(two, us, vs, u2)}
  +hu = {K.p2.snd(Sw.Slice(two, vs, v), Le.Has.all(us, vs), k0) : Le.Has.all(us, vs)}
  top.three(n, two, b, r, e, fc, rp, rd, vs, v, k, le, tops.put(two, b, r, u1, Before(b, 2), k, tops.put(two, b, r, v, Before(b, 1920), Gr.U(e), t0, w1), w2),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Top(), n, 0, 0, vs, v), Me.Code.run(d, n, 0, 0, vs, u1), Me.Code.run(Seven(), n, 0, 0, vs, u2), Tu.put.of(1, Place(1920), G.V(G.Ent()), d, n, vs, v, Before(b, 1920), Gr.U(e), place.at(n, vs, v, b, 1920, fb, hb), at.one(Gr.U(e), fc, rp, rd, vs, hu), w1),
      Tu.put.of(1, Place(2), Keeps(), Seven(), n, vs, u1, Before(b, 2), k, place.at(n, vs, u1, b, 2, fb, Equal.trans(Maybe<&2, U32>, Me.Read(u1, 0, 54), Me.Read(v, 0, 54), Some{Gr.U(Nat.mul(8n, b))}, Pp.stays(v, 1, Before(b, 1920), Gr.U(e), 0, 54, w1, {==}), hb)), ek, w2)),
    sevens(n, two, Gr.U(e), fc, rp, rd, vs, u2, ku, sure.of(two, us, vs, u2, n, Clip(G.Aged()), ku, {==}), l1, l2))

def top.go(+n: U32, +two: Nat, +b: Nat, +r: Nat, +e: Nat, +fc: U32, +rp: U32, +rd: U32, +vs: Vals(), +v: Mm.Buffers, +le: Li.Le(e, 24n), +k: Full(two, Four(Gr.U(e), fc, rp, rd), vs, v), +t: Tops(two, b, r, v), t1: Tops(two, b, r, v), fw: Few(e, fc, rp)) -> Topped.of(n, b, e, Four(Gr.U(e), fc, rp, U32.and(rd, Mask(Gr.U(e)))), vs, v):
  ((+w1, +w2), ((+fb, _), (_, +hb))) = t1
  +u1 = St.Do(v, 1, Before(b, 1920), Gr.U(e))
  +us = Four(Gr.U(e), fc, rp, rd)
  top.puts(n, two, b, r, e, fc, rp, rd, vs, v, le, k, t, w1, W.in.move(v, u1, 1, Before(b, 2), St.do.size(v, 1, Before(b, 1920), Gr.U(e), 1, w1), w2), fw, fb, hb, sure.of(two, us, vs, u1, n, Keeps(), full.put(two, us, vs, v, Before(b, 1920), Gr.U(e), k, w1), {==}))

# LEMMA: Top runs. With no more offers than entries, their numbers stay
def top(+n: U32, +two: Nat, +b: Nat, +r: Nat, +e: Nat, +fc: U32, +rp: U32, +rd: U32, +vs: Vals(), +v: Mm.Buffers, +le: Li.Le(e, 24n), +k: Full(two, Four(Gr.U(e), fc, rp, rd), vs, v), +t: Tops(two, b, r, v), fw: Few(e, fc, rp)) -> Topped.of(n, b, e, Four(Gr.U(e), fc, rp, U32.and(rd, Mask(Gr.U(e)))), vs, v):
  top.go(n, two, b, r, e, fc, rp, rd, vs, v, le, k, t, t, fw)

# Clean and Top
# -------------

# after Clean
def Lasted(+n: U32, +two: Nat, +b: Nat, +e: Nat, +us: Le.Sets(), +vs: Vals(), +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Vals(), ws => Sigma<&2, &2, Mm.Buffers, ds => Sigma<&2, &2, Vals(), zs => Sigma<&2, &2, U32, k => K.P2({Me.Code.run(G.Clean(), n, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>},
    K.P2({Me.Code.run(Bk.Last(), n, 0, 0, vs, v) == Some{Me.St{zs, Topped(b, e, k, ds)}} : Maybe<&2, Me.St>}, Le.Has.all(us, zs)))>>>>

def last.end(+n: U32, +two: Nat, +b: Nat, +e: Nat, +us: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, +f: {Me.Code.run(G.Clean(), n, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, t: Topped.of(n, b, e, us, ws, ds)) -> Lasted(n, two, b, e, us, vs, v):
  (+zs, (+k, (+g, h))) = t
  (ws, (ds, (zs, (k, (f, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Bk.Last(), n, 0, 0, vs, v), Me.Code.run(G.Top(), n, 0, 0, ws, ds), Some{Me.St{zs, Topped(b, e, k, ds)}}, Le.seq(G.Clean(), G.Top(), n, vs, v, ws, ds, f), g), h))))))

# a register that Clean leaves
def clean.low(+n: U32, +two: Nat, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, e: {Me.Code.run(G.Clean(), n, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +h: Sw.Slice(two, vs, v)) -> {Me.Read(ds, 0, 54) == Me.Read(v, 0, 54) : Maybe<&2, U32>}:
  cleaned.leaves(Su.Low{54n}, n, two, vs, v, ws, ds, e, Su.calm(G.Clean(), n, Sw.E0(), 0n, two, Su.Low{54n}, Stay(), vs, v, h, {==}, {==}))

def tops.move(+two: Nat, +b: Nat, +r: Nat, +v: Mm.Buffers, +ds: Mm.Buffers, h: Tops(two, b, r, v), +sz: {W.Size(ds, 1) == W.Size(v, 1) : Maybe<&2, U32>}, lo: {Me.Read(ds, 0, 54) == Me.Read(v, 0, 54) : Maybe<&2, U32>}) -> Tops(two, b, r, ds):
  ((h1, h2), (hn, (ro, hb))) = h
  ((W.in.move(v, ds, 1, Before(b, 1920), sz, h1), W.in.move(v, ds, 1, Before(b, 2), sz, h2)), (hn, (Sw.room.move(v, ds, 1, Nat.add(r, 48n), sz, ro), Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, 54), Me.Read(v, 0, 54), Some{Gr.U(Nat.mul(8n, b))}, lo, hb))))

def four.same(+e: U32, +fc: U32, +rp: U32, +rd: U32, +vs: Vals(), +ws: Vals(), h: Le.Has.all(Four(e, fc, rp, rd), vs), s: Su.Same(Stay(), vs, ws)) -> Le.Has.all(Four(e, fc, rp, rd), ws):
  (_, (s1, (s2, (s3, (s4, _))))) = s
  has.same(Four(e, fc, rp, rd), vs, ws, h, (s1, (s2, (s3, (s4, Unit{})))))

def last.of(+n: U32, +two: Nat, +b: Nat, +r: Nat, +e: Nat, +fc: U32, +rp: U32, +rd: U32, +vs: Vals(), +v: Mm.Buffers, +le: Li.Le(e, 24n), +h: Sw.Slice(two, vs, v), +hu: Le.Has.all(Four(Gr.U(e), fc, rp, rd), vs), +t: Tops(two, b, r, v), +fw: Few(e, fc, rp), c: Cleaned(Su.Sized{1}, n, two, vs, v)) -> Lasted(n, two, b, e, Four(Gr.U(e), fc, rp, U32.and(rd, Mask(Gr.U(e)))), vs, v):
  (+ws, (+ds, (+f, (+hw, (+sm, +sz))))) = c
  last.end(n, two, b, e, Four(Gr.U(e), fc, rp, U32.and(rd, Mask(Gr.U(e)))), vs, v, ws, ds, f,
    top(n, two, b, r, e, fc, rp, rd, ws, ds, le, (hw, four.same(Gr.U(e), fc, rp, rd, vs, ws, hu, sm)), tops.move(two, b, r, v, ds, t, sz, clean.low(n, two, vs, v, ws, ds, f, h)), fw))

# LEMMA: Clean and Top run after the way back
def last(+n: U32, +two: Nat, +b: Nat, +r: Nat, +e: Nat, +fc: U32, +rp: U32, +rd: U32, +vs: Vals(), +v: Mm.Buffers, +le: Li.Le(e, 24n), +h: Sw.Slice(two, vs, v), +hu: Le.Has.all(Four(Gr.U(e), fc, rp, rd), vs), +t: Tops(two, b, r, v), +fw: Few(e, fc, rp)) -> Lasted(n, two, b, e, Four(Gr.U(e), fc, rp, U32.and(rd, Mask(Gr.U(e)))), vs, v):
  last.of(n, two, b, r, e, fc, rp, rd, vs, v, le, h, hu, t, fw, clean(n, two, vs, v, h))
