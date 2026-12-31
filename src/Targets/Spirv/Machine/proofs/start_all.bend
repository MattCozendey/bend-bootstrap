# The first code of the lane machine has a meaning
# ================================================
#
# LEMMA starts, G2 of handover/lane-law-split.txt: Start of ./passes.bend runs on each lane that the host starts, from buffers as Lane.ready of ./start_means.bend says.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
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
import ../peers.bend as Pr
import ./assign.bend as A
import ./board_text.bend as Bt
import ./banks_text.bend as T
import ./banks_run.bend as Rn
import ./banks_peers.bend as Pe
import ./banks_hears.bend as He
import ./begins.bend as Bg
import ./places.bend as P
import ./search.bend as Se
import ./width_text.bend as Wt
import ./width.bend as Wd
import ./passes.bend as Pa
import ./passes_code.bend as Pd
import ./park_pass.bend as Pp
import ./park_kept.bend as Pt
import ./sure.bend as Su
import ./rooms.bend as Rs
import ./touched.bend as To
import ./start_means.bend as Sm
import ./park_turn.bend as Tu
import ./park_rows.bend as Pro
import ./start_run.bend as Sr
import ./start_far.bend as Sf

def Vals() -> Data:
  List<&2, U32>

# The two parts of the first lane and of the others
# -------------------------------------------------

def me.no() -> {U32.is_ne(Gr.U(0n), 0) == False{} : Bool}:
  {==}

def ne.of(+a: U32, h: {U32.is_eq(a, 0) == False{} : Bool}) -> {U32.is_ne(a, 0) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(a, 0), False{}, h) : {Bool.not(_) == True{} : Bool}
  {==}

def me.yes(+p: Nat, +f: Pc.Fits(1n+p)) -> {U32.is_ne(Gr.U(1n+p), 0) == True{} : Bool}:
  ne.of(Gr.U(1n+p), Pp.other.word(1n+p, 0n, f, {==}, {==}))

def lane.fits(+l: Nat, h: Li.Le(1n+l, 64n)) -> Pc.Fits(l):
  N.fits.le(Nu.n32(), l, 64n, K.lt.weak(l, 64n, K.le.lt(l, 64n, h)), {==})

def me.at(+l: Nat, +two: Nat, +w: Nat, +x: U32, +vs: Vals(), h: Le.Has.all(Sr.Kz(l, two, w, x), vs)) -> Ps.Held(vs, G.Me(), Gr.U(l)):
  (_, (_, (_, (_, (h5, _))))) = h
  h5

def after(+q: Bool, +l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +x: U32, +vs: Vals(), +bs: Mm.Buffers, +hm: Ps.Held(vs, G.Me(), Gr.U(l)), +eq: {U32.is_ne(Gr.U(l), 0) == q : Bool}, +su: Se.Small(u), +sw: Se.Small(w), +hl: Li.Le(1n+l, 64n), r: Sr.Came(Ps.Arm(q, Sr.Far(), Sr.Near()), Sf.Kn(l, two, w, b), l, two, b, u, vs, bs)) -> Sm.Ok(Me.Code.run(Sr.Br(), Gr.U(l), 0, 0, vs, bs)):
  (+ws, (+ds, (+e, (+k, +hu)))) = r
  Sm.ok.eq(Me.Code.run(Sr.Br(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(Sr.Tail(), Gr.U(l), 0, 0, ws, ds), Sr.if.then(q, G.V(G.Me()), Sr.Far(), Sr.Near(), Sr.Tail(), Gr.U(l), vs, bs, Gr.U(l), hm, ws, ds, eq, e), Sf.tail.ok(l, two, b, u, w, ws, ds, k, su, sw, hu, hl))

# what the buffers say of the banks for the lane l
def Banked(l: Nat, +two: Nat, +b: Bool, +x: U32, +bs: Mm.Buffers) -> Data:
  match l:
    case 0n:
      {x == Me.Bit(b) : U32}
    case 1n+(+p):
      T.Bank.of(bs, two, b, 1n+p)

def branch(l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +x: U32, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Sr.Kz(l, two, w, x), l, two, vs, bs), +h: Sm.Facts(l, two, b, u, bs), +hx: Bt.Slot.is(bs, two, l, 48n, x), o: Banked(l, two, b, x, bs), se: Sigma<&2, &2, U32, e => Bt.Slot.is(bs, two, 0n, Nat.add(50n, A.One(b)), e)>, +su: Se.Small(u), +sw: Se.Small(w), +hl: Li.Le(1n+l, 64n)) -> Sm.Ok(Me.Code.run(Sr.Br(), Gr.U(l), 0, 0, vs, bs)):
  match l:
    case 0n:
      +k0 = {(%o : Sr.Knows(Sr.Kz(0n, two, w, _), 0n, two, vs, bs); k) : Sr.Knows(Sr.Kz(0n, two, w, Me.Bit(b)), 0n, two, vs, bs)}
      after(False{}, 0n, two, b, u, w, x, vs, bs, me.at(0n, two, w, x, vs, Sr.has.of(Sr.Kz(0n, two, w, x), 0n, two, vs, bs, k)), me.no(), su, sw, hl, Sr.near(two, b, u, 0n, w, vs, bs, k0, h))
    case 1n+(+p):
      after(True{}, 1n+p, two, b, u, w, x, vs, bs, me.at(1n+p, two, w, x, vs, Sr.has.of(Sr.Kz(1n+p, two, w, x), 1n+p, two, vs, bs, k)), me.yes(p, lane.fits(1n+p, hl)), su, sw, hl, Sf.far(1n+p, two, b, u, w, x, vs, bs, k, h, hx, o, se, K.le.of_zero(p), hl))

# The words that the lane reads first
# -----------------------------------

def Walks(j: Nat, c: Sh.Code, +us: Le.Sets()) -> Bool:
  match j c:
    case 0n _:
      True{}
    case 1n+p Sh.Code.set{i, e, d}:
      Su.Sure(e, Su.On()) && (To.Other(i, Sr.Kept.names(us)) && Walks(p, d, us))
    case 1n+_ _:
      False{}

def Walked(+j: Nat, +c: Sh.Code, +us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, Vals(), ws => K.P2({Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Me.Code.run(Pd.Rest(j, c), Gr.U(l), 0, 0, ws, bs) : Maybe<&2, Me.St>}, Sr.Knows(us, l, two, ws, bs))>

def walk.join(+p: Nat, +i: U32, +e: Sh.Exp, +d: Sh.Code, +us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +x: U32, +ex: {Me.Exp.eval(e, Gr.U(l), vs, bs) == Some{x} : Maybe<&2, U32>}, r: Walked(p, d, us, l, two, Me.With(U32, vs, i, 0, x), bs)) -> Walked(1n+p, Sh.Code.set{i, e, d}, us, l, two, vs, bs):
  (+zs, (+f, k)) = r
  +n = Gr.U(l)
  (zs, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Sh.Code.set{i, e, d}, n, 0, 0, vs, bs), Me.Code.run(d, n, 0, 0, Me.With(U32, vs, i, 0, x), bs), Me.Code.run(Pd.Rest(p, d), n, 0, 0, zs, bs), Tu.set.of(i, e, d, n, vs, bs, x, ex), f), k))

def walk.set(+p: Nat, +i: U32, +e: Sh.Exp, +d: Sh.Code, +us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(us, l, two, vs, bs), s: Su.Some.of(Me.Exp.eval(e, Gr.U(l), vs, bs)), +o: Sr.Yes(To.Other(i, Sr.Kept.names(us))), next: @+ws: Vals() -> Sr.Knows(us, l, two, ws, bs) -> Walked(p, d, us, l, two, ws, bs)) -> Walked(1n+p, Sh.Code.set{i, e, d}, us, l, two, vs, bs):
  (+x, +ex) = s
  +ws = Me.With(U32, vs, i, 0, x)
  walk.join(p, i, e, d, us, l, two, vs, bs, x, ex, next(ws)(Sr.knows.set(us, l, two, vs, bs, i, x, k, o)))

def walk(j: Nat, c: Sh.Code, +us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(us, l, two, vs, bs), h: Sr.Yes(Walks(j, c, us))) -> Walked(j, c, us, l, two, vs, bs):
  match j c:
    case 0n +c0:
      (vs, ({==}, k))
    case 1n+(+p) Sh.Code.set{+i, +e, +d}:
      +g = h
      +m = To.Other(i, Sr.Kept.names(us))
      +g1 = K.and.r(Su.Sure(e, Su.On()), m && Walks(p, d, us), g)
      +g2 = K.and.r(m, Walks(p, d, us), g1)
      walk.set(p, i, e, d, us, l, two, vs, bs, k, Su.sure(e, Gr.U(l), vs, bs, Su.On(), l, two, Sr.here.of(us, l, two, vs, bs, k), K.and.l(Su.Sure(e, Su.On()), m && Walks(p, d, us), g)), K.and.l(m, Walks(p, d, us), g1), +ws => kw => walk(p, d, us, l, two, ws, bs, kw, g2))
    case 1n+(+p) Sh.Code.end{}:
      K.ff(Walked(1n+p, Sh.Code.end{}, us, l, two, vs, bs), h)
    case 1n+(+p) Sh.Code.put{+a1, +a2, +a3, +a4}:
      K.ff(Walked(1n+p, Sh.Code.put{a1, a2, a3, a4}, us, l, two, vs, bs), h)
    case 1n+(+p) Sh.Code.if{+a1, +a2, +a3, +a4}:
      K.ff(Walked(1n+p, Sh.Code.if{a1, a2, a3, a4}, us, l, two, vs, bs), h)
    case 1n+(+p) Sh.Code.switch{+a1, +a2, +a3}:
      K.ff(Walked(1n+p, Sh.Code.switch{a1, a2, a3}, us, l, two, vs, bs), h)
    case 1n+(+p) Sh.Code.case{+a1, +a2}:
      K.ff(Walked(1n+p, Sh.Code.case{a1, a2}, us, l, two, vs, bs), h)

# what the lane knows before it reads its links
def Kf(+l: Nat, +two: Nat, +w: Nat) -> Le.Sets():
  [Le.Known{G.Vars(), Gr.U(w)}, Le.Known{Ma.Two(), Gr.U(two)}, Le.Known{G.Me(), Gr.U(l)}, Le.Known{Pr.Peer.parent_bit(), T.Highest(l)}]

def Bank.code() -> Sh.Code:
  Pd.Rest(8n, Sr.Goes.on())

# whether the lane goes to the blocks that push frames in time
def Turn.code() -> Sh.Code:
  Pd.Rest(9n, Sr.Goes.on())

def bank.code() -> {Bank.code() == Ma.Let(G.Bank(), Sr.Links.word(48), Turn.code()) : Sh.Code}:
  {==}

def Reads() -> Sh.Code:
  Pd.Rest(1n, Sr.Goes.on())

def reads.is() -> {Sr.Goes.on() == Ma.Let(Ma.Run(), G.K(1), Reads()) : Sh.Code}:
  {==}

# what stays to say of the buffers
def Rest.ready(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +bs: Mm.Buffers) -> Data:
  K.P2(Sm.Facts(l, two, b, u, bs), K.P2(Sigma<&2, &2, U32, x => K.P2(Bt.Slot.is(bs, two, l, 48n, x), Banked(l, two, b, x, bs))>, Sigma<&2, &2, U32, e => Bt.Slot.is(bs, two, 0n, Nat.add(50n, A.One(b)), e)>))

def turn.go(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +x: U32, +vs: Vals(), +bs: Mm.Buffers, +hf: Sm.Facts(l, two, b, u, bs), +hx: Bt.Slot.is(bs, two, l, 48n, x), o: Banked(l, two, b, x, bs), se: Sigma<&2, &2, U32, e => Bt.Slot.is(bs, two, 0n, Nat.add(50n, A.One(b)), e)>, +su: Se.Small(u), +sw: Se.Small(w), +hl: Li.Le(1n+l, 64n), r: Walked(1n, Turn.code(), Sr.Kz(l, two, w, x), l, two, vs, bs)) -> Sm.Ok(Me.Code.run(Turn.code(), Gr.U(l), 0, 0, vs, bs)):
  (+ws, (+e, +k)) = r
  Sm.ok.eq(Me.Code.run(Turn.code(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(Sr.Br(), Gr.U(l), 0, 0, ws, bs), e, branch(l, two, b, u, w, x, ws, bs, k, hf, hx, o, se, su, sw, hl))

def bank.read(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +su: Se.Small(u), +sw: Se.Small(w), +hl: Li.Le(1n+l, 64n), +k: Sr.Knows(Sr.Kr(l, two, w), l, two, vs, bs), h: Rest.ready(l, two, b, u, bs)) -> Sm.Ok(Me.Code.run(Bank.code(), Gr.U(l), 0, 0, vs, bs)):
  (+hf, ((+x, (+hx, o)), se)) = h
  +us = Sr.Kr(l, two, w)
  +ws = Me.With(U32, vs, G.Bank(), 0, x)
  Sm.ok.eq(Me.Code.run(Bank.code(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(Turn.code(), Gr.U(l), 0, 0, ws, bs), Tu.set.of(G.Bank(), Sr.Links.word(48), Turn.code(), Gr.U(l), vs, bs, x, Sr.word.at(us, l, two, vs, bs, Gr.U(l), k, 48n, x, hx)),
    turn.go(l, two, b, u, w, x, ws, bs, hf, hx, o, se, su, sw, hl, walk(1n, Turn.code(), Sr.Kz(l, two, w, x), l, two, ws, bs, Sr.knows.more(us, l, two, vs, bs, G.Bank(), x, k, {==}, {==}), {==})))

def bank.go(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +su: Se.Small(u), +sw: Se.Small(w), +hl: Li.Le(1n+l, 64n), +h: Rest.ready(l, two, b, u, bs), r: Walked(7n, Reads(), Sr.Kr(l, two, w), l, two, vs, bs)) -> Sm.Ok(Me.Code.run(Reads(), Gr.U(l), 0, 0, vs, bs)):
  (+ws, (+e, +k)) = r
  Sm.ok.eq(Me.Code.run(Reads(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(Bank.code(), Gr.U(l), 0, 0, ws, bs), e, bank.read(l, two, b, u, w, ws, bs, su, sw, hl, k, h))

def big(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +su: Se.Small(u), +sw: Se.Small(w), +hl: Li.Le(1n+l, 64n), +h: Rest.ready(l, two, b, u, bs), +k: Sr.Knows(Kf(l, two, w), l, two, vs, bs)) -> Sm.Ok(Me.Code.run(Sr.Goes.on(), Gr.U(l), 0, 0, vs, bs)):
  +ws = Me.With(U32, vs, Ma.Run(), 0, 1)
  bank.go(l, two, b, u, w, ws, bs, su, sw, hl, h, walk(7n, Reads(), Sr.Kr(l, two, w), l, two, ws, bs, Sr.knows.more(Kf(l, two, w), l, two, vs, bs, Ma.Run(), 1, k, {==}, {==}), {==}))

# Before the lane knows where its links are
# -----------------------------------------

# On is 1
def Ko(+l: Nat, +two: Nat, +w: Nat) -> Le.Sets():
  Con{Le.Known{G.On(), 1}, Kf(l, two, w)}

def Kb(+l: Nat, +w: Nat) -> Le.Sets():
  [Le.Known{G.On(), 1}, Le.Known{G.Vars(), Gr.U(w)}, Le.Known{G.Me(), Gr.U(l)}, Le.Known{Pr.Peer.parent_bit(), T.Highest(l)}]

def Early(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers) -> Data:
  K.P2(Su.Here(Su.Off(), l, two, vs, bs), Le.Has.all(us, vs))

def early.set(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +i: U32, +x: U32, k: Early(us, l, two, vs, bs), n1: Sr.Yes(Su.Nin([G.Base(), G.Rel()], i)), n2: Sr.Yes(Su.Nin(Sr.Names(us), i))) -> Early(us, l, two, Me.With(U32, vs, i, 0, x), bs):
  (+h, +hu) = k
  (Su.here.with(Su.Off(), l, two, vs, bs, i, x, h, n1, {==}), Sr.has.same(us, vs, Me.With(U32, vs, i, 0, x), hu, Su.same.with(Sr.Names(us), vs, i, x, n2)))

def Six() -> Sh.Code:
  Pd.Rest(3n, Sr.Resume())

def resume.is() -> {Sr.Resume() == Ma.Let(Ma.Run(), G.K(1), Ma.Let(Ma.Left(), G.V(G.Turns()), Ma.Let(Ma.Two(), Sh.Exp.at{3, G.K(4)}, Six()))) : Sh.Code}:
  {==}

def Link() -> Sh.Code:
  Pd.Rest(1n, Sr.S0())

def s0.is() -> {Sr.S0() == Sh.Code.if{Sh.Exp.k{1}, Sr.Resume(), Ma.End(), Link()} : Sh.Code}:
  {==}

def Asks() -> Sh.Code:
  Sh.Code.if{G.V(G.On()), Sr.Goes.on(), Ma.End(), Ma.End()}

def link.is() -> {Link() == Ma.Let(G.Rel(), Ma.Add(G.K(128), Ma.Shl(G.V(Ma.Two()), 5)), Asks()) : Sh.Code}:
  {==}

def times32(+x: Nat) -> {Q.times2(5n, x) == Nat.mul(32n, x) : Nat}:
  +e = {Li.E.d{Li.E.d{Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}}} : Li.E}
  %Li.ev.ex(e, [x]) : {_ == Nat.mul(32n, x) : Nat}
  Li.lineq([x], Li.E.ex(e), Li.Ex.mul{32n, Li.Ex.v{0n}}, {==})

def rel.word(+two: Nat) -> {U32.add(128, O.Left(Gr.U(two), 5n)) == Gr.U(Sl.Slice.links(two)) : U32}:
  %Equal.sym(U32, O.Left(Gr.U(two), 5n), Gr.U(Q.times2(5n, two)), Fn.left(5n, two)) : {U32.add(128, _) == Gr.U(Sl.Slice.links(two)) : U32}
  %Equal.sym(Nat, Q.times2(5n, two), Nat.mul(32n, two), times32(two)) : {U32.add(128, Gr.U(_)) == Gr.U(Sl.Slice.links(two)) : U32}
  Gr.add.nat(128n, Nat.mul(32n, two))

# now it knows where they are
def link.known(+l: Nat, +two: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, k: Early(Ko(l, two, w), l, two, vs, bs)) -> Sr.Knows(Ko(l, two, w), l, two, Me.With(U32, vs, G.Rel(), 0, Gr.U(Sl.Slice.links(two))), bs):
  (((hl, +r), ((hb, _), hm)), +hu) = k
  +x = Gr.U(Sl.Slice.links(two))
  +ws = Me.With(U32, vs, G.Rel(), 0, x)
  (((hl, Le.room.puts([Le.Known{G.Rel(), x}], vs, r)), ((Ps.held.other(vs, G.Rel(), G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two))), x, {==}, hb), (Le.with.same(vs, G.Rel(), 0, x, Le.there(vs, G.Rel(), r, {==})), Unit{})), hm)), Sr.has.same(Ko(l, two, w), vs, ws, hu, Su.same.with(Sr.Names(Ko(l, two, w)), vs, G.Rel(), x, {==})))

def two.at(+l: Nat, +two: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, k: Early(Ko(l, two, w), l, two, vs, bs)) -> Ps.Held(vs, Ma.Two(), Gr.U(two)):
  (_, (_, (_, (h, _)))) = k
  h

def on.at(+l: Nat, +two: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, k: Sr.Knows(Ko(l, two, w), l, two, vs, bs)) -> Ps.Held(vs, G.On(), 1):
  (_, (h, _)) = k
  h

def link.ok(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +su: Se.Small(u), +sw: Se.Small(w), +hl: Li.Le(1n+l, 64n), +h: Rest.ready(l, two, b, u, bs), +k: Early(Ko(l, two, w), l, two, vs, bs)) -> Sm.Ok(Me.Code.run(Link(), Gr.U(l), 0, 0, vs, bs)):
  +n = Gr.U(l)
  +x = Gr.U(Sl.Slice.links(two))
  +ws = Me.With(U32, vs, G.Rel(), 0, x)
  +kw = {link.known(l, two, w, vs, bs, k) : Sr.Knows(Ko(l, two, w), l, two, ws, bs)}
  +e = Ma.Add(G.K(128), Ma.Shl(G.V(Ma.Two()), 5))
  Sm.ok.eq(Me.Code.run(Link(), n, 0, 0, vs, bs), Me.Code.run(Asks(), n, 0, 0, ws, bs),
    Tu.set.of(G.Rel(), e, Asks(), n, vs, bs, x, Pw.op(Sh.Bin.add{}, G.K(128), Ma.Shl(G.V(Ma.Two()), 5), n, vs, bs, 128, O.Left(Gr.U(two), 5n), x, {==}, Pw.op(Sh.Bin.shl{}, G.V(Ma.Two()), G.K(5), n, vs, bs, Gr.U(two), 5, O.Left(Gr.U(two), 5n), two.at(l, two, w, vs, bs, k), {==}, Wo.shl(Gr.U(two), 5)),
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.add(128, O.Left(Gr.U(two), 5n)), x, rel.word(two)))),
    Sr.when.ok(G.V(G.On()), Sr.Goes.on(), n, ws, bs, (1, on.at(l, two, w, ws, bs, kw)), big(l, two, b, u, w, ws, bs, su, sw, hl, h, Sf.drop(Kf(l, two, w), G.On(), 1, l, two, ws, bs, kw))))

def six.end(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +vs: Vals(), +us: Vals(), +bs: Mm.Buffers, +su: Se.Small(u), +sw: Se.Small(w), +hl: Li.Le(1n+l, 64n), +h: Rest.ready(l, two, b, u, bs), +hu: Le.Has.all(Ko(l, two, w), us), +ea: {Me.Code.run(Sr.Resume(), Gr.U(l), 0, 0, vs, bs) == Me.Code.run(Six(), Gr.U(l), 0, 0, us, bs) : Maybe<&2, Me.St>}, r: Su.Runs(Six(), Gr.U(l), Su.Off(), l, two, Su.Same{}, Sr.Names(Ko(l, two, w)), us, bs)) -> Sm.Ok(Me.Code.run(Sr.S0(), Gr.U(l), 0, 0, vs, bs)):
  (+ws, (+ds, (+e, (+he, (sm, +wr))))) = r
  +eb = {(%wr : {Me.Code.run(Six(), Gr.U(l), 0, 0, us, bs) == Some{Me.St{ws, _}} : Maybe<&2, Me.St>}; e) : {Me.Code.run(Six(), Gr.U(l), 0, 0, us, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}}
  +hb = {(%wr : Su.Here(Su.Off(), l, two, ws, _); he) : Su.Here(Su.Off(), l, two, ws, bs)}
  Sm.ok.eq(Me.Code.run(Sr.S0(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(Link(), Gr.U(l), 0, 0, ws, bs), Le.seq(Sr.Resume(), Link(), Gr.U(l), vs, bs, ws, bs, Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Sr.Resume(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(Six(), Gr.U(l), 0, 0, us, bs), Some{Me.St{ws, bs}}, ea, eb)),
    link.ok(l, two, b, u, w, ws, bs, su, sw, hl, h, (hb, Sr.has.same(Ko(l, two, w), us, ws, hu, sm))))

# The first values
# ----------------

def two.reads(+l: Nat, +two: Nat, +us: Le.Sets(), +vs: Vals(), +bs: Mm.Buffers, k: Early(us, l, two, vs, bs)) -> {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}:
  ((_, (_, (_, t))), _) = k
  t

def early.room(+l: Nat, +two: Nat, +us: Le.Sets(), +vs: Vals(), +bs: Mm.Buffers, k: Early(us, l, two, vs, bs)) -> Le.Room(vs):
  (((_, r), _), _) = k
  r

def with.two(+l: Nat, +two: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +r: Le.Room(vs), k: Early(Kb(l, w), l, two, Me.With(U32, vs, Ma.Two(), 0, Gr.U(two)), bs)) -> Early(Ko(l, two, w), l, two, Me.With(U32, vs, Ma.Two(), 0, Gr.U(two)), bs):
  (h, (h1, (h2, (h3, (h4, _))))) = k
  (h, (h1, (h2, (Le.with.same(vs, Ma.Two(), 0, Gr.U(two), Le.there(vs, Ma.Two(), r, {==})), (h3, (h4, Unit{}))))))

def six(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +vs: Vals(), +us: Vals(), +bs: Mm.Buffers, +su: Se.Small(u), +sw: Se.Small(w), +hl: Li.Le(1n+l, 64n), +h: Rest.ready(l, two, b, u, bs), +ea: {Me.Code.run(Sr.Resume(), Gr.U(l), 0, 0, vs, bs) == Me.Code.run(Six(), Gr.U(l), 0, 0, us, bs) : Maybe<&2, Me.St>}, k: Early(Ko(l, two, w), l, two, us, bs)) -> Sm.Ok(Me.Code.run(Sr.S0(), Gr.U(l), 0, 0, vs, bs)):
  (+he, +hu) = k
  six.end(l, two, b, u, w, vs, us, bs, su, sw, hl, h, hu, ea, Su.calm(Six(), Gr.U(l), Su.Off(), l, two, Su.Same{}, Sr.Names(Ko(l, two, w)), us, bs, he, Unit{}, {==}))

def resume(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +su: Se.Small(u), +sw: Se.Small(w), +hl: Li.Le(1n+l, 64n), +h: Rest.ready(l, two, b, u, bs), +k: Early(Kb(l, w), l, two, vs, bs), s: Su.Some.of(Me.At(U32, Me.With(U32, vs, Ma.Run(), 0, 1), G.Turns(), 0))) -> Sm.Ok(Me.Code.run(Sr.S0(), Gr.U(l), 0, 0, vs, bs)):
  (+t, +et) = s
  +n = Gr.U(l)
  +us = Kb(l, w)
  +v1 = Me.With(U32, vs, Ma.Run(), 0, 1)
  +v2 = Me.With(U32, v1, Ma.Left(), 0, t)
  +v3 = Me.With(U32, v2, Ma.Two(), 0, Gr.U(two))
  +c2 = Ma.Let(Ma.Two(), Sh.Exp.at{3, G.K(4)}, Six())
  +c1 = Ma.Let(Ma.Left(), G.V(G.Turns()), c2)
  +k2 = {early.set(us, l, two, v1, bs, Ma.Left(), t, early.set(us, l, two, vs, bs, Ma.Run(), 1, k, {==}, {==}), {==}, {==}) : Early(us, l, two, v2, bs)}
  +end = Me.Code.run(Six(), n, 0, 0, v3, bs)
  six(l, two, b, u, w, vs, v3, bs, su, sw, hl, h,
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Sr.Resume(), n, 0, 0, vs, bs), Me.Code.run(c1, n, 0, 0, v1, bs), end, {==},
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c1, n, 0, 0, v1, bs), Me.Code.run(c2, n, 0, 0, v2, bs), end, Tu.set.of(Ma.Left(), G.V(G.Turns()), c2, n, v1, bs, t, et),
        Tu.set.of(Ma.Two(), Sh.Exp.at{3, G.K(4)}, Six(), n, v2, bs, Gr.U(two), two.reads(l, two, us, v2, bs, k2)))),
    with.two(l, two, w, v2, bs, early.room(l, two, us, v2, bs, k2), early.set(us, l, two, v2, bs, Ma.Two(), Gr.U(two), k2, {==}, {==})))

# Me and Base
# -----------

def Kp(+l: Nat, +w: Nat) -> Le.Sets():
  [Le.Known{G.On(), 1}, Le.Known{G.Vars(), Gr.U(w)}, Le.Known{Pr.Peer.parent_bit(), T.Highest(l)}]

def has.me(+l: Nat, +w: Nat, +vs: Vals(), +r: Le.Room(vs), h: Le.Has.all(Kp(l, w), Me.With(U32, vs, G.Me(), 0, Gr.U(l)))) -> Le.Has.all(Kb(l, w), Me.With(U32, vs, G.Me(), 0, Gr.U(l))):
  (h1, (h2, (h3, _))) = h
  (h1, (h2, (Le.with.same(vs, G.Me(), 0, Gr.U(l), Le.there(vs, G.Me(), r, {==})), (h3, Unit{}))))

def TurnsCode() -> Sh.Code:
  Ma.Let(G.Turns(), Sh.Exp.at{0, G.K(2)}, Sr.S0())

def BaseCode() -> Sh.Code:
  Ma.Let(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), TurnsCode())

def start.is() -> {Wd.Start.code() == Ma.Let(G.Me(), Sh.Exp.lane{}, BaseCode()) : Sh.Code}:
  {==}

def pitch.at(+n: U32, +vs: Vals(), +bs: Mm.Buffers, +two: Nat, h: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) -> {Me.Exp.eval(G.Group.pitch(), n, vs, bs) == Some{P.Size(two)} : Maybe<&2, U32>}:
  Pw.op(Sh.Bin.add{}, G.K(256), Ma.Shl(Sh.Exp.at{3, G.K(4)}, 5), n, vs, bs, 256, O.Left(Gr.U(two), 5n), P.Size(two), {==}, Pw.op(Sh.Bin.shl{}, Sh.Exp.at{3, G.K(4)}, G.K(5), n, vs, bs, Gr.U(two), 5, O.Left(Gr.U(two), 5n), h, {==}, Wo.shl(Gr.U(two), 5)), {==})

def two.in(+two: Nat) -> Li.Le(3n, Su.Need(two)):
  K.le.trans(3n, 64n, Su.Need(two), {==}, K.le.right(Nat.mul(64n, Sl.Slice.size(two)), 64n))

def turns.ok(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +su: Se.Small(u), +sw: Se.Small(w), +hl: Li.Le(1n+l, 64n), +h: Rest.ready(l, two, b, u, bs), +k: Early(Kb(l, w), l, two, vs, bs), +r: Pw.Room(bs, 0, Su.Need(two))) -> Sm.Ok(Me.Code.run(TurnsCode(), Gr.U(l), 0, 0, vs, bs)):
  +x = Pw.Val(Me.Read(bs, 0, Gr.U(2n)))
  +ws = Me.With(U32, vs, G.Turns(), 0, x)
  +kw = {early.set(Kb(l, w), l, two, vs, bs, G.Turns(), x, k, {==}, {==}) : Early(Kb(l, w), l, two, ws, bs)}
  +z = Me.With(U32, ws, Ma.Run(), 0, 1)
  Sm.ok.eq(Me.Code.run(TurnsCode(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(Sr.S0(), Gr.U(l), 0, 0, ws, bs), Tu.set.of(G.Turns(), Sh.Exp.at{0, G.K(2)}, Sr.S0(), Gr.U(l), vs, bs, x, Pw.read.some(bs, 0, Gr.U(2n), Pw.room.in(bs, 0, Su.Need(two), r, 2n, two.in(two)))),
    resume(l, two, b, u, w, ws, bs, su, sw, hl, h, kw, Su.var.sure(Me.At(U32, z, G.Turns(), 0), Le.there(z, G.Turns(), Le.room.puts([Le.Known{Ma.Run(), 1}], ws, early.room(l, two, Kb(l, w), ws, bs, kw)), {==}))))

def code.ok(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +su: Se.Small(u), +sw: Se.Small(w), +hl: Li.Le(1n+l, 64n), +h: Rest.ready(l, two, b, u, bs), +rv: Le.Room(vs), +hu: Le.Has.all(Kp(l, w), vs), +r: Pw.Room(bs, 0, Su.Need(two)), +t: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) -> Sm.Ok(Me.Code.run(Wd.Start.code(), Gr.U(l), 0, 0, vs, bs)):
  +n = Gr.U(l)
  +v1 = Me.With(U32, vs, G.Me(), 0, n)
  +r1 = {Le.room.puts([Le.Known{G.Me(), n}], vs, rv) : Le.Room(v1)}
  +h1 = {has.me(l, w, vs, rv, Sr.has.same(Kp(l, w), vs, v1, hu, Su.same.with(Sr.Names(Kp(l, w)), vs, G.Me(), n, {==}))) : Le.Has.all(Kb(l, w), v1)}
  +x = Gr.U(Nat.mul(l, Sl.Slice.size(two)))
  +v2 = Me.With(U32, v1, G.Base(), 0, x)
  +r2 = {Le.room.puts([Le.Known{G.Base(), x}], v1, r1) : Le.Room(v2)}
  +h2 = {Sr.has.same(Kb(l, w), v1, v2, h1, Su.same.with(Sr.Names(Kb(l, w)), v1, G.Base(), x, {==})) : Le.Has.all(Kb(l, w), v2)}
  +hb = {Le.with.same(v1, G.Base(), 0, x, Le.there(v1, G.Base(), r1, {==})) : Ps.Held(v2, G.Base(), x)}
  Sm.ok.eq(Me.Code.run(Wd.Start.code(), n, 0, 0, vs, bs), Me.Code.run(TurnsCode(), n, 0, 0, v2, bs),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Wd.Start.code(), n, 0, 0, vs, bs), Me.Code.run(BaseCode(), n, 0, 0, v1, bs), Me.Code.run(TurnsCode(), n, 0, 0, v2, bs), {==},
      Tu.set.of(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), TurnsCode(), n, v1, bs, x, Pw.op(Sh.Bin.mul{}, Sh.Exp.lane{}, G.Group.pitch(), n, v1, bs, n, P.Size(two), x, {==}, pitch.at(n, v1, bs, two, t), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.mul(n, P.Size(two)), x, P.start(l, two, Sr.small(l, hl)))))),
    turns.ok(l, two, b, u, w, v2, bs, su, sw, hl, h, (((hl, r2), ((hb, (Unit{}, Unit{})), (r, t))), h2), r))

# The clock of the lane, before all of it
# ---------------------------------------

def Class.few(+l: Nat) -> Bool:
  Nat.is_lt(T.Class(l), 38n)

def Few.all(k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+(+p):
      Class.few(p) && Few.all(p)

def few.pick(b: Bool, +p: Nat, +l: Nat, +e: {Nat.is_eq(l, p) == b : Bool}, +a: Sr.Yes(Class.few(p) && Few.all(p)), h: Li.Le(1n+l, 1n+p), next: Sr.Yes(Few.all(p)) -> Li.Le(1n+l, p) -> Sr.Yes(Class.few(l))) -> Sr.Yes(Class.few(l)):
  match b:
    case True{}:
      %Equal.sym(Nat, l, p, K.eq.nat(l, p, e)) : Sr.Yes(Class.few(_))
      K.and.l(Class.few(p), Few.all(p), a)
    case False{}:
      next(K.and.r(Class.few(p), Few.all(p), a))(K.lt.le(l, p, K.lt.before(l, p, K.le.lt(l, 1n+p, h), e)))

def few.in(k: Nat, +l: Nat, a: Sr.Yes(Few.all(k)), h: Li.Le(1n+l, k)) -> Sr.Yes(Class.few(l)):
  match k:
    case 0n:
      K.ff(Sr.Yes(Class.few(l)), h)
    case 1n+(+p):
      few.pick(Nat.is_eq(l, p), p, l, {==}, a, h, b => g => few.in(p, l, b, g))

def class.lt(+l: Nat, +h: Li.Le(1n+l, 64n)) -> Li.Le(1n+Nat.add(90n, T.Class(l)), 128n):
  K.le.mono(90n, 1n+T.Class(l), 38n, K.lt.le(T.Class(l), 38n, few.in(64n, l, {==}, h)))

def first.keep(l: Nat, +two: Nat, +bs: Mm.Buffers, +y: U32, +j: Nat, +r: Pw.Room(bs, 0, Su.Need(two)), +hl: Li.Le(1n+l, 64n), +hj: Li.Le(1n+j, 128n), +ne: {Nat.is_eq(23n, j) == False{} : Bool}) -> {Bt.Slot(Sm.Put(bs, l, two, 23n, y), two, 0n, j) == Bt.Slot(bs, two, 0n, j) : Maybe<&2, U32>}:
  match l:
    case 0n:
      Sm.slot.near(bs, 0n, two, 23n, y, 0n, j, r, hl, {==}, {==}, hj, Sm.own.ne(0n, two, 23n, j, ne))
    case 1n+(+p):
      Sm.slot.near(bs, 1n+p, two, 23n, y, 0n, j, r, hl, {==}, {==}, hj, Sm.first.ne(1n+p, two, 23n, j, K.le.of_zero(p), hj))

def own.keep(+l: Nat, +two: Nat, +bs: Mm.Buffers, +y: U32, +j: Nat, +r: Pw.Room(bs, 0, Su.Need(two)), +hl: Li.Le(1n+l, 64n), +hj: Li.Le(1n+j, 128n), +ne: {Nat.is_eq(23n, j) == False{} : Bool}) -> {Bt.Slot(Sm.Put(bs, l, two, 23n, y), two, l, j) == Bt.Slot(bs, two, l, j) : Maybe<&2, U32>}:
  Sm.slot.near(bs, l, two, 23n, y, l, j, r, hl, {==}, hl, hj, Sm.own.ne(l, two, 23n, j, ne))

def facts.keep(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +bs: Mm.Buffers, +y: U32, h: Sm.Facts(l, two, b, u, bs), +hl: Li.Le(1n+l, 64n)) -> Sm.Facts(l, two, b, u, Sm.Put(bs, l, two, 23n, y)):
  (+r, (t, (s, e))) = h
  +w = Sm.spot.in(l, two, 23n, bs, r, hl, {==})
  +i = Gr.U(Sm.Spot(l, two, 23n))
  +j = Nat.add(82n, A.One(b))
  (Pw.room.do(bs, 0, i, y, 0, Su.Need(two), r, w), (Equal.trans(Maybe<&2, U32>, Me.Read(Sm.Put(bs, l, two, 23n, y), 3, 4), Me.Read(bs, 3, 4), Some{Gr.U(two)}, Su.other.buf(bs, i, y, w), t),
    (Equal.trans(Maybe<&2, U32>, Bt.Slot(Sm.Put(bs, l, two, 23n, y), two, 0n, j), Bt.Slot(bs, two, 0n, j), Some{Gr.U(u)}, first.keep(l, two, bs, y, j, r, hl, Sm.one.lt(82n, b, {==}), {==}), s), Sm.echo.if(False{}, bs, l, two, 23n, y, {==}, r, hl, {==}, e, Inr{{==}}))))

def banked.keep(l: Nat, +two: Nat, +b: Bool, +x: U32, +bs: Mm.Buffers, +y: U32, +r: Pw.Room(bs, 0, Su.Need(two)), +hl: Li.Le(1n+l, 64n), h: Banked(l, two, b, x, bs)) -> Banked(l, two, b, x, Sm.Put(bs, l, two, 23n, y)):
  match l h:
    case 0n e:
      e
    case 1n+(+p) Tuple{+x1, Tuple{+y1, Tuple{+sx, Tuple{+sy, e}}}}:
      +l : Nat = 1n+p
      +c = Nat.add(90n, T.Class(l))
      (x1, (y1, (Equal.trans(Maybe<&2, U32>, Bt.Slot(Sm.Put(bs, l, two, 23n, y), two, l, 48n), Bt.Slot(bs, two, l, 48n), Some{x1}, own.keep(l, two, bs, y, 48n, r, hl, {==}, {==}), sx), (Equal.trans(Maybe<&2, U32>, Bt.Slot(Sm.Put(bs, l, two, 23n, y), two, 0n, c), Bt.Slot(bs, two, 0n, c), Some{y1}, first.keep(l, two, bs, y, c, r, hl, class.lt(l, hl), {==}), sy), e))))

def ready.room(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +bs: Mm.Buffers, h: Rest.ready(l, two, b, u, bs)) -> K.P2(Pw.Room(bs, 0, Su.Need(two)), {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}):
  ((r, (t, _)), _) = h
  (r, t)

def ready.keep(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +bs: Mm.Buffers, +y: U32, h: Rest.ready(l, two, b, u, bs), +hl: Li.Le(1n+l, 64n), +r: Pw.Room(bs, 0, Su.Need(two))) -> Rest.ready(l, two, b, u, Sm.Put(bs, l, two, 23n, y)):
  (hf, ((+x, (+hx, o)), (+e, +he))) = h
  +j = Nat.add(50n, A.One(b))
  (facts.keep(l, two, b, u, bs, y, hf, hl), ((x, (Equal.trans(Maybe<&2, U32>, Bt.Slot(Sm.Put(bs, l, two, 23n, y), two, l, 48n), Bt.Slot(bs, two, l, 48n), Some{x}, own.keep(l, two, bs, y, 48n, r, hl, {==}, {==}), hx), banked.keep(l, two, b, x, bs, y, r, hl, o))),
    (e, Equal.trans(Maybe<&2, U32>, Bt.Slot(Sm.Put(bs, l, two, 23n, y), two, 0n, j), Bt.Slot(bs, two, 0n, j), Some{e}, first.keep(l, two, bs, y, j, r, hl, Sm.one.lt(50n, b, {==}), {==}), he))))

def code.in(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +su: Se.Small(u), +sw: Se.Small(w), +hl: Li.Le(1n+l, 64n), +h: Rest.ready(l, two, b, u, bs), +rv: Le.Room(vs), +hu: Le.Has.all(Kp(l, w), vs), q: K.P2(Pw.Room(bs, 0, Su.Need(two)), {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>})) -> Sm.Ok(Me.Code.run(Wd.Start.code(), Gr.U(l), 0, 0, vs, bs)):
  (+r, +t) = q
  code.ok(l, two, b, u, w, vs, bs, su, sw, hl, h, rv, hu, r, t)

def body.go(+n: Nat, +size: U32, +l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +bs: Mm.Buffers, +su: Se.Small(u), +sw: Se.Small(w), +hl: Li.Le(1n+l, 64n), +h: Rest.ready(l, two, b, u, bs), +ew: {Wt.Wide(n) == w : Nat}, q: K.P2(Pw.Room(bs, 0, Su.Need(two)), {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}), s: Sigma<&2, &2, U32, x => Bt.Slot.is(bs, two, l, 23n, x)>) -> Sm.Ok(Me.Code.run(Wt.Body(Wd.Start.code()), Gr.U(l), 0, 0, Wt.Began(n, size), bs)):
  (+r, +t) = q
  (+x, +hx) = s
  +m = Gr.U(l)
  +vs = Wt.Began(n, size)
  +c = U32.sub(U32.sub(Gr.U(w), 1), m)
  +y = U32.xor(x, U32.or(Pe.Top(m), Pe.Rest(m, c)))
  +us = Pe.Final(m, c, x)
  +ws = Le.Puts(us, vs)
  +cs = Sm.Put(bs, l, two, 23n, y)
  +hw = {(%ew : Bt.Vars.has(vs, G.Vars(), Gr.U(_)); {==}) : Bt.Vars.has(vs, G.Vars(), Gr.U(w))}
  +rv = {{==} : Le.Room(vs)}
  +h1 = {ready.keep(l, two, b, u, bs, y, h, hl, r) : Rest.ready(l, two, b, u, cs)}
  +pg = Pr.Peer.begin(G.Width(), T.Clock(), Ma.End())
  +e = {Pe.peers.run(vs, bs, cs, two, l, Gr.U(w), x, Sr.small(l, hl), rv, hw, t, hx, Sm.put.is(bs, l, two, 23n, y, r, hl, {==})) : {Me.Code.run(pg, m, 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}}
  Sm.ok.eq(Me.Code.run(Wt.Body(Wd.Start.code()), m, 0, 0, vs, bs), Me.Code.run(Wd.Start.code(), m, 0, 0, ws, cs),
    Le.seq(G.When(G.V(G.On()), pg), Wd.Start.code(), m, vs, bs, ws, cs, Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.When(G.V(G.On()), pg), m, 0, 0, vs, bs), Me.Code.run(pg, m, 0, 0, vs, bs), Some{Me.St{ws, cs}}, Pw.way(G.V(G.On()), pg, Ma.End(), m, vs, bs, 1, True{}, {==}, {==}), e)),
    code.in(l, two, b, u, w, ws, cs, su, sw, hl, h1, Le.room.puts(us, vs, rv),
      (Le.knows(us, vs, G.On(), 1, rv, {==}, {==}), (Le.knows(us, vs, G.Vars(), Gr.U(w), rv, {==}, hw), ((%Pe.top.in(64n, l, {==}, hl) : Bt.Vars.has(ws, Pr.Peer.parent_bit(), _); Le.knows(us, vs, 28, Pe.Top(m), rv, {==}, {==})), Unit{}))), ready.room(l, two, b, u, cs, h1)))

# The statement
# -------------

def ready.of(l: Nat, +two: Nat, +b: Bool, +u: Nat, +bs: Mm.Buffers, h: Sm.Lane.ready(two, b, u, l, bs), +t: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +hl: Li.Le(1n+l, 64n), sx: Sigma<&2, &2, U32, x => Bt.Slot.is(bs, two, l, 48n, x)>) -> Rest.ready(l, two, b, u, bs):
  match l h sx:
    case 0n Tuple{+r, Tuple{Tuple{s0, _}, Tuple{Tuple{+e, Tuple{_, he}}, Tuple{Tuple{su, _}, ec}}}} _:
      ((r, (t, (su, ec))), ((Me.Bit(b), (s0, {==})), (e, he)))
    case 1n+(+p) Tuple{+r, Tuple{Tuple{_, bk}, Tuple{Tuple{+e, Tuple{_, he}}, Tuple{Tuple{su, _}, ec}}}} Tuple{+x, hx}:
      ((r, (t, (su, ec))), ((x, (hx, Rn.bank.at(63n, 1n+p, bs, two, b, K.le.of_zero(p), bk, hl))), (e, he)))

def lane.few(+two: Nat, +b: Bool, +u: Nat, +l: Nat, +bs: Mm.Buffers, h: Sm.Lane.ready(two, b, u, l, bs)) -> K.P2(Pw.Room(bs, 0, Su.Need(two)), Li.Le(u, 64n)):
  (r, (_, (_, ((_, hu), _)))) = h
  (r, hu)

def body.ok(+n: Nat, +size: U32, +l: Nat, +two: Nat, +b: Bool, +u: Nat, +bs: Mm.Buffers, +hl: Li.Le(1n+l, 64n), +t: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +h: Sm.Lane.ready(two, b, u, l, bs), q: K.P2(Pw.Room(bs, 0, Su.Need(two)), Li.Le(u, 64n))) -> Sm.Ok(Me.Code.run(Wt.Body(Wd.Start.code()), Gr.U(l), 0, 0, Wt.Began(n, size), bs)):
  (+r, +hu) = q
  +w = Wt.Wide(n)
  +hr = {ready.of(l, two, b, u, bs, h, t, hl, Sm.slot.some(l, two, 48n, bs, r, hl, {==})) : Rest.ready(l, two, b, u, bs)}
  body.go(n, size, l, two, b, u, w, bs, K.le.trans(u, 64n, 448n, hu, {==}), K.le.trans(w, 64n, 448n, Wd.wide.le(n), {==}), hl, hr, {==}, (r, t), Sm.slot.some(l, two, 23n, bs, r, hl, {==}))

def starts.if(q: Bool, +n: Nat, +size: U32, +l: Nat, +two: Nat, +b: Bool, +u: Nat, +bs: Mm.Buffers, +t: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +h: Sm.Lane.ready(two, b, u, l, bs), +e: {Nat.is_lt(l, Wt.Wide(n)) == q : Bool}) -> Sm.Ok(Bool.pick(Maybe<&2, Me.St>, q, Me.Code.run(Wt.Body(Wd.Start.code()), Gr.U(l), 0, 0, Wt.Began(n, size), bs), Some{Me.St{Wt.Began(n, size), bs}})):
  match q:
    case True{}:
      body.ok(n, size, l, two, b, u, bs, K.le.trans(1n+l, Wt.Wide(n), 64n, K.lt.le(l, Wt.Wide(n), e), Wd.wide.le(n)), t, h, lane.few(two, b, u, l, bs, h))
    case False{}:
      {==}

def text() -> {Pa.Start() == G.Group.wide(Wd.Start.code()) : Sh.Code}:
  {==}

# LEMMA G2: the first code runs on the lane l of the n lanes that the host starts
def starts(+n: Nat, +size: U32, +two: Nat, +b: Bool, +u: Nat, +l: Nat, +bs: Mm.Buffers, +hn: Li.Le(1n+l, n), f: Wt.Fits(n, size, two, bs), +h: Sm.Lane.ready(two, b, u, l, bs)) -> Sm.Ok(Me.Code.run(Pa.Start(), Gr.U(l), 0, 0, Wt.Vars(n, size), bs)):
  match f:
    case (+p1, (+fn, (+hs, +t))):
      +q = Nat.is_lt(l, Wt.Wide(n))
      Sm.ok.eq(Me.Code.run(Pa.Start(), Gr.U(l), 0, 0, Wt.Vars(n, size), bs), Bool.pick(Maybe<&2, Me.St>, q, Me.Code.run(Wt.Body(Wd.Start.code()), Gr.U(l), 0, 0, Wt.Began(n, size), bs), Some{Me.St{Wt.Began(n, size), bs}}), Wd.widens.of(n, size, two, bs, l, Wd.Start.code(), hn, p1, fn, hs, t), starts.if(q, n, size, l, two, b, u, bs, t, h, {==}))
