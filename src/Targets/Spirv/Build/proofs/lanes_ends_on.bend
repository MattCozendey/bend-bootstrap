# What a lane still knows after a turn that writes one value
# ==========================================================
#
# The last clauses of L.Knows (Ends of ./lanes_knows_on.bend), for a turn that sets none of the variables Ent, Fc, Phase and Late, and writes one value into the frames: the epoch is a link, the phase is a link of the last entry, the
# status is the word 0, and the first lane has no echo. LEMMA ends.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/floats/numbers.bend as Fn
import ./lanes_state.bend as S
import ./lanes_now.bend as Nw
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_turn_last.bend as Tl
import ./lanes_lane.bend as L
import ./lanes_on_view.bend as V
import ./lanes_pops_turn.bend as Pt
import ./lanes_known_on.bend as Ko
import ./lanes_knows_on.bend as Kn
import ./lanes_stays.bend as Ls

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# Views
# -----

# two views of the same slice have the same links
def view.link(+two: Nat, +a: Mm.Buffers, +b: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +q: Nat, +f: Fn.Fits(Ko.Size(two)), +l: Gc.Le(1n+q, 128n), va: Sc.View(a, bs, start, Ko.Size(two)), vb: Sc.View(b, bs, start, Ko.Size(two))) -> {S.Link(a, two, Gr.U(q)) == S.Link(b, two, Gr.U(q)) : Mu()}:
  (wa, _) = va
  (wb, _) = vb
  +j = U32.add(Ko.Rel(two), Gr.U(q))
  +lt = {Ko.link.lt(two, q, f, l) : {U32.is_lt(j, Gr.U(Ko.Size(two))) == True{} : Bool}}
  Equal.trans(Mu(), Me.Read(a, 0, j), Me.Read(bs, 0, U32.add(start, j)), Me.Read(b, 0, j), Sc.word.at(a, bs, start, Ko.Size(two), j, f, lt, wa), Equal.sym(Mu(), Me.Read(b, 0, j), Me.Read(bs, 0, U32.add(start, j)), Sc.word.at(b, bs, start, Ko.Size(two), j, f, lt, wb)))

def view.of(+vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, s: V.Sees(vs, v, bs, start, size)) -> Sc.View(v, bs, start, size):
  (_, (_, a)) = s
  a

# THE TURN: v and w are what the lane sees before it and after it
def Turn(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32) -> Data:
  Gc.And(Ko.Passed(l, two, vs, bs, ws, cs, v, w), Gc.And(Pt.Slot(v, two, alt, e), Kn.Value(v, w, alt, e)))

def before(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, p: Ko.Passed(l, two, vs, bs, ws, cs, v, w)) -> V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)):
  ((a, _), _) = p
  a

def after(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, p: Ko.Passed(l, two, vs, bs, ws, cs, v, w)) -> V.Sees(ws, w, cs, Ko.Start(l, two), Ko.Size(two)):
  ((_, a), _) = p
  a

# The epoch
# ---------

def epoch(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32, +x: U32, t: Turn(l, two, vs, bs, ws, cs, v, w, alt, e), h: Nw.Lane.link(bs, two, l, G.At.epoch(), x)) -> Nw.Lane.link(cs, two, l, G.At.epoch(), x):
  match t h:
    case Tuple{+p, Tuple{+sl, +wt}} Tuple{+v1, Tuple{+vo, +k}}:
      +f = {Ko.fits.of(l, two, vs, bs, ws, cs, v, w, p) : Fn.Fits(Ko.Size(two))}
      (w, (view.of(ws, w, cs, Ko.Start(l, two), Ko.Size(two), after(l, two, vs, bs, ws, cs, v, w, p)), Equal.trans(Mu(), S.Link(w, two, G.At.epoch()), S.Link(v, two, G.At.epoch()), Some{x}, Kn.link(two, v, w, alt, e, 47n, {==}, sl, wt),
        Equal.trans(Mu(), S.Link(v, two, G.At.epoch()), S.Link(v1, two, G.At.epoch()), Some{x}, view.link(two, v, v1, bs, Ko.Start(l, two), 47n, f, {==}, view.of(vs, v, bs, Ko.Start(l, two), Ko.Size(two), before(l, two, vs, bs, ws, cs, v, w, p)), vo), k))))

# as well the word that says that it works
def doing(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32, +x: U32, t: Turn(l, two, vs, bs, ws, cs, v, w, alt, e), h: Nw.Lane.link(bs, two, l, 17, x)) -> Nw.Lane.link(cs, two, l, 17, x):
  match t h:
    case Tuple{+p, Tuple{+sl, +wt}} Tuple{+v1, Tuple{+vo, +k}}:
      +f = {Ko.fits.of(l, two, vs, bs, ws, cs, v, w, p) : Fn.Fits(Ko.Size(two))}
      (w, (view.of(ws, w, cs, Ko.Start(l, two), Ko.Size(two), after(l, two, vs, bs, ws, cs, v, w, p)), Equal.trans(Mu(), S.Link(w, two, 17), S.Link(v, two, 17), Some{x}, Kn.link(two, v, w, alt, e, 17n, {==}, sl, wt),
        Equal.trans(Mu(), S.Link(v, two, 17), S.Link(v1, two, 17), Some{x}, view.link(two, v, v1, bs, Ko.Start(l, two), 17n, f, {==}, view.of(vs, v, bs, Ko.Start(l, two), Ko.Size(two), before(l, two, vs, bs, ws, cs, v, w, p)), vo), k))))

def own.word(+two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32, +k: Nat, +x: U32, +lt: Gc.Le(1n+k, 128n), t: Turn(0n, two, vs, bs, ws, cs, v, w, alt, e), h: S.Link.is(bs, two, Gr.U(k), x)) -> S.Link.is(cs, two, Gr.U(k), x):
  match t:
    case Tuple{+p, Tuple{+sl, +wt}}:
      +q = {U32.add(Ko.Rel(two), Gr.U(k)) : U32}
      Equal.trans(Mu(), S.Link(cs, two, Gr.U(k)), S.Link(bs, two, Gr.U(k)), Some{x}, (%Kn.first(q) : Ko.Reads(cs, bs, 0, _); Ko.own(0n, two, vs, bs, ws, cs, v, w, q, Ko.link.lt(two, k, Ko.fits.of(0n, two, vs, bs, ws, cs, v, w, p), lt), Kn.link(two, v, w, alt, e, k, lt, sl, wt), p)), h)

# LEMMA: the lane has work behind the turn too
def busy(l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32, +t: Turn(l, two, vs, bs, ws, cs, v, w, alt, e), h: L.Either.lane(l, Gc.Alt(S.Link.is(bs, two, G.At.park(), 0), S.Link.is(bs, two, 17, 1)), Nw.Lane.link(bs, two, l, 17, 1))) ->
  L.Either.lane(l, Gc.Alt(S.Link.is(cs, two, G.At.park(), 0), S.Link.is(cs, two, 17, 1)), Nw.Lane.link(cs, two, l, 17, 1)):
  match l h:
    case 0n Inl{a}:
      Inl{own.word(two, vs, bs, ws, cs, v, w, alt, e, 119n, 0, {==}, t, a)}
    case 0n Inr{a}:
      Inr{own.word(two, vs, bs, ws, cs, v, w, alt, e, 17n, 1, {==}, t, a)}
    case 1n+(+k) a:
      doing(1n+k, two, vs, bs, ws, cs, v, w, alt, e, 1, t, a)

# The phase of the last entry
# ---------------------------

def left(+c: Nat, +h: Gc.Le(c, 24n)) -> {O.Left(Gr.U(c), 1n) == Gr.U(Nat.double(c)) : U32}:
  match c:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n:
      {==}
    case 25n+p:
      K.ff({O.Left(Gr.U(25n+p), 1n) == Gr.U(Nat.double(25n+p)) : U32}, h)

# the place of the phase in the slice. c: how many entries
def Phase.at(+two: Nat, +c: Nat) -> U32:
  U32.add(Ko.Rel(two), Gr.U(Nat.add(63n, Nat.double(c))))

def Phase.exp() -> Sh.Exp:
  Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), G.Last(1)))

def phase.eval(+l: Nat, +two: Nat, +c: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +hc: Gc.Le(c, 24n), +hb: S.Vars.has(vs, G.Base(), Ko.Start(l, two)), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), +he: S.Vars.has(vs, G.Ent(), Gr.U(c))) -> {Me.Exp.eval(Phase.exp(), n, vs, bs) == Some{U32.add(Ko.Start(l, two), Phase.at(two, c))} : Mu()}:
  +i = {O.Left(Gr.U(c), 1n) : U32}
  +e = {Equal.trans(U32, U32.add(63, i), U32.add(63, Gr.U(Nat.double(c))), Gr.U(Nat.add(63n, Nat.double(c))), Equal.cong(U32, U32, x => U32.add(63, x), i, Gr.U(Nat.double(c)), left(c, hc)), Equal.sym(U32, Gr.U(Nat.add(63n, Nat.double(c))), U32.add(63, Gr.U(Nat.double(c))), Gr.nat(63n, Nat.double(c)))) : {U32.add(63, i) == Gr.U(Nat.add(63n, Nat.double(c))) : U32}}
  %e : {Me.Exp.eval(Phase.exp(), n, vs, bs) == Some{U32.add(Ko.Start(l, two), U32.add(Ko.Rel(two), _))} : Mu()}
  Ko.two(Sh.Bin.add{}, G.V(G.Base()), Ma.Add(G.V(G.Rel()), G.Last(1)), n, vs, bs, Ko.Start(l, two), U32.add(Ko.Rel(two), U32.add(63, i)), U32.add(Ko.Start(l, two), U32.add(Ko.Rel(two), U32.add(63, i))), hb,
    Ko.two(Sh.Bin.add{}, G.V(G.Rel()), G.Last(1), n, vs, bs, Ko.Rel(two), U32.add(63, i), U32.add(Ko.Rel(two), U32.add(63, i)), hr, Ko.two(Sh.Bin.add{}, G.K(63), Ma.Shl(G.V(G.Ent()), 1), n, vs, bs, 63, i, U32.add(63, i), {==}, Ko.two(Sh.Bin.shl{}, G.V(G.Ent()), G.K(1), n, vs, bs, Gr.U(c), 1, i, he, {==}, {==}), {==}), {==}), {==})

def phase(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32, +js: Vs(), +c: Nat, +hc: Gc.Le(c, 24n), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +cl: Le.Yes(Ls.Clear(G.Group.slice(L.Phase.code()), js)), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), +he: S.Vars.has(vs, G.Ent(), Gr.U(c)), t: Turn(l, two, vs, bs, ws, cs, v, w, alt, e),
  k: L.Stays(L.Phase.code(), Gr.U(l), Me.St{vs, bs})) -> L.Stays(L.Phase.code(), Gr.U(l), Me.St{ws, cs}):
  match t:
    case Tuple{+p, Tuple{+sl, +wt}}:
      +m = {Nat.add(63n, Nat.double(c)) : Nat}
      +lm = {Li.le([c], [Li.Two{Li.E.v{0n}, Li.E.k{24n}}, Li.Two{Li.E.v{0n}, Li.E.k{24n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{63n}, Li.E.d{Li.E.v{0n}}}}, Li.E.k{128n}, (hc, (hc, Unit{})), {==}) : Gc.Le(1n+m, 128n)}
      +q = {U32.add(Ko.Start(l, two), Phase.at(two, c)) : U32}
      +rd = {Ko.own(l, two, vs, bs, ws, cs, v, w, Phase.at(two, c), Ko.link.lt(two, m, Ko.fits.of(l, two, vs, bs, ws, cs, v, w, p), lm), Kn.link(two, v, w, alt, e, m, lm, sl, wt), p) : Ko.Reads(cs, bs, 0, q)}
      Ls.stays(G.Group.slice(L.Phase.code()), Gr.U(l), vs, bs, ws, cs, js, r, r2, j, {==}, cl,
        ((((Unit{}, Unit{}), (Unit{}, Unit{})), (((Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{})))), Ko.asked(Phase.exp(), 0, Gr.U(l), vs, bs, cs, q, phase.eval(l, two, c, Gr.U(l), vs, bs, hc, Ko.based(l, two, vs, bs, ws, cs, v, w, p), hr, he), rd)), Unit{})), Unit{}), k)

# The status, and the echo
# ------------------------

# the word 0 of two views of the same slice
def status(+two: Nat, +vs: Vs(), +a: Mm.Buffers, +b: Mm.Buffers, +bs: Mm.Buffers, +start: U32, va: V.Sees(vs, a, bs, start, Ko.Size(two)), vb: V.Sees(vs, b, bs, start, Ko.Size(two)), h: S.Control.is(a, 0, 0)) -> S.Control.is(b, 0, 0):
  (+f, (_, (wa, _))) = va
  (_, (_, (wb, _))) = vb
  +lt = {Fn.lt.yes(0n, Ko.Size(two), {==}, f, K.le.trans(1n, 128n, Ko.Size(two), {==}, K.le.add(128n, Sl.Slice.links(two)))) : {U32.is_lt(0, Gr.U(Ko.Size(two))) == True{} : Bool}}
  Equal.trans(Mu(), Me.Read(b, 0, 0), Me.Read(bs, 0, U32.add(start, 0)), Some{0}, Sc.word.at(b, bs, start, Ko.Size(two), 0, f, lt, wb), Equal.trans(Mu(), Me.Read(bs, 0, U32.add(start, 0)), Me.Read(a, 0, 0), Some{0}, Equal.sym(Mu(), Me.Read(a, 0, 0), Me.Read(bs, 0, U32.add(start, 0)), Sc.word.at(a, bs, start, Ko.Size(two), 0, f, lt, wa)), h))

def sound(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +lw: Tl.Long(Me.St{ws, cs}), p: Ko.Passed(l, two, vs, bs, ws, cs, v, w), +st: S.Control.is(w, 0, 0)) -> L.Sound(Gr.U(l), Me.St{ws, cs}):
  V.said(Ma.Eq(Sh.Exp.at{0, G.K(0)}, G.K(6)), Gr.U(l), ws, w, cs, Ko.Start(l, two), Ko.Size(two), 0, lw, {==}, after(l, two, vs, bs, ws, cs, v, w, p), R.bin(Sh.Bin.eq{}, Sh.Exp.at{0, G.K(0)}, G.K(6), ws, w, 0, 6, 0, st, {==}, {==}))

def alone(l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32, t: Turn(l, two, vs, bs, ws, cs, v, w, alt, e), h: L.Alone(l, two, bs)) -> L.Alone(l, two, cs):
  match l t h:
    case 0n Tuple{+p, Tuple{+sl, +wt}} a:
      +q = {U32.add(Ko.Rel(two), 104) : U32}
      Equal.trans(Mu(), S.Link(cs, two, G.At.echo()), S.Link(bs, two, G.At.echo()), Some{0}, (%Kn.first(q) : Ko.Reads(cs, bs, 0, _); Ko.own(0n, two, vs, bs, ws, cs, v, w, q, Ko.link.lt(two, 104n, Ko.fits.of(0n, two, vs, bs, ws, cs, v, w, p), {==}), Kn.link(two, v, w, alt, e, 104n, {==}, sl, wt), p)), a)
    case 1n+_ _ _:
      Unit{}

# LEMMA. c: how many entries the lane has. js: what the turn sets
def ends(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32, +js: Vs(), +c: Nat, +hc: Gc.Le(c, 24n), +r: Le.Room(vs), +r2: Le.Room(ws), +lw: Tl.Long(Me.St{ws, cs}), +j: J.Sets(vs, ws, js), +cl: Le.Yes(Ls.Clear(G.Group.slice(L.Phase.code()), js)), +nl: {Bt.Numbers.has(js, G.Late.var()) == False{} : Bool}, +nf: {Bt.Numbers.has(js, G.Fail()) == False{} : Bool},
  +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(L.Here.two(h))), +he: S.Vars.has(vs, G.Ent(), Gr.U(c)), +la: S.Vars.has(vs, G.Late.var(), 0), +st: S.Control.is(w, 0, 0), z: Gc.And(S.Vars.has(ws, G.Goes(), 0), S.Vars.has(ws, G.Again(), 0)), +t: Turn(L.Here.l(h), L.Here.two(h), vs, bs, ws, cs, v, w, alt, e), k: L.Knows(h, Me.St{vs, bs})) -> Kn.Ends(h, Me.St{ws, cs}):
  match z k:
    case Tuple{z1, z2} Tuple{_, Tuple{_, Tuple{_, Tuple{f, Tuple{_, Tuple{_, Tuple{_, Tuple{ep, Tuple{ph, Tuple{so, Tuple{_, al}}}}}}}}}}}:
      +l = L.Here.l(h)
      +two = L.Here.two(h)
      (T.sets.stay(vs, ws, js, G.Fail(), 0, r, nf, j, f), (z1, (z2, (Inl{T.sets.stay(vs, ws, js, G.Late.var(), 0, r, nl, j, la)}, (epoch(l, two, vs, bs, ws, cs, v, w, alt, e, L.Turn.e(L.Here.t(h)), t, ep), (phase(l, two, vs, bs, ws, cs, v, w, alt, e, js, c, hc, r, r2, j, cl, hr, he, t, ph), (so,
        (sound(l, two, vs, bs, ws, cs, v, w, lw, K.p2.fst(Ko.Passed(l, two, vs, bs, ws, cs, v, w), Gc.And(Pt.Slot(v, two, alt, e), Kn.Value(v, w, alt, e)), t), st), alone(l, two, vs, bs, ws, cs, v, w, alt, e, t, al)))))))))
