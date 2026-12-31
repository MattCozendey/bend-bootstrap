# The lane saves its words, from any variables
# ============================================
#
# L.Save.code of ./lanes_lane.bend runs on what the lane sees when its work did not fail and the word 0 of its slice is not 6 (./lanes_save_plain.bend). Here it is said for a lane of which only this is known: Out is what the lane sees
# then, with the values that its variables have. LEMMA saves: so the save has an end on the slice. LEMMA found: what another run of it, from the same state, gives.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/spots_far.bend as Sf
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/frames.bend as Fm
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_steps_known.bend as Kn
import ./lanes_show_code.bend as Dk
import ./lanes_records_links.bend as Rl
import ./lanes_save_plain.bend as Sp
import ./lanes_save_sees.bend as Se
import ./lanes_known_on.bend as Ko
import ./lanes_run_sizes.bend as Ra
import ./lanes_lane.bend as L
import ./lanes_on_view.bend as V

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Lk(+two: Nat) -> Nat:
  Sl.Slice.links(two)

# The words of the slice are there
# --------------------------------

# the length of a slice as a word, and what the lane sees has this length
def Sized(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And({N.fits(Nu.n30(), Ko.Size(two)) == True{} : Bool}, {W.Size(v, 0) == Some{Gr.U(Ko.Size(two))} : Mu()})

def fits(+two: Nat, +v: Mm.Buffers, s: Sized(two, v)) -> Fn.Fits(Ko.Size(two)):
  (a, _) = s
  Fn.small(Nu.n30(), Ko.Size(two), {==}, a)

def in.at(+two: Nat, +v: Mm.Buffers, +i: Nat, +s: Sized(two, v), +lt: Gc.Le(1n+i, Ko.Size(two))) -> W.In(v, 0, Gr.U(i)):
  (+f, +e) = s
  +le = {K.le.trans(i, 1n+i, Ko.Size(two), K.le.succ(i, i, K.le.refl(i)), lt) : Gc.Le(i, Ko.Size(two))}
  +fs = {fits(two, v, s) : Fn.Fits(Ko.Size(two))}
  (Gr.U(Ko.Size(two)), (e, K.and.i(U32.is_lt(Gr.U(i), 1073741824), U32.is_lt(Gr.U(i), Gr.U(Ko.Size(two))), Fm.lt.pow30(i, N.fits.le(Nu.n30(), i, Ko.Size(two), le, f)), Fn.lt.yes(i, Ko.Size(two), N.fits.le(Nu.n32(), i, Ko.Size(two), le, fs), fs, lt))))

def low.at(+two: Nat, +v: Mm.Buffers, +i: Nat, +s: Sized(two, v), +lt: Gc.Le(1n+i, 128n)) -> W.In(v, 0, Gr.U(i)):
  in.at(two, v, i, s, K.le.trans(1n+i, 128n, Ko.Size(two), lt, K.le.add(128n, Lk(two))))

def link.at(+two: Nat, +v: Mm.Buffers, +i: Nat, +s: Sized(two, v), +lt: Gc.Le(1n+i, 128n)) -> W.In(v, 0, U32.add(Ko.Rel(two), Gr.U(i))):
  +k = Lk(two)
  %Gr.nat(k, i) : W.In(v, 0, _)
  in.at(two, v, Nat.add(k, i), s, Li.le([k, i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{128n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, (lt, Unit{}), {==}))

def links.of(+two: Nat, +v: Mm.Buffers, +s: Sized(two, v)) -> Rl.Links(Lk(two)):
  ((%K.add.comm(128n, Lk(two)) : Fn.Fits(_); fits(two, v, s)), K.le.trans(64n, 128n, Lk(two), {==}, K.le.add(128n, Nat.mul(32n, two))))

# As save of ./lanes_save_plain.bend, for any number of offered calls: where the word of a record is counts only when the save reads it
# ------------------------------------------------------------------------------------------------------------------------------------

def Far.if(t: Bool, +rel: U32, +fc: U32) -> Data:
  match t:
    case True{}:
      {U32.is_le(64, U32.add(rel, U32.add(64, O.Left(fc, 1n)))) == True{} : Bool}
    case False{}:
      Unit

def skips.on(t: Bool, +k: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +rel: U32, +fc: U32, +r: U32, fa: Far.if(t, rel, fc), h: Sp.Skips(t, k, Kn.At{n, us, vs, cs, bs}, rel, fc, r)) ->
  Sp.Skips(t, k, Kn.At{n, us, vs, Kn.Over(Sp.Low(pc, fp, alt, sp, acc), cs), bs}, rel, fc, r):
  match t fa h:
    case True{} +fa g:
      Sp.skips.low(True{}, k, n, us, vs, cs, bs, pc, fp, alt, sp, acc, rel, fc, r, fa, g)
    case False{} _ e:
      e

def save.any(h: Sp.Has, +t: Bool, +k: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +s: U32, +r: U32, +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +lo: Sp.Low.in(bs), +hi: Sp.Up.in(bs, Sp.Has.rel(h)), +fa: Far.if(t, Sp.Has.rel(h), Sp.Has.fc(h)),
  +h0: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 0, s), +e0: {U32.is_eq(s, 6) == False{} : Bool}, +et: {Bool.and(U32.is_lt(Sp.Has.fc(h), Sp.Has.ripe(h)), U32.is_lt(Sp.Has.fc(h), 8)) == t : Bool}, +sk: Sp.Skips(t, k, Kn.At{n, us, vs, cs, bs}, Sp.Has.rel(h), Sp.Has.fc(h), r), kn: Sp.Knows(Kn.At{n, us, vs, cs, bs}, h)) ->
  Kn.Does(L.Save.code(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, Sp.Fc.vars(k, Sp.Has.fc(h), us), vs, Sp.Saved(h, k, cs), bs}):
  match h f kn:
    case Sp.Has{+pc, +fp, +alt, +sp, +acc, +me, +as, +rel, +ripe, +ent, +join, +spec, +fc, +ready} Tuple{+rm, Tuple{+ok, +th}} Tuple{Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, +h5}}}}, Tuple{Tuple{+hm, Tuple{+ha, Tuple{+hf, +hr}}}, Tuple{Tuple{+hp, Tuple{+he, +hj}}, Tuple{+hs, Tuple{+hc, +hy}}}}}:
      +f = {(rm, (ok, th)) : Kn.Fine(Kn.At{n, us, vs, cs, bs})}
      +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
      +cs1 = Kn.Over(Sp.Low(pc, fp, alt, sp, acc), cs)
      +us1 = Sp.Fc.vars(k, fc, us)
      +z = {Kn.At{n, us1, vs, Kn.Over(Sp.Up(rel, ripe, ent, join, spec, Sp.Fc.now(k, fc), ready), cs1), bs} : Kn.At}
      +th1 = Dk.there.over(Sp.Low(pc, fp, alt, sp, acc), cs, bs, Sp.low.there(bs, pc, fp, alt, sp, acc, lo), th)
      +d3 = G.Seq(G.Skip(), L.Kept.code())
      +d2 = G.Seq(Ma.Machine.save(), d3)
      Kn.seq(G.Wrong(), G.Seq(L.Fail.code(), d2), n, vs, bs, us, cs, us, cs, z, Sp.wrong(c, me, as, s, f, hm, ha, h0, e0), Kn.seq(L.Fail.code(), d2, n, vs, bs, us, cs, us, cs, z, Sp.fail(c, me, as, f, hm, ha, hf),
        Kn.seq(Ma.Machine.save(), d3, n, vs, bs, us, cs, us, cs1, z, Sp.low(n, us, vs, cs, bs, pc, fp, alt, sp, acc, f, lo, h1, h2, h3, h4, h5), Kn.seq(G.Skip(), L.Kept.code(), n, vs, bs, us, cs1, us1, cs1, z,
          Sp.skip(t, k, n, us, vs, cs1, bs, rel, fc, ripe, r, (rm, (ok, th1)), hr, hc, hp, et, skips.on(t, k, n, us, vs, cs, bs, pc, fp, alt, sp, acc, rel, fc, r, fa, sk)),
          Sp.up(n, us1, vs, cs1, bs, rel, ripe, ent, join, spec, Sp.Fc.now(k, fc), ready, (rm, (Sp.vars.ok(k, fc, us, ok), th1)), hi, Sp.var(k, n, us, vs, cs, cs1, bs, fc, G.Rel(), rel, {==}, hr), Sp.var(k, n, us, vs, cs, cs1, bs, fc, G.Ripe(), ripe, {==}, hp), Sp.var(k, n, us, vs, cs, cs1, bs, fc, G.Ent(), ent, {==}, he),
            Sp.var(k, n, us, vs, cs, cs1, bs, fc, G.Join(), join, {==}, hj), Sp.var(k, n, us, vs, cs, cs1, bs, fc, G.Spec(), spec, {==}, hs), Sp.var.fc(k, n, us, vs, cs, cs1, bs, fc, hc), Sp.var(k, n, us, vs, cs, cs1, bs, fc, G.Ready(), ready, {==}, hy))))))

# What the lane saves
# -------------------

# the place of the record of the first call that was not offered, and the word there
def At.rec(+two: Nat, +fc: U32) -> U32:
  U32.add(Ko.Rel(two), U32.add(64, O.Left(fc, 1n)))

def Rec(+two: Nat, +vs: Vs(), +v: Mm.Buffers) -> U32:
  Pw.Val(Me.Read(v, 0, At.rec(two, T.D(vs, G.Fc()))))

# whether there is such a call, and whether it has no record
def Asks(+vs: Vs()) -> Bool:
  Bool.and(U32.is_lt(T.D(vs, G.Fc()), T.D(vs, G.Ripe())), U32.is_lt(T.D(vs, G.Fc()), 8))

def Over(+two: Nat, +vs: Vs(), +v: Mm.Buffers) -> Bool:
  Bool.and(Asks(vs), U32.is_eq(Rec(two, vs, v), 0))

def Fc.on(+two: Nat, +vs: Vs(), +v: Mm.Buffers) -> U32:
  Sp.Fc.now(Over(two, vs, v), T.D(vs, G.Fc()))

def Has(+two: Nat, +vs: Vs()) -> Sp.Has:
  Sp.Has{T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), T.D(vs, Ma.Alt()), T.D(vs, Ma.Sp()), T.D(vs, Ma.Acc()), T.D(vs, G.Me()), T.D(vs, G.Aside()), Ko.Rel(two), T.D(vs, G.Ripe()), T.D(vs, G.Ent()), T.D(vs, G.Join()), T.D(vs, G.Spec()), T.D(vs, G.Fc()), T.D(vs, G.Ready())}

def Puts(+two: Nat, +vs: Vs(), +v: Mm.Buffers) -> St.Stores():
  Se.Writes(Lk(two), T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), T.D(vs, Ma.Alt()), T.D(vs, Ma.Sp()), T.D(vs, Ma.Acc()), T.D(vs, G.Ripe()), T.D(vs, G.Ent()), T.D(vs, G.Join()), T.D(vs, G.Spec()), Fc.on(two, vs, v), T.D(vs, G.Ready()), Nil{})

def Out(+two: Nat, +vs: Vs(), +v: Mm.Buffers) -> Mm.Buffers:
  St.After(Puts(two, vs, v), v)

def Out.vars(+two: Nat, +vs: Vs(), +v: Mm.Buffers) -> Vs():
  Le.Puts(Sp.Fc.vars(Over(two, vs, v), T.D(vs, G.Fc()), Nil{}), vs)

# WHAT IS KNOWN OF THE LANE
def Quiet(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +s: U32) -> Data:
  Gc.And(Gc.And(Le.Room(vs), Sized(two, v)), Gc.And(Gc.And(S.Vars.has(vs, G.Fail(), 0), S.Vars.has(vs, G.Rel(), Ko.Rel(two))), Gc.And(S.Control.is(v, 0, s), {U32.is_eq(s, 6) == False{} : Bool})))

def left.eight(m: Nat, +l: Gc.Le(m, 8n)) -> {O.Left(Gr.U(m), 1n) == Gr.U(Nat.double(m)) : U32}:
  match m:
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
    case 9n+p:
      K.ff({O.Left(Gr.U(9n+p), 1n) == Gr.U(Nat.double(9n+p)) : U32}, l)

def rec.link(+two: Nat, +m: Nat, +l: Gc.Le(m, 8n)) -> {U32.add(Ko.Rel(two), Gr.U(Nat.add(64n, Nat.double(m)))) == At.rec(two, Gr.U(m)) : U32}:
  %Equal.sym(U32, O.Left(Gr.U(m), 1n), Gr.U(Nat.double(m)), left.eight(m, l)) : {U32.add(Ko.Rel(two), Gr.U(Nat.add(64n, Nat.double(m)))) == U32.add(Ko.Rel(two), U32.add(64, _)) : U32}
  Equal.cong(U32, U32, x => U32.add(Ko.Rel(two), x), Gr.U(Nat.add(64n, Nat.double(m))), U32.add(64, Gr.U(Nat.double(m))), Gr.nat(64n, Nat.double(m)))

def slots(+m: Nat, +l: Gc.Le(m, 8n)) -> Gc.Le(1n+Nat.add(64n, Nat.double(m)), 128n):
  Li.le([m], [Li.Two{Li.E.v{0n}, Li.E.k{8n}}, Li.Two{Li.E.v{0n}, Li.E.k{8n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{0n}}}}, Li.E.k{128n}, (l, (l, Unit{})), {==})

def rec.in(+two: Nat, +v: Mm.Buffers, +m: Nat, +l: Gc.Le(m, 8n), +s: Sized(two, v)) -> W.In(v, 0, At.rec(two, Gr.U(m))):
  %rec.link(two, m, l) : W.In(v, 0, _)
  link.at(two, v, Nat.add(64n, Nat.double(m)), s, slots(m, l))

# the record is behind the words of the machine
def rec.far(+two: Nat, +v: Mm.Buffers, +m: Nat, +l: Gc.Le(m, 8n), +s: Sized(two, v)) -> {U32.is_le(64, At.rec(two, Gr.U(m))) == True{} : Bool}:
  +i = Nat.add(64n, Nat.double(m))
  +k = Lk(two)
  %rec.link(two, m, l) : {U32.is_le(64, _) == True{} : Bool}
  %Gr.nat(k, i) : {U32.is_le(64, _) == True{} : Bool}
  Sf.le(64n, Nat.add(k, i), {==}, Rl.fits(k, i, links.of(two, v, s), slots(m, l)), K.le.trans(64n, i, Nat.add(k, i), K.le.add(64n, Nat.double(m)), K.le.right(k, i)))

# fewer than 8 calls are offered, when there is one to look at
def few(+vs: Vs(), +e: {Asks(vs) == True{} : Bool}) -> Gc.Le(U32.to_nat(T.D(vs, G.Fc())), 8n):
  +m = U32.to_nat(T.D(vs, G.Fc()))
  K.le.trans(m, 1n+m, 8n, K.le.succ(m, m, K.le.refl(m)), K.lt.le(m, 8n, Q.lt.nat(T.D(vs, G.Fc()), 8, K.and.r(U32.is_lt(T.D(vs, G.Fc()), T.D(vs, G.Ripe())), U32.is_lt(T.D(vs, G.Fc()), 8), e))))

def far.on(t: Bool, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +s: Sized(two, v), +e: {Asks(vs) == t : Bool}) -> Far.if(t, Ko.Rel(two), T.D(vs, G.Fc())):
  match t:
    case True{}:
      %Ra.as.nat(T.D(vs, G.Fc())) : {U32.is_le(64, At.rec(two, _)) == True{} : Bool}
      rec.far(two, v, U32.to_nat(T.D(vs, G.Fc())), few(vs, e), s)
    case False{}:
      Unit{}

def skips(t: Bool, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +s: Sized(two, v), +e: {Asks(vs) == t : Bool}) -> Sp.Skips(t, Over(two, vs, v), Kn.At{0, Nil{}, vs, Nil{}, v}, Ko.Rel(two), T.D(vs, G.Fc()), Rec(two, vs, v)):
  match t:
    case True{}:
      +ri = {(%Ra.as.nat(T.D(vs, G.Fc())) : W.In(v, 0, At.rec(two, _)); rec.in(two, v, U32.to_nat(T.D(vs, G.Fc())), few(vs, e), s)) : W.In(v, 0, At.rec(two, T.D(vs, G.Fc())))}
      (Pw.read.some(v, 0, At.rec(two, T.D(vs, G.Fc())), ri), (%Equal.sym(Bool, Asks(vs), True{}, e) : {U32.is_eq(Rec(two, vs, v), 0) == Bool.and(_, U32.is_eq(Rec(two, vs, v), 0)) : Bool}; {==}))
    case False{}:
      %Equal.sym(Bool, Asks(vs), False{}, e) : {Bool.and(_, U32.is_eq(Rec(two, vs, v), 0)) == False{} : Bool}
      {==}

def low.in(+two: Nat, +v: Mm.Buffers, +s: Sized(two, v)) -> Sp.Low.in(v):
  (low.at(two, v, 6n, s, {==}), (low.at(two, v, 7n, s, {==}), (low.at(two, v, 8n, s, {==}), (low.at(two, v, 9n, s, {==}), low.at(two, v, 10n, s, {==})))))

def up.in(+two: Nat, +v: Mm.Buffers, +s: Sized(two, v)) -> Sp.Up.in(v, Ko.Rel(two)):
  (link.at(two, v, 45n, s, {==}), (link.at(two, v, 20n, s, {==}), (link.at(two, v, 21n, s, {==}), (link.at(two, v, 22n, s, {==}), (link.at(two, v, 44n, s, {==}), link.at(two, v, 103n, s, {==}))))))

def there.of(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +s: Sized(two, v), h: Sp.Up.in(v, Ko.Rel(two))) -> St.There(Puts(two, vs, v), v):
  (a, (b, (c, (d, (e, f))))) = h
  +lo = {Sp.low.there(v, T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), T.D(vs, Ma.Alt()), T.D(vs, Ma.Sp()), T.D(vs, Ma.Acc()), low.in(two, v, s)) : St.There(Sp.Low(T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), T.D(vs, Ma.Alt()), T.D(vs, Ma.Sp()), T.D(vs, Ma.Acc())), v)}
  (f, (e, (d, (c, (b, (a, Dk.there.over(Sp.Low(T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), T.D(vs, Ma.Alt()), T.D(vs, Ma.Sp()), T.D(vs, Ma.Acc())), Nil{}, v, lo, Unit{})))))))

# LEMMA: the places of all that it writes
def there(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +s: Sized(two, v)) -> St.There(Puts(two, vs, v), v):
  there.of(two, vs, v, s, up.in(two, v, s))

def knows(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +r: Le.Room(vs), +f0: S.Vars.has(vs, G.Fail(), 0), +rl: S.Vars.has(vs, G.Rel(), Ko.Rel(two))) -> Sp.Knows(Kn.At{0, Nil{}, vs, Nil{}, v}, Has(two, vs)):
  ((T.held(vs, Ma.Pc(), r, {==}), (T.held(vs, Ma.Fp(), r, {==}), (T.held(vs, Ma.Alt(), r, {==}), (T.held(vs, Ma.Sp(), r, {==}), T.held(vs, Ma.Acc(), r, {==}))))),
    ((T.held(vs, G.Me(), r, {==}), (T.held(vs, G.Aside(), r, {==}), (f0, rl))), ((T.held(vs, G.Ripe(), r, {==}), (T.held(vs, G.Ent(), r, {==}), T.held(vs, G.Join(), r, {==}))), (T.held(vs, G.Spec(), r, {==}), (T.held(vs, G.Fc(), r, {==}), T.held(vs, G.Ready(), r, {==}))))))

# LEMMA: the save on what the lane sees
def runs(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +s: U32, q: Quiet(two, vs, v, s)) -> J.Runs(L.Save.code(), vs, v, Out.vars(two, vs, v), Out(two, vs, v)):
  ((+r, +sz), ((+f0, +rl), (+st, +s6))) = q
  save.any(Has(two, vs), Asks(vs), Over(two, vs, v), 0, Nil{}, vs, Nil{}, v, s, Rec(two, vs, v), (r, ({==}, Unit{})), low.in(two, v, sz), up.in(two, v, sz), far.on(Asks(vs), two, vs, v, sz, {==}), st, s6, {==}, skips(Asks(vs), two, vs, v, sz, {==}), knows(two, vs, v, r, f0, rl))

# LEMMA
def saves(+two: Nat, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +s: U32, q: Quiet(two, vs, v, s), se: V.Sees(vs, v, bs, start, Ko.Size(two))) -> V.Ended(L.Save.code(), n, vs, bs, Out.vars(two, vs, v), Out(two, vs, v), start, Ko.Size(two)):
  V.does(L.Save.code(), n, vs, v, bs, Out.vars(two, vs, v), Out(two, vs, v), start, Ko.Size(two), {==}, se, runs(two, vs, v, s, q))

def found.of(+two: Nat, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +u: Me.St, +e: {L.Does(L.Save.code(), n, Me.St{vs, bs}) == Some{u} : Maybe<&2, Me.St>}, h: V.Ended(L.Save.code(), n, vs, bs, Out.vars(two, vs, v), Out(two, vs, v), start, Ko.Size(two))) -> Sc.View(Out(two, vs, v), C.St.bs(u), start, Ko.Size(two)):
  (+ds, (+a, (_, (_, +w)))) = h
  +i = {K.some.inj(Me.St, Me.St{Out.vars(two, vs, v), ds}, u, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{Out.vars(two, vs, v), ds}}, L.Does(L.Save.code(), n, Me.St{vs, bs}), Some{u}, Equal.sym(Maybe<&2, Me.St>, L.Does(L.Save.code(), n, Me.St{vs, bs}), Some{Me.St{Out.vars(two, vs, v), ds}}, a), e)) : {Me.St{Out.vars(two, vs, v), ds} == u : Me.St}}
  %Equal.cong(Me.St, Mm.Buffers, x => C.St.bs(x), Me.St{Out.vars(two, vs, v), ds}, u, i) : Sc.View(Out(two, vs, v), _, start, Ko.Size(two))
  w

# LEMMA: the slice after any save is this one
def found(+two: Nat, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +s: U32, +u: Me.St, q: Quiet(two, vs, v, s), se: V.Sees(vs, v, bs, start, Ko.Size(two)), +e: {L.Does(L.Save.code(), n, Me.St{vs, bs}) == Some{u} : Maybe<&2, Me.St>}) -> Sc.View(Out(two, vs, v), C.St.bs(u), start, Ko.Size(two)):
  found.of(two, n, vs, v, bs, start, u, e, saves(two, n, vs, v, bs, start, s, q, se))
