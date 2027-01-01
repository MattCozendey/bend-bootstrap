# The save of a lane that rests without work
# ==========================================
#
# As ./lanes_ready_sim.bend and ./lanes_ready_save.bend, for a lane of which the state says nothing about the words 7, 8 and 10 of the machine, and nothing about the link 22. LEMMA moved: the save changes the slice as ./lanes_rests_slice.bend says.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/passes_count.bend as Pc
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as La
import ./lanes_on_view.bend as V
import ./lanes_ready_save.bend as Sv
import ./lanes_ready_sim.bend as Rs
import ./lanes_ready_slice.bend as R
import ./lanes_rests_slice.bend as W
import ./lanes_rests_slot.bend as Mw
import ./lanes_saves_on.bend as So
import ./lanes_start_saved.bend as Ns
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_still.bend as Q

def Xs() -> Data:
  List<&2, U32>

# WHAT THE VARIABLES SAY of the slice. The links in the order of the save
def Vals(+two: Nat, +zs: Xs(), +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Link.is(v, two, 44, T.D(zs, G.Fc())), Gc.And(S.Link.is(v, two, 21, T.D(zs, G.Join())), Gc.And(S.Link.is(v, two, 20, T.D(zs, G.Ent())), S.Link.is(v, two, 45, T.D(zs, G.Ripe()))))),
    Gc.And(S.Control.is(v, 9, T.D(zs, Ma.Sp())), S.Control.is(v, 6, T.D(zs, Ma.Pc()))))

def Stands(+two: Nat, +vs: So.Vs(), +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Link.is(v, two, 44, So.Fc.on(two, vs, v)), Gc.And(S.Link.is(v, two, 21, T.D(vs, G.Join())), Gc.And(S.Link.is(v, two, 20, T.D(vs, G.Ent())), S.Link.is(v, two, 45, T.D(vs, G.Ripe()))))),
    Gc.And(S.Control.is(v, 9, T.D(vs, Ma.Sp())), S.Control.is(v, 6, T.D(vs, Ma.Pc()))))

def or.no(a: Bool, +b: Bool, h: {a || b == False{} : Bool}) -> Gc.And({a == False{} : Bool}, {b == False{} : Bool}):
  match a h:
    case True{} h0:
      K.ft(Gc.And({True{} == False{} : Bool}, {b == False{} : Bool}), h0)
    case False{} h0:
      ({==}, h0)

# no link of the place p can move
def Link(+two: Nat, +p: Nat) -> Data:
  Gc.And({R.Is.loose(So.Lk(two), p) == False{} : Bool}, {Nat.is_eq(Nat.sub(p, So.Lk(two)), 22n) == False{} : Bool})

# the place p is none of the words that can move
def Far(+two: Nat, +p: Nat) -> Data:
  Gc.And(Link(two, p), Gc.And({Nat.is_eq(p, 7n) == False{} : Bool}, Gc.And({Nat.is_eq(p, 8n) == False{} : Bool}, {Nat.is_eq(p, 10n) == False{} : Bool})))

def far.low(+two: Nat, +p: Nat, +a: Link(two, p), +c: {Nat.is_eq(p, 10n) == False{} : Bool}, h: Gc.And({Nat.is_eq(p, 7n) == False{} : Bool}, {Nat.is_eq(p, 8n) == False{} : Bool})) -> Far(two, p):
  match h:
    case Tuple{+b, +d}:
      (a, (b, (d, c)))

def far.cpu(+two: Nat, +p: Nat, +a: Link(two, p), h: Gc.And({Nat.is_eq(p, 7n) || Nat.is_eq(p, 8n) == False{} : Bool}, {Nat.is_eq(p, 10n) == False{} : Bool})) -> Far(two, p):
  match h:
    case Tuple{+b, +c}:
      far.low(two, p, a, c, or.no(Nat.is_eq(p, 7n), Nat.is_eq(p, 8n), b))

def far.of(+two: Nat, +p: Nat, h: Gc.And({W.Is.link(Nat.sub(p, So.Lk(two))) == False{} : Bool}, {W.Is.cpu(p) == False{} : Bool})) -> Far(two, p):
  match h:
    case Tuple{+a, +b}:
      far.cpu(two, p, (a, K.p2.snd({Nat.is_eq(Nat.sub(p, So.Lk(two)), 103n) == False{} : Bool}, {Nat.is_eq(Nat.sub(p, So.Lk(two)), 22n) == False{} : Bool}, or.no(Nat.is_eq(Nat.sub(p, So.Lk(two)), 103n), Nat.is_eq(Nat.sub(p, So.Lk(two)), 22n), a))), or.no(Nat.is_eq(p, 7n) || Nat.is_eq(p, 8n), Nat.is_eq(p, 10n), b))

def eq.refl(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      eq.refl(p)

def away(z: Bool, +q: Nat, +p: Nat, +fq: Fn.Fits(q), +fp: Fn.Fits(p), +nl: {Nat.is_eq(p, q) == False{} : Bool}, +e: {U32.is_eq(Gr.U(q), Gr.U(p)) == z : Bool}) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      +i = {Equal.trans(Nat, q, U32.to_nat(Gr.U(q)), p, Equal.sym(Nat, U32.to_nat(Gr.U(q)), q, Pc.to.u(q, fq)), Equal.trans(Nat, U32.to_nat(Gr.U(q)), U32.to_nat(Gr.U(p)), p, Equal.cong(U32, Nat, x => U32.to_nat(x), Gr.U(q), Gr.U(p), No.eq.of(Gr.U(q), Gr.U(p), e)), Pc.to.u(p, fp))) : {q == p : Nat}}
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_eq(p, p), False{}, Equal.sym(Bool, Nat.is_eq(p, p), True{}, eq.refl(p)), (%i : {Nat.is_eq(p, _) == False{} : Bool}; nl)))

def idle(+two: Nat, +vs: So.Vs(), +v: Mm.Buffers, +p: Nat, +a: {U32.is_eq(U32.add(Ko.Rel(two), 103), Gr.U(p)) == False{} : Bool}, +a2: {U32.is_eq(U32.add(Ko.Rel(two), 22), Gr.U(p)) == False{} : Bool}, +c7: {U32.is_eq(7, Gr.U(p)) == False{} : Bool}, +c8: {U32.is_eq(8, Gr.U(p)) == False{} : Bool}, +c10: {U32.is_eq(10, Gr.U(p)) == False{} : Bool}, h: Stands(two, vs, v)) -> Rs.Idle(So.Puts(two, vs, v), v, 0, Gr.U(p)):
  match h:
    case Tuple{Tuple{+a1, Tuple{+a3, Tuple{+a4, +a5}}}, Tuple{+b2, +b5}}:
      (Inl{a}, (Inr{a1}, (Inl{a2}, (Inr{a3}, (Inr{a4}, (Inr{a5}, (Inl{c10}, (Inr{b2}, (Inl{c8}, (Inl{c7}, (Inr{b5}, Unit{})))))))))))

def apart.if(z: Bool, +two: Nat, +p: Nat, +q: Nat, +n: {Nat.is_eq(Nat.sub(p, So.Lk(two)), q) == False{} : Bool}, +e: {Nat.is_eq(p, Nat.add(So.Lk(two), q)) == z : Bool}) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      +i = {K.eq.nat(p, Nat.add(So.Lk(two), q), e) : {p == Nat.add(So.Lk(two), q) : Nat}}
      +m = {(%i : {Nat.is_eq(Nat.sub(_, So.Lk(two)), q) == False{} : Bool}; n) : {Nat.is_eq(Nat.sub(Nat.add(So.Lk(two), q), So.Lk(two)), q) == False{} : Bool}}
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_eq(q, q), False{}, Equal.sym(Bool, Nat.is_eq(q, q), True{}, eq.refl(q)), (%K.sub.add(So.Lk(two), q) : {Nat.is_eq(_, q) == False{} : Bool}; m)))

def apart(+two: Nat, +p: Nat, +q: Nat, +n: {Nat.is_eq(Nat.sub(p, So.Lk(two)), q) == False{} : Bool}) -> {Nat.is_eq(p, Nat.add(So.Lk(two), q)) == False{} : Bool}:
  apart.if(Nat.is_eq(p, Nat.add(So.Lk(two), q)), two, p, q, n, {==})

def at(+two: Nat, +vs: So.Vs(), +v: Mm.Buffers, +s: So.Sized(two, v), +h: Stands(two, vs, v), +p: Nat, +hp: Gc.Le(p, Ko.Size(two)), n: Far(two, p)) -> Q.Same.at(So.Out(two, vs, v), v, p):
  match n:
    case Tuple{Tuple{+nl, +n2}, Tuple{+n7, Tuple{+n8, +n10}}}:
      +fp = Rs.sizes(two, p, So.fits(two, v, s), hp)
      Rs.kept(So.Puts(two, vs, v), v, 0, Gr.U(p), So.there(two, vs, v, s), idle(two, vs, v, p, (%Gr.nat(So.Lk(two), 103n) : {U32.is_eq(_, Gr.U(p)) == False{} : Bool}; Rs.away(U32.is_eq(Gr.U(Nat.add(So.Lk(two), 103n)), Gr.U(p)), two, p, So.fits(two, v, s), hp, nl, {==})),
        (%Gr.nat(So.Lk(two), 22n) : {U32.is_eq(_, Gr.U(p)) == False{} : Bool}; away(U32.is_eq(Gr.U(Nat.add(So.Lk(two), 22n)), Gr.U(p)), Nat.add(So.Lk(two), 22n), p, Rs.sizes(two, Nat.add(So.Lk(two), 22n), So.fits(two, v, s), (%K.add.comm(22n, So.Lk(two)) : Gc.Le(_, Ko.Size(two)); K.le.trans(Nat.add(22n, So.Lk(two)), Nat.add(128n, So.Lk(two)), Ko.Size(two), K.le.right(106n, Nat.add(22n, So.Lk(two))), K.le.refl(Nat.add(128n, So.Lk(two)))))), fp, apart(two, p, 22n, n2), {==})),
        away(U32.is_eq(7, Gr.U(p)), 7n, p, {==}, fp, n7, {==}), away(U32.is_eq(8, Gr.U(p)), 8n, p, {==}, fp, n8, {==}), away(U32.is_eq(10, Gr.U(p)), 10n, p, {==}, fp, n10, {==}), h))

def word(z: Bool, +two: Nat, +vs: So.Vs(), +v: Mm.Buffers, +s: So.Sized(two, v), +h: Stands(two, vs, v), +p: Nat, +hp: Gc.Le(p, Ko.Size(two)), +e: {W.Is.loose(So.Lk(two), p) == z : Bool}) -> W.One.sim(So.Lk(two), v, So.Out(two, vs, v), p):
  match z:
    case True{}:
      Inl{e}
    case False{}:
      Inr{at(two, vs, v, s, h, p, hp, far.of(two, p, or.no(W.Is.link(Nat.sub(p, So.Lk(two))), W.Is.cpu(p), e)))}

def words(n: Nat, +two: Nat, +vs: So.Vs(), +v: Mm.Buffers, +s: So.Sized(two, v), +h: Stands(two, vs, v), +hn: Gc.Le(n, Ko.Size(two))) -> W.Words(n, So.Lk(two), v, So.Out(two, vs, v)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +hp = {K.le.trans(p, 1n+p, Ko.Size(two), K.le.succ(p, p, K.le.refl(p)), hn) : Gc.Le(p, Ko.Size(two))}
      (word(W.Is.loose(So.Lk(two), p), two, vs, v, s, h, p, hp, {==}), words(p, two, vs, v, s, h, hp))

def sim(+two: Nat, +vs: So.Vs(), +v: Mm.Buffers, +s: So.Sized(two, v), +h: Stands(two, vs, v)) -> W.Sim(two, v, So.Out(two, vs, v)):
  (words(Ko.Size(two), two, vs, v, s, h, K.le.refl(Ko.Size(two))), Rs.shared(two, v, So.Out(two, vs, v), Ns.sees(two, vs, v, s)))

def stands(+two: Nat, +zs: Xs(), +v: Mm.Buffers, +e: {So.Asks(zs) == False{} : Bool}, h: Vals(two, zs, v)) -> Stands(two, zs, v):
  match h:
    case Tuple{Tuple{+a, +b}, +c}:
      (((%Equal.sym(U32, So.Fc.on(two, zs, v), T.D(zs, G.Fc()), Ns.over.no(two, zs, v, Sv.over(two, zs, v, e))) : S.Link.is(v, two, 44, _); a), b), c)

def moved.on(+two: Nat, +l: Nat, +zs: Xs(), +u: Mm.Buffers, +bs: Mm.Buffers, +y: Me.St, +v: Mm.Buffers, +vu: S.View.of(u, l, two, v), +se: V.Sees(zs, v, bs, Ko.Start(l, two), Ko.Size(two)), +sz: So.Sized(two, v), +s0: S.Control.is(v, 0, 0), +hv: Vals(two, zs, v), h: Sv.Rests(two, l, zs),
  +e: {La.Does(La.Save.code(), Gr.U(l), Me.St{zs, bs}) == Some{y} : Maybe<&2, Me.St>}) -> Mw.Moved(two, l, u, C.St.bs(y)):
  match h:
    case Tuple{+r, Tuple{+fr, Tuple{+ba, +no}}}:
      (v, (So.Out(two, zs, v), ((vu, So.found(two, Gr.U(l), zs, v, bs, Ko.Start(l, two), 0, y, ((r, sz), (fr, (s0, {==}))), se, e)), sim(two, zs, v, sz, stands(two, zs, v, no, hv)))))

# LEMMA
def moved(+two: Nat, +l: Nat, +zs: Xs(), +u: Mm.Buffers, +bs: Mm.Buffers, +y: Me.St, +v: Mm.Buffers, +f: {Nm.fits(Nu.n30(), Ko.Size(two)) == True{} : Bool}, +tw: Sv.Twin(u, bs), +vu: S.View.of(u, l, two, v), +s0: S.Control.is(v, 0, 0), +hv: Vals(two, zs, v), +h: Sv.Rests(two, l, zs),
  +e: {La.Does(La.Save.code(), Gr.U(l), Me.St{zs, bs}) == Some{y} : Maybe<&2, Me.St>}) -> Mw.Moved(two, l, u, C.St.bs(y)):
  moved.on(two, l, zs, u, bs, y, v, vu, Sv.sees(two, l, zs, bs, v, f, Sv.based(two, l, zs, h), Sv.view(l, two, u, bs, v, tw, vu)), Sv.sized(two, l, u, v, f, vu), s0, hv, h, e)
