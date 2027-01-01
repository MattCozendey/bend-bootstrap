# Settles.law: a lane that fails behind a collection
# ==================================================
#
# The instruction is the goto behind a collection. The first lane does not fail there (LEMMA first of ./lanes_settle_writes.bend). A helper fails there when a cell that it lent died: it wrote two links and the two words of its watched frames (LEMMA wrote), and gives its offer back as in Quits.law (LEMMA gives of ./lanes_quits_law.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Nn
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/lens.bend as Ln2
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/names.bend as Na
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_atop.bend as At
import ./lanes_bridge.bend as Br
import ./lanes_end_facts.bend as Ef
import ./lanes_end_from.bend as En
import ./lanes_end_lanes.bend as Enl
import ./lanes_end_law.bend as El
import ./lanes_end_other.bend as Ot
import ./lanes_end_run.bend as Ru
import ./lanes_end_there.bend as Et
import ./lanes_fail_writes.bend as Fw
import ./lanes_failed.bend as Fd
import ./lanes_fails_law.bend as Fa
import ./lanes_end_join.bend as J
import ./lanes_lane.bend as L
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_own_law.bend as Ol
import ./lanes_own_zones.bend as Oz
import ./lanes_place_lane.bend as Pla
import ./lanes_quits_busy.bend as Qy
import ./lanes_quits_done.bend as Qd
import ./lanes_quits_law.bend as Ql
import ./lanes_quits_pair.bend as Qpr
import ./lanes_quits_saves.bend as Qs
import ./lanes_quits_vars.bend as Qv
import ./lanes_quits_wide.bend as Wi
import ./lanes_quits_zero.bend as Q0
import ./lanes_rest.bend as Re
import ./lanes_room.bend as Ro2
import ./lanes_saved.bend as Sa
import ./lanes_settle_writes.bend as Se
import ./lanes_state.bend as S
import ./lanes_steps.bend as St
import ./lanes_turn_fails.bend as Tf
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss

def Vs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# what the law Quits asks for
def Got(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers) -> Data:
  Hp.Ex(Wi.Ps(), ps => Gc.And(Qd.Turned(ps, vs, bs, ys, ds), Gc.And(Qpr.Pr(l, ps, two, bs), Fa.Lent(vs))))

def Failed(+ys: Vs()) -> Data:
  Hp.Ex(U32, f => Gc.And(S.Vars.has(ys, G.Fail(), f), {U32.is_eq(f, 0) == False{} : Bool}))

# the variables that rest between two turns
def Rest(+vs: Vs()) -> Data:
  Gc.And(Le.Room(vs), Gc.And(S.Vars.has(vs, G.Fail(), 0), Gc.And(S.Vars.has(vs, G.Goes(), 0), S.Vars.has(vs, G.Again(), 0))))

# the head of the turn and the instruction
def Ran(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers) -> Data:
  Gc.And({Me.Code.run(Fw.Head(), n, 0, 0, vs, bs) == Some{Me.St{us, u}} : End()}, Gc.And(Se.At(us), {Me.Code.run(G.Group.slice(Gt.Group.sw()), n, 0, 0, us, u) == Some{Me.St{ys, ds}} : End()}))

# The places
# ----------

def Full(+l: Nat, +two: Nat) -> U32:
  Se.Link(Ln.Start(l, two), Fd.Rl(two), G.At.full())

def Count(+l: Nat, +two: Nat) -> U32:
  Se.Link(Ln.Start(l, two), Fd.Rl(two), G.At.count())

def reg.before(+l: Nat, +two: Nat, +k: Nat, +j: U32, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +e: {U32.to_nat(j) == Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), k)) : Nat}) -> Gc.Le(1n+U32.to_nat(U32.add(Ln.Start(l, two), G.Reg.base())), U32.to_nat(j)):
  +a = Nat.mul(l, Sl.Slice.size(two))
  %Equal.sym(Nat, U32.to_nat(j), Nat.add(a, Nat.add(Sl.Slice.links(two), k)), e) : Gc.Le(1n+U32.to_nat(U32.add(Ln.Start(l, two), G.Reg.base())), _)
  %Equal.sym(Nat, U32.to_nat(U32.add(Ln.Start(l, two), G.Reg.base())), Nat.add(a, 54n), Oz.place(l, two, 54n, hl, {==}, ro)) : Gc.Le(1n+_, Nat.add(a, Nat.add(Sl.Slice.links(two), k)))
  %K.add.succ(a, 54n) : Gc.Le(_, Nat.add(a, Nat.add(Sl.Slice.links(two), k)))
  K.le.mono(a, 55n, Nat.add(Sl.Slice.links(two), k), {==})

def two.ne(+l: Nat, +two: Nat, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two)) -> No(U32.is_eq(Count(l, two), Full(l, two))):
  +a = Nat.mul(l, Sl.Slice.size(two))
  +x = {Nat.add(a, Nat.add(Sl.Slice.links(two), 87n)) : Nat}
  +y = {Nat.add(a, Nat.add(Sl.Slice.links(two), 88n)) : Nat}
  Q.eq.sym(Full(l, two), Count(l, two), False{},
    (%Equal.sym(Bool, U32.is_eq(Full(l, two), Count(l, two)), Nat.is_eq(U32.to_nat(Full(l, two)), U32.to_nat(Count(l, two))), Nn.eq.to(Full(l, two), Count(l, two))) : No(_);
      %Equal.sym(Nat, U32.to_nat(Full(l, two)), x, Q0.full.at(l, two, hl, ro)) : No(Nat.is_eq(_, U32.to_nat(Count(l, two))));
      %Equal.sym(Nat, U32.to_nat(Count(l, two)), y, Q0.count.at(l, two, hl, ro)) : No(Nat.is_eq(x, _));
      K.lt.ne(x, y, K.le.lt(x, y, (%K.add.succ(a, Nat.add(Sl.Slice.links(two), 87n)) : Gc.Le(_, y); K.le.mono(a, 1n+Nat.add(Sl.Slice.links(two), 87n), Nat.add(Sl.Slice.links(two), 88n), (%K.add.succ(Sl.Slice.links(two), 87n) : Gc.Le(_, Nat.add(Sl.Slice.links(two), 88n)); K.le.refl(Nat.add(Sl.Slice.links(two), 88n)))))))))

# A helper
# --------

def amb(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +r: U32, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +hb: S.Vars.has(vs, G.Base(), Ln.Start(l, two)), +hr: S.Vars.has(vs, G.Rel(), Fd.Rl(two)), +er: {Me.Read(bs, 0, U32.add(Ln.Start(l, two), G.Reg.base())) == Some{r} : Maybe<&2, U32>}) -> Se.Amb.right(Se.Amb{vs, bs, Ln.Start(l, two), Fd.Rl(two), r}):
  ((hr, hb), (er, (Wi.before(Ln.Start(l, two), Fd.Rl(two), Qpr.Of.reg(r), U32.add(Ln.Start(l, two), G.Reg.base()), reg.before(l, two, 87n, Full(l, two), hl, ro, Q0.full.at(l, two, hl, ro)), reg.before(l, two, 88n, Count(l, two), hl, ro, Q0.count.at(l, two, hl, ro))), two.ne(l, two, hl, ro))))

def turned(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +r: U32, +hb: S.Vars.has(vs, G.Base(), Ln.Start(l, two)), +hr: S.Vars.has(vs, G.Rel(), Fd.Rl(two)), +f: Failed(ys), h: Se.Fine(Se.Amb{vs, bs, Ln.Start(l, two), Fd.Rl(two), r}, Me.St{ys, ds})) -> Qd.Turned(Qpr.Of.reg(r), vs, bs, ys, ds):
  match h:
    case Inl{z}:
      Empty.absurd(Qd.Turned(Qpr.Of.reg(r), vs, bs, ys, ds), Fa.no.fail(Me.St{ys, ds}, f, z))
    case Inr{Tuple{a, Tuple{b, Tuple{c, Tuple{+d, +e}}}}}:
      +eb = {At.held.is(vs, G.Base(), Ln.Start(l, two), hb) : {St.D(vs, G.Base()) == Ln.Start(l, two) : U32}}
      +el = {At.held.is(vs, G.Rel(), Fd.Rl(two), hr) : {St.D(vs, G.Rel()) == Fd.Rl(two) : U32}}
      (a, (b, (c, (
        (%Equal.sym(U32, St.D(vs, G.Base()), Ln.Start(l, two), eb) : Sa.From(Wi.Words(_, St.D(vs, G.Rel()), Qpr.Of.reg(r)), bs, ds); %Equal.sym(U32, St.D(vs, G.Rel()), Fd.Rl(two), el) : Sa.From(Wi.Words(Ln.Start(l, two), _, Qpr.Of.reg(r)), bs, ds); d),
        (%Equal.sym(U32, St.D(vs, G.Base()), Ln.Start(l, two), eb) : Fw.Bits(Fw.Spot(_, St.D(vs, G.Rel())), bs, ds); %Equal.sym(U32, St.D(vs, G.Rel()), Fd.Rl(two), el) : Fw.Bits(Fw.Spot(Ln.Start(l, two), _), bs, ds); e)))))

def there(+vs: Vs(), +i: U32, +rm: Le.Room(vs), +g: Le.Yes(Le.Ok(i))) -> Fw.There(vs, i):
  Le.there(vs, i, rm, g)

def helper(+i: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +hl: Gc.Le(2n+i, 64n), +ro: Re.Room(two), +re: Rest(vs), +f: Failed(ys), rn: Ran(Gr.U(1n+i), vs, bs, us, u, ys, ds), va: El.Vars(1n+i, two, b, w, vs, bs), x: Hp.Ex(U32, x => {Me.Read(bs, 0, U32.add(Ln.Start(1n+i, two), G.Reg.base())) == Some{x} : Maybe<&2, U32>})) ->
  Got(1n+i, two, vs, bs, ys, ds):
  match re rn va x:
    case Tuple{+rm, Tuple{+h1, Tuple{+h2, +h3}}} Tuple{+e, Tuple{+c, +t}} Tuple{_, Tuple{_, Tuple{+fx, Tuple{+wo, _}}}} Tuple{+r, +er}:
      +n = {Gr.U(1n+i) : U32}
      +hm = {K.p2.fst(Ef.Has(vs, G.Me(), n), Gc.And(Ef.Has(vs, G.Base(), Ln.Start(1n+i, two)), Gc.And(Ef.Has(vs, Ma.Two(), Gr.U(two)), Gc.And(Ef.Has(vs, G.Rel(), Ar.Real(Ar.Wrd{1n, 0}, Ln.Areas(Ln.Halves(two)))), Gc.And(Ef.Has(vs, G.On(), 1), Gc.And(Ef.Has(vs, G.Bank(), Me.Bit(b)), Ef.Has(vs, G.Vars(), Gr.U(w))))))), fx) : S.Vars.has(vs, G.Me(), n)}
      +ne = {Ot.nonzero(i, Enl.number(i, hl)) : No(U32.is_eq(n, 0))}
      +hb = {Qv.based(1n+i, two, b, w, vs, fx) : S.Vars.has(vs, G.Base(), Ln.Start(1n+i, two))}
      +hr = {Qv.reled(1n+i, two, b, w, vs, fx) : S.Vars.has(vs, G.Rel(), Fd.Rl(two))}
      +q1 = {Na.first(G.Mode(), G.K(G.Mode.none()), Pla.W1(), n, vs, bs, {==}, Le.there(vs, G.Mode(), rm, {==}), wo) : Na.First(G.Mode(), G.K(G.Mode.none()), Pla.W1(), n, vs, bs)}
      +q2 = {Na.first(G.Aside(), G.K(0), Pla.W2(), n, vs, bs, {==}, Le.there(vs, G.Aside(), rm, {==}), Ef.any(G.Mode(), G.K(G.Mode.none()), Pla.W1(), n, vs, bs, q1)) : Na.First(G.Aside(), G.K(0), Pla.W2(), n, vs, bs)}
      +rs = {((h1, (h3, (h2, (there(vs, G.Taken(), rm, {==}), (there(vs, Ma.Many.var(), rm, {==}), (there(vs, Ma.Code(), rm, {==}), (there(vs, Ma.XHi(), rm, {==}), Pla.set.is(vs, G.Mode(), G.Mode.none(), Pla.W1(), n, bs, q1)))))))), ((n, (hm, ne)), Ru.val(vs, G.Fc(), rm, {==}))) : Se.Rests(vs)}
      (Qpr.Of.reg(r), (turned(1n+i, two, vs, bs, ys, ds, r, hb, hr, f, Se.wrote(vs, bs, Ln.Start(1n+i, two), Fd.Rl(two), r, n, us, u, Me.St{ys, ds}, amb(1n+i, two, vs, bs, r, hl, ro, hb, hr, er), rs, e, c, t)),
        (Inr{({==}, (r, (er, {==})))}, (n, (0, (hm, (Pla.set.is(vs, G.Aside(), 0, Pla.W2(), n, bs, q2), Pla.or.some(n, ne))))))))

# The first lane
# --------------

def first(+two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +re: Rest(vs), +f: Failed(ys), rn: Ran(0, vs, bs, us, u, ys, ds), va: El.Vars(0n, two, b, w, vs, bs), x: Hp.Ex(U32, x => {Me.Read(bs, 0, U32.add(Ln.Start(0n, two), G.Reg.base())) == Some{x} : Maybe<&2, U32>}), +ro: Re.Room(two)) -> Empty:
  match re rn va x:
    case Tuple{+rm, Tuple{+h1, Tuple{+h2, +h3}}} Tuple{+e, Tuple{+c, +t}} Tuple{_, Tuple{_, Tuple{Tuple{+hm, +fr}, _}}} Tuple{+r, +er}:
      +fx = {(hm, fr) : Ef.Fix(0n, two, b, w, vs)}
      +hb = {Qv.based(0n, two, b, w, vs, fx) : S.Vars.has(vs, G.Base(), Ln.Start(0n, two))}
      +hr = {Qv.reled(0n, two, b, w, vs, fx) : S.Vars.has(vs, G.Rel(), Fd.Rl(two))}
      Fa.no.fail(Me.St{ys, ds}, f, Se.first(Se.Amb{vs, bs, Ln.Start(0n, two), Fd.Rl(two), r}, vs, bs, 0, us, u, Me.St{ys, ds}, amb(0n, two, vs, bs, r, {==}, ro, hb, hr, er),
        (h1, (h3, (h2, (there(vs, G.Taken(), rm, {==}), (there(vs, Ma.Many.var(), rm, {==}), (there(vs, Ma.Code(), rm, {==}), (there(vs, Ma.XHi(), rm, {==}), hm))))))), e, c, t))

# Each lane
# ---------

def lanes(l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +re: Rest(vs), +f: Failed(ys), rn: Ran(Gr.U(l), vs, bs, us, u, ys, ds), va: Gc.And(Ln2.Enough(vs), El.Vars(l, two, b, w, vs, bs))) -> Got(l, two, vs, bs, ys, ds):
  match l hl rn va:
    case 0n _ rn0 Tuple{_, Tuple{+a, Tuple{+g0, +c}}}:
      Empty.absurd(Got(0n, two, vs, bs, ys, ds), first(two, b, w, vs, bs, us, u, ys, ds, re, f, rn0, (a, (g0, c)), Et.there(0n, two, bs, 54n, {==}, {==}, g0), ro))
    case 1n+(+i) +hl1 rn1 Tuple{_, Tuple{+a, Tuple{+g0, +c}}}:
      helper(i, two, b, w, vs, bs, us, u, ys, ds, hl1, ro, re, f, rn1, (a, (g0, c)), Et.there(1n+i, two, bs, 54n, hl1, {==}, g0))

# The turn
# --------

# the state behind the head is the one that the law speaks of
def same.ran(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +m: Me.St, +y: Me.St, +e: {Me.Code.run(Fw.Head(), n, 0, 0, vs, bs) == Some{m} : End()}, h: Fw.Parts(Fw.Head(), G.Group.slice(Gt.Group.sw()), n, vs, bs, y)) -> {Me.Code.run(G.Group.slice(Gt.Group.sw()), n, 0, 0, C.St.vs(m), C.St.bs(m)) == Some{y} : End()}:
  match h:
    case Tuple{+k, Tuple{+a, +b}}:
      %K.some.inj(Me.St, k, m, Equal.trans(End(), Some{k}, Me.Code.run(Fw.Head(), n, 0, 0, vs, bs), Some{m}, Equal.sym(End(), Me.Code.run(Fw.Head(), n, 0, 0, vs, bs), Some{k}, a), e)) : {Me.Code.run(G.Group.slice(Gt.Group.sw()), n, 0, 0, C.St.vs(_), C.St.bs(_)) == Some{y} : End()}
      b

def run.of(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +m: Me.St, +y: Me.St, +st: S.Vars.has(vs, G.Stage(), 0), +r: {L.Run(Pa.Pass(), n, Me.St{vs, bs}) == Some{y} : End()}, +e: {Me.Code.run(Fw.Head(), n, 0, 0, vs, bs) == Some{m} : End()}) -> {Me.Code.run(G.Group.slice(Gt.Group.sw()), n, 0, 0, C.St.vs(m), C.St.bs(m)) == Some{y} : End()}:
  +o = Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, bs)
  +run = {Equal.trans(End(), o, Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), Some{y}, Equal.sym(End(), Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), o, Tf.turn(n, vs, bs, st)), r) : {Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, bs) == Some{y} : End()}}
  same.ran(n, vs, bs, m, y, e, Fw.parts(Fw.Head(), G.Group.slice(Gt.Group.sw()), n, vs, bs, y, Fw.line(), (%Fw.split() : {Me.Code.run(_, n, 0, 0, vs, bs) == Some{y} : End()}; run)))

def turn(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +a: S.All, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +us: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +le: Gc.Le(1n+l, w), +ft: M.Fits(d, N.Prog.two(g), w, yb), +rn: Qy.Run(l, vs, bs, yv, yb), +kn: Ol.Kept(l, N.Prog.two(g), r, w, d, vs, bs), +op: L.Open.far(Some{i}, N.Turn{g, q, s, r, e, w}, l, w0, a, yb),
  +re: Rest(vs), +f: Failed(ys), +rd: Ran(Gr.U(l), vs, bs, us, u, ys, ds)) -> Got(l, N.Prog.two(g), vs, bs, ys, ds):
  +two = {N.Prog.two(g) : Nat}
  +hw = {Ol.width.few(g, q, s, r, e, w, yb, Ol.width.low(Some{i}, N.Turn{g, q, s, r, e, w}, l, w0, a, yb, op)) : Gc.Le(w, 64n)}
  +hl = {K.le.trans(1n+l, w, 64n, le, hw) : Gc.Le(1n+l, 64n)}
  +hr = {El.bank.low(yb, two, r, l, w, J.banks.open(Some{i}, g, q, s, r, e, w, l, w0, a, yb, op)) : {U32.is_lt(r, 2) == True{} : Bool}}
  +kb = {(%Equal.sym(U32, Me.Bit(U32.is_eq(r, 1)), r, Br.bit.of(r, hr)) : Ol.Kept(l, two, _, w, d, vs, bs); kn) : Ol.Kept(l, two, Me.Bit(U32.is_eq(r, 1)), w, d, vs, bs)}
  lanes(l, two, Bool.not(U32.is_eq(r, 1)), w, vs, bs, us, u, ys, ds, hl, Qs.room(d, two, w, yb, ft), re, f, rd, El.vars.of(d, l, two, U32.is_eq(r, 1), w, vs, bs, yv, yb, hl, rn, ft, kb))

# the facts of the lane that the turn asks for
def rest.of(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, k: L.Knows(h, Me.St{vs, bs})) -> Gc.And(Ql.Kn(h, vs, bs), Rest(vs)):
  match k:
    case Tuple{+a, Tuple{b, Tuple{_, Tuple{+f, Tuple{g, Tuple{ag, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{so, _}}}}}}}}}}}:
      ((a, (b, (f, so))), (St.room(vs, Tf.room.known(h, Me.St{vs, bs}, a)), (f, (g, ag))))

def kept.of(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, k: Ql.Kn(h, vs, bs)) -> Gc.And(L.Known(h, Me.St{vs, bs}), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), Me.St{vs, bs})):
  match k:
    case Tuple{a, Tuple{b, _}}:
      (a, b)

def finish(room: Ro2.Room.law(), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), wk: L.Works(h, Me.St{vs, bs}), +f: Fa.Fails(h, Me.St{vs, bs}, Me.St{ys, ds}), g: Got(L.Here.l(h), L.Here.two(h), vs, bs, ys, ds)) -> L.Saved(True{}, h, Me.St{ys, ds}):
  match g:
    case Tuple{+ps, Tuple{+t, Tuple{+p, +lt}}}:
      Ql.gives(room, ps, h, Me.St{vs, bs}, le, wk, Me.St{ys, ds}, f, t, p, lt)

def settles(room: Ro2.Room.law(), h: L.Here, x: Me.St, +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), wk: L.Works(h, x), y: Me.St, f: Fa.Fails(h, x, y), m: Me.St, +e: Fa.Headed(h, x, m), +c: Fa.Collected(C.St.vs(m))) -> L.Saved(True{}, h, y):
  match h x le wk y f m e c:
    case L.Here{N.Turn{+g, +q, +s, +r, +e0, +w}, +d, +l, +w0, +most, +a0, +j, +b0} Me.St{+vs, +bs} +le0 Tuple{Tuple{+st, Tuple{+z1, Tuple{+kn, +z2}}}, Tuple{+z, Tuple{Me.St{+yv, +yb}, Tuple{+sv, Tuple{+a, Tuple{+i, Tuple{mm, Tuple{+op, Tuple{+ft, +re}}}}}}}}} Me.St{+ys, +ds} Tuple{+rn, +fa} Me.St{+us, +u} +e1 +c1:
      +h1 = {L.Here{N.Turn{g, q, s, r, e0, w}, d, l, w0, most, a0, j, b0} : L.Here}
      +ro = {rest.of(h1, vs, bs, kn) : Gc.And(Ql.Kn(h1, vs, bs), Rest(vs))}
      finish(room, h1, vs, bs, ys, ds, le0, ((st, (z1, (kn, z2))), (z, (Me.St{yv, yb}, (sv, (a, (i, (mm, (op, (ft, re))))))))), (rn, fa),
        turn(i, g, q, s, r, e0, w, d, l, w0, a, vs, bs, yv, yb, us, u, ys, ds, le0, ft, sv, kept.of(h1, vs, bs, K.p2.fst(Ql.Kn(h1, vs, bs), Rest(vs), ro)), op, K.p2.snd(Ql.Kn(h1, vs, bs), Rest(vs), ro), fa,
          (e1, (c1, run.of(Gr.U(l), vs, bs, Me.St{us, u}, Me.St{ys, ds}, st, rn, e1)))))

# LAW, from Room.law
def settles.law(room: Ro2.Room.law()) -> Fa.Settles.law():
  +h => +x => r => +le => wk => +y => f => +m => +e => +c => settles(room, h, x, le, wk, y, f, m, e, c)
