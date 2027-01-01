# X2: the host answers, and the program goes on
# =============================================
#
# LAW steps: Steps.law of lanes_x2_ask.bend. The first lane is on its way with the slices (lanes_x2_ask_way.bend), before control has them (lanes_x2_ask_early.bend), or behind a call (lanes_x2_ask_behind.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as Br
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_control_zero.bend as Ze
import ./lanes_solo.bend as So
import ./lanes_x2.bend as X
import ./lanes_x2_ask.bend as Ask
import ./lanes_x2_ask_does.bend as Do
import ./lanes_x2_ask_grows.bend as Gs
import ./lanes_x2_pages.bend as Pg
import ./lanes_x2_word.bend as Wo
import ./lanes_x2_ask_early.bend as E
import ./lanes_x2_ask_way.bend as Wy
import ./lanes_x2_ask_behind.bend as Bd

def MT() -> Data:
  Maybe<&2, X.Told>

# With the slices
# ---------------

def lanes.at(+k: Nat, +z: X.Fixed, +b: Bool, +o: Br.Says, +s: Fl.Step, +xs1: X.Bs(), +u: Mm.Buffers, h: Sigma<Nat, j => Gc.Le(j, k) & (X.Slices(N.Prog.two(X.Fixed.g(z)), u) & X.Ahead.way(True{}, j, X.Fixed.driver(z), o, X.Fixed.g(z), X.Fixed.x(z), s, xs1, u))>) -> Sigma<Nat, j => Gc.Le(j, k) & X.Ahead(True{}, b, j, z, o, s, xs1, u)>:
  (j, (l, w)) = h
  (j, (l, Inl{w}))

def lanes.to(+k: Nat, +z: X.Fixed, +b: Bool, +o: Br.Says, +o1: Br.Says, +s: Fl.Step, +m: Mm.Buffers, +q: X.Asking, +m1: Mm.Buffers, +xs1: X.Bs(), h: Ask.Fits(z, q, o, s, m) & Wy.On(k, z, o1, s, xs1, m1)) -> Ask.Fits(z, q, o, s, m) & E.Next(k, z, b, o1, s, xs1, m1):
  (a, f) = h
  (a, +n => lanes.at(k, z, b, o1, s, xs1, Md.Ready(m1, n), f(n)))

def lanes(+k: Nat, +z: X.Fixed, +b: Bool, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +q: X.Asking, +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +fz: X.Fixed.fine(z), +fi: Pg.Fine(m, X.Fixed.most(z)), +gr: X.Grants(X.Run.free(X.Fixed.run(z)), X.Asking.grows(q, Nil{})), +cq: {Sv.Spirv.control(m, 0) == X.Asking.status(q) : U32}, +e: {X.Served(q, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : MT()}, h: X.Slices(N.Prog.two(X.Fixed.g(z)), m) & X.Ahead.way(False{}, k, X.Fixed.driver(z), o, X.Fixed.g(z), X.Fixed.x(z), s, xs, m)) -> Ask.Fits(z, q, o, s, m) & E.Next(k, z, b, Ask.After(q, o, m, xs), s, xs1, m1):
  (+sl, w) = h
  lanes.to(k, z, b, o, Ask.After(q, o, m, xs), s, m, q, m1, xs1, Wy.way(k, z, o, s, xs, qs, m, q, m1, xs1, qs1, fz, fi, gr, cq, e, sl, w))

# Without them
# ------------

def status(+m: Mm.Buffers, h: Hp.Ex(U32, x => S.Control.is(m, 0, x))) -> S.Control.is(m, 0, Sv.Spirv.control(m, 0)):
  (+x, +r) = h
  %Equal.sym(U32, Sv.Spirv.control(m, 0), x, Bh.control(m, 0, x, r)) : S.Control.is(m, 0, _)
  r

def told(+k: Nat, +z: X.Fixed, +b: Bool, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +q: X.Asking, +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +sv: Gs.Serves(q, m, X.Fixed.most(z), m1), +fi: Pg.First(m), +e: {X.Served(q, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : MT()}, +start: Bool, +x: S.Cpu, +st: E.Stays(start, b, z, x, m),
  h: E.Told(k, start, z, s, o, x, m, xs, qs, q)) -> Ask.Fits(z, q, o, s, m) & E.Next(k, z, b, Ask.After(q, o, m, xs), s, xs1, m1):
  (a, f) = h
  (a, +n => E.next(k, z, b, Ask.After(q, o, m, xs), s, xs1, m, m1, q, start, x, n, fw, sv, fi, st, (%e : E.Out(_, k, start, z, s, Ask.After(q, o, m, xs), x); f)))

def early.step(+p: Nat, +z: X.Fixed, +b: Bool, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +q: X.Asking, +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +fz: X.Fixed.fine(z), +fi: Pg.Fine(m, X.Fixed.most(z)), +gr: X.Grants(X.Run.free(X.Fixed.run(z)), X.Asking.grows(q, Nil{})), +cq: {Sv.Spirv.control(m, 0) == X.Asking.status(q) : U32}, +e: {X.Served(q, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : MT()}, +start: Bool, +keep: Bool, +x: S.Cpu, +c: So.Early.count(m), +ek: {keep == X.Nonzero(Sv.Spirv.control(m, 0)) : Bool},
  h: So.Early(1n+p, start, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, keep, o, xs, x, m), +st: E.Stays(start, b, z, x, m)) -> Ask.Fits(z, q, o, s, m) & E.Next(1n+p, z, b, Ask.After(q, o, m, xs), s, xs1, m1):
  match h:
    case Inl{y}:
      ((_, _), (+r, (+five, (+bl, _)))) = st
      +i = E.in.at(m, 0, {==}, Gs.one(m, X.Fixed.most(z), fi))
      lanes(1n+p, z, b, o, s, xs, qs, m, q, m1, xs1, qs1, fz, fi, gr, cq, e, E.begins(start, 1n+p, z, s, o, xs, x, m, Wo.fits(z, fz), Sv.Spirv.control(m, 0), status(m, E.status(m, i)), r, five, bl, (%ek : So.Begins.if(start, 1n+p, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, _, o, xs, x, m); y)))
    case Inr{y}:
      ((_, _), (_, (+five, _))) = st
      +i = E.in.at(m, 0, {==}, Gs.one(m, X.Fixed.most(z), fi))
      told(1n+p, z, b, o, s, xs, qs, m, q, m1, xs1, qs1, Wo.fits(z, fz), ((Wy.small(z, fz), fi), (xs, (qs, (xs1, (qs1, e))))), Gs.one(m, X.Fixed.most(z), fi), e, start, x, st,
        E.does(q, o, p, start, z, s, keep, x, m, xs, qs, Wo.fits(z, fz), Wy.small(z, fz), i, status(m, E.status(m, i)), c, five, cq, Do.grant(z, q, gr), y))

def early.of(k: Nat, +z: X.Fixed, +b: Bool, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +q: X.Asking, +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +fz: X.Fixed.fine(z), +fi: Pg.Fine(m, X.Fixed.most(z)), +gr: X.Grants(X.Run.free(X.Fixed.run(z)), X.Asking.grows(q, Nil{})), +cq: {Sv.Spirv.control(m, 0) == X.Asking.status(q) : U32}, +e: {X.Served(q, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : MT()}, +start: Bool, +keep: Bool, +x: S.Cpu, +st: E.Stays(start, b, z, x, m), +c: So.Early.count(m), +ek: {keep == X.Nonzero(Sv.Spirv.control(m, 0)) : Bool},
  h: So.Early(k, start, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, keep, o, xs, x, m)) -> Ask.Fits(z, q, o, s, m) & E.Next(k, z, b, Ask.After(q, o, m, xs), s, xs1, m1):
  match k h:
    case 0n no:
      Empty.absurd(Ask.Fits(z, q, o, s, m) & E.Next(0n, z, b, Ask.After(q, o, m, xs), s, xs1, m1), no)
    case 1n++p y:
      early.step(p, z, b, o, s, xs, qs, m, q, m1, xs1, qs1, fz, fi, gr, cq, e, start, keep, x, c, ek, y, st)

# LEMMA
def early(+k: Nat, +z: X.Fixed, +b: Bool, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +q: X.Asking, +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +fz: X.Fixed.fine(z), +fi: Pg.Fine(m, X.Fixed.most(z)), +gr: X.Grants(X.Run.free(X.Fixed.run(z)), X.Asking.grows(q, Nil{})), +cq: {Sv.Spirv.control(m, 0) == X.Asking.status(q) : U32}, +e: {X.Served(q, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : MT()}, +zm: Ze.Zeros(m), h: X.Ahead.early(False{}, b, k, X.Fixed.driver(z), o, X.Fixed.g(z), X.Fixed.x(z), s, xs, m)) -> Ask.Fits(z, q, o, s, m) & E.Next(k, z, b, Ask.After(q, o, m, xs), s, xs1, m1):
  (+x, (+keep, (+start, (((+wb, (+r, +ek)), (+five, (+c, +bl))), y)))) = h
  early.of(k, z, b, o, s, xs, qs, m, q, m1, xs1, qs1, fz, fi, gr, cq, e, start, keep, x, (wb, (r, (five, (bl, zm)))), c, ek, y)

# The three cases
# ---------------

def under(c: Maybe<&2, Nat>, +p: Nat, +j: Nat, +k: Nat, +l: Gc.Le(j, k), h: X.Under(c, p, k)) -> X.Under(c, p, j):
  match c h:
    case Some{+a} +h0:
      K.le.trans(Nat.add(p, j), Nat.add(p, k), a, K.le.mono(p, j, k, l), h0)
    case None{} _:
      Unit{}

def Goal(+z: X.Fixed, +b: Bool, +c: Maybe<&2, Nat>, +p: Nat, +o: Br.Says, +o1: Br.Says, +s: Fl.Step, +m: Mm.Buffers, +q: X.Asking, +m1: Mm.Buffers, +xs1: X.Bs()) -> Type:
  Ask.Fits(z, q, o, s, m) & (@+n: Nat -> X.Middle(True{}, b, c, p, z, o1, s, xs1, Md.Ready(m1, n)))

def ahead.at(+k: Nat, +z: X.Fixed, +b: Bool, +c: Maybe<&2, Nat>, +p: Nat, +o1: Br.Says, +s: Fl.Step, +xs1: X.Bs(), +u: Mm.Buffers, +le: X.Under(c, p, k), h: Sigma<Nat, j => Gc.Le(j, k) & X.Ahead(True{}, b, j, z, o1, s, xs1, u)>) -> X.Middle(True{}, b, c, p, z, o1, s, xs1, u):
  (+j, (+l, w)) = h
  Inl{(j, (under(c, p, j, k, l, le), w))}

def ahead.to(+k: Nat, +z: X.Fixed, +b: Bool, +c: Maybe<&2, Nat>, +p: Nat, +o: Br.Says, +o1: Br.Says, +s: Fl.Step, +m: Mm.Buffers, +q: X.Asking, +m1: Mm.Buffers, +xs1: X.Bs(), +le: X.Under(c, p, k), h: Ask.Fits(z, q, o, s, m) & E.Next(k, z, b, o1, s, xs1, m1)) -> Goal(z, b, c, p, o, o1, s, m, q, m1, xs1):
  (a, f) = h
  (a, +n => ahead.at(k, z, b, c, p, o1, s, xs1, Md.Ready(m1, n), le, f(n)))

def ahead(+k: Nat, +z: X.Fixed, +b: Bool, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +q: X.Asking, +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +fz: X.Fixed.fine(z), +fi: Pg.Fine(m, X.Fixed.most(z)), +gr: X.Grants(X.Run.free(X.Fixed.run(z)), X.Asking.grows(q, Nil{})), +cq: {Sv.Spirv.control(m, 0) == X.Asking.status(q) : U32}, +e: {X.Served(q, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : MT()}, +zm: Ze.Zeros(m), h: X.Ahead(False{}, b, k, z, o, s, xs, m)) -> Ask.Fits(z, q, o, s, m) & E.Next(k, z, b, Ask.After(q, o, m, xs), s, xs1, m1):
  match h:
    case Inl{w}:
      lanes(k, z, b, o, s, xs, qs, m, q, m1, xs1, qs1, fz, fi, gr, cq, e, w)
    case Inr{y}:
      early(k, z, b, o, s, xs, qs, m, q, m1, xs1, qs1, fz, fi, gr, cq, e, zm, y)

def behind(+z: X.Fixed, +b: Bool, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +q: X.Asking, +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +fz: X.Fixed.fine(z), +fi: Pg.Fine(m, X.Fixed.most(z)), +gr: X.Grants(X.Run.free(X.Fixed.run(z)), X.Asking.grows(q, Nil{})), +cq: {Sv.Spirv.control(m, 0) == X.Asking.status(q) : U32}, +e: {X.Served(q, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : MT()}, +c: Maybe<&2, Nat>, +p: Nat, +le: X.Under(c, p, 0n), +eo: {o == Br.Says.has{} : Br.Says}, +h: X.Behind(False{}, b, X.Fixed.g(z), X.Fixed.x(z), s, m)) -> Goal(z, b, c, p, o, Ask.After(q, o, m, xs), s, m, q, m1, xs1):
  +a = Bd.asked(z, b, s, m, q, fz, cq, h)
  (Bd.fits(z, q, o, s, m, Sv.Spirv.control(m, 3), a),
    +n => Inr{((le, Equal.trans(Br.Says, Ask.After(q, o, m, xs), o, Br.Says.has{}, Bd.after(q, o, m, xs, Sv.Spirv.control(m, 3), a), eo)), Bd.behind(z, b, s, o, m, q, xs, qs, m1, xs1, qs1, n, fz, fi, cq, e, h))})

def steps.of(+z: X.Fixed, +b: Bool, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +q: X.Asking, +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +fz: X.Fixed.fine(z), +fi: Pg.Fine(m, X.Fixed.most(z)), +gr: X.Grants(X.Run.free(X.Fixed.run(z)), X.Asking.grows(q, Nil{})), +cq: {Sv.Spirv.control(m, 0) == X.Asking.status(q) : U32}, +e: {X.Served(q, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : MT()}, +c: Maybe<&2, Nat>, +p: Nat, +zm: Ze.Zeros(m), h: X.Middle(False{}, b, c, p, z, o, s, xs, m)) -> Goal(z, b, c, p, o, Ask.After(q, o, m, xs), s, m, q, m1, xs1):
  match h:
    case Inl{Tuple{+k, Tuple{+le, w}}}:
      ahead.to(k, z, b, c, p, o, Ask.After(q, o, m, xs), s, m, q, m1, xs1, le, ahead(k, z, b, o, s, xs, qs, m, q, m1, xs1, qs1, fz, fi, gr, cq, e, zm, w))
    case Inr{Tuple{Tuple{+le, +eo}, +w}}:
      behind(z, b, o, s, xs, qs, m, q, m1, xs1, qs1, fz, fi, gr, cq, e, c, p, le, eo, w)

# LAW
def steps() -> Ask.Steps.law():
  +z => +b => +c => +p => +o => +s => +xs => +qs => +m => +q => +m1 => +xs1 => +qs1 => +fz => +fi => +zm => +gr => +cq => +e => h => steps.of(z, b, o, s, xs, qs, m, q, m1, xs1, qs1, fz, fi, gr, cq, e, c, p, zm, h)
