# X2: the host answers a program that is on its way
# =================================================
#
# The first lane is before the first call of the turn, and control has the slices of all lanes. LEMMA way: the host gives what the program asked for, and the lane goes on.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../shared/skeletons/proofs/spec.bend as Ss
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as Br
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_first.bend as Fi
import ./lanes_first_rest.bend as Fr
import ./lanes_solo.bend as So
import ./lanes_solo_host.bend as Sh
import ./lanes_solo_state.bend as Sst
import ./lanes_x2.bend as X
import ./lanes_x2_ask.bend as Ask
import ./lanes_x2_ask_does.bend as Do
import ./lanes_x2_ask_grows.bend as Gs
import ./lanes_x2_pages.bend as Pg

def MU() -> Data:
  Maybe<&2, U32>

def MT() -> Data:
  Maybe<&2, X.Told>

# The slices stay
# ---------------

def sliced(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +z: U32, +n: U32, +n2: U32, +s: {W.Size(m, 0) == Some{z} : MU()}, +sz: {W.Size(m, 0) == Some{n} : MU()}, +s2: {W.Size(u, 0) == Some{n2} : MU()}, +g: Gc.Le(U32.to_nat(z), U32.to_nat(n2)),
  l: Gc.Le(Nat.add(Nat.mul(N.Lanes.most(), Sl.Slice.size(two)), N.Lanes.most()), U32.to_nat(n))) -> So.Sliced(two, u):
  (n2, (s2, K.le.trans(Nat.add(Nat.mul(N.Lanes.most(), Sl.Slice.size(two)), N.Lanes.most()), U32.to_nat(z), U32.to_nat(n2),
    (%K.some.inj(U32, n, z, Equal.trans(MU(), Some{n}, W.Size(m, 0), Some{z}, Equal.sym(MU(), W.Size(m, 0), Some{n}, sz), s)) : Gc.Le(Nat.add(Nat.mul(N.Lanes.most(), Sl.Slice.size(two)), N.Lanes.most()), U32.to_nat(_)); l), g)))

def sliced.at(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +z: U32, +n2: U32, +s: {W.Size(m, 0) == Some{z} : MU()}, +s2: {W.Size(u, 0) == Some{n2} : MU()}, +g: Gc.Le(U32.to_nat(z), U32.to_nat(n2)), h: So.Sliced(two, m)) -> So.Sliced(two, u):
  (+n, (+sz, +l)) = h
  sliced(two, m, u, z, n, n2, s, sz, s2, g, l)

def tail(+two: Nat, +q: X.Asking, +m: Mm.Buffers, +most: U32, +m1: Mm.Buffers, +n: Nat, +z: U32, +s: {W.Size(m, 0) == Some{z} : MU()}, +l: Gc.Le(Nat.mul(64n, Sl.Slice.size(two)), U32.to_nat(z)), +h: Gs.Serves(q, m, most, m1)) -> Fr.Tail(two, m, Md.Ready(m1, n)):
  +o = Sl.Slice.links(two)
  +a = Nat.mul(N.Lanes.most(), Sl.Slice.size(two))
  Gs.words(Nat.sub(a, o), q, m, most, m1, n, o, z, s, {==}, (%Equal.sym(Nat, Nat.add(o, Nat.sub(a, o)), a, K.le.sub(o, a, K.le.trans(o, Sl.Slice.size(two), a, A.link.all(two), K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two)))))) : Gc.Le(_, U32.to_nat(z)); l), h)

def longer(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +z: U32, +s: {W.Size(m, 0) == Some{z} : MU()}, +l: Gc.Le(Nat.mul(64n, Sl.Slice.size(two)), U32.to_nat(z)), +f: A.Fits(two), +c: So.Sliced(two, m), +b: Fi.Behind(m, two), +t: Fr.Tail(two, m, u),
  h: Hp.Ex(U32, n => Gc.And({W.Size(u, 0) == Some{n} : MU()}, Gc.Le(U32.to_nat(z), U32.to_nat(n))))) -> X.Slices(two, u):
  (+n2, (+s2, +g)) = h
  (((n2, (s2, (K.le.trans(Nat.mul(64n, Sl.Slice.size(two)), U32.to_nat(z), U32.to_nat(n2), l, g), f))), sliced.at(two, m, u, z, n2, s, s2, g, c)), Sst.blank(two, m, u, t, b))

# LEMMA
def slices(+two: Nat, +q: X.Asking, +m: Mm.Buffers, +most: U32, +m1: Mm.Buffers, +n: Nat, +h: Gs.Serves(q, m, most, m1), sl: X.Slices(two, m)) -> X.Slices(two, Md.Ready(m1, n)):
  (((+z, (+s, (+l, +f))), +c), +b) = sl
  longer(two, m, Md.Ready(m1, n), z, s, l, f, c, b, tail(two, q, m, most, m1, n, z, s, l, h), Gs.longer(m, 5, Md.Ready(m1, n), z, s, Gs.ready(q, m, most, m1, n, 5, {==}, h)))

# The way goes on
# ---------------

def small(+z: X.Fixed, h: X.Fixed.fine(z)) -> S.Yes(U32.is_lt(X.Fixed.most(z), 65536)):
  (_, (l, _)) = h
  l

# what the host did, as Br.Host.does has it
def Done(+k: Nat, +z: X.Fixed, +o: Br.Says, +s: Fl.Step, +m: Mm.Buffers, +xs: X.Bs(), +x: Maybe<&2, Nat>, +n: Nat) -> Type:
  Sh.Done(k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, 0, 0, 1n, n, o, xs, m, x, X.Fixed.most(z))

def done(+k: Nat, +z: X.Fixed, +o: Br.Says, +s: Fl.Step, +m: Mm.Buffers, +xs: X.Bs(), +x: Maybe<&2, Nat>, +hm: S.Yes(U32.is_lt(X.Fixed.most(z), 65536)), +gv: Br.Driver.gives(X.Fixed.driver(z), x), h: X.Ahead.way(False{}, k, X.Fixed.driver(z), o, X.Fixed.g(z), X.Fixed.x(z), s, xs, m)) -> Done(k, z, o, s, m, xs, x, Br.Status(m)):
  (+v, (+y, (((a, b), (((r, calm), t), (((+n, +st), five), (c, d)))), way))) = h
  Sh.by.now(k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, 0, 0, 1n, o, xs, y, v, m, x, X.Fixed.most(z), hm, {==}, gv, (a, (b, (r, t))), c, d, calm, n, st, five, way)

# the state behind the answer
def On(+k: Nat, +z: X.Fixed, +o: Br.Says, +s: Fl.Step, +xs1: X.Bs(), +m1: Mm.Buffers) -> Type:
  @+n: Nat -> Sigma<Nat, j => Gc.Le(j, k) & (X.Slices(N.Prog.two(X.Fixed.g(z)), Md.Ready(m1, n)) & X.Ahead.way(True{}, j, X.Fixed.driver(z), o, X.Fixed.g(z), X.Fixed.x(z), s, xs1, Md.Ready(m1, n)))>

def on(+k: Nat, +z: X.Fixed, +o: Br.Says, +s: Fl.Step, +xs1: X.Bs(), +qs1: X.Bs(), +m: Mm.Buffers, +m1: Mm.Buffers, +q: X.Asking, +sv: Gs.Serves(q, m, X.Fixed.most(z), m1), +sl: X.Slices(N.Prog.two(X.Fixed.g(z)), m), +n: Nat,
  h: Sh.Answer(k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, 0, 0, 1n, Do.Served.as(o, Some{X.Told{m1, xs1, qs1}}))) ->
    Sigma<Nat, j => Gc.Le(j, k) & (X.Slices(N.Prog.two(X.Fixed.g(z)), Md.Ready(m1, n)) & X.Ahead.way(True{}, j, X.Fixed.driver(z), o, X.Fixed.g(z), X.Fixed.x(z), s, xs1, Md.Ready(m1, n)))>:
  (+j, (l, b)) = h
  (j, (l, (slices(N.Prog.two(X.Fixed.g(z)), q, m, X.Fixed.most(z), m1, n, sv, sl), Sh.fresh(j, o, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, 0, 0, 1n, xs1, Br.Served(m1), U32.from_nat(n), b))))

def split(+k: Nat, +z: X.Fixed, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +q: X.Asking, +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +hm: S.Yes(U32.is_lt(X.Fixed.most(z), 65536)), +e: {X.Served(q, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : MT()},
  +sv: Gs.Serves(q, m, X.Fixed.most(z), m1), +sl: X.Slices(N.Prog.two(X.Fixed.g(z)), m), h: Done(k, z, o, s, m, xs, Do.Grant(q), U32.to_nat(X.Asking.status(q)))) -> Ask.Fits(z, q, o, s, m) & On(k, z, Ask.After(q, o, m, xs), s, xs1, m1):
  (a, b) = h
  (a, +n => on(k, z, Ask.After(q, o, m, xs), s, xs1, qs1, m, m1, q, sv, sl, n,
    (%Do.does(q, o, m, xs, qs, X.Fixed.most(z), X.Told{m1, xs1, qs1}, hm, e) : Sh.Answer(k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, 0, 0, 1n, _); b)))

# LEMMA
def way(+k: Nat, +z: X.Fixed, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +q: X.Asking, +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +fz: X.Fixed.fine(z), +fi: Pg.Fine(m, X.Fixed.most(z)), +gr: X.Grants(X.Run.free(X.Fixed.run(z)), X.Asking.grows(q, Nil{})), +cq: {Sv.Spirv.control(m, 0) == X.Asking.status(q) : U32},
  +e: {X.Served(q, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : MT()}, +sl: X.Slices(N.Prog.two(X.Fixed.g(z)), m), h: X.Ahead.way(False{}, k, X.Fixed.driver(z), o, X.Fixed.g(z), X.Fixed.x(z), s, xs, m)) -> Ask.Fits(z, q, o, s, m) & On(k, z, Ask.After(q, o, m, xs), s, xs1, m1):
  +hm = small(z, fz)
  split(k, z, o, s, xs, qs, m, q, m1, xs1, qs1, hm, e, ((hm, fi), (xs, (qs, (xs1, (qs1, e))))), sl, (%cq : Done(k, z, o, s, m, xs, Do.Grant(q), U32.to_nat(_)); done(k, z, o, s, m, xs, Do.Grant(q), hm, Do.grant(z, q, gr), h)))
