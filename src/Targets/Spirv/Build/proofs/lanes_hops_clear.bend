# Where the lane is on a way from function to function
# ====================================================
#
# LEMMA clear gives Want.clear of ./lanes_ways.bend from Hops of ./lanes_hops.bend and Want.alone. Hops must say two things more for it, so the way is Told here until they are in it:
#
#   Still   behind a turn inside a function the lane is in its call, and at no start of one of fns
#   Around  a goto by the word of a frame of no values, with one word or more, is the way back from a collection (Back of ./lanes_now.bend)
#
# Each other turn is a jump to the next function. This is one of Alone.run: it is none of fns, or the collection goes back to it, or it is the aim. The aim stands at the end of the way: no function comes behind it, as each one has fewer steps than the one
# before. So the turns behind the jump to the aim are inside, and the lane is at the start of the aim again at the end; but behind such a turn it is at no start of one of fns. So the aim is none of fns, or the way ends with the jump.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/tagged_hop.bend as Tg
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/more.bend as Mo
import ../../Link/impl.bend as Lk
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ../../../shared/place.bend as Pl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_track.bend as Tr
import ./lanes_turns.bend as Tu
import ./lanes_ways.bend as Wy
import ./lanes_hops.bend as Hs
import ./lanes_hops_goes.bend as Go
import ./lanes_hops_next.bend as Nx
import ./lanes_hops_jump.bend as Hj
import ./lane_twice.bend as Tw
import ./lane_live.bend as Lv

def Fns() -> Data:
  List<&2, Nt.Fn>

# What Hops must say too
# ----------------------

def Still(+n: Lr.Nums, +fns: Fns(), +d1: S.Cpu) -> Data:
  Gc.And({Wy.Enters(n, fns, d1) == False{} : Bool}, N.Above(d1))

def Around(how: Isq.How, us: Bl.Words(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  match how us:
    case Isq.How.goto{Nt.Wd.hdr{0n, _}, _} Con{_, _}:
      Tu.Turn.back(two, d, v, d1, u, 1)
    case _ _:
      Unit

# Hops, with Still
def Told(as: Tr.Acts(), +a: Wk.Aim, +q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +two: Nat, +fns: Fns(), +x: Hs.Spot, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Hs.Over(a, x, q, ev)
    case Con{Tr.Act.host{+w}, rest}:
      Told(rest, a, q ak, ev, two, fns, x, d, w)
    case Con{Tr.Act.bulk{+d1, +u}, rest}:
      Told(rest, a, q ak, ev, two, fns, x, d1, u)
    case Con{Tr.Act.turn{}, +rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Gc.Alt(Gc.And(Gc.And(Hs.Inside(q, ak, two, d, v, d1, u), Still(I.Env.n(ev), fns, d1)), Told(rest, a, q ak, ev, two, fns, x, d1, u)),
        Hp.Ex(Isq.How, how => Hp.Ex(Hs.Spot, y => Hp.Ex(Nt.Ins, c => Gc.And(Gc.And(Hs.Spot.code(x, c, q, ev), Hs.Gone(how, y, ev, Hs.Spot.tags(x, c, q, ev))),
          Gc.And(Gc.And(Hs.Jump(how, q, ak, I.Env.n(I.Env.at(ev, Hs.Spot.f(x))), two, d, v, d1, u), Hs.Spot.begins(y, ev, d1, u)), Told(rest, a, q ak, ev, two, fns, y, d1, u)))))))))

# The steps of the way
# --------------------

def T() -> Tr.Act:
  Tr.Act.turn{}

def Steps(+a: Tr.Act, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(N.Halfs(), gs => Tr.Step(a, two, d, v, d1, u, gs))

def Tracks(+as: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers) -> Data:
  Hp.Ex(N.Halfs(), hs => Tr.Track(as, two, d, v, zb, ub, hs))

def both.step(+q: Ck.Rule, +ak: Mo.Asks, +two: Nat, +us: Tr.Vs(), +m: Mm.Buffers, +ws: Tr.Vs(), +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Hs.Both(q, ak, two, us, m, ws, d, v, d1, u)) -> Steps(T(), two, d, v, d1, u):
  ((f, c), ((_, t), _)) = h
  (N.Turn.half(ws, u), (us, (ws, (f, (t, (c, {==}))))))

def inside.step(+q: Ck.Rule, +ak: Mo.Asks, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Hs.Inside(q, ak, two, d, v, d1, u)) -> Steps(T(), two, d, v, d1, u):
  (+us, (+m, (+ws, (b, _)))) = h
  both.step(q, ak, two, us, m, ws, d, v, d1, u, b)

def jump.step(+how: Isq.How, +q: Ck.Rule, +ak: Mo.Asks, +n: Lr.Nums, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Hs.Jump(how, q, ak, n, two, d, v, d1, u)) -> Steps(T(), two, d, v, d1, u):
  (+us, (+m, (+ws, (b, _)))) = h
  both.step(q, ak, two, us, m, ws, d, v, d1, u, b)

def moved(+rest: Tr.Acts(), +two: Nat, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +js: N.Halfs(), +zb: S.Cpu, +ub: Mm.Buffers, +ks: N.Halfs(), o: Tr.One(d2, w, js, d1, u, gs), t: Tr.Track(rest, two, d2, w, zb, ub, ks)) -> Tracks(rest, two, d1, u, zb, ub):
  (e1, (e2, _)) = o
  %e1 : Tracks(rest, two, _, u, zb, ub)
  %e2 : Tracks(rest, two, d2, _, zb, ub)
  (ks, t)

# the rest of the way begins where the step ends
def on(+a: Tr.Act, +rest: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers, s: Steps(a, two, d, v, d1, u), t: Tracks(Con{a, rest}, two, d, v, zb, ub)) -> Tracks(rest, two, d1, u, zb, ub):
  (+gs, k) = s
  (+hs, (+d2, (+w, (+js, (+ks, (h, (_, r))))))) = t
  moved(rest, two, d1, u, gs, d2, w, js, zb, ub, ks, Tr.step.one(a, two, d, v, d2, w, js, d1, u, gs, h, k), r)

def host.put(+w: Mm.Buffers, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), h: Tr.Step(Tr.Act.host{w}, two, d, v, d2, u, gs)) -> Steps(Tr.Act.host{w}, two, d, v, d, w):
  ((_, (e, _)), p) = h
  (Nil{}, (({==}, ({==}, {==})), (%e : N.Break.puts(v, _, two); p)))

def host.step(+w: Mm.Buffers, +rest: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers, t: Tracks(Con{Tr.Act.host{w}, rest}, two, d, v, zb, ub)) -> Steps(Tr.Act.host{w}, two, d, v, d, w):
  (+hs, (+d2, (+u, (+js, (+ks, (h, _)))))) = t
  host.put(w, two, d, v, d2, u, js, h)

def bulk.put(+d3: S.Cpu, +w: Mm.Buffers, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), h: Tr.Step(Tr.Act.bulk{d3, w}, two, d, v, d2, u, gs)) -> Steps(Tr.Act.bulk{d3, w}, two, d, v, d3, w):
  ((e1, (e2, _)), (+vs, (+ws, (f, (b, c))))) = h
  (Nil{}, (({==}, ({==}, {==})), (vs, (ws, (f, ((%e2 : N.Bulk(two, vs, v, ws, _); b), (%e1 : S.Vars.cpu(ws, _); c)))))))

def bulk.step(+d3: S.Cpu, +w: Mm.Buffers, +rest: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers, t: Tracks(Con{Tr.Act.bulk{d3, w}, rest}, two, d, v, zb, ub)) -> Steps(Tr.Act.bulk{d3, w}, two, d, v, d3, w):
  (+hs, (+d2, (+u, (+js, (+ks, (h, _)))))) = t
  bulk.put(d3, w, two, d, v, d2, u, js, h)

# The way behind the aim
# ----------------------

def self.not(-X: Type, p: Nat, h: {Nat.is_lt(p, p) == True{} : Bool}) -> X:
  match p:
    case 0n:
      K.ff(X, h)
    case 1n+a:
      self.not(X, a, h)

def under(+p: Nat, +nf: Nat, +j: Nat, +a: {Nat.is_le(1n+p, nf) == True{} : Bool}, +b: {Nat.is_le(j, p) == True{} : Bool}) -> {Nat.is_le(j, nf) == True{} : Bool}:
  K.le.trans(j, p, nf, b, K.lt.weak(p, nf, K.le.lt(p, nf, a)))

def Stop.n(g: P.Stop) -> Nat:
  match g:
    case P.Stop{j, _, _, _}:
      j

# LEMMA: no function of the way has fewer steps than its aim
def falls(as: Tr.Acts(), +j: Nat, +f0: Nt.Fn, +u0: Bl.Words(), +s0: Nt.State, +q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +two: Nat, +fns: Fns(), +nf: Nat, +f: Nt.Fn, +us: Bl.Words(), +st: I.St, +oks: List<&2, Bool>, +d: S.Cpu, +v: Mm.Buffers, h: Told(as, Wk.Aim.stop{P.Stop{j, f0, u0, s0}}, q, ak, ev, two, fns, Hs.Spot{nf, f, us, st, oks}, d, v)) -> {Nat.is_le(j, nf) == True{} : Bool}:
  match as h:
    case Nil{} e:
      %Equal.cong(P.Stop, Nat, z => Stop.n(z), P.Stop{nf, f, us, I.St.nt(st, ev, oks)}, P.Stop{j, f0, u0, s0}, e) : {Nat.is_le(_, nf) == True{} : Bool}
      K.le.refl(nf)
    case Con{Tr.Act.host{+w}, +rest} h:
      falls(rest, j, f0, u0, s0, q, ak, ev, two, fns, nf, f, us, st, oks, d, w, h)
    case Con{Tr.Act.bulk{+d1, +u}, +rest} h:
      falls(rest, j, f0, u0, s0, q, ak, ev, two, fns, nf, f, us, st, oks, d1, u, h)
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Inl{Tuple{_, r}}}}:
      falls(rest, j, f0, u0, s0, q, ak, ev, two, fns, nf, f, us, st, oks, d1, u, r)
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Inr{Tuple{+how, Tuple{Hs.Spot{+p, +g, +vs, +t, +ok2}, Tuple{+c, Tuple{Tuple{_, +go}, Tuple{_, r}}}}}}}}:
      under(p, nf, j, Nx.less(how, q, ev, nf, c, us, I.St.nt(st, ev, oks), g, p, vs, t, ok2, go), falls(rest, j, f0, u0, s0, q, ak, ev, two, fns, p, g, vs, t, ok2, d1, u, r))

# so no function comes behind it
def none(-X: Type, +rest: Tr.Acts(), +j: Nat, +f0: Nt.Fn, +u0: Bl.Words(), +s0: Nt.State, +q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +two: Nat, +fns: Fns(), +f: Nt.Fn, +us: Bl.Words(), +s: Nt.State, +how: Isq.How, +p: Nat, +g: Nt.Fn, +vs: Bl.Words(), +t: I.St, +ok2: List<&2, Bool>, +c: Nt.Ins, +d1: S.Cpu, +u: Mm.Buffers,
  +go: Hs.Gone(how, Hs.Spot{p, g, vs, t, ok2}, ev, Tg.run(q, j, c, us, s, I.Env.fs(ev))), +r: Told(rest, Wk.Aim.stop{P.Stop{j, f0, u0, s0}}, q, ak, ev, two, fns, Hs.Spot{p, g, vs, t, ok2}, d1, u)) -> X:
  self.not(X, p, K.lt.le.lt(p, j, p, K.le.lt(p, j, Nx.less(how, q, ev, j, c, us, s, g, p, vs, t, ok2, go)), falls(rest, j, f0, u0, s0, q, ak, ev, two, fns, p, g, vs, t, ok2, d1, u, r)))

def still.at(rest: Tr.Acts(), all: Bool, +n: Lr.Nums, +fns: Fns(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, h: Wy.Clear.turn(n, fns, two, d, v, d1)) -> Wy.Clear.at(T(), rest, all, n, fns, two, d, v, d1):
  match rest all:
    case Nil{} False{}:
      Unit{}
    case Nil{} True{}:
      h
    case Con{_, _} False{}:
      h
    case Con{_, _} True{}:
      h

def still.turn(+n: Lr.Nums, +fns: Fns(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, h: Still(n, fns, d1)) -> Wy.Clear.turn(n, fns, two, d, v, d1):
  (a, b) = h
  (Inl{a}, b)

def con(+a: Tr.Act, +rest: Tr.Acts(), +all: Bool, +n: Lr.Nums, +fns: Fns(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, s: Steps(a, two, d, v, d1, u), c: Wy.Clear.at(a, rest, all, n, fns, two, d, v, d1), r: Wy.Clear(rest, all, n, fns, two, d1, u)) -> Wy.Clear(Con{a, rest}, all, n, fns, two, d, v):
  (gs, s) = s
  (d1, (u, (gs, (s, (c, r)))))

# LEMMA: behind the jump to the aim the way is clear
def inner(as: Tr.Acts(), +all: Bool, +j: Nat, +f0: Nt.Fn, +u0: Bl.Words(), +s0: Nt.State, +q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +two: Nat, +fns: Fns(), +f: Nt.Fn, +us: Bl.Words(), +st: I.St, +oks: List<&2, Bool>, +d: S.Cpu, +v: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers,
  h: Told(as, Wk.Aim.stop{P.Stop{j, f0, u0, s0}}, q, ak, ev, two, fns, Hs.Spot{j, f, us, st, oks}, d, v), +t: Tracks(as, two, d, v, zb, ub)) -> Wy.Clear(as, all, I.Env.n(ev), fns, two, d, v):
  match as h:
    case Nil{} _:
      Unit{}
    case Con{Tr.Act.host{+w}, +rest} h:
      +s = host.step(w, rest, two, d, v, zb, ub, t)
      con(Tr.Act.host{w}, rest, all, I.Env.n(ev), fns, two, d, v, d, w, s, Unit{}, inner(rest, all, j, f0, u0, s0, q, ak, ev, two, fns, f, us, st, oks, d, w, zb, ub, h, on(Tr.Act.host{w}, rest, two, d, v, d, w, zb, ub, s, t)))
    case Con{Tr.Act.bulk{+d1, +u}, +rest} h:
      +s = bulk.step(d1, u, rest, two, d, v, zb, ub, t)
      con(Tr.Act.bulk{d1, u}, rest, all, I.Env.n(ev), fns, two, d, v, d1, u, s, Unit{}, inner(rest, all, j, f0, u0, s0, q, ak, ev, two, fns, f, us, st, oks, d1, u, zb, ub, h, on(Tr.Act.bulk{d1, u}, rest, two, d, v, d1, u, zb, ub, s, t)))
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Inl{Tuple{Tuple{+i, +e}, r}}}}:
      +s = inside.step(q, ak, two, d, v, d1, u, i)
      con(T(), rest, all, I.Env.n(ev), fns, two, d, v, d1, u, s, still.at(rest, all, I.Env.n(ev), fns, two, d, v, d1, still.turn(I.Env.n(ev), fns, two, d, v, d1, e)), inner(rest, all, j, f0, u0, s0, q, ak, ev, two, fns, f, us, st, oks, d1, u, zb, ub, r, on(T(), rest, two, d, v, d1, u, zb, ub, s, t)))
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Inr{Tuple{+how, Tuple{Hs.Spot{+p, +g, +vs, +t2, +ok2}, Tuple{+c, Tuple{Tuple{_, +go}, Tuple{_, +r}}}}}}}}:
      none(Wy.Clear(Con{T(), rest}, all, I.Env.n(ev), fns, two, d, v), rest, j, f0, u0, s0, q, ak, ev, two, fns, f, us, I.St.nt(st, ev, oks), how, p, g, vs, t2, ok2, c, d1, u, go, r)

def track.nil(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers, t: Tracks(Nil{}, two, d, v, zb, ub)) -> {zb == d : S.Cpu}:
  (_, (e, _)) = t
  e

# LEMMA: and its end is at no start of one of fns, when the last act is a turn
def ends(as: Tr.Acts(), +j: Nat, +f0: Nt.Fn, +u0: Bl.Words(), +s0: Nt.State, +q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +two: Nat, +fns: Fns(), +f: Nt.Fn, +us: Bl.Words(), +st: I.St, +oks: List<&2, Bool>, +d: S.Cpu, +v: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers,
  lt: {Tr.Ends.turn(as) == True{} : Bool}, h: Told(as, Wk.Aim.stop{P.Stop{j, f0, u0, s0}}, q, ak, ev, two, fns, Hs.Spot{j, f, us, st, oks}, d, v), +t: Tracks(as, two, d, v, zb, ub)) -> {Wy.Enters(I.Env.n(ev), fns, zb) == False{} : Bool}:
  match as lt h:
    case Nil{} lt _:
      K.ff({Wy.Enters(I.Env.n(ev), fns, zb) == False{} : Bool}, lt)
    case Con{Tr.Act.host{+w}, +rest} lt h:
      ends(rest, j, f0, u0, s0, q, ak, ev, two, fns, f, us, st, oks, d, w, zb, ub, lt, h, on(Tr.Act.host{w}, rest, two, d, v, d, w, zb, ub, host.step(w, rest, two, d, v, zb, ub, t), t))
    case Con{Tr.Act.bulk{+d1, +u}, +rest} lt h:
      ends(rest, j, f0, u0, s0, q, ak, ev, two, fns, f, us, st, oks, d1, u, zb, ub, lt, h, on(Tr.Act.bulk{d1, u}, rest, two, d, v, d1, u, zb, ub, bulk.step(d1, u, rest, two, d, v, zb, ub, t), t))
    case Con{Tr.Act.turn{}, Nil{}} _ Tuple{+d1, Tuple{+u, Inl{Tuple{Tuple{+i, Tuple{+e, _}}, _}}}}:
      %Equal.sym(S.Cpu, zb, d1, track.nil(two, d1, u, zb, ub, on(T(), Nil{}, two, d, v, d1, u, zb, ub, inside.step(q, ak, two, d, v, d1, u, i), t))) : {Wy.Enters(I.Env.n(ev), fns, _) == False{} : Bool}
      e
    case Con{Tr.Act.turn{}, Con{+b, +rest}} lt Tuple{+d1, Tuple{+u, Inl{Tuple{Tuple{+i, _}, r}}}}:
      ends(Con{b, rest}, j, f0, u0, s0, q, ak, ev, two, fns, f, us, st, oks, d1, u, zb, ub, lt, r, on(T(), Con{b, rest}, two, d, v, d1, u, zb, ub, inside.step(q, ak, two, d, v, d1, u, i), t))
    case Con{Tr.Act.turn{}, +rest} _ Tuple{+d1, Tuple{+u, Inr{Tuple{+how, Tuple{Hs.Spot{+p, +g, +vs, +t2, +ok2}, Tuple{+c, Tuple{Tuple{_, +go}, Tuple{_, +r}}}}}}}}:
      none({Wy.Enters(I.Env.n(ev), fns, zb) == False{} : Bool}, rest, j, f0, u0, s0, q, ak, ev, two, fns, f, us, I.St.nt(st, ev, oks), how, p, g, vs, t2, ok2, c, d1, u, go, r)

# The jump
# --------

def Begun(+n: Lr.Nums, +g: Nt.Fn, +z: S.Cpu) -> Data:
  Hp.Ex(U32, at => Gc.And(Lr.Place.at(n, g, at), Hp.Ex(U32, fp => Hp.Ex(U32, alt => {z == S.Cpu{U32.inc(at), fp, alt, 1, 4294967295} : S.Cpu}))))

def begun(+ev: I.Env, +st: I.St, +g: Nt.Fn, +us: Bl.Words(), +z: S.Cpu, +v: Mm.Buffers, h: Wy.Begins(ev, st, g, us, z, v)) -> Begun(I.Env.n(ev), g, z):
  (_, (_, (_, (+bank, (+at, (_, (p, e))))))) = h
  (at, (p, (Gr.U(Fr.Fp(1n, I.Env.top(ev), bank)), (Gr.U(Fr.Alt(1n, I.Env.top(ev), bank)), e))))

def above(+n: Lr.Nums, +g: Nt.Fn, +z: S.Cpu, h: Begun(n, g, z)) -> N.Above(z):
  (+at, (_, (+fp, (+alt, e)))) = h
  %Equal.sym(S.Cpu, z, S.Cpu{U32.inc(at), fp, alt, 1, 4294967295}, e) : N.Above(_)
  {==}

def place.one(n: Lr.Nums, +g: Nt.Fn, +a: U32, +b: U32, h: Lr.Place.at(n, g, a), k: Lr.Place.at(n, g, b)) -> {a == b : U32}:
  match n:
    case Lr.Nums{+ps, _, _}:
      K.some.inj(U32, a, b, Equal.trans(Maybe<&2, U32>, Some{a}, Pl.Places.get(ps, Lk.Fn.key(g), 5), Some{b}, Equal.sym(Maybe<&2, U32>, Pl.Places.get(ps, Lk.Fn.key(g), 5), Some{a}, h), k))

# two starts of g are both at the start of one of fns, or none is
def enters.same(+n: Lr.Nums, +fns: Fns(), +g: Nt.Fn, +z: S.Cpu, +y: S.Cpu, h: Begun(n, g, z), k: Begun(n, g, y), +no: {Wy.Enters(n, fns, y) == False{} : Bool}) -> {Wy.Enters(n, fns, z) == False{} : Bool}:
  (+a, (+pa, (+f1, (+a1, +e1)))) = h
  (+b, (+pb, (+f2, (+a2, +e2)))) = k
  %Equal.sym(S.Cpu, z, S.Cpu{U32.inc(a), f1, a1, 1, 4294967295}, e1) : {Wy.Enters(n, fns, _) == False{} : Bool}
  %Equal.sym(U32, a, b, place.one(n, g, a, b, pa, pb)) : {N.Starts.nums(n, fns, U32.inc(_)) == False{} : Bool}
  (%e2 : {Wy.Enters(n, fns, _) == False{} : Bool}; no)

def enters.none(+n: Lr.Nums, +fns: Fns(), +g: Nt.Fn, +z: S.Cpu, h: Begun(n, g, z), +f: {Wy.Off(n, fns, g) == True{} : Bool}, +o: {Wy.Fns.has(fns, g) == False{} : Bool}) -> {Wy.Enters(n, fns, z) == False{} : Bool}:
  (+a, (+pa, (+f1, (+a1, +e1)))) = h
  %Equal.sym(S.Cpu, z, S.Cpu{U32.inc(a), f1, a1, 1, 4294967295}, e1) : {Wy.Enters(n, fns, _) == False{} : Bool}
  Nx.enters.no(n, fns, g, a, pa, f, o)

# the word hdr{0, g} has the high half 1920, and with words the operation is goto_one
def goes.one(+some: Bool, +op: U32, +xh: U32, +y: U32, +eo: {op == Isq.How.code(some) : U32}, +es: {some == True{} : Bool}, +eh: {xh == 1920 : U32}, +ey: {y == Hj.Goes(op, xh) : U32}) -> {y == 1 : U32}:
  Equal.trans(U32, y, Hj.Goes(op, xh), 1, ey, (%Equal.sym(U32, xh, 1920, eh) : {Hj.Goes(op, _) == 1 : U32}; (%Equal.sym(U32, op, Isq.How.code(some), eo) : {Hj.Goes(_, 1920) == 1 : U32}; (%Equal.sym(Bool, some, True{}, es) : {Hj.Goes(Isq.How.code(_), 1920) == 1 : U32}; {==}))))

def high.zero(n: Lr.Nums, +c: Nt.Fn, +f: Nt.Fn, +xh: U32, e: {xh == Lr.Flagged(n, c, f, 1920) : U32}) -> {xh == 1920 : U32}:
  match n:
    case Lr.Nums{_, _, _}:
      e

# y: what Back is behind the jump
def one.of(+n: Lr.Nums, +f: Nt.Fn, +some: Bool, +y: U32, +es: {some == True{} : Bool}, h: Hj.Jumped(Isq.How.goto{Nt.Wd.hdr{0n, f}, some}, n, y)) -> {y == 1 : U32}:
  (+op, (+xl, (+xh, (+eo, ((+c, (_, (_, +eh))), +ey))))) = h
  goes.one(some, op, xh, y, eo, es, high.zero(n, c, f, xh, eh), ey)

def one.back(+n: Lr.Nums, +f: Nt.Fn, +some: Bool, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +es: {some == True{} : Bool}, h: Hj.Goal(Isq.How.goto{Nt.Wd.hdr{0n, f}, some}, n, two, d, v, d1, u)) -> Tu.Turn.back(two, d, v, d1, u, 1):
  (+y, (j, +b)) = h
  %one.of(n, f, some, y, es, j) : Tu.Turn.back(two, d, v, d1, u, _)
  b

def no.words(w: Nt.Wd, +some: Bool, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Around(Isq.How.goto{w, some}, Nil{}, two, d, v, d1, u):
  match w:
    case Nt.Wd.hdr{0n, _}:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{1n+_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def words.of(w: Nt.Wd, +some: Bool, +x: Nt.Wd, +ys: Bl.Words(), +n: Lr.Nums, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +es: {some == True{} : Bool}, h: Hj.Goal(Isq.How.goto{w, some}, n, two, d, v, d1, u)) -> Around(Isq.How.goto{w, some}, Con{x, ys}, two, d, v, d1, u):
  match w:
    case Nt.Wd.hdr{0n, +f}:
      one.back(n, f, some, two, d, v, d1, u, es, h)
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{1n+_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def around.of(how: Isq.How, vs: Bl.Words(), +n: Lr.Nums, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +p: Nat, +g: Nt.Fn, +t: I.St, +oks: List<&2, Bool>, +ev: I.Env, +r: Nt.Res, go: Hs.Gone(how, Hs.Spot{p, g, vs, t, oks}, ev, r), h: Hj.Goal(how, n, two, d, v, d1, u)) -> Around(how, vs, two, d, v, d1, u):
  match how vs go:
    case Isq.How.jump{_, _} _ _:
      Unit{}
    case Isq.How.goto{+w, +some} Con{+x, +ys} Tuple{+es, _}:
      words.of(w, some, x, ys, n, two, d, v, d1, u, es, h)
    case Isq.How.goto{+w, +some} Nil{} _:
      no.words(w, some, two, d, v, d1, u)

# LEMMA
def around(+how: Isq.How, +q: Ck.Rule, +ak: Mo.Asks, +n: Lr.Nums, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +p: Nat, +g: Nt.Fn, +vs: Bl.Words(), +t: I.St, +oks: List<&2, Bool>, +ev: I.Env, +r: Nt.Res, j: Hs.Jump(how, q, ak, n, two, d, v, d1, u), go: Hs.Gone(how, Hs.Spot{p, g, vs, t, oks}, ev, r)) -> Around(how, vs, two, d, v, d1, u):
  around.of(how, vs, n, two, d, v, d1, u, p, g, t, oks, ev, r, go, Hj.jump(how, q, ak, n, two, d, v, d1, u, j))

def backs.of(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Tu.Turn.back(two, d, v, d1, u, 1)) -> Tr.Backs(True{}, two, d, v):
  (+vs, (+ws, (a, (b, (_, e))))) = h
  (vs, (ws, (u, (1, (a, (b, (e, {==})))))))

def left.back(how: Isq.How, vs: Bl.Words(), +h: Nt.Fn, +xs: Bl.Words(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +ev: I.Env, +g: Nt.Fn, +p: Nat, +t: I.St, +oks: List<&2, Bool>, +r: Nt.Res, go: Hs.Gone(how, Hs.Spot{p, g, vs, t, oks}, ev, r), k: Go.Left(r, Go.Wish(xs, h)), ar: Around(how, vs, two, d, v, d1, u)) -> Tr.Backs(True{}, two, d, v):
  match how vs go:
    case Isq.How.jump{_, _} +vs Tuple{_, +e}:
      Empty.absurd(Tr.Backs(True{}, two, d, v), (%e : Go.Left(_, Go.Wish(xs, h)); k))
    case Isq.How.goto{+w, +some} Nil{} Tuple{_, +e}:
      Empty.absurd(Tr.Backs(True{}, two, d, v), (%e : Go.Left(_, Go.Wish(xs, h)); k))
    case Isq.How.goto{+w, +some} Con{+x, +ys} Tuple{_, +e}:
      backs.of(two, d, v, d1, u, (%{(%e : Go.Left(_, Go.Wish(xs, h)); k) : {w == Nt.Wd.hdr{0n, h} : Nt.Wd}} : Around(Isq.How.goto{_, some}, Con{x, ys}, two, d, v, d1, u); ar))

# the turn to the next function, which is not the aim
def clear.next(+q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +two: Nat, +fns: Fns(), +nf: Nat, +f: Nt.Fn, +us: Bl.Words(), +s: Nt.State, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +how: Isq.How, +p: Nat, +g: Nt.Fn, +vs: Bl.Words(), +t: I.St, +oks: List<&2, Bool>, +c: Nt.Ins, +ec: {Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>},
  +go: Hs.Gone(how, Hs.Spot{p, g, vs, t, oks}, ev, Tg.run(q, nf, c, us, s, I.Env.fs(ev))), +b: Begun(I.Env.n(ev), g, d1), +ar: Around(how, vs, two, d, v, d1, u), +off: {Wy.Off(I.Env.n(ev), fns, g) == True{} : Bool},
  h: Gc.Alt({Wy.Fns.has(fns, g) == False{} : Bool}, Hp.Ex(Nt.Wd, x => Hp.Ex(Bl.Words(), xs => Hp.Ex(Nt.Wd, w => Tw.Asked(I.Env.fs(ev), f, Con{x, xs}, w, us, g)))))) -> Wy.Clear.turn(I.Env.n(ev), fns, two, d, v, d1):
  match h:
    case Inl{+no}:
      (Inl{enters.none(I.Env.n(ev), fns, g, d1, b, off, no)}, above(I.Env.n(ev), g, d1, b))
    case Inr{Tuple{+x, Tuple{+xs, Tuple{+w, +a}}}}:
      (Inr{left.back(how, vs, g, xs, two, d, v, d1, u, ev, g, p, t, oks, Tg.run(q, nf, c, us, s, I.Env.fs(ev)), go, Go.collects(q, nf, s, I.Env.fs(ev), f, x, xs, w, us, g, c, a, ec), ar)}, above(I.Env.n(ev), g, d1, b))

# The jump to the aim
# -------------------

def Is.tail(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{Nt.Wd.flat{_, 1n+_}, _}:
      True{}
    case _:
      False{}

# what is known of the end of the way
def Last(as: Tr.Acts()) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{+a, +rest}:
      Tr.Ends.turn(Con{a, rest})

def Fin(a: Wk.Aim, +as: Tr.Acts()) -> Data:
  match a:
    case Wk.Aim.stop{_}:
      {Last(as) == True{} : Bool}
    case _:
      Unit

def last.of(rest: Tr.Acts(), h: {Tr.Ends.turn(rest) == True{} : Bool}) -> {Last(rest) == True{} : Bool}:
  match rest h:
    case Nil{} h:
      K.ff({True{} == True{} : Bool}, h)
    case Con{_, _} h:
      h

def last.turn(rest: Tr.Acts(), h: {Tr.Ends.turn(Con{T(), rest}) == True{} : Bool}) -> {Last(rest) == True{} : Bool}:
  match rest h:
    case Nil{} _:
      {==}
    case Con{_, _} h:
      h

def fin.turn(a: Wk.Aim, +rest: Tr.Acts(), h: Fin(a, Con{T(), rest})) -> Fin(a, rest):
  match a h:
    case Wk.Aim.stop{_} h:
      last.turn(rest, h)
    case Wk.Aim.last{_, _} _:
      Unit{}
    case Wk.Aim.trap{} _:
      Unit{}

def fin.host(a: Wk.Aim, +w: Mm.Buffers, +rest: Tr.Acts(), h: Fin(a, Con{Tr.Act.host{w}, rest})) -> Fin(a, rest):
  match a h:
    case Wk.Aim.stop{_} h:
      last.of(rest, h)
    case Wk.Aim.last{_, _} _:
      Unit{}
    case Wk.Aim.trap{} _:
      Unit{}

def fin.bulk(a: Wk.Aim, +d1: S.Cpu, +w: Mm.Buffers, +rest: Tr.Acts(), h: Fin(a, Con{Tr.Act.bulk{d1, w}, rest})) -> Fin(a, rest):
  match a h:
    case Wk.Aim.stop{_} h:
      last.of(rest, h)
    case Wk.Aim.last{_, _} _:
      Unit{}
    case Wk.Aim.trap{} _:
      Unit{}

def aim.at(rest: Tr.Acts(), +j: Nat, +f0: Nt.Fn, +u0: Bl.Words(), +s0: Nt.State, +q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +two: Nat, +fns: Fns(), +vs: Bl.Words(), +t: I.St, +oks: List<&2, Bool>, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers,
  lt: {Last(rest) == True{} : Bool}, h: Told(rest, Wk.Aim.stop{P.Stop{j, f0, u0, s0}}, q, ak, ev, two, fns, Hs.Spot{j, f0, vs, t, oks}, d1, u), +tr: Tracks(rest, two, d1, u, zb, ub), +b: Begun(I.Env.n(ev), f0, d1), +e: Begun(I.Env.n(ev), f0, zb)) -> Wy.Clear.at(T(), rest, False{}, I.Env.n(ev), fns, two, d, v, d1):
  match rest lt h:
    case Nil{} _ _:
      Unit{}
    case Con{+a, +r} lt h:
      (Inl{enters.same(I.Env.n(ev), fns, f0, d1, zb, b, e, ends(Con{a, r}, j, f0, u0, s0, q, ak, ev, two, fns, f0, vs, t, oks, d1, u, zb, ub, lt, h, tr))}, above(I.Env.n(ev), f0, d1, b))

def meets.stop(+j: Nat, +f0: Nt.Fn, +u0: Bl.Words(), s0: Nt.State, +ev: I.Env, +two: Nat, +zb: S.Cpu, +ub: Mm.Buffers, h: Wy.Meets(Wk.Aim.stop{P.Stop{j, f0, u0, s0}}, ev, two, zb, ub)) -> Begun(I.Env.n(ev), f0, zb):
  match s0 h:
    case Nt.State{+m, +gs, +pg, _, _} h:
      begun(ev, I.St{m, gs, pg}, f0, u0, zb, ub, h)

def aim.stop(+rest: Tr.Acts(), +j: Nat, +f0: Nt.Fn, +u0: Bl.Words(), +s0: Nt.State, +q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +two: Nat, +fns: Fns(), +p: Nat, +g: Nt.Fn, +vs: Bl.Words(), +t: I.St, +oks: List<&2, Bool>, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers,
  +ej: {p == j : Nat}, +ef: {g == f0 : Nt.Fn}, +s: Steps(T(), two, d, v, d1, u), +lt: {Last(rest) == True{} : Bool}, +h: Told(rest, Wk.Aim.stop{P.Stop{j, f0, u0, s0}}, q, ak, ev, two, fns, Hs.Spot{p, g, vs, t, oks}, d1, u), +tr: Tracks(rest, two, d1, u, zb, ub), +b: Begun(I.Env.n(ev), g, d1), +e: Begun(I.Env.n(ev), f0, zb)) -> Wy.Clear(Con{T(), rest}, False{}, I.Env.n(ev), fns, two, d, v):
  +h1 = {(%ef : Told(rest, Wk.Aim.stop{P.Stop{j, f0, u0, s0}}, q, ak, ev, two, fns, Hs.Spot{p, _, vs, t, oks}, d1, u); h) : Told(rest, Wk.Aim.stop{P.Stop{j, f0, u0, s0}}, q, ak, ev, two, fns, Hs.Spot{p, f0, vs, t, oks}, d1, u)}
  +h2 = {(%ej : Told(rest, Wk.Aim.stop{P.Stop{j, f0, u0, s0}}, q, ak, ev, two, fns, Hs.Spot{_, f0, vs, t, oks}, d1, u); h1) : Told(rest, Wk.Aim.stop{P.Stop{j, f0, u0, s0}}, q, ak, ev, two, fns, Hs.Spot{j, f0, vs, t, oks}, d1, u)}
  con(T(), rest, False{}, I.Env.n(ev), fns, two, d, v, d1, u, s, aim.at(rest, j, f0, u0, s0, q, ak, ev, two, fns, vs, t, oks, d, v, d1, u, zb, ub, lt, h2, tr, (%ef : Begun(I.Env.n(ev), _, d1); b), e),
    inner(rest, False{}, j, f0, u0, s0, q, ak, ev, two, fns, f0, vs, t, oks, d1, u, zb, ub, h2, tr))

# the turn to the aim, and what comes behind it
def clear.aim(a: Wk.Aim, +rest: Tr.Acts(), +q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +two: Nat, +fns: Fns(), +p: Nat, +g: Nt.Fn, +vs: Bl.Words(), +t: I.St, +oks: List<&2, Bool>, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers,
  e: {Ho.tail(p, g, vs, I.St.nt(t, ev, oks)) == Wy.Aim.goal(a) : Nt.Res}, +s: Steps(T(), two, d, v, d1, u), lt: Fin(a, rest), h: Told(rest, a, q ak, ev, two, fns, Hs.Spot{p, g, vs, t, oks}, d1, u), +tr: Tracks(rest, two, d1, u, zb, ub), +b: Begun(I.Env.n(ev), g, d1), m: Wy.Meets(a, ev, two, zb, ub)) -> Wy.Clear(Con{T(), rest}, Wy.Is.end(a), I.Env.n(ev), fns, two, d, v):
  match a e lt h m:
    case Wk.Aim.stop{P.Stop{+j, +f0, +u0, +s0}} +e +lt +h +m:
      aim.stop(rest, j, f0, u0, s0, q, ak, ev, two, fns, p, g, vs, t, oks, d, v, d1, u, zb, ub, Equal.cong(Nt.Res, Nat, x => Lv.Get.n(x), Ho.tail(p, g, vs, I.St.nt(t, ev, oks)), Ho.tail(j, f0, u0, s0), e), Equal.cong(Nt.Res, Nt.Fn, x => Lv.Get.f(x), Ho.tail(p, g, vs, I.St.nt(t, ev, oks)), Ho.tail(j, f0, u0, s0), e),
        s, lt, h, tr, b, meets.stop(j, f0, u0, s0, ev, two, zb, ub, m))
    case Wk.Aim.last{+w, +s0} e _ _ _:
      K.ft(Wy.Clear(Con{T(), rest}, True{}, I.Env.n(ev), fns, two, d, v), Equal.cong(Nt.Res, Bool, x => Is.tail(x), Ho.tail(p, g, vs, I.St.nt(t, ev, oks)), Ho.done(w, s0), e))
    case Wk.Aim.trap{} e _ _ _:
      K.ft(Wy.Clear(Con{T(), rest}, True{}, I.Env.n(ev), fns, two, d, v), Equal.cong(Nt.Res, Bool, x => Is.tail(x), Ho.tail(p, g, vs, I.St.nt(t, ev, oks)), Nt.Res.trap{}, e))

# The way
# -------

# the two cases of a jump. r: the rest of the way, from the next function
def clear.jump(+a: Wk.Aim, +rest: Tr.Acts(), +q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +two: Nat, +fns: Fns(), +nf: Nat, +f: Nt.Fn, +us: Bl.Words(), +s: Nt.State, +how: Isq.How, +p: Nat, +g: Nt.Fn, +vs: Bl.Words(), +t: I.St, +oks: List<&2, Bool>, +c: Nt.Ins, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers,
  +st: Steps(T(), two, d, v, d1, u), +lt: Fin(a, rest), +h: Told(rest, a, q ak, ev, two, fns, Hs.Spot{p, g, vs, t, oks}, d1, u), +tr: Tracks(rest, two, d1, u, zb, ub), +b: Begun(I.Env.n(ev), g, d1), +m: Wy.Meets(a, ev, two, zb, ub), +ec: {Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>},
  +go: Hs.Gone(how, Hs.Spot{p, g, vs, t, oks}, ev, Tg.run(q, nf, c, us, s, I.Env.fs(ev))), +ar: Around(how, vs, two, d, v, d1, u), +ap: {Wy.Apart(I.Env.fs(ev), I.Env.n(ev), fns) == True{} : Bool},
  r: @+i: Nat -> Wy.Alone.run(i, fns, I.Env.fs(ev), p, g, vs, I.St.nt(t, ev, oks), Wy.Aim.goal(a)) -> Wy.Clear(rest, Wy.Is.end(a), I.Env.n(ev), fns, two, d1, u),
  x: Nx.Next(fns, I.Env.fs(ev), f, us, Wy.Aim.goal(a), p, g, vs, I.St.nt(t, ev, oks))) -> Wy.Clear(Con{T(), rest}, Wy.Is.end(a), I.Env.n(ev), fns, two, d, v):
  match x:
    case Inl{Tuple{+i, Tuple{+al, +k}}}:
      con(T(), rest, Wy.Is.end(a), I.Env.n(ev), fns, two, d, v, d1, u, st, still.at(rest, Wy.Is.end(a), I.Env.n(ev), fns, two, d, v, d1, clear.next(q, ak, ev, two, fns, nf, f, us, s, d, v, d1, u, how, p, g, vs, t, oks, c, ec, go, b, ar,
        Nx.off.of(I.Env.fs(ev), I.Env.n(ev), fns, g, ap, Nx.known(i, fns, I.Env.fs(ev), p, g, vs, I.St.nt(t, ev, oks), Wy.Aim.goal(a), k)), al)), r(i)(k))
    case Inr{+e}:
      clear.aim(a, rest, q, ak, ev, two, fns, p, g, vs, t, oks, d, v, d1, u, zb, ub, e, st, lt, h, tr, b, m)

# LEMMA
def clear.from(as: Tr.Acts(), +a: Wk.Aim, +q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +two: Nat, +fns: Fns(), +i: Nat, +nf: Nat, +f: Nt.Fn, +us: Bl.Words(), +st: I.St, +oks: List<&2, Bool>, +d: S.Cpu, +v: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers, +ap: {Wy.Apart(I.Env.fs(ev), I.Env.n(ev), fns) == True{} : Bool}, +al: Wy.Alone.run(i, fns, I.Env.fs(ev), nf, f, us, I.St.nt(st, ev, oks), Wy.Aim.goal(a)),
  lt: Fin(a, as), h: Told(as, a, q ak, ev, two, fns, Hs.Spot{nf, f, us, st, oks}, d, v), +t: Tracks(as, two, d, v, zb, ub), +m: Wy.Meets(a, ev, two, zb, ub)) -> Wy.Clear(as, Wy.Is.end(a), I.Env.n(ev), fns, two, d, v):
  match as lt h:
    case Nil{} _ _:
      Unit{}
    case Con{Tr.Act.host{+w}, +rest} lt h:
      +s = host.step(w, rest, two, d, v, zb, ub, t)
      con(Tr.Act.host{w}, rest, Wy.Is.end(a), I.Env.n(ev), fns, two, d, v, d, w, s, Unit{}, clear.from(rest, a, q, ak, ev, two, fns, i, nf, f, us, st, oks, d, w, zb, ub, ap, al, fin.host(a, w, rest, lt), h, on(Tr.Act.host{w}, rest, two, d, v, d, w, zb, ub, s, t), m))
    case Con{Tr.Act.bulk{+d1, +u}, +rest} lt h:
      +s = bulk.step(d1, u, rest, two, d, v, zb, ub, t)
      con(Tr.Act.bulk{d1, u}, rest, Wy.Is.end(a), I.Env.n(ev), fns, two, d, v, d1, u, s, Unit{}, clear.from(rest, a, q, ak, ev, two, fns, i, nf, f, us, st, oks, d1, u, zb, ub, ap, al, fin.bulk(a, d1, u, rest, lt), h, on(Tr.Act.bulk{d1, u}, rest, two, d, v, d1, u, zb, ub, s, t), m))
    case Con{Tr.Act.turn{}, +rest} lt Tuple{+d1, Tuple{+u, Inl{Tuple{Tuple{+y, +e}, r}}}}:
      +s = inside.step(q, ak, two, d, v, d1, u, y)
      con(T(), rest, Wy.Is.end(a), I.Env.n(ev), fns, two, d, v, d1, u, s, still.at(rest, Wy.Is.end(a), I.Env.n(ev), fns, two, d, v, d1, still.turn(I.Env.n(ev), fns, two, d, v, d1, e)),
        clear.from(rest, a, q, ak, ev, two, fns, i, nf, f, us, st, oks, d1, u, zb, ub, ap, al, fin.turn(a, rest, lt), r, on(T(), rest, two, d, v, d1, u, zb, ub, s, t), m))
    case Con{Tr.Act.turn{}, +rest} +lt Tuple{+d1, Tuple{+u, Inr{Tuple{+how, Tuple{Hs.Spot{+p, +g, +vs, +t2, +ok2}, Tuple{+c, Tuple{Tuple{+cd, +go}, Tuple{Tuple{+j, +b}, +r}}}}}}}}:
      +s = jump.step(how, q, ak, I.Env.n(I.Env.at(ev, f)), two, d, v, d1, u, j)
      +tr = on(T(), rest, two, d, v, d1, u, zb, ub, s, t)
      +ec = Nx.code.up(q, f, us, I.Env.fs(ev), c, cd)
      clear.jump(a, rest, q, ak, ev, two, fns, nf, f, us, I.St.nt(st, ev, oks), how, p, g, vs, t2, ok2, c, d, v, d1, u, zb, ub, s, fin.turn(a, rest, lt), r, tr, begun(ev, t2, g, vs, d1, u, b), m, ec, go, around(how, q, ak, I.Env.n(I.Env.at(ev, f)), two, d, v, d1, u, p, g, vs, t2, ok2, ev, Tg.run(q, nf, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev)), j, go), ap,
        +i2 => al2 => clear.from(rest, a, q, ak, ev, two, fns, i2, p, g, vs, t2, ok2, d1, u, zb, ub, ap, al2, fin.turn(a, rest, lt), r, tr, m),
        Nx.next(i, fns, I.Env.fs(ev), nf, f, us, I.St.nt(st, ev, oks), Wy.Aim.goal(a), c, p, g, vs, I.St.nt(t2, ev, ok2), ec, Nx.run.of(how, q, ev, nf, c, us, I.St.nt(st, ev, oks), g, p, vs, t2, ok2, go), al))

def far(a: Wk.Aim, +as: Tr.Acts(), h: Wy.Far(a, as)) -> Fin(a, as):
  match a h:
    case Wk.Aim.stop{_} Tuple{_, e}:
      last.of(as, e)
    case Wk.Aim.last{_, _} _:
      Unit{}
    case Wk.Aim.trap{} _:
      Unit{}

# LEMMA
def clear(+bs: Tr.Acts(), +a: Wk.Aim, +q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +two: Nat, +fns: Fns(), +nf: Nat, +f: Nt.Fn, +us: Bl.Words(), +st: I.St, +oks: List<&2, Bool>, +z: S.Cpu, +v: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), al: Wy.Want.alone(Some{fns}, a, ev, f, us, nf, I.St.nt(st, ev, oks)),
  h: Told(bs, a, q ak, ev, two, fns, Hs.Spot{nf, f, us, st, oks}, z, v), t: Tr.Track(bs, two, z, v, z2, u, hs), fr: Wy.Far(a, bs), m: Wy.Meets(a, ev, two, z2, u)) -> Wy.Want.clear(Some{fns}, a, ev, two, z, v, bs):
  ((+i, +al), (_, +ap)) = al
  clear.from(bs, a, q, ak, ev, two, fns, i, nf, f, us, st, oks, z, v, z2, u, ap, al, far(a, bs, fr), h, (hs, t), m)
