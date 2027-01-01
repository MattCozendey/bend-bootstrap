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
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/tagged_hop.bend as Tg
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Link/impl.bend as Lk
import ../../Link/proofs/rel.bend as Lr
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
    case Isq.How.goto{Nt.Wd.hdr{0n, _}} Con{_, _}:
      Tu.Turn.back(two, d, v, d1, u, 1)
    case _ _:
      Unit

def Spot.us(x: Hs.Spot) -> Bl.Words():
  match x:
    case Hs.Spot{_, _, us, _, _}:
      us

# Hops, with the two
def Told(as: Tr.Acts(), +a: Wk.Aim, +q: Ck.Rule, +ev: I.Env, +two: Nat, +fns: Fns(), +x: Hs.Spot, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Hs.Over(a, x, q, ev)
    case Con{Tr.Act.host{+w}, rest}:
      Told(rest, a, q, ev, two, fns, x, d, w)
    case Con{Tr.Act.bulk{+d1, +u}, rest}:
      Told(rest, a, q, ev, two, fns, x, d1, u)
    case Con{Tr.Act.turn{}, +rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Gc.Alt(Gc.And(Gc.And(Hs.Inside(q, two, d, v, d1, u), Still(I.Env.n(ev), fns, d1)), Told(rest, a, q, ev, two, fns, x, d1, u)),
        Hp.Ex(Isq.How, how => Hp.Ex(Hs.Spot, y => Hp.Ex(Nt.Ins, c => Gc.And(Gc.And(Hs.Spot.code(x, c, q, ev), Hs.Gone(how, y, ev, Hs.Spot.tags(x, c, q, ev))),
          Gc.And(Gc.And(Gc.And(Hs.Jump(how, q, I.Env.n(I.Env.at(ev, Hs.Spot.f(x))), two, d, v, d1, u), Hs.Spot.begins(y, ev, d1, u)), Around(how, Spot.us(y), two, d, v, d1, u)), Told(rest, a, q, ev, two, fns, y, d1, u)))))))))

# The steps of the way
# --------------------

def T() -> Tr.Act:
  Tr.Act.turn{}

def Steps(+a: Tr.Act, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(N.Halfs(), gs => Tr.Step(a, two, d, v, d1, u, gs))

def Tracks(+as: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers) -> Data:
  Hp.Ex(N.Halfs(), hs => Tr.Track(as, two, d, v, zb, ub, hs))

def both.step(+q: Ck.Rule, +two: Nat, +us: Tr.Vs(), +m: Mm.Buffers, +ws: Tr.Vs(), +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Hs.Both(q, two, us, m, ws, d, v, d1, u)) -> Steps(T(), two, d, v, d1, u):
  ((f, c), ((_, t), _)) = h
  (N.Turn.half(ws, u), (us, (ws, (f, (t, (c, {==}))))))

def inside.step(+q: Ck.Rule, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Hs.Inside(q, two, d, v, d1, u)) -> Steps(T(), two, d, v, d1, u):
  (+us, (+m, (+ws, (b, _)))) = h
  both.step(q, two, us, m, ws, d, v, d1, u, b)

def jump.step(+how: Isq.How, +q: Ck.Rule, +n: Lr.Nums, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Hs.Jump(how, q, n, two, d, v, d1, u)) -> Steps(T(), two, d, v, d1, u):
  (+us, (+m, (+ws, (b, _)))) = h
  both.step(q, two, us, m, ws, d, v, d1, u, b)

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
def falls(as: Tr.Acts(), +j: Nat, +f0: Nt.Fn, +u0: Bl.Words(), +s0: Nt.State, +q: Ck.Rule, +ev: I.Env, +two: Nat, +fns: Fns(), +nf: Nat, +f: Nt.Fn, +us: Bl.Words(), +st: I.St, +oks: List<&2, Bool>, +d: S.Cpu, +v: Mm.Buffers, h: Told(as, Wk.Aim.stop{P.Stop{j, f0, u0, s0}}, q, ev, two, fns, Hs.Spot{nf, f, us, st, oks}, d, v)) -> {Nat.is_le(j, nf) == True{} : Bool}:
  match as h:
    case Nil{} e:
      %Equal.cong(P.Stop, Nat, z => Stop.n(z), P.Stop{nf, f, us, I.St.nt(st, ev, oks)}, P.Stop{j, f0, u0, s0}, e) : {Nat.is_le(_, nf) == True{} : Bool}
      K.le.refl(nf)
    case Con{Tr.Act.host{+w}, +rest} h:
      falls(rest, j, f0, u0, s0, q, ev, two, fns, nf, f, us, st, oks, d, w, h)
    case Con{Tr.Act.bulk{+d1, +u}, +rest} h:
      falls(rest, j, f0, u0, s0, q, ev, two, fns, nf, f, us, st, oks, d1, u, h)
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Inl{Tuple{_, r}}}}:
      falls(rest, j, f0, u0, s0, q, ev, two, fns, nf, f, us, st, oks, d1, u, r)
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Inr{Tuple{+how, Tuple{Hs.Spot{+p, +g, +vs, +t, +ok2}, Tuple{+c, Tuple{Tuple{_, +go}, Tuple{_, r}}}}}}}}:
      under(p, nf, j, Nx.less(how, q, ev, nf, c, us, I.St.nt(st, ev, oks), g, p, vs, t, ok2, go), falls(rest, j, f0, u0, s0, q, ev, two, fns, p, g, vs, t, ok2, d1, u, r))

# so no function comes behind it
def none(-X: Type, +rest: Tr.Acts(), +j: Nat, +f0: Nt.Fn, +u0: Bl.Words(), +s0: Nt.State, +q: Ck.Rule, +ev: I.Env, +two: Nat, +fns: Fns(), +f: Nt.Fn, +us: Bl.Words(), +s: Nt.State, +how: Isq.How, +p: Nat, +g: Nt.Fn, +vs: Bl.Words(), +t: I.St, +ok2: List<&2, Bool>, +c: Nt.Ins, +d1: S.Cpu, +u: Mm.Buffers,
  +go: Hs.Gone(how, Hs.Spot{p, g, vs, t, ok2}, ev, Tg.run(q, j, c, us, s, I.Env.fs(ev))), +r: Told(rest, Wk.Aim.stop{P.Stop{j, f0, u0, s0}}, q, ev, two, fns, Hs.Spot{p, g, vs, t, ok2}, d1, u)) -> X:
  self.not(X, p, K.lt.le.lt(p, j, p, K.le.lt(p, j, Nx.less(how, q, ev, j, c, us, s, g, p, vs, t, ok2, go)), falls(rest, j, f0, u0, s0, q, ev, two, fns, p, g, vs, t, ok2, d1, u, r)))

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
def inner(as: Tr.Acts(), +all: Bool, +j: Nat, +f0: Nt.Fn, +u0: Bl.Words(), +s0: Nt.State, +q: Ck.Rule, +ev: I.Env, +two: Nat, +fns: Fns(), +f: Nt.Fn, +us: Bl.Words(), +st: I.St, +oks: List<&2, Bool>, +d: S.Cpu, +v: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers,
  h: Told(as, Wk.Aim.stop{P.Stop{j, f0, u0, s0}}, q, ev, two, fns, Hs.Spot{j, f, us, st, oks}, d, v), +t: Tracks(as, two, d, v, zb, ub)) -> Wy.Clear(as, all, I.Env.n(ev), fns, two, d, v):
  match as h:
    case Nil{} _:
      Unit{}
    case Con{Tr.Act.host{+w}, +rest} h:
      +s = host.step(w, rest, two, d, v, zb, ub, t)
      con(Tr.Act.host{w}, rest, all, I.Env.n(ev), fns, two, d, v, d, w, s, Unit{}, inner(rest, all, j, f0, u0, s0, q, ev, two, fns, f, us, st, oks, d, w, zb, ub, h, on(Tr.Act.host{w}, rest, two, d, v, d, w, zb, ub, s, t)))
    case Con{Tr.Act.bulk{+d1, +u}, +rest} h:
      +s = bulk.step(d1, u, rest, two, d, v, zb, ub, t)
      con(Tr.Act.bulk{d1, u}, rest, all, I.Env.n(ev), fns, two, d, v, d1, u, s, Unit{}, inner(rest, all, j, f0, u0, s0, q, ev, two, fns, f, us, st, oks, d1, u, zb, ub, h, on(Tr.Act.bulk{d1, u}, rest, two, d, v, d1, u, zb, ub, s, t)))
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Inl{Tuple{Tuple{+i, +e}, r}}}}:
      +s = inside.step(q, two, d, v, d1, u, i)
      con(T(), rest, all, I.Env.n(ev), fns, two, d, v, d1, u, s, still.at(rest, all, I.Env.n(ev), fns, two, d, v, d1, still.turn(I.Env.n(ev), fns, two, d, v, d1, e)), inner(rest, all, j, f0, u0, s0, q, ev, two, fns, f, us, st, oks, d1, u, zb, ub, r, on(T(), rest, two, d, v, d1, u, zb, ub, s, t)))
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Inr{Tuple{+how, Tuple{Hs.Spot{+p, +g, +vs, +t2, +ok2}, Tuple{+c, Tuple{Tuple{_, +go}, Tuple{_, +r}}}}}}}}:
      none(Wy.Clear(Con{T(), rest}, all, I.Env.n(ev), fns, two, d, v), rest, j, f0, u0, s0, q, ev, two, fns, f, us, I.St.nt(st, ev, oks), how, p, g, vs, t2, ok2, c, d1, u, go, r)

def track.nil(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers, t: Tracks(Nil{}, two, d, v, zb, ub)) -> {zb == d : S.Cpu}:
  (_, (e, _)) = t
  e

# LEMMA: and its end is at no start of one of fns, when the last act is a turn
def ends(as: Tr.Acts(), +j: Nat, +f0: Nt.Fn, +u0: Bl.Words(), +s0: Nt.State, +q: Ck.Rule, +ev: I.Env, +two: Nat, +fns: Fns(), +f: Nt.Fn, +us: Bl.Words(), +st: I.St, +oks: List<&2, Bool>, +d: S.Cpu, +v: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers,
  lt: {Tr.Ends.turn(as) == True{} : Bool}, h: Told(as, Wk.Aim.stop{P.Stop{j, f0, u0, s0}}, q, ev, two, fns, Hs.Spot{j, f, us, st, oks}, d, v), +t: Tracks(as, two, d, v, zb, ub)) -> {Wy.Enters(I.Env.n(ev), fns, zb) == False{} : Bool}:
  match as lt h:
    case Nil{} lt _:
      K.ff({Wy.Enters(I.Env.n(ev), fns, zb) == False{} : Bool}, lt)
    case Con{Tr.Act.host{+w}, +rest} lt h:
      ends(rest, j, f0, u0, s0, q, ev, two, fns, f, us, st, oks, d, w, zb, ub, lt, h, on(Tr.Act.host{w}, rest, two, d, v, d, w, zb, ub, host.step(w, rest, two, d, v, zb, ub, t), t))
    case Con{Tr.Act.bulk{+d1, +u}, +rest} lt h:
      ends(rest, j, f0, u0, s0, q, ev, two, fns, f, us, st, oks, d1, u, zb, ub, lt, h, on(Tr.Act.bulk{d1, u}, rest, two, d, v, d1, u, zb, ub, bulk.step(d1, u, rest, two, d, v, zb, ub, t), t))
    case Con{Tr.Act.turn{}, Nil{}} _ Tuple{+d1, Tuple{+u, Inl{Tuple{Tuple{+i, Tuple{+e, _}}, _}}}}:
      %Equal.sym(S.Cpu, zb, d1, track.nil(two, d1, u, zb, ub, on(T(), Nil{}, two, d, v, d1, u, zb, ub, inside.step(q, two, d, v, d1, u, i), t))) : {Wy.Enters(I.Env.n(ev), fns, _) == False{} : Bool}
      e
    case Con{Tr.Act.turn{}, Con{+b, +rest}} lt Tuple{+d1, Tuple{+u, Inl{Tuple{Tuple{+i, _}, r}}}}:
      ends(Con{b, rest}, j, f0, u0, s0, q, ev, two, fns, f, us, st, oks, d1, u, zb, ub, lt, r, on(T(), Con{b, rest}, two, d, v, d1, u, zb, ub, inside.step(q, two, d, v, d1, u, i), t))
    case Con{Tr.Act.turn{}, +rest} _ Tuple{+d1, Tuple{+u, Inr{Tuple{+how, Tuple{Hs.Spot{+p, +g, +vs, +t2, +ok2}, Tuple{+c, Tuple{Tuple{_, +go}, Tuple{_, +r}}}}}}}}:
      none({Wy.Enters(I.Env.n(ev), fns, zb) == False{} : Bool}, rest, j, f0, u0, s0, q, ev, two, fns, f, us, I.St.nt(st, ev, oks), how, p, g, vs, t2, ok2, c, d1, u, go, r)
