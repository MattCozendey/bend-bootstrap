# The registers at each start of a function on the way
# ====================================================
#
# For ./lanes_limit.bend. Between two calls the run of Native goes over few functions: the one that collects, and the one that asked for it again. Way names these places, each with registers in the limit.
# LEMMA walk: where the lane comes to the start of a function of the program before its aim, it is at one of them (./lanes_hops.bend says each jump of the lane).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Nx
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hoc
import ../../../../Compiler/Native/proofs/checked_hits.bend as Ch
import ../../../../Compiler/Native/proofs/checked_same.bend as Cs
import ../../../../Compiler/Native/proofs/tagged_hop.bend as Tg
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ruled_ins_hop.bend as Hr
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_turns.bend as Tu
import ./lanes_track.bend as Tr
import ./lanes_over_run.bend as Ov
import ./lanes_ways.bend as Wy
import ./lanes_hops.bend as Hs
import ./lanes_hops_kind.bend as Hk
import ./lanes_link.bend as Ln
import ./lanes_limit_left.bend as Lf

def Ws() -> Data:
  List<&2, Nt.Wd>

# A turn inside a function begins with turns left. ./lanes_hops_left.bend has why ./lanes_hops.bend must say it
def Alive.law() -> Type:
  @+q: Ck.Rule -> @+two: Nat -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+d1: S.Cpu -> @+u: Mm.Buffers -> Hs.Inside(q, two, d, v, d1, u) -> Hk.Inside(q, two, d, v, d1, u)

# The places
# ----------

def Code.at(+fs: P.Fs(), x: P.Stop, +c: Nt.Ins) -> Data:
  match x:
    case P.Stop{_, +f, +us, _}:
      {Wk.Code(f, us, fs) == Some{c} : Maybe<&2, Nt.Ins>}

def Run.at(+fs: P.Fs(), x: P.Stop, +c: Nt.Ins) -> Nt.Res:
  match x:
    case P.Stop{n, _, us, s}:
      Ho.run(n, c, us, s, fs)

def Tail(x: P.Stop) -> Nt.Res:
  match x:
    case P.Stop{j, f, us, s}:
      Ho.tail(j, f, us, s)

def Left(x: P.Stop) -> Nat:
  match x:
    case P.Stop{j, _, _, _}:
      j

def Goes(+fs: P.Fs(), +x: P.Stop, +c: Nt.Ins, +k: P.Stop) -> Data:
  {Run.at(fs, x, c) == Tail(k) : Nt.Res}

# the registers of this state are in the limit
def Good(+y: Rt.Layout, +lq: Gc.Lim, x: P.Stop) -> Data:
  match x:
    case P.Stop{_, _, _, Nt.State{_, +gs, _, _, _}}:
      Hp.Ex(Gc.Regs, r => Hp.Ex(Ws(), us => Gc.And({gs == Ln.Regs(r, us) : Ws()}, Gc.Lim.bounds(y, lq, r))))

def Is.tail(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.fun{_}, _}, 1n+_}, _}:
      True{}
    case _:
      False{}

# the place x is the aim, or the run ends in its function
def Last(a: Wk.Aim, +fs: P.Fs(), +x: P.Stop) -> Data:
  match a:
    case Wk.Aim.stop{+g}:
      {x == g : P.Stop}
    case _:
      Hp.Ex(Nt.Ins, c => Gc.And(Code.at(fs, x, c), {Is.tail(Run.at(fs, x, c)) == False{} : Bool}))

# the places ks come behind x, and then the aim
def Way(ks: List<&2, P.Stop>, +a: Wk.Aim, +fs: P.Fs(), +y: Rt.Layout, +lq: Gc.Lim, +x: P.Stop) -> Data:
  match ks:
    case Nil{}:
      Last(a, fs, x)
    case Con{+k, rest}:
      Hp.Ex(Nt.Ins, c => Gc.And(Gc.And(Code.at(fs, x, c), Goes(fs, x, c, k)), Gc.And(Good(y, lq, k), Way(rest, a, fs, y, lq, k))))

# One hop
# -------

def sub.of(+r: Nt.Res, +p: Nt.Res, +t: Nt.Res, +e: {r == t : Nt.Res}, +no: {Cs.Bad(t) == False{} : Bool}, h: Cs.Sub(r, p)) -> {p == t : Nt.Res}:
  match h:
    case Inl{b}:
      K.ft({p == t : Nt.Res}, Equal.trans(Bool, True{}, Cs.Bad(r), False{}, Equal.sym(Bool, Cs.Bad(r), True{}, b), (%Equal.sym(Nt.Res, r, t, e) : {Cs.Bad(_) == False{} : Bool}; no)))
    case Inr{b}:
      Equal.trans(Nt.Res, p, r, t, Equal.sym(Nt.Res, r, p, b), e)

def hop.by(+q: Ck.Rule, +n: Nat, +c: Nt.Ins, +us: Ws(), +s: Nt.State, +fs: P.Fs(), +p: Nat, +g: Nt.Fn, +vs: Ws(), +t: Nt.State, +r: Nt.Res, +er: {Tg.run(q, n, c, us, s, fs) == r : Nt.Res}, +ep: {Tg.Plain(r) == Ho.tail(p, g, vs, t) : Nt.Res}) -> {Ho.run(n, c, us, s, fs) == Ho.tail(p, g, vs, t) : Nt.Res}:
  sub.of(Hoc.run(q, n, c, us, s, fs), Ho.run(n, c, us, s, fs), Ho.tail(p, g, vs, t), Equal.trans(Nt.Res, Hoc.run(q, n, c, us, s, fs), Tg.Plain(Tg.run(q, n, c, us, s, fs)), Ho.tail(p, g, vs, t), Tg.plain(q, n, c, us, s, fs),
    (%Equal.sym(Nt.Res, Tg.run(q, n, c, us, s, fs), r, er) : {Tg.Plain(_) == Ho.tail(p, g, vs, t) : Nt.Res}; ep)), {==}, Ch.hops(q, n, c, us, s, fs))

# LEMMA: the jump of the lane is that of the run
def hop(how: Isq.How, +q: Ck.Rule, +ev: I.Env, x: Hs.Spot, y: Hs.Spot, +c: Nt.Ins, cd: Hs.Spot.code(x, c, q, ev), h: Hs.Gone(how, y, ev, Hs.Spot.tags(x, c, q, ev))) -> Gc.And(Code.at(I.Env.fs(ev), Hs.Spot.stop(x, ev), c), Goes(I.Env.fs(ev), Hs.Spot.stop(x, ev), c, Hs.Spot.stop(y, ev))):
  match how x y cd h:
    case Isq.How.jump{_} Hs.Spot{+n, +f, +us, +st, +oks} Hs.Spot{+p, +g, +vs, +t, +ok2} cd Tuple{_, +e}:
      (Hoc.up(q, I.Env.fs(ev), f, List.length(&2, Nt.Wd, us), c, cd), hop.by(q, n, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev), p, g, vs, I.St.nt(t, ev, ok2), Ho.tail(p, g, vs, I.St.nt(t, ev, ok2)), e, {==}))
    case Isq.How.goto{+w} Hs.Spot{+n, +f, +us, +st, +oks} Hs.Spot{+p, +g, +vs, +t, +ok2} cd +e:
      (Hoc.up(q, I.Env.fs(ev), f, List.length(&2, Nt.Wd, us), c, cd), hop.by(q, n, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev), p, g, vs, I.St.nt(t, ev, ok2), Tg.gone(p, w, g, vs, I.St.nt(t, ev, ok2)), e, {==}))

def less(+fs: P.Fs(), x: P.Stop, y: P.Stop, +c: Nt.Ins, h: Goes(fs, x, c, y)) -> {Left(x) == 1n+Left(y) : Nat}:
  match x y h:
    case P.Stop{+n, _, +us, +s} P.Stop{+p, +g, +vs, +t} h:
      Lf.less(n, c, us, s, fs, p, g, vs, t, h)

# the run to the aim a has these steps left at x
def Floor(a: Wk.Aim, +x: P.Stop) -> Data:
  match a:
    case Wk.Aim.stop{+g}:
      Gc.Le(Left(g), Left(x))
    case _:
      Unit

def floor.up(a: Wk.Aim, +x: P.Stop, +y: P.Stop, +e: {Left(x) == 1n+Left(y) : Nat}, h: Floor(a, y)) -> Floor(a, x):
  match a h:
    case Wk.Aim.stop{+g} h:
      %Equal.sym(Nat, Left(x), 1n+Left(y), e) : Gc.Le(Left(g), _)
      K.le.succ(Left(g), Left(y), h)
    case Wk.Aim.last{_, _} _:
      Unit{}
    case Wk.Aim.trap{} _:
      Unit{}

def floor.over(a: Wk.Aim, +x: Hs.Spot, +q: Ck.Rule, +ev: I.Env, h: Hs.Over(a, x, q, ev)) -> Floor(a, Hs.Spot.stop(x, ev)):
  match a h:
    case Wk.Aim.stop{+g} h:
      %h : Gc.Le(Left(_), Left(Hs.Spot.stop(x, ev)))
      K.le.refl(Left(Hs.Spot.stop(x, ev)))
    case Wk.Aim.last{_, _} _:
      Unit{}
    case Wk.Aim.trap{} _:
      Unit{}

def floor.alt(-A: Data, +a: Wk.Aim, +q: Ck.Rule, +ev: I.Env, +x: Hs.Spot, +y: Hs.Spot, +how: Isq.How, +c: Nt.Ins, +cd: Hs.Spot.code(x, c, q, ev), +h: Hs.Gone(how, y, ev, Hs.Spot.tags(x, c, q, ev)), f: Floor(a, Hs.Spot.stop(y, ev))) -> Floor(a, Hs.Spot.stop(x, ev)):
  floor.up(a, Hs.Spot.stop(x, ev), Hs.Spot.stop(y, ev), less(I.Env.fs(ev), Hs.Spot.stop(x, ev), Hs.Spot.stop(y, ev), c, K.p2.snd(Code.at(I.Env.fs(ev), Hs.Spot.stop(x, ev), c), Goes(I.Env.fs(ev), Hs.Spot.stop(x, ev), c, Hs.Spot.stop(y, ev)), hop(how, q, ev, x, y, c, cd, h))), f)

def floor(as: Tr.Acts(), +a: Wk.Aim, +q: Ck.Rule, +ev: I.Env, +two: Nat, +x: Hs.Spot, +d: S.Cpu, +v: Mm.Buffers, h: Hs.Hops(as, a, q, ev, two, x, d, v)) -> Floor(a, Hs.Spot.stop(x, ev)):
  match as h:
    case Nil{} h:
      floor.over(a, x, q, ev, h)
    case Con{Tr.Act.host{+w}, +rest} h:
      floor(rest, a, q, ev, two, x, d, w, h)
    case Con{Tr.Act.bulk{+d1, +u}, +rest} h:
      floor(rest, a, q, ev, two, x, d1, u, h)
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Inl{Tuple{_, h}}}}:
      floor(rest, a, q, ev, two, x, d1, u, h)
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Inr{Tuple{+how, Tuple{+y, Tuple{+c, Tuple{Tuple{+cd, +g}, Tuple{_, h}}}}}}}}:
      floor.alt(Unit, a, q, ev, x, y, how, c, cd, g, floor(rest, a, q, ev, two, y, d1, u, h))

# The next place
# --------------

def Tail.stop(r: Nt.Res, +d: P.Stop) -> P.Stop:
  match r:
    case Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.fun{+f}, +ws}, 1n+(+p)}, +s}:
      P.Stop{p, f, ws, s}
    case _:
      d

def tail.stop(x: P.Stop, +d: P.Stop) -> {Tail.stop(Tail(x), d) == x : P.Stop}:
  match x:
    case P.Stop{_, _, _, _}:
      {==}

def tail.is(x: P.Stop) -> {Is.tail(Tail(x)) == True{} : Bool}:
  match x:
    case P.Stop{_, _, _, _}:
      {==}

def tails(+x: P.Stop, +y: P.Stop, e: {Tail(x) == Tail(y) : Nt.Res}) -> {x == y : P.Stop}:
  Equal.trans(P.Stop, x, Tail.stop(Tail(x), x), y, Equal.sym(P.Stop, Tail.stop(Tail(x), x), x, tail.stop(x, x)), Equal.trans(P.Stop, Tail.stop(Tail(x), x), Tail.stop(Tail(y), x), y, Equal.cong(Nt.Res, P.Stop, r => Tail.stop(r, x), Tail(x), Tail(y), e), tail.stop(y, x)))

def code.one(+fs: P.Fs(), x: P.Stop, +c: Nt.Ins, +d: Nt.Ins, a: Code.at(fs, x, c), b: Code.at(fs, x, d)) -> {c == d : Nt.Ins}:
  match x a b:
    case P.Stop{_, +f, +us, _} a b:
      K.some.inj(Nt.Ins, c, d, Equal.trans(Maybe<&2, Nt.Ins>, Some{c}, Wk.Code(f, us, fs), Some{d}, Equal.sym(Maybe<&2, Nt.Ins>, Wk.Code(f, us, fs), Some{c}, a), b))

def Next(ks: List<&2, P.Stop>, +a: Wk.Aim, +fs: P.Fs(), +y: Rt.Layout, +lq: Gc.Lim, +x: P.Stop) -> Data:
  match ks:
    case Nil{}:
      Empty
    case Con{_, rest}:
      Gc.And(Good(y, lq, x), Way(rest, a, fs, y, lq, x))

def not.less(-X: Type, +n: Nat, h: Gc.Le(1n+n, n)) -> X:
  K.ft(X, Equal.trans(Bool, True{}, Nat.is_le(1n+n, n), False{}, Equal.sym(Bool, Nat.is_le(1n+n, n), True{}, h), Nx.succ.not(n)))

def last.not(-X: Type, a: Wk.Aim, +fs: P.Fs(), +x: P.Stop, +z: P.Stop, +c: Nt.Ins, +cd: Code.at(fs, x, c), +go: Goes(fs, x, c, z), fl: Floor(a, z), h: Last(a, fs, x)) -> X:
  match a fl h:
    case Wk.Aim.stop{+g} fl +h:
      not.less(X, Left(z), (%less(fs, x, z, c, go) : Gc.Le(_, Left(z)); (%Equal.sym(P.Stop, x, g, h) : Gc.Le(Left(_), Left(z)); fl)))
    case Wk.Aim.last{_, _} _ Tuple{+d, Tuple{+cd2, +n}}:
      K.ft(X, Equal.trans(Bool, True{}, Is.tail(Run.at(fs, x, c)), False{}, Equal.sym(Bool, Is.tail(Run.at(fs, x, c)), True{}, (%Equal.sym(Nt.Res, Run.at(fs, x, c), Tail(z), go) : {Is.tail(_) == True{} : Bool}; tail.is(z))), (%code.one(fs, x, d, c, cd2, cd) : {Is.tail(Run.at(fs, x, _)) == False{} : Bool}; n)))
    case Wk.Aim.trap{} _ Tuple{+d, Tuple{+cd2, +n}}:
      K.ft(X, Equal.trans(Bool, True{}, Is.tail(Run.at(fs, x, c)), False{}, Equal.sym(Bool, Is.tail(Run.at(fs, x, c)), True{}, (%Equal.sym(Nt.Res, Run.at(fs, x, c), Tail(z), go) : {Is.tail(_) == True{} : Bool}; tail.is(z))), (%code.one(fs, x, d, c, cd2, cd) : {Is.tail(Run.at(fs, x, _)) == False{} : Bool}; n)))

# LEMMA
def next(ks: List<&2, P.Stop>, +a: Wk.Aim, +fs: P.Fs(), +y: Rt.Layout, +lq: Gc.Lim, +x: P.Stop, +z: P.Stop, +c: Nt.Ins, +cd: Code.at(fs, x, c), +go: Goes(fs, x, c, z), fl: Floor(a, z), w: Way(ks, a, fs, y, lq, x)) -> Next(ks, a, fs, y, lq, z):
  match ks w:
    case Nil{} w:
      last.not(Empty, a, fs, x, z, c, cd, go, fl, w)
    case Con{+k, +rest} Tuple{+d, Tuple{Tuple{+cd2, +go2}, Tuple{g, w}}}:
      +e = {tails(k, z, Equal.trans(Nt.Res, Tail(k), Run.at(fs, x, c), Tail(z), Equal.sym(Nt.Res, Run.at(fs, x, c), Tail(k), (%code.one(fs, x, d, c, cd2, cd) : {Run.at(fs, x, _) == Tail(k) : Nt.Res}; go2)), go)) : {k == z : P.Stop}}
      ((%e : Good(y, lq, _); g), (%e : Way(rest, a, fs, y, lq, _); w))

# The turn to the start of a function
# -----------------------------------

def back.zero(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Tu.Turn.back(two, d, v, d1, u, 0)) -> Tr.Backs(False{}, two, d, v):
  (+vs, (+ws, (a, (b, (_, e))))) = h
  (vs, (ws, (u, (0, (a, (b, (e, {==})))))))

def inside.step(+q: Ck.Rule, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Hs.Inside(q, two, d, v, d1, u)) -> Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs)):
  (+us, (+m, (+ws, (((f, w), ((_, t), _)), _)))) = h
  (N.Turn.half(ws, u), (us, (ws, (f, (t, (w, {==}))))))

def jump.step(+how: Isq.How, +q: Ck.Rule, +n: Lr.Nums, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Hs.Jump(how, q, n, two, d, v, d1, u)) -> Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs)):
  (+us, (+m, (+ws, (((f, w), ((_, t), _)), _)))) = h
  (N.Turn.half(ws, u), (us, (ws, (f, (t, (w, {==}))))))

def buffers.one(+d: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +ks: N.Halfs(), h: Tr.One(d, u, hs, d2, w, ks)) -> {u == w : Mm.Buffers}:
  (_, (e, _)) = h
  e

def six.at(-X: Type, +u: Mm.Buffers, +u2: Mm.Buffers, +cm: S.Control.is(u, 0, 0), +e: {Me.Read(u2, 0, 0) == Some{6} : Maybe<&2, U32>}, +q: {u == u2 : Mm.Buffers}) -> X:
  Ov.six.not(X, u2, 0, {==}, e, (%q : S.Control.is(_, 0, 0); cm))

def six.zero(-X: Type, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +cm: S.Control.is(u, 0, 0), s: Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs)), h: Tu.Traps(two, d, v)) -> X:
  match s h:
    case Tuple{+gs, +s} Tuple{+d2, Tuple{+u2, Tuple{+ks, Tuple{+s2, +e}}}}:
      six.at(X, u, u2, cm, e, buffers.one(d1, u, gs, d2, u2, ks, Tr.step.one(Tr.Act.turn{}, two, d, v, d1, u, gs, d2, u2, ks, s, s2)))

def kind.not(-X: Type, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +cm: S.Control.is(u, 0, 0), +b: Tr.Backs(True{}, two, d, v), s: Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs)), h: Hk.Goal(two, d, v, d1, u)) -> X:
  match h:
    case Tuple{Inl{z}, _}:
      Tr.backs.not(X, two, d, v, b, back.zero(two, d, v, d1, u, z))
    case Tuple{Inr{t}, _}:
      six.zero(X, two, d, v, d1, u, cm, s, t)

# the lane is at a place with registers in the limit
def Arrived(+y: Rt.Layout, +lq: Gc.Lim, +ev: I.Env, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Hs.Spot, z => Gc.And(Good(y, lq, Hs.Spot.stop(z, ev)), Hs.Spot.begins(z, ev, d, v)))

# one turn of Hops
def Turn(+rest: Tr.Acts(), +a: Wk.Aim, +q: Ck.Rule, +ev: I.Env, +two: Nat, +x: Hs.Spot, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And(Hs.Inside(q, two, d, v, d1, u), Hs.Hops(rest, a, q, ev, two, x, d1, u)),
    Hp.Ex(Isq.How, how => Hp.Ex(Hs.Spot, y => Hp.Ex(Nt.Ins, c => Gc.And(Gc.And(Hs.Spot.code(x, c, q, ev), Hs.Gone(how, y, ev, Hs.Spot.tags(x, c, q, ev))), Gc.And(Gc.And(Hs.Jump(how, q, I.Env.n(I.Env.at(ev, Hs.Spot.f(x))), two, d, v, d1, u), Hs.Spot.begins(y, ev, d1, u)), Hs.Hops(rest, a, q, ev, two, y, d1, u)))))))

def turn.step(+rest: Tr.Acts(), +a: Wk.Aim, +q: Ck.Rule, +ev: I.Env, +two: Nat, +x: Hs.Spot, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Turn(rest, a, q, ev, two, x, d, v, d1, u)) -> Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs)):
  match h:
    case Inl{Tuple{h, _}}:
      inside.step(q, two, d, v, d1, u, h)
    case Inr{Tuple{+how, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{h, _}, _}}}}}}:
      jump.step(how, q, I.Env.n(I.Env.at(ev, Hs.Spot.f(x))), two, d, v, d1, u, h)

def went(+ks: List<&2, P.Stop>, +a: Wk.Aim, +ev: I.Env, +y: Rt.Layout, +lq: Gc.Lim, +z: Hs.Spot, +d1: S.Cpu, +u: Mm.Buffers, b: Hs.Spot.begins(z, ev, d1, u), h: Next(ks, a, I.Env.fs(ev), y, lq, Hs.Spot.stop(z, ev))) -> Arrived(y, lq, ev, d1, u):
  match ks h:
    case Nil{} h:
      Empty.absurd(Arrived(y, lq, ev, d1, u), h)
    case Con{_, _} Tuple{g, _}:
      (z, (g, b))

# the turn is the last one, and comes to the start of a function of the program
def lands(al: Alive.law(), +ks: List<&2, P.Stop>, +rest: Tr.Acts(), +a: Wk.Aim, +q: Ck.Rule, +ev: I.Env, +two: Nat, +x: Hs.Spot, +y: Rt.Layout, +lq: Gc.Lim, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +cm: S.Control.is(u, 0, 0), +b: Tr.Backs(True{}, two, d, v),
  s: Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs)), w: Way(ks, a, I.Env.fs(ev), y, lq, Hs.Spot.stop(x, ev)), h: Turn(rest, a, q, ev, two, x, d, v, d1, u)) -> Arrived(y, lq, ev, d1, u):
  match h:
    case Inl{Tuple{h, _}}:
      kind.not(Arrived(y, lq, ev, d1, u), two, d, v, d1, u, cm, b, s, Hk.inside(q, two, d, v, d1, u, al(q)(two)(d)(v)(d1)(u)(h)))
    case Inr{Tuple{+how, Tuple{+z, Tuple{+c, Tuple{Tuple{+cd, +g}, Tuple{Tuple{_, be}, h}}}}}}:
      +k = hop(how, q, ev, x, z, c, cd, g)
      went(ks, a, ev, y, lq, z, d1, u, be, next(ks, a, I.Env.fs(ev), y, lq, Hs.Spot.stop(x, ev), Hs.Spot.stop(z, ev), c, K.p2.fst(Code.at(I.Env.fs(ev), Hs.Spot.stop(x, ev), c), Goes(I.Env.fs(ev), Hs.Spot.stop(x, ev), c, Hs.Spot.stop(z, ev)), k),
        K.p2.snd(Code.at(I.Env.fs(ev), Hs.Spot.stop(x, ev), c), Goes(I.Env.fs(ev), Hs.Spot.stop(x, ev), c, Hs.Spot.stop(z, ev)), k), floor(rest, a, q, ev, two, z, d1, u, h), w))

def moves(+ks: List<&2, P.Stop>, +rest: Tr.Acts(), +a: Wk.Aim, +q: Ck.Rule, +ev: I.Env, +two: Nat, +x: Hs.Spot, +z: Hs.Spot, +y: Rt.Layout, +lq: Gc.Lim, +c: Nt.Ins, +d1: S.Cpu, +u: Mm.Buffers, +k: Gc.And(Code.at(I.Env.fs(ev), Hs.Spot.stop(x, ev), c), Goes(I.Env.fs(ev), Hs.Spot.stop(x, ev), c, Hs.Spot.stop(z, ev))), h: Hs.Hops(rest, a, q, ev, two, z, d1, u),
  w: Way(ks, a, I.Env.fs(ev), y, lq, Hs.Spot.stop(x, ev))) -> Next(ks, a, I.Env.fs(ev), y, lq, Hs.Spot.stop(z, ev)):
  next(ks, a, I.Env.fs(ev), y, lq, Hs.Spot.stop(x, ev), Hs.Spot.stop(z, ev), c, K.p2.fst(Code.at(I.Env.fs(ev), Hs.Spot.stop(x, ev), c), Goes(I.Env.fs(ev), Hs.Spot.stop(x, ev), c, Hs.Spot.stop(z, ev)), k),
    K.p2.snd(Code.at(I.Env.fs(ev), Hs.Spot.stop(x, ev), c), Goes(I.Env.fs(ev), Hs.Spot.stop(x, ev), c, Hs.Spot.stop(z, ev)), k), floor(rest, a, q, ev, two, z, d1, u, h), w)

# the way goes on behind the acts
def More(r: Tr.Acts(), all: Bool) -> Bool:
  match r all:
    case Nil{} False{}:
      False{}
    case _ _:
      True{}

def clear.turn(r: Tr.Acts(), all: Bool, +n: Lr.Nums, +fns: List<&2, Nt.Fn>, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +m: {More(r, all) == True{} : Bool}, h: Wy.Clear.at(Tr.Act.turn{}, r, all, n, fns, two, d, v, d1)) -> Wy.Clear.turn(n, fns, two, d, v, d1):
  match r all m h:
    case Nil{} False{} m _:
      K.ff(Wy.Clear.turn(n, fns, two, d, v, d1), m)
    case Nil{} True{} _ h:
      h
    case Con{_, _} False{} _ h:
      h
    case Con{_, _} True{} _ h:
      h

def back.of(+n: Lr.Nums, +fns: List<&2, Nt.Fn>, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +en: {Wy.Enters(n, fns, d1) == True{} : Bool}, h: Wy.Clear.turn(n, fns, two, d, v, d1)) -> Tr.Backs(True{}, two, d, v):
  match h:
    case Tuple{Inl{no}, _}:
      K.ft(Tr.Backs(True{}, two, d, v), Equal.trans(Bool, True{}, Wy.Enters(n, fns, d1), False{}, Equal.sym(Bool, Wy.Enters(n, fns, d1), True{}, en), no))
    case Tuple{Inr{b}, _}:
      b

def clear.to(+r: Tr.Acts(), +all: Bool, +n: Lr.Nums, +fns: List<&2, Nt.Fn>, +two: Nat, +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +ks: N.Halfs(), o: Tr.One(d, u, gs, d2, u2, ks), h: Wy.Clear(r, all, n, fns, two, d, u)) -> Wy.Clear(r, all, n, fns, two, d2, u2):
  match o:
    case Tuple{+a, Tuple{+b, _}}:
      %a : Wy.Clear(r, all, n, fns, two, _, u2)
      %b : Wy.Clear(r, all, n, fns, two, d, _)
      h

def at.to(+r: Tr.Acts(), +all: Bool, +n: Lr.Nums, +fns: List<&2, Nt.Fn>, +two: Nat, +d0: S.Cpu, +v0: Mm.Buffers, +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +ks: N.Halfs(), o: Tr.One(d, u, gs, d2, u2, ks), h: Wy.Clear.at(Tr.Act.turn{}, r, all, n, fns, two, d0, v0, d)) -> Wy.Clear.at(Tr.Act.turn{}, r, all, n, fns, two, d0, v0, d2):
  match o:
    case Tuple{+a, _}:
      (%a : Wy.Clear.at(Tr.Act.turn{}, r, all, n, fns, two, d0, v0, _); h)

def track.to(+r: Tr.Acts(), +two: Nat, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +ks: N.Halfs(), o: Tr.One(d, u, gs, d2, u2, ks), h: Tr.Track(r, two, d, u, zh, vh, hh)) -> Tr.Track(r, two, d2, u2, zh, vh, hh):
  match o:
    case Tuple{+a, Tuple{+b, _}}:
      %a : Tr.Track(r, two, _, u2, zh, vh, hh)
      %b : Tr.Track(r, two, d, _, zh, vh, hh)
      h

def arrived.to(+y: Rt.Layout, +lq: Gc.Lim, +ev: I.Env, +d: S.Cpu, +u: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +a: {zh == d : S.Cpu}, +b: {vh == u : Mm.Buffers}, h: Arrived(y, lq, ev, d, u)) -> Arrived(y, lq, ev, zh, vh):
  %Equal.sym(S.Cpu, zh, d, a) : Arrived(y, lq, ev, _, vh)
  %Equal.sym(Mm.Buffers, vh, u, b) : Arrived(y, lq, ev, d, _)
  h

def known(+d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +e: S.Cpu, +y: Mm.Buffers, h: Gc.And({d1 == e : S.Cpu}, Gc.And({u == y : Mm.Buffers}, {gs == Nil{} : N.Halfs()}))) -> Tr.One(d1, u, gs, e, y, Nil{}):
  h

# the end of the track, with its forks out of sight
def Trk(+r: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  Hp.Ex(N.Halfs(), hh => Tr.Track(r, two, d, v, zh, vh, hh))

# a step that is known
def Kn(a: Tr.Act, +d: S.Cpu, +e: S.Cpu, +y: Mm.Buffers) -> Data:
  match a:
    case Tr.Act.turn{}:
      Empty
    case Tr.Act.host{+w}:
      Gc.And({e == d : S.Cpu}, {y == w : Mm.Buffers})
    case Tr.Act.bulk{+d3, +w}:
      Gc.And({e == d3 : S.Cpu}, {y == w : Mm.Buffers})

def kn.step(a: Tr.Act, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +e: S.Cpu, +y: Mm.Buffers, k: Kn(a, d, e, y), s: Tr.Step(a, two, d, v, d1, u, gs)) -> Tr.One(d1, u, gs, e, y, Nil{}):
  match a k s:
    case Tr.Act.turn{} k _:
      Empty.absurd(Tr.One(d1, u, gs, e, y, Nil{}), k)
    case Tr.Act.host{+w} Tuple{+a1, +b1} Tuple{Tuple{+a2, Tuple{+b2, c}}, _}:
      (Equal.trans(S.Cpu, d1, d, e, a2, Equal.sym(S.Cpu, e, d, a1)), (Equal.trans(Mm.Buffers, u, w, y, b2, Equal.sym(Mm.Buffers, y, w, b1)), c))
    case Tr.Act.bulk{+d3, +w} Tuple{+a1, +b1} Tuple{Tuple{+a2, Tuple{+b2, c}}, _}:
      (Equal.trans(S.Cpu, d1, d3, e, a2, Equal.sym(S.Cpu, e, d3, a1)), (Equal.trans(Mm.Buffers, u, w, y, b2, Equal.sym(Mm.Buffers, y, w, b1)), c))

def trk.kn(+a: Tr.Act, +rest: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, k: Kn(a, d, e, y), t: Trk(Con{a, rest}, two, d, v, zh, vh)) -> Trk(rest, two, e, y, zh, vh):
  (_, (+d1, (+u, (+gs, (+ks, (s, (_, t))))))) = t
  (ks, track.to(rest, two, zh, vh, ks, d1, u, gs, e, y, Nil{}, kn.step(a, two, d, v, d1, u, gs, e, y, k, s), t))

def clear.kn(+a: Tr.Act, +rest: Tr.Acts(), +all: Bool, +n: Lr.Nums, +fns: List<&2, Nt.Fn>, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, k: Kn(a, d, e, y), t: Wy.Clear(Con{a, rest}, all, n, fns, two, d, v)) -> Wy.Clear(rest, all, n, fns, two, e, y):
  (+d1, (+u, (+gs, (s, (_, t))))) = t
  clear.to(rest, all, n, fns, two, d1, u, gs, e, y, Nil{}, kn.step(a, two, d, v, d1, u, gs, e, y, k, s), t)

def trk.turn(+rest: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, k: Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.turn{}, two, d, v, e, y, gs)), t: Trk(Con{Tr.Act.turn{}, rest}, two, d, v, zh, vh)) -> Trk(rest, two, e, y, zh, vh):
  (+g2, k) = k
  (_, (+d1, (+u, (+gs, (+ks, (s, (_, t))))))) = t
  (ks, track.to(rest, two, zh, vh, ks, d1, u, gs, e, y, g2, Tr.step.one(Tr.Act.turn{}, two, d, v, d1, u, gs, e, y, g2, s, k), t))

def clear.turn.on(+rest: Tr.Acts(), +all: Bool, +n: Lr.Nums, +fns: List<&2, Nt.Fn>, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, k: Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.turn{}, two, d, v, e, y, gs)), t: Wy.Clear(Con{Tr.Act.turn{}, rest}, all, n, fns, two, d, v)) ->
  Gc.And(Wy.Clear.at(Tr.Act.turn{}, rest, all, n, fns, two, d, v, e), Wy.Clear(rest, all, n, fns, two, e, y)):
  (+g2, k) = k
  (+d1, (+u, (+gs, (s, (c, t))))) = t
  +o = Tr.step.one(Tr.Act.turn{}, two, d, v, d1, u, gs, e, y, g2, s, k)
  (at.to(rest, all, n, fns, two, d, v, d1, u, gs, e, y, g2, o, c), clear.to(rest, all, n, fns, two, d1, u, gs, e, y, g2, o, t))

def clear.fst(+r: Tr.Acts(), +all: Bool, +n: Lr.Nums, +fns: List<&2, Nt.Fn>, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, h: Gc.And(Wy.Clear.at(Tr.Act.turn{}, r, all, n, fns, two, d, v, e), Wy.Clear(r, all, n, fns, two, e, y))) -> Wy.Clear.at(Tr.Act.turn{}, r, all, n, fns, two, d, v, e):
  (a, _) = h
  a

def clear.snd(+r: Tr.Acts(), +all: Bool, +n: Lr.Nums, +fns: List<&2, Nt.Fn>, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, h: Gc.And(Wy.Clear.at(Tr.Act.turn{}, r, all, n, fns, two, d, v, e), Wy.Clear(r, all, n, fns, two, e, y))) -> Wy.Clear(r, all, n, fns, two, e, y):
  (_, a) = h
  a

# the turn is the last one of the way
def final(al: Alive.law(), +ks: List<&2, P.Stop>, +r: Tr.Acts(), +all: Bool, +fns: List<&2, Nt.Fn>, +a: Wk.Aim, +q: Ck.Rule, +ev: I.Env, +two: Nat, +x: Hs.Spot, +y: Rt.Layout, +lq: Gc.Lim, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers,
  +cm: S.Control.is(vh, 0, 0), +en: {Wy.Enters(I.Env.n(ev), fns, zh) == True{} : Bool}, +m: {More(r, all) == True{} : Bool}, +h: Turn(r, a, q, ev, two, x, d, v, d1, u), t: Trk(Nil{}, two, d1, u, zh, vh), cl: Wy.Clear.at(Tr.Act.turn{}, r, all, I.Env.n(ev), fns, two, d, v, d1), w: Way(ks, a, I.Env.fs(ev), y, lq, Hs.Spot.stop(x, ev))) -> Arrived(y, lq, ev, zh, vh):
  (_, (+ed, (+eu, _))) = t
  arrived.to(y, lq, ev, d1, u, zh, vh, ed, eu, lands(al, ks, r, a, q, ev, two, x, y, lq, d, v, d1, u, (%eu : S.Control.is(_, 0, 0); cm), back.of(I.Env.n(ev), fns, two, d, v, d1, (%ed : {Wy.Enters(I.Env.n(ev), fns, _) == True{} : Bool}; en), clear.turn(r, all, I.Env.n(ev), fns, two, d, v, d1, m, cl)),
    turn.step(r, a, q, ev, two, x, d, v, d1, u, h), w, h))

# LEMMA
def walk(as: Tr.Acts(), al: Alive.law(), ks: List<&2, P.Stop>, +r: Tr.Acts(), +all: Bool, +fns: List<&2, Nt.Fn>, +a: Wk.Aim, +q: Ck.Rule, +ev: I.Env, +two: Nat, +x: Hs.Spot, +y: Rt.Layout, +lq: Gc.Lim, +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers,
  +cm: S.Control.is(vh, 0, 0), +en: {Wy.Enters(I.Env.n(ev), fns, zh) == True{} : Bool}, +m: {More(r, all) == True{} : Bool}, +lt: {Tr.Ends.turn(as) == True{} : Bool}, +h: Hs.Hops(Tr.Join(as, r), a, q, ev, two, x, d, v), t: Trk(as, two, d, v, zh, vh), cl: Wy.Clear(Tr.Join(as, r), all, I.Env.n(ev), fns, two, d, v), w: Way(ks, a, I.Env.fs(ev), y, lq, Hs.Spot.stop(x, ev))) -> Arrived(y, lq, ev, zh, vh):
  match as ks lt h w:
    case Nil{} _ lt _ _:
      K.ff(Arrived(y, lq, ev, zh, vh), lt)
    case Con{Tr.Act.host{+w0}, +rest} +ks lt h w:
      walk(rest, al, ks, r, all, fns, a, q, ev, two, x, y, lq, d, w0, zh, vh, cm, en, m, lt, h, trk.kn(Tr.Act.host{w0}, rest, two, d, v, zh, vh, d, w0, ({==}, {==}), t), clear.kn(Tr.Act.host{w0}, Tr.Join(rest, r), all, I.Env.n(ev), fns, two, d, v, d, w0, ({==}, {==}), cl), w)
    case Con{Tr.Act.bulk{+d1, +u}, +rest} +ks lt h w:
      walk(rest, al, ks, r, all, fns, a, q, ev, two, x, y, lq, d1, u, zh, vh, cm, en, m, lt, h, trk.kn(Tr.Act.bulk{d1, u}, rest, two, d, v, zh, vh, d1, u, ({==}, {==}), t), clear.kn(Tr.Act.bulk{d1, u}, Tr.Join(rest, r), all, I.Env.n(ev), fns, two, d, v, d1, u, ({==}, {==}), cl), w)
    case Con{Tr.Act.turn{}, Nil{}} +ks _ Tuple{+d1, Tuple{+u, +h}} w:
      +s = turn.step(r, a, q, ev, two, x, d, v, d1, u, h)
      final(al, ks, r, all, fns, a, q, ev, two, x, y, lq, d, v, d1, u, zh, vh, cm, en, m, h, trk.turn(Nil{}, two, d, v, zh, vh, d1, u, s, t), clear.fst(r, all, I.Env.n(ev), fns, two, d, v, d1, u, clear.turn.on(r, all, I.Env.n(ev), fns, two, d, v, d1, u, s, cl)), w)
    case Con{Tr.Act.turn{}, Con{+b, +r2}} +ks lt Tuple{+d1, Tuple{+u, Inl{Tuple{+i, +h}}}} w:
      +s = inside.step(q, two, d, v, d1, u, i)
      +rr = {Tr.Join(Con{b, r2}, r) : Tr.Acts()}
      walk(Con{b, r2}, al, ks, r, all, fns, a, q, ev, two, x, y, lq, d1, u, zh, vh, cm, en, m, lt, h, trk.turn(Con{b, r2}, two, d, v, zh, vh, d1, u, s, t), clear.snd(rr, all, I.Env.n(ev), fns, two, d, v, d1, u, clear.turn.on(rr, all, I.Env.n(ev), fns, two, d, v, d1, u, s, cl)), w)
    case Con{Tr.Act.turn{}, Con{+b, +r2}} Nil{} _ Tuple{+d1, Tuple{+u, Inr{Tuple{+how, Tuple{+z, Tuple{+c, Tuple{Tuple{+cd, +g}, Tuple{_, +h}}}}}}}} w:
      +k = hop(how, q, ev, x, z, c, cd, g)
      Empty.absurd(Arrived(y, lq, ev, zh, vh), moves(Nil{}, Tr.Join(Con{b, r2}, r), a, q, ev, two, x, z, y, lq, c, d1, u, k, h, w))
    case Con{Tr.Act.turn{}, Con{+b, +r2}} Con{+k0, +ks2} lt Tuple{+d1, Tuple{+u, Inr{Tuple{+how, Tuple{+z, Tuple{+c, Tuple{Tuple{+cd, +g}, Tuple{Tuple{+j, _}, +h}}}}}}}} w:
      +k = hop(how, q, ev, x, z, c, cd, g)
      +s = jump.step(how, q, I.Env.n(I.Env.at(ev, Hs.Spot.f(x))), two, d, v, d1, u, j)
      +rr = {Tr.Join(Con{b, r2}, r) : Tr.Acts()}
      walk(Con{b, r2}, al, ks2, r, all, fns, a, q, ev, two, z, y, lq, d1, u, zh, vh, cm, en, m, lt, h, trk.turn(Con{b, r2}, two, d, v, zh, vh, d1, u, s, t), clear.snd(rr, all, I.Env.n(ev), fns, two, d, v, d1, u, clear.turn.on(rr, all, I.Env.n(ev), fns, two, d, v, d1, u, s, cl)),
        K.p2.snd(Good(y, lq, Hs.Spot.stop(z, ev)), Way(ks2, a, I.Env.fs(ev), y, lq, Hs.Spot.stop(z, ev)), moves(Con{k0, ks2}, rr, a, q, ev, two, x, z, y, lq, c, d1, u, k, h, w)))
