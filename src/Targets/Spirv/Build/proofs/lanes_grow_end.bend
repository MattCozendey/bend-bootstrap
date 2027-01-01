# The whole state between two dispatches stays when the host answers
# ==================================================================
#
# What N.Between.far says of the buffers that the last dispatch left, it says of those after the host's answer: the turn, the epoch and what the lanes do are the same. Only how far the first lane is in its call may be one
# turn more (Q.Ix): then the host did what this turn asked.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_host.bend as H
import ./lanes_grow.bend as Q
import ./lanes_grow_goes.bend as Go
import ./lanes_grow_state.bend as A
import ./lanes_grow_first.bend as F
import ./lanes_grow_halt.bend as Ha
import ./lanes_grow_loaded.bend as Lo
import ./lanes_grow_lines.bend as Li
import ./lanes_calm.bend as Cm
import ./lanes_used.bend as Us

def Turn(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Q.Host, +e: U32, +w: Nat) -> N.Turn:
  N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}

# The modes
# ---------

def calms(k: Nat, +l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +n: A.Ended(l, r, two, bs, cs), +hk: Gc.Le(1n+k, 64n), h: N.Lanes.calm(k, 0n, bs, two, e)) -> N.Lanes.calm(k, 0n, cs, two, e):
  match k hk h:
    case 0n _ _:
      Unit{}
    case 1n++p +hk Tuple{Inl{a}, _}:
      K.ff(N.Lanes.calm(1n+p, 0n, cs, two, e), a)
    case 1n++p +hk Tuple{Inr{a}, d}:
      +lt = {K.le.lt(1n+p, 64n, hk) : {Nat.is_lt(1n+p, 64n) == True{} : Bool}}
      (Inr{Cm.lane(bs, cs, two, e, 1n+p, +x => b => A.lane.link(l, r, two, bs, cs, 1n+p, 47n, x, n, lt, {==}, Q.loose.no(Nat.is_eq(1n+p, l), Q.Is.link(47n), {==}), b),
        b => A.lane.link(l, r, two, bs, cs, 1n+p, 17n, 0, n, lt, {==}, Q.loose.no(Nat.is_eq(1n+p, l), Q.Is.link(17n), {==}), b), b => A.lane.link(l, r, two, bs, cs, 1n+p, 104n, 0, n, lt, {==}, Q.loose.no(Nat.is_eq(1n+p, l), Q.Is.link(104n), {==}), b), a)},
        calms(p, l, r, two, bs, cs, e, n, K.le.trans(1n+p, 2n+p, 64n, K.le.succ(1n+p, 1n+p, K.le.refl(1n+p)), hk), d))

def mode(+o: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +ts: A.Tasks(), +m: U32, +n: A.Ended(0n, r, two, bs, cs), +ho: Gc.Le(o, 64n), h: N.Mode.now(bs, two, Me.Bit(Q.Bank(r)), e, ts, o, m)) -> N.Mode.now(cs, two, Me.Bit(Q.Bank(r)), e, ts, o, m):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, Tuple{c, d}}}:
      Inr{(a, (F.quiets(o, 0n, r, two, bs, cs, Q.Bank(r), e, n, ho, c), calms(63n, 0n, r, two, bs, cs, e, n, {==}, d)))}

def echo(+o: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +i: Q.Sim(True{}, r, two, bs, cs), h: N.Echo.first(o, bs, two, b)) -> N.Echo.first(o, cs, two, b):
  match h:
    case Inl{a}:
      Inl{Q.link(True{}, r, two, bs, cs, 104n, 0, i, {==}, {==}, a)}
    case Inr{Tuple{+id, a}}:
      Inr{(id, Q.link(True{}, r, two, bs, cs, 104n, U32.add(S.Bytes(id), U32.shln(U32.add(2, Bool.pick(U32, Nat.is_eq(o, 0n), b, N.Other(b))), 2n)), i, {==}, {==}, a))}

# The banks
# ---------

# the word that the first lane has for all lanes of the class of l
def Classes(k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++p:
      Nat.is_lt(U32.to_nat(U32.add(G.At.away(), S.Class(1n+p))), 128n) && Classes(p)

def class(+r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +q: U32, +y: U32, +i: Q.Sim(True{}, r, two, bs, cs), +hq: {Nat.is_lt(U32.to_nat(q), 128n) == True{} : Bool}, h: S.Link.is(bs, two, q, y)) -> S.Link.is(cs, two, q, y):
  %Equal.sym(U32, q, Gr.U(U32.to_nat(q)), Dv.U32.nat(q)) : S.Link.is(cs, two, _, y)
  Q.link(True{}, r, two, bs, cs, U32.to_nat(q), y, i, K.lt.le(U32.to_nat(q), 128n, hq), {==}, (%Dv.U32.nat(q) : S.Link.is(bs, two, _, y); h))

def bank.of(+b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +x: U32, +i: Q.Sim(True{}, r, two, bs, cs), +hc: {Nat.is_lt(U32.to_nat(U32.add(G.At.away(), S.Class(l))), 128n) == True{} : Bool}, z: Q.Seen(b, r, l, two, v, cs),
  h: Hp.Ex(U32, c => Hp.Ex(U32, y => Gc.And(S.Link.is(v, two, G.At.parity(), c), Gc.And(S.Link.is(bs, two, U32.add(G.At.away(), S.Class(l)), y), {U32.xor(c, y) == x : U32}))))) -> S.Bank.of(cs, two, x, l):
  match z h:
    case Tuple{+u, Tuple{uw, m}} Tuple{+c, Tuple{+y, Tuple{a, Tuple{d, e}}}}:
      (u, (uw, (c, (y, (Q.link(b, r, two, v, u, 48n, c, m, {==}, {==}, a), (class(r, two, bs, cs, U32.add(G.At.away(), S.Class(l)), y, i, hc, d), e))))))

def bank(+r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +x: U32, +n: A.Ended(0n, r, two, bs, cs), +hl: {Nat.is_lt(l, 64n) == True{} : Bool}, +hc: {Nat.is_lt(U32.to_nat(U32.add(G.At.away(), S.Class(l))), 128n) == True{} : Bool}, h: S.Bank.of(bs, two, x, l)) -> S.Bank.of(cs, two, x, l):
  match h:
    case Tuple{+v, Tuple{+vw, a}}:
      bank.of(Nat.is_eq(l, 0n), r, two, v, bs, cs, l, x, A.first(0n, r, two, bs, cs, n), hc, A.seen(0n, r, two, bs, cs, n, l, v, hl, vw), a)

def banks.next(k: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +o: Nat, +w: Nat, +n: A.Ended(0n, r, two, bs, cs), +hk: Gc.Le(1n+k, 64n), +hc: {Classes(k) == True{} : Bool}, h: N.Banks.next(k, bs, two, b, o, w)) -> N.Banks.next(k, cs, two, b, o, w):
  match k hk hc h:
    case 0n _ _ _:
      Unit{}
    case 1n++p +hk +hc Tuple{a, t}:
      +few = Nat.is_lt(U32.to_nat(U32.add(G.At.away(), S.Class(1n+p))), 128n)
      (bank(r, two, bs, cs, 1n+p, N.Bank.next(b, o, w, 1n+p), n, K.le.lt(1n+p, 64n, hk), K.and.l(few, Classes(p), hc), a), banks.next(p, r, two, bs, cs, b, o, w, n, K.le.trans(1n+p, 2n+p, 64n, K.le.succ(1n+p, 1n+p, K.le.refl(1n+p)), hk), K.and.r(few, Classes(p), hc), t))

def banks(+r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +o: Nat, +w: Nat, +n: A.Ended(0n, r, two, bs, cs), +i: Q.Sim(True{}, r, two, bs, cs), h: N.Banks.now(bs, two, b, o, w)) -> N.Banks.now(cs, two, b, o, w):
  match h:
    case Tuple{a, Tuple{c, d}}:
      (a, (Q.link(True{}, r, two, bs, cs, 48n, N.Bank.next(b, o, w, 0n), i, {==}, {==}, c), banks.next(63n, r, two, bs, cs, b, o, w, n, {==}, {==}, d)))

# All lanes at work
# -----------------

def less(w: Nat, h: Gc.Le(1n, w), +hw: Gc.Le(w, 64n)) -> Gc.Le(1n+Nat.sub(w, 1n), 64n):
  match w h hw:
    case 0n h _:
      K.ff((Gc.Le(1n+Nat.sub(0n, 1n), 64n)), h)
    case 1n++p _ +hw:
      (%Equal.sym(Nat, Nat.sub(p, 0n), p, K.sub.zero(p)) : Gc.Le(1n+_, 64n); hw)

def body(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Q.Host, +e: U32, +w: Nat, +a: S.All, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +n: A.Ended(0n, r, N.Prog.two(g), bs, cs), +i: Q.Sim(True{}, r, N.Prog.two(g), bs, cs), +h1: Gc.Le(1n, w), +hw: Gc.Le(w, 64n),
  h: N.Body.far(ix, Turn(g, q, s, r, e, w), w, a, ks, bs, m, p, k, c)) -> N.Body.far(Q.Ix(r, ix), Turn(g, q, s, r, e, w), w, a, ks, cs, m, p, k, c):
  match h:
    case Tuple{y1, Tuple{Tuple{Tuple{y2, yl}, y3}, Tuple{Tuple{y4, Tuple{y5, Tuple{u1, u2}}}, Tuple{y6, Tuple{Tuple{Tuple{y7, y8}, Tuple{y9, ye}}, Tuple{z1, Tuple{z2, z3}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +b = {Me.Bit(Q.Bank(r)) : U32}
      +ts = {N.All.tasks(a) : A.Tasks()}
      (A.others(ix, g, q, s, e, w, w, 0n, r, a, ts, ks, bs, cs, p, k, c, n, hw, h1, y1), (((F.boards(w, 0n, r, two, bs, cs, Q.Bank(r), e, ts, n, hw, y2), Li.all(w, 0n, r, two, bs, cs, b, e, n, hw, yl)), F.pages(Nat.sub(w, 1n), 0n, r, two, bs, cs, Q.Bank(r), e, ks, p, k, c, n, less(w, h1, hw), y3)),
        ((mode(w, r, two, bs, cs, e, ts, m, n, hw, y4), (y5, (F.new(True{}, r, two, bs, cs, m, i, u1), F.asked(True{}, r, two, bs, cs, m, i, u2)))), (F.memory(g, q, ks, True{}, r, bs, cs, m, N.All.check(a), i, y6), (((Q.link(True{}, r, two, bs, cs, 47n, e, i, {==}, {==}, y7), F.asks(True{}, r, two, bs, cs, i, y8)), (F.root.idle(g, ts, ks, True{}, r, bs, cs, i, y9), echo(w, r, two, bs, cs, b, i, ye))),
          (Q.link(True{}, r, two, bs, cs, 49n, m, i, {==}, {==}, z1), (F.pieces(True{}, r, two, bs, cs, m, p, k, c, ks, i, z2), z3)))))))

def works(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Q.Host, +e: U32, +w: Nat, +a: S.All, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(0n, r, N.Prog.two(g), bs, cs), +i: Q.Sim(True{}, r, N.Prog.two(g), bs, cs), +h1: Gc.Le(1n, w), +hw: Gc.Le(w, 64n), h: N.Works.now.far(ix, Turn(g, q, s, r, e, w), a, bs)) ->
  N.Works.now.far(Q.Ix(r, ix), Turn(g, q, s, r, e, w), a, cs):
  match h:
    case Tuple{+ks, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{x, Tuple{f, Tuple{b, aw}}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      (ks, (m, (p, (k, (c, (body(ix, g, q, s, r, e, w, a, ks, bs, cs, m, p, k, c, n, i, h1, hw, x), (F.firsts(0n, r, two, bs, cs, Q.Bank(r), e, w, m, p, k, c, i, f), (banks(r, two, bs, cs, Me.Bit(Q.Bank(r)), w, w, n, i, b),
        Us.away.same(two, w, bs, cs, N.Cells.lanes(ks), N.Cells.lanes(ks), {==}, +z => z0 => Q.link(True{}, r, two, bs, cs, 84n, z, i, {==}, {==}, z0), aw)))))))))

# In a stop
# ---------

def small(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, n: A.Ended(l, r, two, bs, cs)) -> S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))):
  match n:
    case Tuple{sm, _}:
      Q.small(two, sm)

def halts.at(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +r: Q.Host, +c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, +cs: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(N.Prog.two(g)))), z: Q.Seen(True{}, r, 0n, N.Prog.two(g), v, cs),
  h: N.Halts.at.far(ix, g, q, c, ck, v)) -> Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, 0n, N.Prog.two(g), u), N.Halts.at.far(Q.Ix(r, ix), g, q, c, ck, u))):
  match z:
    case Tuple{+u, Tuple{uw, +m}}:
      (u, (uw, Ha.halts(r, ix, g, q, c, good, ck, v, u, fs, m, h)))

def halts(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +r: Q.Host, +c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(0n, r, N.Prog.two(g), bs, cs), +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(N.Prog.two(g)))),
  h: Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 0n, N.Prog.two(g), v), N.Halts.at.far(ix, g, q, c, ck, v)))) -> Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(cs, 0n, N.Prog.two(g), v), N.Halts.at.far(Q.Ix(r, ix), g, q, c, ck, v))):
  match h:
    case Tuple{+v, Tuple{+vw, x}}:
      halts.at(ix, g, q, r, c, good, ck, v, cs, fs, A.seen(0n, r, N.Prog.two(g), bs, cs, n, 0n, v, {==}, vw), x)

# only the program is left, and its call is good
def Good(+a: S.All) -> Type:
  @+c: Ss.Call -> @+ck: Maybe<&2, Ss.Call> -> {a == N.Alone(c, ck) : S.All} -> Ss.T(Ss.Call.is_good(c))

def stops(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Q.Host, +e: U32, +w: Nat, +a: S.All, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(0n, r, N.Prog.two(g), bs, cs), +i: Q.Sim(True{}, r, N.Prog.two(g), bs, cs), +h1: Gc.Le(1n, w), +hw: Gc.Le(w, 64n), good: Good(a), h: N.Stops.now.far(ix, Turn(g, q, s, r, e, w), a, bs)) ->
  N.Stops.now.far(Q.Ix(r, ix), Turn(g, q, s, r, e, w), a, cs):
  match h:
    case Tuple{Tuple{Tuple{+c, Tuple{+ck, Tuple{+x1, x2}}}, Tuple{x3, Tuple{x4, Tuple{Tuple{x5, x6}, Tuple{x7, x8}}}}}, Tuple{f, b}}:
      +two = {N.Prog.two(g) : Nat}
      (((c, (ck, (x1, halts(ix, g, q, r, c, good(c)(ck)(x1), ck, bs, cs, n, small(0n, r, two, bs, cs, n), x2)))), (A.lanes(63n, g, q, s, e, w, w, 0n, r, bs, cs, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, 0, 0, 0, n, hw, h1, {==}, x3), (F.quiets(w, 0n, r, two, bs, cs, Q.Bank(r), e, n, hw, x4),
        ((Q.link(True{}, r, two, bs, cs, 47n, e, i, {==}, {==}, x5), F.asks(True{}, r, two, bs, cs, i, x6)), (Q.link(True{}, r, two, bs, cs, 49n, G.Mode.stop(), i, {==}, {==}, x7), x8))))), (F.firsts(0n, r, two, bs, cs, Q.Bank(r), e, w, G.Mode.stop(), 0, 0, 0, i, f), banks(r, two, bs, cs, Me.Bit(Q.Bank(r)), w, w, n, i, b)))

# The status
# ----------

def has(k: Q.Reply, x: H.Act, +two: Nat, +v: Mm.Buffers, h: Q.Facts(k, x, two, v)) -> H.Has(v, 0):
  match k x h:
    case Q.Reply.stay{} H.Act.idle{} h:
      H.has(v, 0, 0, h)
    case Q.Reply.stay{} H.Act.more{_, _} Tuple{_, Tuple{h, _}}:
      H.has(v, 0, 4, h)
    case Q.Reply.said{} H.Act.idle{} h:
      Empty.absurd(H.Has(v, 0), h)
    case Q.Reply.said{} H.Act.more{_, _} Tuple{h, _}:
      H.has(v, 0, 4, h)
    case Q.Reply.more{} H.Act.idle{} h:
      Empty.absurd(H.Has(v, 0), h)
    case Q.Reply.more{} H.Act.more{_, _} Tuple{_, Tuple{h, _}}:
      H.has(v, 0, 4, h)

def status.to(r: Q.Host, +two: Nat, +v: Mm.Buffers, h: Q.Base(r, two, v)) -> S.Control.is(Q.To(r, v), 0, 0):
  match r h:
    case Q.Host{_, +x, +t, +k} Tuple{+f, Tuple{_, h}}:
      Go.lane.zero(x, t, two, v, f, has(k, x, two, v, h))

def status(+r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, -p: Data, n: A.Ended(0n, r, two, bs, cs)) -> N.Goes(p, cs):
  match n:
    case Tuple{_, Tuple{_, Tuple{e, Tuple{_, b}}}}:
      (0, ((%Equal.sym(Mm.Buffers, cs, Q.To(r, bs), e) : S.Control.is(_, 0, 0); status.to(r, two, bs, b)), Inl{{==}}))

# LEMMA. Everything
def between(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Q.Host, +e: U32, +w: Nat, +a: S.All, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(0n, r, N.Prog.two(g), bs, cs), +h1: Gc.Le(1n, w), +hw: Gc.Le(w, 64n), good: Good(a), h: N.Between.far(ix, Turn(g, q, s, r, e, w), a, bs)) ->
  N.Between.far(Q.Ix(r, ix), Turn(g, q, s, r, e, w), a, cs):
  match h:
    case Tuple{Inl{x}, Tuple{l, _}}:
      (Inl{works(ix, g, q, s, r, e, w, a, bs, cs, n, A.first(0n, r, N.Prog.two(g), bs, cs, n), h1, hw, x)}, (Lo.loaded(g, q, s, Me.Bit(Q.Bank(r)), e, w, 0n, r, bs, cs, n, l), Inl{status(r, N.Prog.two(g), bs, cs, N.Stuck(g, s), n)}))
    case Tuple{Inr{x}, Tuple{l, _}}:
      (Inr{stops(ix, g, q, s, r, e, w, a, bs, cs, n, A.first(0n, r, N.Prog.two(g), bs, cs, n), h1, hw, good, x)}, (Lo.loaded(g, q, s, Me.Bit(Q.Bank(r)), e, w, 0n, r, bs, cs, n, l), Inl{status(r, N.Prog.two(g), bs, cs, N.Stuck(g, s), n)}))
