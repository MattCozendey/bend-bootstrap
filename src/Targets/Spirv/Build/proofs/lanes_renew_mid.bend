# The state when a lane without work begins an epoch
# ==================================================
#
# The lane 1 + i has no work, and wrote words of its slice that say so (New of ./lanes_renew.bend). LEMMA mid: the state after 1 + i lanes is as it was. It says so of the cells of ./lanes_stay_ways.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/banks.bend as Bk
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_exact_word.bend as Xw
import ../../Machine/proofs/writes.bend as W
import ./lanes_renew.bend as Q
import ./lanes_renew_state.bend as A
import ./lanes_renew_first.bend as F
import ./lanes_calm.bend as Cm
import ./lanes_renew_loaded.bend as Lo
import ./lanes_renew_lines.bend as Li
import ./lanes_renew_off.bend as Of
import ./lanes_renew_stood.bend as St
import ./lanes_used.bend as Us
import ./lanes_stay_ways.bend as Wy
import ../../Machine/proofs/slot_view.bend as Sw

def Turn(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat) -> N.Turn:
  N.Turn{g, q, s, Me.Bit(r), e, w}

# The modes
# ---------

def calm.far(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +p: Nat, +n: A.Ended(l, r, two, bs, cs), +lt: {Nat.is_lt(p, 64n) == True{} : Bool}, +ne: {Nat.is_eq(p, l) == False{} : Bool}, h: N.Lane.calm(bs, two, e, p)) -> N.Lane.calm(cs, two, e, p):
  Cm.lane(bs, cs, two, e, p, +x => b => A.lane.link(l, r, two, bs, cs, p, 47n, x, n, lt, {==}, (%Equal.sym(Bool, Nat.is_eq(p, l), False{}, ne) : {_ && Q.Is.link(r, 47n) == False{} : Bool}; {==}), b),
    b => A.lane.link(l, r, two, bs, cs, p, 17n, 0, n, lt, {==}, (%Equal.sym(Bool, Nat.is_eq(p, l), False{}, ne) : {_ && Q.Is.link(r, 17n) == False{} : Bool}; {==}), b), b => A.lane.link(l, r, two, bs, cs, p, 104n, 0, n, lt, {==}, (%Equal.sym(Bool, Nat.is_eq(p, l), False{}, ne) : {_ && Q.Is.link(r, 104n) == False{} : Bool}; {==}), b), h)

# the lane that wrote has nothing to say: it was calm
def calm.say(+l: Nat, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +e: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +k: S.Link.is(v, two, 47, e), c: Q.Same(two, v, u, 104), h: N.Lane.calm(bs, two, e, l)) -> S.Link.is(u, two, 104, 0):
  match h:
    case Inl{Tuple{+x, Tuple{Tuple{+w, Tuple{+ww, a}}, ne}}}:
      Q.older(S.Link.is(u, two, 104, 0), two, v, e, x, Q.link.view(l, two, bs, w, v, 47n, x, sm, {==}, ww, vw, a), ne, k)
    case Inr{Tuple{_, Tuple{+w, Tuple{+ww, a}}}}:
      Q.same.to(two, v, u, 104, 0, c, Q.link.view(l, two, bs, w, v, 104n, 0, sm, {==}, ww, vw, a))

def calm.new(+l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +sm: Sw.Small(two), nw: Q.New(l, two, bs, cs, e), h: N.Lane.calm(bs, two, e, l)) -> N.Lane.calm(cs, two, e, l):
  match nw:
    case Tuple{_, Tuple{+v, Tuple{+vw, Tuple{+u, Tuple{+uw, Tuple{Tuple{_, Tuple{a, _}}, Inl{Tuple{_, Tuple{b, _}}}}}}}}}:
      Inr{((u, (uw, a)), (u, (uw, b)))}
    case Tuple{_, Tuple{+v, Tuple{+vw, Tuple{+u, Tuple{+uw, Tuple{Tuple{_, Tuple{a, _}}, Inr{Tuple{+k, Tuple{_, Tuple{b, _}}}}}}}}}}:
      Inr{((u, (uw, a)), (u, (uw, calm.say(l, two, bs, v, u, e, sm, vw, k, b, h))))}

def calm.at(z: Bool, +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +p: Nat, +n: A.Ended(l, r, two, bs, cs), +nw: Q.New(l, two, bs, cs, e), +lt: {Nat.is_lt(p, 64n) == True{} : Bool}, +ez: {Nat.is_eq(p, l) == z : Bool}, h: N.Lane.calm(bs, two, e, p)) -> N.Lane.calm(cs, two, e, p):
  match z ez:
    case True{} +ez:
      %Equal.sym(Nat, p, l, K.eq.nat(p, l, ez)) : N.Lane.calm(cs, two, e, _)
      calm.new(l, two, bs, cs, e, A.lanes.small(l, r, two, bs, cs, n), nw, (%K.eq.nat(p, l, ez) : N.Lane.calm(bs, two, e, _); h))
    case False{} +ez:
      calm.far(l, r, two, bs, cs, e, p, n, lt, ez, h)

def calms(k: Nat, +i: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +n: A.Ended(1n+i, r, two, bs, cs), +nw: Q.New(1n+i, two, bs, cs, e), +hk: Gc.Le(1n+k, 64n), h: N.Lanes.calm(k, 0n, bs, two, e)) -> N.Lanes.calm(k, 0n, cs, two, e):
  match k hk h:
    case 0n _ _:
      Unit{}
    case 1n++p +hk Tuple{Inl{a}, _}:
      K.ff(N.Lanes.calm(1n+p, 0n, cs, two, e), a)
    case 1n++p +hk Tuple{Inr{a}, d}:
      (Inr{calm.at(Nat.is_eq(1n+p, 1n+i), 1n+i, r, two, bs, cs, e, 1n+p, n, nw, K.le.lt(1n+p, 64n, hk), {==}, a)}, calms(p, i, r, two, bs, cs, e, n, nw, K.le.trans(1n+p, 2n+p, 64n, K.le.succ(1n+p, 1n+p, K.le.refl(1n+p)), hk), d))

def mode(+o: Nat, +i: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +ts: A.Tasks(), +m: U32, +n: A.Ended(1n+i, r, two, bs, cs), +nw: Q.New(1n+i, two, bs, cs, e), +ho: Gc.Le(o, 64n), h: N.Mode.now(bs, two, Me.Bit(r), e, ts, o, m)) -> N.Mode.now(cs, two, Me.Bit(r), e, ts, o, m):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, Tuple{c, d}}}:
      Inr{(a, (F.quiets(o, i, r, two, bs, cs, r, e, n, ho, c), calms(63n, i, r, two, bs, cs, e, n, nw, {==}, d)))}

def echo(+o: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +m: Q.Sim(False{}, r, two, bs, cs), h: N.Echo.first(o, bs, two, b)) -> N.Echo.first(o, cs, two, b):
  match h:
    case Inl{a}:
      Inl{Q.link.at(False{}, r, two, bs, cs, 104n, 0, m, {==}, {==}, a)}
    case Inr{Tuple{+id, a}}:
      Inr{(id, Q.link.at(False{}, r, two, bs, cs, 104n, U32.add(S.Bytes(id), U32.shln(U32.add(2, Bool.pick(U32, Nat.is_eq(o, 0n), b, N.Other(b))), 2n)), m, {==}, {==}, a))}

# The banks
# ---------

# the word that the first lane has for all lanes of the class of l
def Classes(k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++p:
      Nat.is_lt(U32.to_nat(U32.add(G.At.away(), S.Class(1n+p))), 128n) && Classes(p)

def class(+r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +q: U32, +y: U32, +m: Q.Sim(False{}, r, two, bs, cs), +hq: {Nat.is_lt(U32.to_nat(q), 128n) == True{} : Bool}, h: S.Link.is(bs, two, q, y)) -> S.Link.is(cs, two, q, y):
  %Equal.sym(U32, q, Gr.U(U32.to_nat(q)), Dv.U32.nat(q)) : S.Link.is(cs, two, _, y)
  Q.link.at(False{}, r, two, bs, cs, U32.to_nat(q), y, m, K.lt.le(U32.to_nat(q), 128n, hq), {==}, (%Dv.U32.nat(q) : S.Link.is(bs, two, _, y); h))

def bank.of(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +x: U32, +i: Q.Sim(False{}, r, two, bs, cs), +hc: {Nat.is_lt(U32.to_nat(U32.add(G.At.away(), S.Class(l))), 128n) == True{} : Bool}, z: Q.Seen(b, r, l, two, v, cs),
  h: Hp.Ex(U32, c => Hp.Ex(U32, y => Gc.And(S.Link.is(v, two, G.At.parity(), c), Gc.And(S.Link.is(bs, two, U32.add(G.At.away(), S.Class(l)), y), {U32.xor(c, y) == x : U32}))))) -> S.Bank.of(cs, two, x, l):
  match z h:
    case Tuple{+u, Tuple{uw, m}} Tuple{+c, Tuple{+y, Tuple{a, Tuple{d, e}}}}:
      (u, (uw, (c, (y, (Q.link(b, r, two, v, u, 48n, c, m, {==}, {==}, a), (class(r, two, bs, cs, U32.add(G.At.away(), S.Class(l)), y, i, hc, d), e))))))

def bank(+i: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +x: U32, +n: A.Ended(1n+i, r, two, bs, cs), +hl: {Nat.is_lt(l, 64n) == True{} : Bool}, +hc: {Nat.is_lt(U32.to_nat(U32.add(G.At.away(), S.Class(l))), 128n) == True{} : Bool}, h: S.Bank.of(bs, two, x, l)) -> S.Bank.of(cs, two, x, l):
  match h:
    case Tuple{+v, Tuple{+vw, a}}:
      bank.of(Nat.is_eq(l, 1n+i), r, two, v, bs, cs, l, x, A.first(1n+i, r, two, bs, cs, n), hc, A.seen(1n+i, r, two, bs, cs, n, l, v, hl, vw), a)

def banks.next(k: Nat, +i: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +o: Nat, +w: Nat, +n: A.Ended(1n+i, r, two, bs, cs), +hk: Gc.Le(1n+k, 64n), +hc: {Classes(k) == True{} : Bool}, h: N.Banks.next(k, bs, two, b, o, w)) -> N.Banks.next(k, cs, two, b, o, w):
  match k hk hc h:
    case 0n _ _ _:
      Unit{}
    case 1n++p +hk +hc Tuple{a, t}:
      +few = Nat.is_lt(U32.to_nat(U32.add(G.At.away(), S.Class(1n+p))), 128n)
      (bank(i, r, two, bs, cs, 1n+p, N.Bank.next(b, o, w, 1n+p), n, K.le.lt(1n+p, 64n, hk), K.and.l(few, Classes(p), hc), a), banks.next(p, i, r, two, bs, cs, b, o, w, n, K.le.trans(1n+p, 2n+p, 64n, K.le.succ(1n+p, 1n+p, K.le.refl(1n+p)), hk), K.and.r(few, Classes(p), hc), t))

def banks(+i: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +o: Nat, +w: Nat, +n: A.Ended(1n+i, r, two, bs, cs), h: N.Banks.now(bs, two, b, o, w)) -> N.Banks.now(cs, two, b, o, w):
  match h:
    case Tuple{a, Tuple{c, d}}:
      (a, (Q.link.at(False{}, r, two, bs, cs, 48n, N.Bank.next(b, o, w, 0n), A.first(1n+i, r, two, bs, cs, n), {==}, {==}, c), banks.next(63n, i, r, two, bs, cs, b, o, w, n, {==}, {==}, d)))

# All lanes go on
# ---------------

def below(+o: Nat, h: Gc.Le(1n+o, 64n)) -> Gc.Le(1n+Nat.sub(1n+o, 1n), 64n):
  %Equal.sym(Nat, Nat.sub(o, 0n), o, K.sub.zero(o)) : Gc.Le(1n+_, 64n)
  h

def firsts(+i: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +c: Bool, +e: U32, +w: Nat, +m: U32, +p: U32, +k: U32, +z: U32, +n: A.Ended(1n+i, r, two, bs, cs), h: N.Firsts(bs, two, Me.Bit(c), e, w, m, p, k, z)) -> N.Firsts(cs, two, Me.Bit(c), e, w, m, p, k, z):
  F.firsts(i, r, two, bs, cs, c, e, w, m, p, k, z, A.first(1n+i, r, two, bs, cs, n), h)

def said(+o: Nat, +i: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +w: Nat, +m: U32, +p: U32, +k: U32, +z: U32, +n: A.Ended(1n+i, r, two, bs, cs), h: N.Said.first(o, N.Firsts(bs, two, Me.Bit(r), e, w, m, p, k, z))) -> N.Said.first(o, N.Firsts(cs, two, Me.Bit(r), e, w, m, p, k, z)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{firsts(i, r, two, bs, cs, r, e, w, m, p, k, z, n, a)}

def read(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +i: Nat, +r: Bool, +w0: Nat, +ts: A.Tasks(), +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(1n+i, r, N.Prog.two(g), bs, cs), +h0: Gc.Le(w0, 64n), +nw: Q.New(1n+i, N.Prog.two(g), bs, cs, e), +sh: Gc.Alt({Nat.sub(w0, 1n+i) == 0n : Nat}, Li.Shut(bs, N.Prog.two(g), N.Other(Me.Bit(r)), e, 1n+i)), h: N.Read.now(Turn(g, q, s, r, e, w), 1n+i, w0, ts, bs)) -> N.Read.now(Turn(g, q, s, r, e, w), 1n+i, w0, ts, cs):
  match h:
    case (a0, ((+m, (+p, (+k, (+c, a)))), (+t0, (a1, a2)))):
      +two = {N.Prog.two(g) : Nat}
      +o1 = {Equal.sym(U32, N.Other(Me.Bit(r)), Me.Bit(Bool.not(r)), Bk.other(r)) : {Me.Bit(Bool.not(r)) == N.Other(Me.Bit(r)) : U32}}
      (Li.behind(w0, 1n+i, r, two, bs, cs, e, N.Other(Me.Bit(r)), e, n, nw, h0, sh, a0), ((m, (p, (k, (c, (%o1 : N.Firsts(cs, two, _, e, w0, m, p, k, c); firsts(i, r, two, bs, cs, Bool.not(r), e, w0, m, p, k, c, n, (%Bk.other(r) : N.Firsts(bs, two, _, e, w0, m, p, k, c); a))))))),
        (t0, ((%o1 : N.Boards.now(w0, cs, two, _, e, t0); F.boards(w0, i, r, two, bs, cs, Bool.not(r), e, t0, n, h0, (%Bk.other(r) : N.Boards.now(w0, bs, two, _, e, t0); a1))), a2))))

def body(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +i: Nat, +a: S.All, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +n: A.Ended(1n+i, r, N.Prog.two(g), bs, cs), +an: A.Answer(ix, 1n+i, N.Prog.two(g), bs, cs), +ho: Gc.Le(1n+i, 64n), +hw: Gc.Le(w, 64n), +nw: Q.New(1n+i, N.Prog.two(g), bs, cs, e), +oc: A.Clears(N.All.tasks(a), 1n+i),
  h: N.Body.far(ix, Turn(g, q, s, r, e, w), 1n+i, a, ks, bs, m, p, k, c)) -> N.Body.far(ix, Turn(g, q, s, r, e, w), 1n+i, a, ks, cs, m, p, k, c):
  match h:
    case Tuple{y1, Tuple{Tuple{Tuple{y2, yl}, y3}, Tuple{Tuple{y4, Tuple{y5, Tuple{u1, u2}}}, Tuple{y6, Tuple{Tuple{Tuple{y7, y8}, Tuple{y9, ye}}, Tuple{z1, Tuple{z2, z3}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +ts = {N.All.tasks(a) : A.Tasks()}
      +b = A.first(1n+i, r, two, bs, cs, n)
      (A.others(ix, g, q, s, e, w, 1n+i, 1n+i, r, a, ts, ks, bs, cs, p, k, c, n, nw, an, hw, oc, y1), (((F.boards(1n+i, i, r, two, bs, cs, r, e, ts, n, ho, y2), Li.lines(1n+i, 0n, 1n+i, r, two, bs, cs, Me.Bit(r), e, n, ho, Inl{K.le.refl(1n+i)}, yl)), F.pages(Nat.sub(1n+i, 1n), i, r, two, bs, cs, r, e, ks, p, k, c, n, below(i, ho), y3)),
        ((mode(1n+i, i, r, two, bs, cs, e, ts, m, n, nw, ho, y4), (y5, (F.new(False{}, r, two, bs, cs, m, b, u1), F.asked(False{}, r, two, bs, cs, m, b, u2)))), (F.memory(g, q, ks, False{}, r, bs, cs, m, N.All.check(a), b, y6), (((Q.link.at(False{}, r, two, bs, cs, 47n, e, b, {==}, {==}, y7), F.asks(False{}, r, two, bs, cs, b, y8)), (F.root.idle(g, ts, ks, False{}, r, bs, cs, b, y9), echo(1n+i, r, two, bs, cs, Me.Bit(r), b, ye))),
          (Q.link.at(False{}, r, two, bs, cs, 49n, m, b, {==}, {==}, z1), (F.pieces(False{}, r, two, bs, cs, m, p, k, c, ks, b, z2), z3)))))))

def away(+i: Nat, +r: Bool, +two: Nat, +w: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +ks: S.Cells, +n: A.Ended(1n+i, r, two, bs, cs), h: N.Away.now(bs, two, w, N.Cells.lanes(ks))) -> N.Away.now(cs, two, w, N.Cells.lanes(ks)):
  Us.away.same(two, w, bs, cs, N.Cells.lanes(ks), N.Cells.lanes(ks), {==}, +z => z0 => Q.link.at(False{}, r, two, bs, cs, 84n, z, A.first(1n+i, r, two, bs, cs, n), {==}, {==}, z0), h)

def on(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +i: Nat, +w0: Nat, +a: S.All, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(1n+i, r, N.Prog.two(g), bs, cs), +an: A.Answer(ix, 1n+i, N.Prog.two(g), bs, cs), +ho: Gc.Le(1n+i, 64n), +hw: Gc.Le(w, 64n), +nw: Q.New(1n+i, N.Prog.two(g), bs, cs, e), +sh: Gc.Alt({Nat.sub(w0, 1n+i) == 0n : Nat}, Li.Shut(bs, N.Prog.two(g), N.Other(Me.Bit(r)), e, 1n+i)), +oc: A.Clears(N.All.tasks(a), 1n+i), +h0: Gc.Le(w0, 64n),
  h: Wy.Mid.on(ix, Turn(g, q, s, r, e, w), 1n+i, w0, a, bs, ks)) -> Wy.Mid.on(ix, Turn(g, q, s, r, e, w), 1n+i, w0, a, cs, ks):
  match h:
    case Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{x, Tuple{Tuple{x1, Tuple{x2, Tuple{aw, xp}}}, Tuple{f, b}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      (m, (p, (k, (c, (body(ix, g, q, s, r, e, w, i, a, ks, bs, cs, m, p, k, c, n, an, ho, hw, nw, oc, x), ((read(g, q, s, e, w, i, r, w0, N.All.tasks(a), bs, cs, n, h0, nw, sh, x1), (A.deal(g, q, s, e, w, 1n+i, 1n+i, r, w0, N.All.tasks(a), ks, bs, cs, n, nw, hw, x2), (away(i, r, two, w, bs, cs, ks, n, aw), St.read(i, r, two, bs, cs, p, k, c, ks, n, xp)))),
        (said(1n+i, i, r, two, bs, cs, e, w, m, p, k, c, n, f), banks(i, r, two, bs, cs, Me.Bit(r), 1n+i, w, n, b))))))))

# The first lane stopped the others
# ---------------------------------

def clears.rest(ts: A.Tasks(), +l: Nat, h: A.Clears(ts, l)) -> A.Clears(S.Tasks.rest(ts), l):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{_, _} Tuple{_, a}:
      a

def off(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +i: Nat, +w0: Nat, +a: S.All, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(1n+i, r, N.Prog.two(g), bs, cs), +an: A.Answer(ix, 1n+i, N.Prog.two(g), bs, cs), +ho: Gc.Le(1n+i, 64n), +hw: Gc.Le(w, 64n), +nw: Q.New(1n+i, N.Prog.two(g), bs, cs, e), +sh: Gc.Alt({Nat.sub(w0, 1n+i) == 0n : Nat}, Li.Shut(bs, N.Prog.two(g), N.Other(Me.Bit(r)), e, 1n+i)), +oc: A.Clears(N.All.tasks(a), 1n+i), +h0: Gc.Le(w0, 64n),
  h: Wy.Mid.off(ix, Turn(g, q, s, r, e, w), 1n+i, w0, a, bs, ks)) -> Wy.Mid.off(ix, Turn(g, q, s, r, e, w), 1n+i, w0, a, cs, ks):
  match h:
    case Tuple{+p, Tuple{+k, Tuple{+c, Tuple{z0, Tuple{x1, Tuple{Tuple{x2, x3}, Tuple{Tuple{x4, Tuple{x5, x6}}, Tuple{x7, Tuple{Tuple{+x8, x9}, Tuple{y1, Tuple{y2, y3}}}}}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +b = A.first(1n+i, r, two, bs, cs, n)
      (p, (k, (c, (z0, (Of.others(ix, g, q, s, e, w, 1n+i, i, r, a, S.Tasks.rest(N.All.tasks(a)), ks, bs, cs, p, k, c, n, nw, an, hw, clears.rest(N.All.tasks(a), 1n+i, oc), x1), ((F.knowns(Nat.sub(1n+i, 1n), i, r, two, bs, cs, r, e, n, below(i, ho), x2), F.quiet(i, r, two, bs, cs, 0n, r, U32.inc(e), n, {==}, x3)),
        ((read(g, q, s, e, w, i, r, w0, N.All.tasks(a), bs, cs, n, h0, nw, sh, x4), (A.deal(g, q, s, e, w, 1n+i, 1n+i, r, w0, N.All.tasks(a), ks, bs, cs, n, nw, hw, x5), St.pieces(i, r, two, bs, cs, p, k, c, ks, n, x6))), (St.stood(ix, g, q, e, a, ks, i, r, bs, cs, n, an, x => Li.lined(1n+i, r, two, bs, cs, Me.Bit(r), U32.inc(e), 0n, n, {==}, {==}, x), x7),
          ((Q.link.at(False{}, r, two, bs, cs, 47n, U32.inc(e), b, {==}, {==}, x8), F.asks(False{}, r, two, bs, cs, b, x9)), (firsts(i, r, two, bs, cs, r, U32.inc(e), w, 0, 0, 0, 0, n, y1), (banks(i, r, two, bs, cs, Me.Bit(r), 1n+i, w, n, y2), y3)))))))))))

# In a stop
# ---------

def stop(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +i: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(1n+i, r, N.Prog.two(g), bs, cs), +an: A.Answer(ix, 1n+i, N.Prog.two(g), bs, cs), +ho: Gc.Le(1n+i, 64n), +hw: Gc.Le(w, 64n), +nw: Q.New(1n+i, N.Prog.two(g), bs, cs, e), +sh: Gc.Alt({Nat.sub(w0, 1n+i) == 0n : Nat}, Li.Shut(bs, N.Prog.two(g), N.Other(Me.Bit(r)), e, 1n+i)), +oc: A.Clears(N.All.tasks(a), 1n+i), +h0: Gc.Le(w0, 64n),
  h: N.Mid.stop.far(ix, Turn(g, q, s, r, e, w), 1n+i, w0, a, bs)) -> N.Mid.stop.far(ix, Turn(g, q, s, r, e, w), 1n+i, w0, a, cs):
  match h:
    case Tuple{Tuple{Tuple{+c, Tuple{+ck, Tuple{x1, x2}}}, Tuple{x3, Tuple{x4, Tuple{Tuple{x5, x6}, Tuple{x7, x8}}}}}, Tuple{Tuple{x9, y1}, Tuple{y2, y3}}}:
      +two = {N.Prog.two(g) : Nat}
      +b = A.first(1n+i, r, two, bs, cs, n)
      +o1 = {Equal.sym(U32, N.Other(Me.Bit(r)), Me.Bit(Bool.not(r)), Bk.other(r)) : {Me.Bit(Bool.not(r)) == N.Other(Me.Bit(r)) : U32}}
      (((c, (ck, (x1, F.halts.all(ix, g, q, c, ck, i, r, bs, cs, n, an, x2)))), (A.lanes(63n, g, q, s, e, w, 1n+i, 1n+i, r, bs, cs, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, 0, 0, 0, n, nw, hw, {==}, x3), (F.quiets(1n+i, i, r, two, bs, cs, r, e, n, ho, x4),
          ((Q.link.at(False{}, r, two, bs, cs, 47n, e, b, {==}, {==}, x5), F.asks(False{}, r, two, bs, cs, b, x6)), (Q.link.at(False{}, r, two, bs, cs, 49n, G.Mode.stop(), b, {==}, {==}, x7), x8))))),
        (((%o1 : N.Firsts(cs, two, _, e, w0, G.Mode.stop(), 0, 0, 0); firsts(i, r, two, bs, cs, Bool.not(r), e, w0, G.Mode.stop(), 0, 0, 0, n, (%Bk.other(r) : N.Firsts(bs, two, _, e, w0, G.Mode.stop(), 0, 0, 0); x9))),
            (%o1 : N.Boards.quiet(w0, cs, two, _, e); F.quiets(w0, i, r, two, bs, cs, Bool.not(r), e, n, h0, (%Bk.other(r) : N.Boards.quiet(w0, bs, two, _, e); y1)))),
          (said(1n+i, i, r, two, bs, cs, e, w, G.Mode.stop(), 0, 0, 0, n, y2), banks(i, r, two, bs, cs, Me.Bit(r), 1n+i, w, n, y3))))

# What the host is asked
# ----------------------

def question.high(+r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: U32, +m: Q.Sim(False{}, r, two, v, u), h: Gc.Alt({s == 0 : U32}, S.Control.is(v, 5, 0))) -> Gc.Alt({s == 0 : U32}, S.Control.is(u, 5, 0)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{Q.control.at(False{}, r, two, v, u, 5n, 0, m, {==}, {==}, a)}

def Question.end(+two: Nat, +v: Mm.Buffers, +s: U32, +z: U32) -> Data:
  Gc.Alt({s == 0 : U32}, Gc.Alt({s == 4 : U32}, Gc.Alt(Gc.Alt({s == 5 : U32}, {s == 6 : U32}), Gc.And(Gc.Alt({z == G.Mode.none() : U32}, {z == G.Mode.new() : U32}), S.Link.is(v, two, 20, 0)))))

def question.end(+r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: U32, +z: U32, +m: Q.Sim(False{}, r, two, v, u), h: Question.end(two, v, s, z)) -> Question.end(two, u, s, z):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{a}}:
      Inr{Inl{a}}
    case Inr{Inr{Inl{a}}}:
      Inr{Inr{Inl{a}}}
    case Inr{Inr{Inr{Tuple{a, c}}}}:
      Inr{Inr{Inr{(a, Q.link.at(False{}, r, two, v, u, 20n, 0, m, {==}, {==}, c))}}}

def size.one(+r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, m: Q.Sim(False{}, r, two, v, u)) -> {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}:
  (_, (_, (+e, _))) = m
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, b => W.Size.of(b), Mm.Buffers.at(u, 1), Mm.Buffers.at(v, 1), e)

def question(+r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(False{}, r, two, v, u), h: N.Question.now(v, two)) -> N.Question.now(u, two):
  match h:
    case Tuple{+s, Tuple{+x, Tuple{+a, Tuple{+p, Tuple{+z, Tuple{Tuple{b1, Tuple{b2, Tuple{b3, Tuple{b4, b5}}}}, Tuple{c1, Tuple{c2, Tuple{c3, c4}}}}}}}}}:
      (s, (x, (a, (p, (z, ((Q.control.at(False{}, r, two, v, u, 0n, s, m, {==}, {==}, b1), (Q.control.at(False{}, r, two, v, u, 3n, x, m, {==}, {==}, b2), (Q.link.at(False{}, r, two, v, u, 123n, a, m, {==}, {==}, b3), (Q.link.at(False{}, r, two, v, u, 89n, p, m, {==}, {==}, b4), Q.link.at(False{}, r, two, v, u, 49n, z, m, {==}, {==}, b5))))),
        (c1, (question.high(r, two, v, u, s, m, c2), (question.end(r, two, v, u, s, z, m, c3), Xw.move(v, u, 2, p, z, w => b => Q.control.at(False{}, r, two, v, u, 34n, w, m, {==}, {==}, b), size.one(r, two, v, u, m), c4))))))))))

def goes(-p: Data, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(False{}, r, two, v, u), h: N.Goes(p, v)) -> N.Goes(p, u):
  match h:
    case (+s, (a, b)):
      (s, (Q.control.at(False{}, r, two, v, u, 0n, s, m, {==}, {==}, a), b))

def fit(-p: Data, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +a: S.All, +m: Q.Sim(False{}, r, two, v, u), h: N.Asks.fit(p, two, a, v)) -> N.Asks.fit(p, two, a, u):
  match h:
    case Inl{x}:
      Inl{goes(p, r, two, v, u, m, x)}
    case Inr{Tuple{x, Tuple{+y, Tuple{d, e}}}}:
      Inr{(x, (y, (Q.link.at(False{}, r, two, v, u, 49n, y, m, {==}, {==}, d), e)))}

def asked(-p: Data, +o: Nat, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +a: S.All, +m: Q.Sim(False{}, r, two, v, u), h: N.Said.first(o, Gc.And(N.Question.now(v, two), N.Asks.fit(p, two, a, v)))) -> N.Said.first(o, Gc.And(N.Question.now(u, two), N.Asks.fit(p, two, a, u))):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{Tuple{x, y}}:
      Inr{(question(r, two, v, u, m, x), fit(p, r, two, v, u, a, m, y))}

# The state
# ---------

def cells(z: Wy.Cells(), +ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +i: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(1n+i, r, N.Prog.two(g), bs, cs), +an: A.Answer(ix, 1n+i, N.Prog.two(g), bs, cs), +ho: Gc.Le(1n+i, 64n), +hw: Gc.Le(w, 64n), +nw: Q.New(1n+i, N.Prog.two(g), bs, cs, e), +sh: Gc.Alt({Nat.sub(w0, 1n+i) == 0n : Nat}, Li.Shut(bs, N.Prog.two(g), N.Other(Me.Bit(r)), e, 1n+i)), +oc: A.Clears(N.All.tasks(a), 1n+i), +h0: Gc.Le(w0, 64n),
  h: Wy.Mid.cells(z, ix, Turn(g, q, s, r, e, w), 1n+i, w0, a, bs)) -> Wy.Mid.cells(z, ix, Turn(g, q, s, r, e, w), 1n+i, w0, a, cs):
  match z h:
    case Some{+ks} Inl{x}:
      Inl{on(ix, g, q, s, r, e, w, i, w0, a, ks, bs, cs, n, an, ho, hw, nw, sh, oc, h0, x)}
    case Some{+ks} Inr{x}:
      Inr{off(ix, g, q, s, r, e, w, i, w0, a, ks, bs, cs, n, an, ho, hw, nw, sh, oc, h0, x)}
    case None{} x:
      stop(ix, g, q, s, r, e, w, i, w0, a, bs, cs, n, an, ho, hw, nw, sh, oc, h0, x)

# LEMMA
def mid(+z: Wy.Cells(), +ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +i: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(1n+i, r, N.Prog.two(g), bs, cs), +an: A.Answer(ix, 1n+i, N.Prog.two(g), bs, cs), +ho: Gc.Le(1n+i, 64n), +hw: Gc.Le(w, 64n), +nw: Q.New(1n+i, N.Prog.two(g), bs, cs, e), +sh: Gc.Alt({Nat.sub(w0, 1n+i) == 0n : Nat}, Li.Shut(bs, N.Prog.two(g), N.Other(Me.Bit(r)), e, 1n+i)), +oc: A.Clears(N.All.tasks(a), 1n+i),
  h: Wy.Mid(z, ix, Turn(g, q, s, r, e, w), 1n+i, w0, a, bs)) -> Wy.Mid(z, ix, Turn(g, q, s, r, e, w), 1n+i, w0, a, cs):
  match h:
    case Tuple{Tuple{x, y}, Tuple{+h0, l}}:
      ((cells(z, ix, g, q, s, r, e, w, i, w0, a, bs, cs, n, an, ho, hw, nw, sh, oc, h0, x), asked(N.Stuck(g, s), 1n+i, r, N.Prog.two(g), bs, cs, a, A.first(1n+i, r, N.Prog.two(g), bs, cs, n), y)), (h0, Lo.loaded(g, q, s, Me.Bit(r), e, w, 1n+i, r, bs, cs, n, l)))
