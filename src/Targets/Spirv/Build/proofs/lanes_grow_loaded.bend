# The program stays, when the host answers
# ========================================
#
# N.Loaded of ./lanes_now.bend: the buffer 3 has the program, and the word 34 of control says no more pages than the memory has. The host writes the new count of pages there, when it made the memory longer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/turn.bend as Tu
import ../../Link/impl.bend as Lk
import ../../Link/proofs/layout.bend as Ly
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_program.bend as Pr
import ./lanes_words.bend as Lw
import ./lanes_grow.bend as Q
import ./lanes_host.bend as H
import ./lanes_grow_ghost.bend as Gh
import ./lanes_grow_break.bend as B
import ./lanes_grow_bond.bend as Bo
import ./lanes_grow_stay.bend as St
import ./lanes_grow_out.bend as Ot
import ./lanes_grow_state.bend as A
import ./lanes_like_host.bend as Lh

def body(+n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, b: Cd.Body, +s: Bl.Same3(m, m2), h: Ly.BodyIn(n, m, b)) -> Ly.BodyIn(n, m2, b):
  match b h:
    case Cd.Body{+f, _, _, +ws} Tuple{+at, Tuple{a, c}}:
      (at, (a, Ly.codes.same3(f, Re.Nums.at(n, f), m, m2, at, Re.Body.here(Re.Nums.at(n, f), ws), s, c)))

def bodies(bs: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +s: Bl.Same3(m, m2), h: Ly.BodiesIn(bs, n, m)) -> Ly.BodiesIn(bs, n, m2):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{+b, +rest} Tuple{a, c}:
      (body(n, m, m2, b, s, a), bodies(rest, n, m, m2, s, c))

def read3(+v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +x: U32, s: Bl.Same3(v, u), h: {Me.Read(v, 3, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(u, 3, i) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 3, i), Me.Read(v, 3, i), Some{x}, Bl.same3.read(v, u, i, s), h)

def turn(+n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +s: Bl.Same3(m, m2), h: Pr.Turn.in(n, m)) -> Pr.Turn.in(n, m2):
  (+at, (p, b)) = h
  (at, (p, Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), n, m, m2, U32.add(at, 1), U32.add(U32.add(at, 1), 76), s, b)))

def program(q: Ss.Fix, +blocks: Pr.Blocks(), +n: Re.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +m: Mm.Buffers, +m2: Mm.Buffers, +s: Bl.Same3(m, m2), h: Pr.Loaded(q, blocks, n, y, top, two, ms, m)) -> Pr.Loaded(q, blocks, n, y, top, two, ms, m2):
  match q h:
    case Ss.Fix{_, _, _, +st, +ps} Tuple{a, Tuple{c, Tuple{Tuple{d, t}, Tuple{+ds, Tuple{e1, Tuple{e2, Tuple{e3, Tuple{e4, Tuple{e5, Tuple{e6, Tuple{e7, e8}}}}}}}}}}}:
      +k = {Re.Nums{Lw.Nums.ps(n), Lw.Nums.ls(n), Con{Re.Mark.at{Nt.Fn.rt{0n}}, ms}} : Re.Nums}
      (a, (c, ((d, turn(n, m, m2, s, t)), (ds, (e1, (e2, (e3, (e4, (e5, (e6, (e7, bodies(Ly.Source.here(k, Pr.Source(y, st, ps)), k, m, m2, s, e8))))))))))))

# the table that the way back reads
def places(k: Nat, +i: Nat, +nn: Re.Nums, +tb: U32, +v: Mm.Buffers, +u: Mm.Buffers, +s: Bl.Same3(v, u), h: N.Back.places(k, i, nn, tb, v)) -> N.Back.places(k, i, nn, tb, u):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{Tuple{+at, Tuple{a, b}}, more}:
      ((at, (a, read3(v, u, U32.add(tb, U32.add(U32.from_nat(i), 42)), at, s, b))), places(p, 1n+i, nn, tb, v, u, s, more))

def table(+nn: Re.Nums, +v: Mm.Buffers, +u: Mm.Buffers, +s: Bl.Same3(v, u), h: Hp.Ex(U32, tb => N.Back.table(nn, tb, v))) -> Hp.Ex(U32, tb => N.Back.table(nn, tb, u)):
  match h:
    case (+tb, (a, b)):
      (tb, (read3(v, u, 1, tb, s, a), places(41n, 0n, nn, tb, v, u, s, b)))

def Mu() -> Data:
  Maybe<&2, U32>

# the memory has p pages, and the word 34 says so
def True.count(+v: Mm.Buffers, +p: U32) -> Data:
  Gc.And(S.Control.is(v, 34, p), Gc.And({W.Size(v, 1) == Some{U32.mul(p, 16384)} : Mu()}, S.Yes(U32.is_lt(p, 65536))))

# the word 34 says p, and the memory has q pages, no fewer
def Count.of(+v: Mm.Buffers, +p: U32, +q: U32) -> Data:
  Gc.And(S.Control.is(v, 34, p), Gc.And({W.Size(v, 1) == Some{U32.mul(q, 16384)} : Mu()}, Gc.And(Gc.And(S.Yes(U32.is_lt(p, 65536)), S.Yes(U32.is_lt(q, 65536))), S.Yes(U32.is_le(p, q)))))

def Count(+v: Mm.Buffers, +p: U32) -> Data:
  Hp.Ex(U32, q => Count.of(v, p, q))

def count.to(+v: Mm.Buffers, +p: U32, h: Count(v, p)) -> N.Counted(v):
  match h:
    case Tuple{+q, Tuple{a, Tuple{b, Tuple{Tuple{c, d}, le}}}}:
      (p, (U32.mul(q, 16384), (a, (b, (c, (q, ((d, {==}), le)))))))

def count.of(+v: Mm.Buffers, h: N.Counted(v)) -> Hp.Ex(U32, p => Count(v, p)):
  match h:
    case Tuple{+p, Tuple{+n, Tuple{a, Tuple{b, Tuple{c, Tuple{+q, Tuple{Tuple{d, +e}, le}}}}}}}:
      (p, (q, (a, ((%e : {W.Size(v, 1) == Some{_} : Mu()}; b), ((c, d), le)))))

def count.true(+v: Mm.Buffers, +p: U32, h: True.count(v, p)) -> Count(v, p):
  match h:
    case Tuple{a, Tuple{b, +c}}:
      (p, (a, (b, ((c, c), Lh.le.of.nat(p, p, K.le.refl(U32.to_nat(p)))))))

def count.word(+v: Mm.Buffers, +p: U32, h: Count(v, p)) -> S.Control.is(v, 34, p):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

# it says so after an answer for the memory
def count.one(+k: U32, +t: Nat, +v: Mm.Buffers, +f: H.Fine(v, H.Act.more{1, k}), +h4: H.Has(v, 4), +h: H.Has(v, 34), +lk: S.Yes(U32.is_lt(k, 65536))) -> True.count(Gh.Up(H.Act.more{1, k}, t, v), k):
  +x = {H.Act.more{1, k} : H.Act}
  (H.put.there(H.To(v, x, t), 34, k, B.to.has(1, k, t, v, 34, f, h)),
    (Equal.trans(Mu(), W.Size(Gh.Up(x, t, v), 1), W.Size(H.To(v, x, t), 1), Some{U32.mul(k, 16384)}, Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), m => W.Size.of(m), Mm.Buffers.at(Gh.Up(x, t, v), 1), Mm.Buffers.at(H.To(v, x, t), 1), Q.say.at(x, H.To(v, x, t), 1, {==})), Bo.said.one(k, v, t, h4, H.said(v, 1, k, t, f, h4))), lk))

# an answer for the arrays leaves the memory
def count.two(+k: U32, +t: Nat, +v: Mm.Buffers, +p: U32, +f: H.Fine(v, H.Act.more{2, k}), h: Count(v, p)) -> Count(Gh.Up(H.Act.more{2, k}, t, v), p):
  match h:
    case Tuple{+q, Tuple{a, Tuple{b, c}}}:
      +x = {H.Act.more{2, k} : H.Act}
      (q, (Equal.trans(Mu(), Me.Read(Gh.Up(x, t, v), 0, 34), Me.Read(H.To(v, x, t), 0, 34), Some{p}, H.put.other(H.To(v, x, t), 38, k, 34, {==}), Equal.trans(Mu(), Me.Read(H.To(v, x, t), 0, 34), Me.Read(v, 0, 34), Some{p}, H.to.word(v, x, t, 34, H.far(34n, {==}, {==}), f), a)),
        (Equal.trans(Mu(), W.Size(Gh.Up(x, t, v), 1), W.Size(v, 1), Some{U32.mul(q, 16384)}, Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), m => W.Size.of(m), Mm.Buffers.at(Gh.Up(x, t, v), 1), Mm.Buffers.at(v, 1),
          Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Gh.Up(x, t, v), 1), Mm.Buffers.at(H.Done(v, x), 1), Mm.Buffers.at(v, 1), Bo.one.up(x, t, v, 1, {==}), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(H.Done(v, x), 1), Mm.Buffers.at(H.Grown(v, 2, k), 1), Mm.Buffers.at(v, 1), H.put.at(H.Grown(v, 2, k), 4, k, 1, {==}), H.grown.other(v, 2, k, 1, {==})))), b), c)))

def count.stay(+x: H.Act, +t: Nat, +two: Nat, +v: Mm.Buffers, +p: U32, +f: H.Fine(v, x), +h: St.Stay(x, two, v), c: Count(v, p)) -> Count(Gh.Up(x, t, v), p):
  match c:
    case Tuple{+q, Tuple{a, Tuple{b, c}}}:
      (q, (Equal.trans(Mu(), Me.Read(Gh.Up(x, t, v), 0, 34), Me.Read(v, 0, 34), Some{p}, St.word(x, t, two, v, 34, H.far(34n, {==}, {==}), f, h), a), (Equal.trans(Mu(), W.Size(Gh.Up(x, t, v), 1), W.Size(v, 1), Some{U32.mul(q, 16384)}, St.size(x, t, two, v, f, h), b), c)))

def count.at(+a: U32, +k: U32, +t: Nat, +v: Mm.Buffers, +p: U32, +f: H.Fine(v, H.Act.more{a, k}), +h4: H.Has(v, 4), +lk: S.Yes(U32.is_lt(k, 65536)), pa: H.Place(a), +h: Count(v, p)) -> N.Counted(Gh.Up(H.Act.more{a, k}, t, v)):
  match pa:
    case Inl{+e}:
      %Equal.sym(U32, a, 1, e) : N.Counted(Gh.Up(H.Act.more{_, k}, t, v))
      count.to(Gh.Up(H.Act.more{1, k}, t, v), k, count.true(Gh.Up(H.Act.more{1, k}, t, v), k, count.one(k, t, v, (%e : H.Fine(v, H.Act.more{_, k}); f), h4, H.has(v, 34, p, count.word(v, p, h)), lk)))
    case Inr{+e}:
      %Equal.sym(U32, a, 2, e) : N.Counted(Gh.Up(H.Act.more{_, k}, t, v))
      count.to(Gh.Up(H.Act.more{2, k}, t, v), p, count.two(k, t, v, p, (%e : H.Fine(v, H.Act.more{_, k}); f), h))

def has.four(+v: Mm.Buffers, +v5: S.Control.is(v, 5, 0)) -> H.Has(v, 4):
  B.has.le(v, 4n, 5n, {==}, {==}, {==}, H.has(v, 5, 0, v5))

def counted.at(r: Q.Host, +two: Nat, +v: Mm.Buffers, +p: U32, b: Q.Base(r, two, v), +h: Count(v, p)) -> N.Counted(Q.To(r, v)):
  match r b:
    case Q.Host{_, +x, +t, Q.Reply.stay{}} Tuple{+f, Tuple{_, +y}}:
      count.to(Gh.Up(x, t, v), p, count.stay(x, t, two, v, p, f, y, h))
    case Q.Host{_, H.Act.more{+a, +k}, +t, Q.Reply.said{}} Tuple{+f, Tuple{_, Tuple{_, Tuple{_, Tuple{+v5, Tuple{_, Tuple{+lk, _}}}}}}}:
      count.at(a, k, t, v, p, f, has.four(v, v5), lk, Ot.place(a, k, v, f), h)
    case Q.Host{_, H.Act.more{+a, +k}, +t, Q.Reply.more{}} Tuple{+f, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+v5, Tuple{_, Tuple{+lk, _}}}}}}}}:
      count.at(a, k, t, v, p, f, has.four(v, v5), lk, Ot.place(a, k, v, f), h)
    case Q.Host{+c, H.Act.idle{}, +t, Q.Reply.said{}} Tuple{_, Tuple{_, q}}:
      Empty.absurd(N.Counted(Q.To(Q.Host{c, H.Act.idle{}, t, Q.Reply.said{}}, v)), q)
    case Q.Host{+c, H.Act.idle{}, +t, Q.Reply.more{}} Tuple{_, Tuple{_, q}}:
      Empty.absurd(N.Counted(Q.To(Q.Host{c, H.Act.idle{}, t, Q.Reply.more{}}, v)), q)

def counted(+r: Q.Host, +two: Nat, +v: Mm.Buffers, +b: Q.Base(r, two, v), h: Hp.Ex(U32, p => Count(v, p))) -> N.Counted(Q.To(r, v)):
  match h:
    case Tuple{+p, +c}:
      counted.at(r, two, v, p, b, c)

# The word 34 is as it was, or it is the number of the pages
def Turned(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.Alt({Me.Read(u, 0, 34) == Me.Read(v, 0, 34) : Mu()}, Hp.Ex(U32, k => True.count(u, k)))

def turned.at(+a: U32, +k: U32, +t: Nat, +v: Mm.Buffers, +p: U32, +f: H.Fine(v, H.Act.more{a, k}), +h4: H.Has(v, 4), +lk: S.Yes(U32.is_lt(k, 65536)), pa: H.Place(a), +h: S.Control.is(v, 34, p)) -> Turned(v, Gh.Up(H.Act.more{a, k}, t, v)):
  match pa:
    case Inl{+e}:
      %Equal.sym(U32, a, 1, e) : Turned(v, Gh.Up(H.Act.more{_, k}, t, v))
      Inr{(k, count.one(k, t, v, (%e : H.Fine(v, H.Act.more{_, k}); f), h4, H.has(v, 34, p, h), lk))}
    case Inr{+e}:
      %Equal.sym(U32, a, 2, e) : Turned(v, Gh.Up(H.Act.more{_, k}, t, v))
      +x = {H.Act.more{2, k} : H.Act}
      Inl{Equal.trans(Mu(), Me.Read(Gh.Up(x, t, v), 0, 34), Me.Read(H.To(v, x, t), 0, 34), Me.Read(v, 0, 34), H.put.other(H.To(v, x, t), 38, k, 34, {==}), H.to.word(v, x, t, 34, H.far(34n, {==}, {==}), (%e : H.Fine(v, H.Act.more{_, k}); f)))}

def turned.of(r: Q.Host, +two: Nat, +v: Mm.Buffers, +p: U32, b: Q.Base(r, two, v), +h: S.Control.is(v, 34, p)) -> Turned(v, Q.To(r, v)):
  match r b:
    case Q.Host{_, +x, +t, Q.Reply.stay{}} Tuple{+f, Tuple{_, +y}}:
      Inl{St.word(x, t, two, v, 34, H.far(34n, {==}, {==}), f, y)}
    case Q.Host{_, H.Act.more{+a, +k}, +t, Q.Reply.said{}} Tuple{+f, Tuple{_, Tuple{_, Tuple{_, Tuple{+v5, Tuple{_, Tuple{+lk, _}}}}}}}:
      turned.at(a, k, t, v, p, f, has.four(v, v5), lk, Ot.place(a, k, v, f), h)
    case Q.Host{_, H.Act.more{+a, +k}, +t, Q.Reply.more{}} Tuple{+f, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+v5, Tuple{_, Tuple{+lk, _}}}}}}}}:
      turned.at(a, k, t, v, p, f, has.four(v, v5), lk, Ot.place(a, k, v, f), h)
    case Q.Host{+c, H.Act.idle{}, +t, Q.Reply.said{}} Tuple{_, Tuple{_, q}}:
      Empty.absurd(Turned(v, Q.To(Q.Host{c, H.Act.idle{}, t, Q.Reply.said{}}, v)), q)
    case Q.Host{+c, H.Act.idle{}, +t, Q.Reply.more{}} Tuple{_, Tuple{_, q}}:
      Empty.absurd(Turned(v, Q.To(Q.Host{c, H.Act.idle{}, t, Q.Reply.more{}}, v)), q)

# LEMMA
def turned(+r: Q.Host, +two: Nat, +v: Mm.Buffers, +b: Q.Base(r, two, v), h: Hp.Ex(U32, p => Count(v, p))) -> Turned(v, Q.To(r, v)):
  match h:
    case Tuple{+p, +c}:
      turned.of(r, two, v, p, b, count.word(v, p, c))

# LEMMA: the word 34 says no more pages than the memory has
def counts(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, n: A.Ended(l, r, two, bs, cs), h: N.Counted(bs)) -> N.Counted(cs):
  match n:
    case Tuple{_, Tuple{_, Tuple{+e, Tuple{_, b}}}}:
      %Equal.sym(Mm.Buffers, cs, Q.To(r, bs), e) : N.Counted(_)
      counted(r, two, bs, b, count.of(bs, h))

def shared(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, two, bs, cs)) -> Q.Shared.same(cs, bs):
  Q.shared(Nat.is_eq(0n, l), r, two, bs, cs, A.first(l, r, two, bs, cs, n))

def loaded.of(g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r1: U32, +e: U32, +w: Nat, +l: Nat, +r: Q.Host, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), sh: Q.Shared.same(cs, bs), h: N.Loaded(N.Turn{g, q, s, r1, e, w}, bs)) -> N.Loaded(N.Turn{g, q, s, r1, e, w}, cs):
  match g n sh h:
    case N.Prog{+ps, +k, +y, +top, +two, +ms} +n Tuple{_, Tuple{_, +e3}} Tuple{a, Tuple{c, Tuple{d, Tuple{t, o}}}}:
      (a, (program(q, ps, k, y, top, two, ms, bs, cs, e3, c), (counts(l, r, two, bs, cs, n, d), (table(k, bs, cs, e3, t), o))))

# THE PROGRAM STAYS
def loaded(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r1: U32, +e: U32, +w: Nat, +l: Nat, +r: Q.Host, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), h: N.Loaded(N.Turn{g, q, s, r1, e, w}, bs)) -> N.Loaded(N.Turn{g, q, s, r1, e, w}, cs):
  loaded.of(g, q, s, r1, e, w, l, r, bs, cs, n, shared(l, r, N.Prog.two(g), bs, cs, n), h)
