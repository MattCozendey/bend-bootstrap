# What the host is asked for, when the call has not come yet
# ===========================================================
#
# N.Question.now of lanes_now.bend, from what Boots of lanes_boots.bend says of the first lane before the host has answered.

import Base
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Act

def link(+v: Mm.Buffers, +bs: Mm.Buffers, +two: Nat, +i: U32, +x: U32, +f: Act.Fits(two), +vw: S.View.of(bs, 0n, two, v), h: S.Link.is(v, two, i, x)) -> S.Link.is(bs, two, i, x):
  Act.view.read(v, bs, two, U32.add(Gr.U(Sl.Slice.links(two)), i), x, f, vw, h)

def calm(+m: U32, c: B.Calm.mode(m)) -> {U32.is_eq(m, G.Mode.asked()) == False{} : Bool}:
  match c:
    case Inl{+e}:
      %Equal.sym(U32, m, G.Mode.none(), e) : {U32.is_eq(_, G.Mode.asked()) == False{} : Bool}
      {==}
    case Inr{+e}:
      %Equal.sym(U32, m, G.Mode.new(), e) : {U32.is_eq(_, G.Mode.asked()) == False{} : Bool}
      {==}

def zero.of(b: Bool, +q: U32, +e: {U32.is_eq(q, 0) == b : Bool}, h: {Bool.not(b) == False{} : Bool}) -> {q == 0 : U32}:
  match b:
    case True{}:
      No.eq.of(q, 0, e)
    case False{}:
      K.ff({q == 0 : U32}, Equal.sym(Bool, True{}, False{}, h))

# with a question open the word 5 is 0
def five(+v: Mm.Buffers, +bs: Mm.Buffers, +two: Nat, +q: U32, +f: Act.Fits(two), +vw: S.View.of(bs, 0n, two, v), h: B.Kept(Bool.not(U32.is_eq(q, 0)), v)) -> Gc.Alt({q == 0 : U32}, S.Control.is(bs, 5, 0)):
  match h:
    case Inl{+e}:
      Inl{zero.of(U32.is_eq(q, 0), q, {==}, e)}
    case Inr{+c}:
      Inr{Act.view.read(v, bs, two, 5, 0, f, vw, c)}

# the slice of the first lane has a word 3
def third.of(+bs: Mm.Buffers, h: Sigma<&2, &2, U32, x => {Me.Read(bs, 0, U32.add(Gr.U(0n), Gr.U(3n))) == Some{x} : Maybe<&2, U32>}>) -> Sigma<&2, &2, U32, x => S.Control.is(bs, 3, x)>:
  match h:
    case (+x, +e):
      (x, e)

def three.in(+two: Nat) -> {Nat.is_lt(3n, Sl.Slice.size(two)) == True{} : Bool}:
  {==}

def third(+v: Mm.Buffers, +bs: Mm.Buffers, +two: Nat, +f: Act.Fits(two), vw: S.View.of(bs, 0n, two, v)) -> Sigma<&2, &2, U32, x => S.Control.is(bs, 3, x)>:
  match vw:
    case Tuple{+w, Tuple{+s, _}}:
      third.of(bs, Sw.there.word(v, bs, bs, Gr.U(0n), Sl.Slice.size(two), 3n, Act.size.fits(two, f), Nu.fits.le(Nm.n30(), Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two))), f), three.in(two), w, s, {==}))

def Same(+bs: Mm.Buffers, +two: Nat, +q: U32, +a: U32, +p: U32, +m: U32) -> Data:
  Gc.And(S.Control.is(bs, 0, q), Gc.And(S.Link.is(bs, two, G.At.asks(), a), Gc.And(S.Link.is(bs, two, G.At.short(), p), S.Link.is(bs, two, G.At.mode(), m))))

def below(+a: U32, h: Gc.Alt({a == 1 : U32}, {a == 2 : U32})) -> S.Yes(U32.is_lt(a, 3)):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, a, 1, e) : S.Yes(U32.is_lt(_, 3))
      {==}
    case Inr{+e}:
      %Equal.sym(U32, a, 2, e) : S.Yes(U32.is_lt(_, 3))
      {==}

# the program asked, or nobody did
def program(+bs: Mm.Buffers, +two: Nat, +q: U32, +a: U32, +p: U32, +m: U32, +v: Mm.Buffers, +f: Act.Fits(two), +vw: S.View.of(bs, 0n, two, v), w: Same(bs, two, q, a, p, m), +np: {U32.is_eq(p, 2) == False{} : Bool}, +cm: B.Calm.mode(m), +l20: S.Link.is(bs, two, 20, 0), +fv: Gc.Alt({q == 0 : U32}, S.Control.is(bs, 5, 0)),
    h: Gc.Alt(Gc.And({a == 0 : U32}, {U32.is_eq(q, 4) == False{} : Bool}), Gc.And(Gc.Alt({a == 1 : U32}, {a == 2 : U32}), Gc.And({q == 4 : U32}, S.Control.is(v, 3, a)))), t: Sigma<&2, &2, U32, x => S.Control.is(bs, 3, x)>) -> N.Question.now(bs, two):
  match w h t:
    case Tuple{c0, Tuple{la, Tuple{lp, lm}}} Inl{Tuple{+a0, +n4}} Tuple{+x, +c3}:
      (q, (x, (a, (p, (m, ((c0, (c3, (la, (lp, lm)))), (Inl{(n4, (a0, (np, calm(m, cm))))}, (fv, Inr{Inr{Inr{(cm, l20)}}}))))))))
    case Tuple{c0, Tuple{la, Tuple{lp, lm}}} Inr{Tuple{+a12, Tuple{+q4, +c3}}} _:
      (q, (a, (a, (p, (m, ((c0, (Act.view.read(v, bs, two, 3, a, f, vw, c3), (la, (lp, lm)))), (Inr{Inr{(q4, (({==}, below(a, a12)), (np, calm(m, cm))))}}, (fv, Inr{Inr{Inr{(cm, l20)}}}))))))))

# LEMMA. The state stays for more use
def question(+k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +e: U32, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, +f: Act.Fits(N.Prog.two(g)), h: B.Root(False{}, k, d, g, fx, s, e, o, xs, bs)) -> N.Question.now(bs, N.Prog.two(g)) & B.Root(False{}, k, d, g, fx, s, e, o, xs, bs):
  match h:
    case (+v, (+z, (Tuple{+vw, Tuple{+cpu, Tuple{Tuple{Tuple{+l17, Tuple{+l20, +l21}}, Tuple{Tuple{+pk, Tuple{Tuple{+m, Tuple{+hm, +cm}}, +ep}}, +more}}, +mem}}}, Inl{Tuple{Tuple{Tuple{+p, Tuple{+hp, +np}}, Tuple{+q, Tuple{+c0, Tuple{+kp, Tuple{+a, Tuple{+ha, +alt}}}}}}, road}}))):
      +two = N.Prog.two(g)
      (program(bs, two, q, a, p, m, v, f, vw, (Act.view.read(v, bs, two, 0, q, f, vw, c0), (link(v, bs, two, G.At.asks(), a, f, vw, ha), (link(v, bs, two, G.At.short(), p, f, vw, hp), link(v, bs, two, G.At.mode(), m, f, vw, hm)))), np, cm, link(v, bs, two, 20, 0, f, vw, l20), five(v, bs, two, q, f, vw, kp), alt, third(v, bs, two, f, vw)),
        (v, (z, ((vw, (cpu, (((l17, (l20, l21)), ((pk, ((m, (hm, cm)), ep)), more)), mem))), Inl{(((p, (hp, np)), (q, (c0, (kp, (a, (ha, alt)))))), road)}))))
    case (+v, (+z, (Tuple{+vw, Tuple{+cpu, Tuple{Tuple{Tuple{+l17, Tuple{+l20, +l21}}, Tuple{Tuple{+pk, Tuple{Tuple{+m, Tuple{+hm, +cm}}, +ep}}, +more}}, +mem}}}, Inr{Tuple{Tuple{Tuple{+hp, Tuple{+c0, Tuple{+c5, Tuple{+n, Tuple{+c3, +c4}}}}}, +ha}, road}}))):
      +two = N.Prog.two(g)
      ((4, (1, (0, (2, (m, ((Act.view.read(v, bs, two, 0, 4, f, vw, c0), (Act.view.read(v, bs, two, 3, 1, f, vw, c3), (link(v, bs, two, G.At.asks(), 0, f, vw, ha), (link(v, bs, two, G.At.short(), 2, f, vw, hp), link(v, bs, two, G.At.mode(), m, f, vw, hm))))),
          (Inr{Inl{({==}, ({==}, ({==}, Inr{(calm(m, cm), {==})})))}}, (Inr{Act.view.read(v, bs, two, 5, 0, f, vw, c5)}, Inr{Inl{{==}}})))))))),
        (v, (z, ((vw, (cpu, (((l17, (l20, l21)), ((pk, ((m, (hm, cm)), ep)), more)), mem))), Inr{(((hp, (c0, (c5, (n, (c3, c4))))), ha), road)}))))
