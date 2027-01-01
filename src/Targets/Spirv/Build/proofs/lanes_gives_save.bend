# The save of a lane that gave its work up
# ========================================
#
# v1 is what the lane sees after the word of the record, v2 after it wrote that it waits for nobody (Views of ./lanes_gives_two.bend), and its save follows, with no entries in its variables. LEMMA freed: then it sees some x that is as v1,
# but for the words that ./lanes_gives_slice.bend leaves open, and there the links 17, 44 and 45 are 0.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/blind.bend as Bl
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ./lanes_gives_slice.bend as Gs
import ./lanes_gives_two.bend as Gt
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as La
import ./lanes_on_view.bend as V
import ./lanes_ready_save.bend as Sv
import ./lanes_ready_sim.bend as Rs
import ./lanes_rests_save.bend as Ss
import ./lanes_saves_on.bend as So
import ./lanes_start_saved.bend as Ns
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_still.bend as Q

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# WHAT THE VARIABLES SAY of the slice
def Vals(+two: Nat, +zs: Xs(), +v: Mm.Buffers) -> Data:
  Gc.And(S.Link.is(v, two, 22, T.D(zs, G.Spec())), Gc.And(S.Control.is(v, 9, T.D(zs, Ma.Sp())), S.Control.is(v, 6, T.D(zs, Ma.Pc()))))

# The words that the save does not reach
# --------------------------------------

def sub.if(z: Bool, +lk: Nat, +p: Nat, +q: Nat, +nl: No(Nat.is_eq(Nat.sub(p, lk), q)), +e: {Nat.is_eq(p, Nat.add(lk, q)) == z : Bool}) -> No(z):
  match z:
    case False{}:
      {==}
    case True{}:
      +i = {K.eq.nat(p, Nat.add(lk, q), e) : {p == Nat.add(lk, q) : Nat}}
      +g = {(%K.sub.add(lk, q) : No(Nat.is_eq(_, q)); (%i : No(Nat.is_eq(Nat.sub(_, lk), q)); nl)) : No(Nat.is_eq(q, q))}
      K.ft(No(True{}), Equal.trans(Bool, True{}, Nat.is_eq(q, q), False{}, Equal.sym(Bool, Nat.is_eq(q, q), True{}, Ss.eq.refl(q)), g))

# a link of the slice is not the word p
def away(+two: Nat, +p: Nat, +q: Nat, +f: Fn.Fits(Ko.Size(two)), +hp: Gc.Le(p, Ko.Size(two)), +hq: Gc.Le(1n+q, 128n), +nl: No(Nat.is_eq(Nat.sub(p, So.Lk(two)), q))) -> No(U32.is_eq(U32.add(Ko.Rel(two), Gr.U(q)), Gr.U(p))):
  +i = Nat.add(So.Lk(two), q)
  +li = {Sl.link.word(two, q, hq) : Gc.Le(1n+i, Ko.Size(two))}
  %Gr.nat(So.Lk(two), q) : No(U32.is_eq(_, Gr.U(p)))
  Ss.away(U32.is_eq(Gr.U(i), Gr.U(p)), i, p, Rs.sizes(two, i, f, K.le.trans(i, 1n+i, Ko.Size(two), K.le.succ(i, i, K.le.refl(i)), li)), Rs.sizes(two, p, f, hp), sub.if(Nat.is_eq(p, i), So.Lk(two), p, q, nl, {==}), {==})

def Six(+two: Nat, +p: Nat) -> Data:
  +q = Nat.sub(p, So.Lk(two))
  Gc.And(No(Nat.is_eq(q, 103n)), Gc.And(No(Nat.is_eq(q, 17n)), Gc.And(No(Nat.is_eq(q, 20n)), Gc.And(No(Nat.is_eq(q, 21n)), Gc.And(No(Nat.is_eq(q, 44n)), No(Nat.is_eq(q, 45n)))))))

def six.n5(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +x1: No(a), +x2: No(b), +x3: No(c), +x4: No(d), h: Gc.And(No(e), No(f))) -> Gc.And(No(a), Gc.And(No(b), Gc.And(No(c), Gc.And(No(d), Gc.And(No(e), No(f)))))):
  (x1, (x2, (x3, (x4, h))))

def six.n4(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +x1: No(a), +x2: No(b), +x3: No(c), h: Gc.And(No(d), No(e || f))) -> Gc.And(No(a), Gc.And(No(b), Gc.And(No(c), Gc.And(No(d), Gc.And(No(e), No(f)))))):
  match h:
    case Tuple{+x4, +r}:
      six.n5(a, b, c, d, e, f, x1, x2, x3, x4, Ss.or.no(e, f, r))

def six.n3(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +x1: No(a), +x2: No(b), h: Gc.And(No(c), No(d || (e || f)))) -> Gc.And(No(a), Gc.And(No(b), Gc.And(No(c), Gc.And(No(d), Gc.And(No(e), No(f)))))):
  match h:
    case Tuple{+x3, +r}:
      six.n4(a, b, c, d, e, f, x1, x2, x3, Ss.or.no(d, e || f, r))

def six.n2(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +x1: No(a), h: Gc.And(No(b), No(c || (d || (e || f))))) -> Gc.And(No(a), Gc.And(No(b), Gc.And(No(c), Gc.And(No(d), Gc.And(No(e), No(f)))))):
  match h:
    case Tuple{+x2, +r}:
      six.n3(a, b, c, d, e, f, x1, x2, Ss.or.no(c, d || (e || f), r))

def six.n1(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, h: Gc.And(No(a), No(b || (c || (d || (e || f)))))) -> Gc.And(No(a), Gc.And(No(b), Gc.And(No(c), Gc.And(No(d), Gc.And(No(e), No(f)))))):
  match h:
    case Tuple{+x1, +r}:
      six.n2(a, b, c, d, e, f, x1, Ss.or.no(b, c || (d || (e || f)), r))

def six(+two: Nat, +p: Nat, h: No(Gs.Is.link(Nat.sub(p, So.Lk(two))))) -> Six(two, p):
  +q = Nat.sub(p, So.Lk(two))
  +a = Nat.is_eq(q, 103n)
  +r = Nat.is_eq(q, 17n) || (Nat.is_eq(q, 20n) || (Nat.is_eq(q, 21n) || (Nat.is_eq(q, 44n) || Nat.is_eq(q, 45n))))
  six.n1(a, Nat.is_eq(q, 17n), Nat.is_eq(q, 20n), Nat.is_eq(q, 21n), Nat.is_eq(q, 44n), Nat.is_eq(q, 45n), Ss.or.no(a, r, h))

def Cpu(+p: Nat) -> Data:
  Gc.And(Gc.And(No(Nat.is_eq(p, 7n)), No(Nat.is_eq(p, 8n))), No(Nat.is_eq(p, 10n)))

def cpu.n1(+p: Nat, h: Gc.And(No(Nat.is_eq(p, 7n) || Nat.is_eq(p, 8n)), No(Nat.is_eq(p, 10n)))) -> Cpu(p):
  match h:
    case Tuple{+a, +b}:
      (Ss.or.no(Nat.is_eq(p, 7n), Nat.is_eq(p, 8n), a), b)

def cpu(+p: Nat, h: No(Gs.Is.cpu(p))) -> Cpu(p):
  cpu.n1(p, Ss.or.no(Nat.is_eq(p, 7n) || Nat.is_eq(p, 8n), Nat.is_eq(p, 10n), h))

# One word
# --------

def idle(+two: Nat, +vs: Xs(), +v: Mm.Buffers, +p: Nat, +f: Fn.Fits(Ko.Size(two)), +hp: Gc.Le(p, Ko.Size(two)), a: Six(two, p), b: Cpu(p), h: Vals(two, vs, v)) -> Rs.Idle(So.Puts(two, vs, v), v, 0, Gr.U(p)):
  match a b h:
    case Tuple{+a103, Tuple{_, Tuple{+a20, Tuple{+a21, Tuple{+a44, +a45}}}}} Tuple{Tuple{+c7, +c8}, +c10} Tuple{+b22, Tuple{+b9, +b6}}:
      +fp = {Rs.sizes(two, p, f, hp) : Fn.Fits(p)}
      (Inl{away(two, p, 103n, f, hp, {==}, a103)}, (Inl{away(two, p, 44n, f, hp, {==}, a44)}, (Inr{b22}, (Inl{away(two, p, 21n, f, hp, {==}, a21)}, (Inl{away(two, p, 20n, f, hp, {==}, a20)}, (Inl{away(two, p, 45n, f, hp, {==}, a45)},
        (Inl{Ss.away(U32.is_eq(10, Gr.U(p)), 10n, p, {==}, fp, c10, {==})}, (Inr{b9}, (Inl{Ss.away(U32.is_eq(8, Gr.U(p)), 8n, p, {==}, fp, c8, {==})}, (Inl{Ss.away(U32.is_eq(7, Gr.U(p)), 7n, p, {==}, fp, c7, {==})}, (Inr{b6}, Unit{})))))))))))

def flip(+a: U32, +b: U32, +h: No(U32.is_eq(a, b))) -> No(U32.is_eq(b, a)):
  Equal.trans(Bool, U32.is_eq(b, a), U32.is_eq(a, b), False{}, Bl.flip.eq(b, a), h)

def seventeen(+two: Nat, +p: Nat, a: Six(two, p)) -> No(Nat.is_eq(Nat.sub(p, So.Lk(two)), 17n)):
  (_, (e, _)) = a
  e

# the write of the link 17 is at another word too
def first(+two: Nat, +v1: Mm.Buffers, +v2: Mm.Buffers, +p: Nat, +f: Fn.Fits(Ko.Size(two)), +hp: Gc.Le(p, Ko.Size(two)), +n17: No(Nat.is_eq(Nat.sub(p, So.Lk(two)), 17n)), +w: {Me.Write(v1, 0, Gt.Lk17(two), 0) == Some{v2} : Maybe<&2, Mm.Buffers>}) -> {Me.Read(v2, 0, Gr.U(p)) == Me.Read(v1, 0, Gr.U(p)) : Mu()}:
  W.other(v1, 0, Gt.Lk17(two), 0, v2, 0, Gr.U(p), w, Sc.apart.word(0, Gt.Lk17(two), Gr.U(p), flip(Gt.Lk17(two), Gr.U(p), away(two, p, 17n, f, hp, {==}, n17))))

def word(z: Bool, +two: Nat, +vs: Xs(), +v1: Mm.Buffers, +v2: Mm.Buffers, +s: So.Sized(two, v2), +h: Vals(two, vs, v2), +w: {Me.Write(v1, 0, Gt.Lk17(two), 0) == Some{v2} : Maybe<&2, Mm.Buffers>}, +p: Nat, +hp: Gc.Le(p, Ko.Size(two)), +e: {Gs.Is.loose(So.Lk(two), p) == z : Bool}) -> Gs.One.sim(So.Lk(two), v1, So.Out(two, vs, v2), p):
  match z:
    case True{}:
      Inl{e}
    case False{}:
      +f = {So.fits(two, v2, s) : Fn.Fits(Ko.Size(two))}
      +b = {Ss.or.no(Gs.Is.link(Nat.sub(p, So.Lk(two))), Gs.Is.cpu(p), e) : Gc.And(No(Gs.Is.link(Nat.sub(p, So.Lk(two)))), No(Gs.Is.cpu(p)))}
      +a = {six(two, p, K.p2.fst(No(Gs.Is.link(Nat.sub(p, So.Lk(two)))), No(Gs.Is.cpu(p)), b)) : Six(two, p)}
      Inr{Equal.trans(Mu(), Me.Read(So.Out(two, vs, v2), 0, Gr.U(p)), Me.Read(v2, 0, Gr.U(p)), Me.Read(v1, 0, Gr.U(p)), Rs.kept(So.Puts(two, vs, v2), v2, 0, Gr.U(p), So.there(two, vs, v2, s), idle(two, vs, v2, p, f, hp, a, cpu(p, K.p2.snd(No(Gs.Is.link(Nat.sub(p, So.Lk(two)))), No(Gs.Is.cpu(p)), b)), h)),
        first(two, v1, v2, p, f, hp, seventeen(two, p, a), w))}

def words(n: Nat, +two: Nat, +vs: Xs(), +v1: Mm.Buffers, +v2: Mm.Buffers, +s: So.Sized(two, v2), +h: Vals(two, vs, v2), +w: {Me.Write(v1, 0, Gt.Lk17(two), 0) == Some{v2} : Maybe<&2, Mm.Buffers>}, +hn: Gc.Le(n, Ko.Size(two))) -> Gs.Words(n, So.Lk(two), v1, So.Out(two, vs, v2)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +hp = {K.le.trans(p, 1n+p, Ko.Size(two), K.le.succ(p, p, K.le.refl(p)), hn) : Gc.Le(p, Ko.Size(two))}
      (word(Gs.Is.loose(So.Lk(two), p), two, vs, v1, v2, s, h, w, p, hp, {==}), words(p, two, vs, v1, v2, s, h, w, hp))

def keep(+v1: Mm.Buffers, +v2: Mm.Buffers, +i: U32, +x: U32, +w: {Me.Write(v1, 0, i, x) == Some{v2} : Maybe<&2, Mm.Buffers>}) -> Sc.Shared.same(v2, v1):
  (Sc.buffer.keep(v1, 0, i, x, v2, 1, {==}, w), (Sc.buffer.keep(v1, 0, i, x, v2, 2, {==}, w), Sc.buffer.keep(v1, 0, i, x, v2, 3, {==}, w)))

# LEMMA
def sim(+two: Nat, +vs: Xs(), +v1: Mm.Buffers, +v2: Mm.Buffers, +s: So.Sized(two, v2), +h: Vals(two, vs, v2), +w: {Me.Write(v1, 0, Gt.Lk17(two), 0) == Some{v2} : Maybe<&2, Mm.Buffers>}) -> Gc.And(Gs.Sim(two, v1, So.Out(two, vs, v2)), Sc.Shared.same(So.Out(two, vs, v2), v1)):
  (words(Ko.Size(two), two, vs, v1, v2, s, h, w, K.le.refl(Ko.Size(two))), Sv.shared.then(So.Out(two, vs, v2), v2, v1, Rs.shared(two, v2, So.Out(two, vs, v2), Ns.sees(two, vs, v2, s)), keep(v1, v2, Gt.Lk17(two), 0, w)))

# The save
# --------

# the lane waits for nobody, and has nothing to do. cs: the memory of the state then
def Freed(+two: Nat, +l: Nat, +v1: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, x => Gc.And(S.View.of(cs, l, two, x), Gc.And(Gc.And(Gs.Sim(two, v1, x), Sc.Shared.same(x, v1)), Gc.And(S.Link.is(x, two, 17, 0), Gc.And(S.Link.is(x, two, 44, 0), S.Link.is(x, two, 45, 0))))))

def None(+zs: Xs()) -> Data:
  Gc.And(S.Vars.has(zs, G.Fc(), 0), S.Vars.has(zs, G.Ripe(), 0))

def freed.on(+two: Nat, +l: Nat, +zs: Xs(), +bs: Mm.Buffers, +y: Me.St, +v1: Mm.Buffers, +v2: Mm.Buffers, +vw: S.View.of(bs, l, two, v2), +w: {Me.Write(v1, 0, Gt.Lk17(two), 0) == Some{v2} : Maybe<&2, Mm.Buffers>}, +se: V.Sees(zs, v2, bs, Ko.Start(l, two), Ko.Size(two)), +sz: So.Sized(two, v2), +s0: S.Control.is(v2, 0, 0), +hv: Vals(two, zs, v2), n: None(zs), h: Sv.Rests(two, l, zs),
  +e: {La.Does(La.Save.code(), Gr.U(l), Me.St{zs, bs}) == Some{y} : Maybe<&2, Me.St>}) -> Freed(two, l, v1, C.St.bs(y)):
  match n h:
    case Tuple{+hf, +hr} Tuple{+r, Tuple{+fr, Tuple{+ba, +no}}}:
      +six6 = {Ns.written(two, zs, v2, sz) : Ns.Six(two, zs, v2)}
      (So.Out(two, zs, v2), (So.found(two, Gr.U(l), zs, v2, bs, Ko.Start(l, two), 0, y, ((r, sz), (fr, (s0, {==}))), se, e), (sim(two, zs, v1, v2, sz, hv, w),
        (Ns.on(two, zs, v2, 17, 0, Ns.stays(two, zs, v2, 17n, sz, {==}, Ns.six(17, {==}, {==}, {==}, {==}, {==}, {==})), W.there(v1, 0, Gt.Lk17(two), 0, v2, w)),
          ((%Ns.known(zs, G.Fc(), 0, hf) : S.Link.is(So.Out(two, zs, v2), two, 44, _); (%Ns.over.no(two, zs, v2, Sv.over(two, zs, v2, no)) : S.Link.is(So.Out(two, zs, v2), two, 44, _); Ns.six.fc(two, zs, v2, six6))),
            (%Ns.known(zs, G.Ripe(), 0, hr) : S.Link.is(So.Out(two, zs, v2), two, 45, _); Ns.six.ripe(two, zs, v2, six6)))))))

# LEMMA
def freed(+two: Nat, +l: Nat, +zs: Xs(), +bs: Mm.Buffers, +y: Me.St, +v1: Mm.Buffers, +v2: Mm.Buffers, +f: {Nm.fits(Nu.n30(), Ko.Size(two)) == True{} : Bool}, +vw: S.View.of(bs, l, two, v2), +w: {Me.Write(v1, 0, Gt.Lk17(two), 0) == Some{v2} : Maybe<&2, Mm.Buffers>}, +s0: S.Control.is(v2, 0, 0), +hv: Vals(two, zs, v2), +n: None(zs), +h: Sv.Rests(two, l, zs),
  +e: {La.Does(La.Save.code(), Gr.U(l), Me.St{zs, bs}) == Some{y} : Maybe<&2, Me.St>}) -> Freed(two, l, v1, C.St.bs(y)):
  freed.on(two, l, zs, bs, y, v1, v2, vw, w, Sv.sees(two, l, zs, bs, v2, f, Sv.based(two, l, zs, h), vw), Sv.sized(two, l, bs, v2, f, vw), s0, hv, n, h, e)
