# The buffers have whole pages on the way
# ======================================
#
# F.Paged of ./lanes_follow.bend at the start of a way holds at each place of it. LEMMAS turn, bulk, host: one for each kind of act.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Mt
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/puts.bend as Pu
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_like_rest.bend as Lr

def Mu() -> Data:
  Maybe<&2, U32>

def moved(host: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +e1: F.Size.same(v, u, 1), +e2: F.Size.same(v, u, 2), h: F.Paged.at(host, v)) -> F.Paged.at(host, u):
  match host h:
    case True{} Tuple{Tuple{+p, +a}, Tuple{+q, +b}}:
      ((p, Lr.pages.move(v, u, 1, p, a, e1)), (q, Lr.pages.move(v, u, 2, q, b, e2)))
    case False{} Tuple{Tuple{+p, +a}, Tuple{+n, +b}}:
      ((p, Lr.pages.move(v, u, 1, p, a, e1)), (n, Equal.trans(Mu(), W.Size(u, 2), W.Size(v, 2), Some{n}, e2, b)))

def turn.at(+host: Bool, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +ks: N.Halfs(), +h: F.Paged.at(host, v), s: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, ks)) -> F.Paged.at(host, u):
  (+vs, h1) = s
  (+ws, h2) = h1
  (_, h3) = h2
  (h4, _) = h3
  (_, +run) = h4
  moved(host, v, u, Pu.sizes(Ma.Turn(), 1, 0, 0, vs, v, ws, u, run), Pu.sizes(Ma.Turn(), 2, 0, 0, vs, v, ws, u, run), h)

def bulk.at(+host: Bool, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +h: F.Paged.at(host, v), s: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{})) -> F.Paged.at(host, u):
  (_, h0) = s
  (+vs, h1) = h0
  (+ws, h2) = h1
  (_, h3) = h2
  (h4, _) = h3
  (+xs, h5) = h4
  (+ys, h6) = h5
  (_, h7) = h6
  (_, h8) = h7
  (_, +run) = h8
  +as = {List.append(&2, U32, vs, xs) : List<&2, U32>}
  +bs = {List.append(&2, U32, ws, ys) : List<&2, U32>}
  moved(host, v, u, Pu.sizes(G.Group.turn(), 1, 0, 0, as, v, bs, u, run), Pu.sizes(G.Group.turn(), 2, 0, 0, as, v, bs, u, run), h)

def known(+v: Mm.Buffers, +w: Mm.Buffers, h: N.Pages.known(v, w)) -> Hp.Ex(U32, p => F.Pages(w, 1, p)):
  (_, h1) = h
  (+q, h2) = h1
  (h3, _) = h2
  (_, b) = h3
  (q, b)

def memory(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, h: N.Break.puts(v, w, two)) -> Hp.Ex(U32, p => F.Pages(w, 1, p)):
  (h1, _) = h
  (_, h2) = h1
  (_, h3) = h2
  (h4, _) = h3
  (_, h5) = h4
  known(v, w, h5)

def stay(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, h: N.Break.puts(v, w, two)) -> N.Arrays.stay(v, w):
  (_, (h1, _)) = h
  h1

def there(a: Maybe<&2, Mm.Buffer>, b: Maybe<&2, Mm.Buffer>, e: {N.Buffer.all(b) == N.Buffer.all(a) : Maybe<&2, Mt.Tree<Word(32n)>>}, h: Hp.Ex(U32, n => {W.Size.of(a) == Some{n} : Mu()})) -> Hp.Ex(U32, n => {W.Size.of(b) == Some{n} : Mu()}):
  match a b e h:
    case None{} _ _ Tuple{+n, g}:
      K.none.some(U32, Hp.Ex(U32, n => {W.Size.of(b) == Some{n} : Mu()}), n, g)
    case Some{Mm.Buffer{_, +x, _}} None{} e0 _:
      K.none.some(Mt.Tree<Word(32n)>, Hp.Ex(U32, n => {None{} == Some{n} : Mu()}), x, e0)
    case Some{_} Some{+d} _ _:
      (Mm.Buffer.size(d), {==})

def two.one(-G: Type, +v: Mm.Buffers, a: S.Control.is(v, 3, 1), b: S.Control.is(v, 3, 2)) -> G:
  K.ft(G, Equal.cong(Mu(), Bool, x => U32.is_eq(Maybe.default(&2, U32, x, 0), 1), Some{1}, Some{2}, Equal.trans(Mu(), Some{1}, Me.Read(v, 0, 3), Some{2}, Equal.sym(Mu(), Me.Read(v, 0, 3), Some{1}, a), b)))

def granted.at(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +q: U32, +v3: S.Control.is(v, 3, 2), f: Gc.Alt({b == 1 : U32}, {b == 2 : U32}), a: S.Control.is(v, 3, b), g: F.Pages(w, b, q)) -> Hp.Ex(U32, p => F.Pages(w, 2, p)):
  match f:
    case Inl{+e}:
      two.one(Hp.Ex(U32, p => F.Pages(w, 2, p)), v, (%e : S.Control.is(v, 3, _); a), v3)
    case Inr{+e}:
      (q, (%e : F.Pages(w, _, q); g))

def pages.on(+v: Mm.Buffers, +w: Mm.Buffers, +e: F.Size.same(v, w, 2), h: Hp.Ex(U32, p => F.Pages(v, 2, p))) -> Hp.Ex(U32, p => F.Pages(w, 2, p)):
  (+p, +g) = h
  (p, Lr.pages.move(v, w, 2, p, g, e))

def arrays(+most: U32, +v: Mm.Buffers, +w: Mm.Buffers, +h: Hp.Ex(U32, p => F.Pages(v, 2, p)), a: Gc.Alt(S.Control.is(v, 0, 0), F.Granted(most, v, w)), b: Gc.Alt(Gc.And(S.Control.is(v, 0, 4), S.Control.is(v, 3, 2)), Gc.And(F.Size.same(v, w, 2), F.Word.same(v, w, 38)))) -> Hp.Ex(U32, p => F.Pages(w, 2, p)):
  match a b:
    case _ Inr{Tuple{+e, _}}:
      pages.on(v, w, e, h)
    case Inl{+z} Inl{Tuple{+y, _}}:
      Lr.not.four(Hp.Ex(U32, p => F.Pages(w, 2, p)), v, z, y)
    case Inr{Tuple{+b0, Tuple{_, Tuple{_, Tuple{+q, Tuple{Tuple{f, Tuple{v3, _}}, Tuple{Tuple{_, pw}, _}}}}}}} Inl{Tuple{_, +t}}:
      granted.at(v, w, b0, q, t, f, v3, pw)

def host.at(hs: Bool, +most: U32, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: F.Paged.at(hs, v), +p: N.Break.puts(v, w, two), a: F.Answers(hs, most, v, w)) -> F.Paged.at(hs, w):
  match hs h a:
    case True{} Tuple{_, +h2} Tuple{a1, Tuple{a2, _}}:
      (memory(v, w, two, p), arrays(most, v, w, h2, a1, a2))
    case False{} Tuple{_, h2} _:
      (memory(v, w, two, p), there(Mm.Buffers.at(v, 2), Mm.Buffers.at(w, 2), stay(v, w, two, p), h2))

def both(+host: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: F.Paged(host, two, v), f: F.Paged.at(host, v) -> F.Paged.at(host, u)) -> F.Paged(host, two, u):
  (a, b) = h
  (a, f(b))

# LEMMA
def turn(+host: Bool, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +ks: N.Halfs(), h: F.Paged(host, two, v), +s: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, ks)) -> F.Paged(host, two, u):
  both(host, two, v, u, h, +a => turn.at(host, two, d, v, d1, u, ks, a, s))

# LEMMA
def bulk(+host: Bool, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: F.Paged(host, two, v), +s: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{})) -> F.Paged(host, two, u):
  both(host, two, v, u, h, +a => bulk.at(host, two, d, v, d1, u, a, s))

# LEMMA
def host(+hs: Bool, +most: U32, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: F.Paged(hs, two, v), +p: N.Break.puts(v, w, two), +a: F.Answers(hs, most, v, w)) -> F.Paged(hs, two, w):
  both(hs, two, v, w, h, +b => host.at(hs, most, two, v, w, b, p, a))
