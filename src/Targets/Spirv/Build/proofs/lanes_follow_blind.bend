# A turn of the first lane, with the pages that the model takes
# =============================================================
#
# For Turn.law of ./lanes_follow_way.bend. The round of the model says how many pages the machine has in the turn. A turn that asks for pages must have as many as the
# lane has; one that reads the word 34 must read there what the lane reads. No turn does both (Turn.dry of ../../Machine/proofs/host/sure.bend). So the lane alone says
# which number it is (Goal): the lane runs once with the word 34 as it would be in the model, and if it asks then, the number is that of its pages, else its word 34.
# LEMMA host: with this number the turn of the model is that of the lane, and the two are as like behind it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/like_turn.bend as Lt
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_walk_more.bend as Wm
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_free.bend as Fr
import ./lanes_like_rest.bend as Lr
import ./lanes_follow_gave.bend as Fv
import ./lanes_follow_near.bend as Fn
import ./lanes_follow_hat.bend as Fh

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Mbu() -> Data:
  Maybe<&2, Mm.Buffer>

# Questions
# ---------

def read.of(+m: Mm.Buffers, +i: U32, +x: U32, r: Sigma<&2, &2, U32, y => S.Control.is(m, i, y)>, e: Yes(U32.is_eq(Sv.Spirv.control(m, i), x))) -> S.Control.is(m, i, x):
  (+y, +h) = r
  %Equal.trans(U32, y, Sv.Spirv.control(m, i), x, Equal.sym(U32, Sv.Spirv.control(m, i), y, Lo.control(m, i, y, h)), Q.eq.of(Sv.Spirv.control(m, i), x, e)) : S.Control.is(m, i, _)
  h

def read(+m: Mm.Buffers, +i: U32, +x: U32, b: Lo.Big(m), +l: Yes(U32.is_lt(i, 127)), e: Yes(U32.is_eq(Sv.Spirv.control(m, i), x))) -> S.Control.is(m, i, x):
  read.of(m, i, x, Sa.in.some(m, 0, i, Lo.big.in(m, i, b, l)), e)

def Asked(+m: Mm.Buffers) -> Data:
  K.P2(S.Control.is(m, 0, 4), S.Control.is(m, 3, 1))

def asked.of(+m: Mm.Buffers, +b: Lo.Big(m), +q: Yes(Su.Question(m))) -> Asked(m):
  (read(m, 0, 4, b, {==}, K.and.l(U32.is_eq(Sv.Spirv.control(m, 0), 4), U32.is_eq(Sv.Spirv.control(m, 3), 1), q)), read(m, 3, 1, b, {==}, K.and.r(U32.is_eq(Sv.Spirv.control(m, 0), 4), U32.is_eq(Sv.Spirv.control(m, 3), 1), q)))

def asked.to(+m: Mm.Buffers, h: Asked(m)) -> Yes(Su.Question(m)):
  (a, b) = h
  %Equal.sym(U32, Sv.Spirv.control(m, 0), 4, Lo.control(m, 0, 4, a)) : Yes(U32.is_eq(_, 4) && U32.is_eq(Sv.Spirv.control(m, 3), 1))
  %Equal.sym(U32, Sv.Spirv.control(m, 3), 1, Lo.control(m, 3, 1, b)) : Yes(U32.is_eq(4, 4) && U32.is_eq(_, 1))
  {==}

# what the model and the lane have behind the turn when one of them asks
def Both(+ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers) -> Data:
  K.P2(Yes(Su.Asks.of(Some{Me.St{ws, m2}})), K.P2(Asked(m2), Asked(u)))

def to.both(+ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, s: {Maybe.default(&2, U32, Me.At(U32, ws, Ma.Run(), 0), 0) == 0 : U32}, +a: Asked(m2), b: Asked(u)) -> Both(ws, m2, u):
  ((%Equal.sym(U32, Su.Var(ws, Ma.Run()), 0, s) : Yes(U32.is_eq(_, 0) && Su.Question(m2)); asked.to(m2, a)), (a, b))

def back.go(+ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, +m0: S.Control.is(m2, 0, 4), +a0: S.Control.is(u, 0, 4), +a3: S.Control.is(u, 3, 1), h: K.P2(Lt.Stopped(ws), K.P2(Sa.Is(m2, u, 0, 3), Sa.Is(m2, u, 0, 4)))) -> Both(ws, m2, u):
  (s, h1) = h
  (e, _) = h1
  to.both(ws, m2, u, s, (m0, Equal.trans(Mu(), Me.Read(m2, 0, 3), Me.Read(u, 0, 3), Some{1}, e, a3)), (a0, a3))

def back.at(+ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, +z: Sa.Is(m2, u, 0, 0), ak: Lt.Ask(False{}, ws, m2, u), a: Asked(u)) -> Both(ws, m2, u):
  (+a0, +a3) = a
  +m0 = {Equal.trans(Mu(), Me.Read(m2, 0, 0), Me.Read(u, 0, 0), Some{4}, z, a0) : S.Control.is(m2, 0, 4)}
  back.go(ws, m2, u, m0, a0, a3, Fn.asks(K.P2(Lt.Stopped(ws), K.P2(Sa.Is(m2, u, 0, 3), Sa.Is(m2, u, 0, 4))), m2, u, 4, m0, {==}, ak))

# LEMMA. The lane asks
def asked.back(+ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, +b: Lo.Big(u), z: Sa.Is(m2, u, 0, 0), ak: Lt.Ask(False{}, ws, m2, u), q: Yes(Su.Question(u))) -> Both(ws, m2, u):
  back.at(ws, m2, u, z, ak, asked.of(u, b, q))

def there.go(+ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, +a0: S.Control.is(m2, 0, 4), +a3: S.Control.is(m2, 3, 1), +u0: S.Control.is(u, 0, 4), h: K.P2(Lt.Stopped(ws), K.P2(Sa.Is(m2, u, 0, 3), Sa.Is(m2, u, 0, 4)))) -> Both(ws, m2, u):
  (s, h1) = h
  (e, _) = h1
  to.both(ws, m2, u, s, (a0, a3), (u0, Equal.trans(Mu(), Me.Read(u, 0, 3), Me.Read(m2, 0, 3), Some{1}, Equal.sym(Mu(), Me.Read(m2, 0, 3), Me.Read(u, 0, 3), e), a3)))

def there.at(+ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, +z: Sa.Is(m2, u, 0, 0), ak: Lt.Ask(False{}, ws, m2, u), a: Asked(m2)) -> Both(ws, m2, u):
  (+a0, +a3) = a
  +u0 = {Equal.trans(Mu(), Me.Read(u, 0, 0), Me.Read(m2, 0, 0), Some{4}, Equal.sym(Mu(), Me.Read(m2, 0, 0), Me.Read(u, 0, 0), z), a0) : S.Control.is(u, 0, 4)}
  there.go(ws, m2, u, a0, a3, u0, Fn.asks(K.P2(Lt.Stopped(ws), K.P2(Sa.Is(m2, u, 0, 3), Sa.Is(m2, u, 0, 4))), m2, u, 4, a0, {==}, ak))

# LEMMA. The model asks
def asked.there(+ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, +b: Lo.Big(m2), z: Sa.Is(m2, u, 0, 0), ak: Lt.Ask(False{}, ws, m2, u), q: Yes(Su.Asks.of(Some{Me.St{ws, m2}}))) -> Both(ws, m2, u):
  there.at(ws, m2, u, z, ak, asked.of(m2, b, K.and.r(U32.is_eq(Su.Var(ws, Ma.Run()), 0), Su.Question(m2), q)))

# How many pages there are
# ------------------------

def Rel38(+z: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.Alt(F.Word.same(z, v, 38), Gc.Alt(Hp.Ex(U32, x => Gc.And(F.Pages(v, 2, x), S.Control.is(v, 38, x))), F.Untold(z, 38)))

def Rel34(+p: U32, +q: U32, +z: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.Alt(F.Word.same(z, v, 34), Gc.Alt(F.Wants(v), Gc.Alt(Hp.Ex(U32, x => Gc.And(S.Control.is(v, 34, x), Gc.And({U32.is_le(p, x) == True{} : Bool}, {U32.is_le(x, q) == True{} : Bool}))), F.Untold(z, 34))))

def V(+z: Mm.Buffers, +v: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers) -> Sa.View:
  Sa.View{z, v, m2, u}

def after.same(+z: Mm.Buffers, +v: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +i: U32, a: Sa.Is(m2, z, 0, i), b: Sa.Is(u, v, 0, i), c: F.Word.same(z, v, i)) -> F.Word.same(m2, u, i):
  K.trans3(Mu(), Me.Read(u, 0, i), Me.Read(v, 0, i), Me.Read(z, 0, i), Me.Read(m2, 0, i), b, c, Equal.sym(Mu(), Me.Read(m2, 0, i), Me.Read(z, 0, i), a))

def after38(+z: Mm.Buffers, +v: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, su: Sa.Size.is(v, u, 2), c: Sa.Ctl(V(z, v, m2, u), 38), h: Rel38(z, v)) -> Rel38(m2, u):
  match c h:
    case Inl{s} _:
      Inl{Equal.sym(Mu(), Me.Read(m2, 0, 38), Me.Read(u, 0, 38), s)}
    case Inr{Tuple{a, b}} Inl{s}:
      Inl{after.same(z, v, m2, u, 38, a, b, s)}
    case Inr{Tuple{_, b}} Inr{Inl{Tuple{+x, Tuple{p, e}}}}:
      Inr{Inl{(x, (Lr.pages.move(v, u, 2, x, p, su), Equal.trans(Mu(), Me.Read(u, 0, 38), Me.Read(v, 0, 38), Some{x}, b, e)))}}
    case Inr{Tuple{a, _}} Inr{Inr{e}}:
      Inr{Inr{Equal.trans(Mu(), Me.Read(m2, 0, 38), Me.Read(z, 0, 38), Some{65536}, a, e)}}

def wants.not(-G: Type, +v: Mm.Buffers, +z: S.Control.is(v, 0, 0), h: F.Wants(v)) -> G:
  (a, _) = h
  Lr.not.four(G, v, z, a)

def after34(+p: U32, +q: U32, +z: Mm.Buffers, +v: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, v0: S.Control.is(v, 0, 0), c: Sa.Ctl(V(z, v, m2, u), 34), h: Rel34(p, q, z, v)) -> Rel34(p, q, m2, u):
  match c h:
    case Inl{s} _:
      Inl{Equal.sym(Mu(), Me.Read(m2, 0, 34), Me.Read(u, 0, 34), s)}
    case Inr{Tuple{a, b}} Inl{s}:
      Inl{after.same(z, v, m2, u, 34, a, b, s)}
    case Inr{Tuple{_, _}} Inr{Inl{w}}:
      wants.not(Rel34(p, q, m2, u), v, v0, w)
    case Inr{Tuple{_, b}} Inr{Inr{Inl{Tuple{+x, Tuple{e, l}}}}}:
      Inr{Inr{Inl{(x, (Equal.trans(Mu(), Me.Read(u, 0, 34), Me.Read(v, 0, 34), Some{x}, b, e), l))}}}
    case Inr{Tuple{a, _}} Inr{Inr{Inr{e}}}:
      Inr{Inr{Inr{Equal.trans(Mu(), Me.Read(m2, 0, 34), Me.Read(z, 0, 34), Some{65536}, a, e)}}}

def size.after(+z: Mm.Buffers, +v: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +b: U32, a: Sa.Size.is(z, m2, b), c: Sa.Size.is(v, u, b), e: F.Size.same(z, v, b)) -> F.Size.same(m2, u, b):
  K.trans3(Mu(), W.Size(u, b), W.Size(v, b), W.Size(z, b), W.Size(m2, b), c, e, Equal.sym(Mu(), W.Size(m2, b), W.Size(z, b), a))

# LEMMA
def pages.after(+z: Mm.Buffers, +v: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, v0: S.Control.is(v, 0, 0), a: Sa.Sizes(z, m2), b: Sa.Sizes(v, u), c34: Sa.Ctl(V(z, v, m2, u), 34), c38: Sa.Ctl(V(z, v, m2, u), 38), h: F.Pages.like(True{}, z, v)) -> F.Pages.like(True{}, m2, u):
  (_, a0) = a
  (a1, a2) = a0
  (_, b0) = b
  (b1, +b2) = b0
  (h0, h1) = h
  (s2, r) = h0
  (+p, h2) = h1
  (+q, h3) = h2
  (l, h4) = h3
  (h5, t) = h4
  (pz, pv) = h5
  ((size.after(z, v, m2, u, 2, a2, b2, s2), after38(z, v, m2, u, b2, c38, r)), (p, (q, (l, ((Lr.pages.move(z, m2, 1, p, pz, a1), Lr.pages.move(v, u, 1, q, pv, b1)), after34(p, q, z, v, m2, u, v0, c34, t))))))

# the lane asks, and both have as many
def pages.ask(+z: Mm.Buffers, +v: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +q: U32, a: Sa.Sizes(z, m2), b: Sa.Sizes(v, u), c38: Sa.Ctl(V(z, v, m2, u), 38), s2: F.Size.same(z, v, 2), r: Rel38(z, v), pz: F.Pages(z, 1, q), pv: F.Pages(v, 1, q), w: F.Wants(u)) -> F.Pages.like(True{}, m2, u):
  (_, a0) = a
  (a1, a2) = a0
  (_, b0) = b
  (b1, +b2) = b0
  ((size.after(z, v, m2, u, 2, a2, b2, s2), after38(z, v, m2, u, b2, c38, r)), (q, (q, (Lr.le.same(q), ((Lr.pages.move(z, m2, 1, q, pz, a1), Lr.pages.move(v, u, 1, q, pv, b1)), Inr{Inl{w}})))))

# The word 38
def counted.at(a: Mbu(), +z: Mm.Buffers, +b: U32, +x: U32, +e: {Mm.Buffers.at(z, b) == a : Mbu()}, +h: Yes(Su.Counted(a, x))) -> F.Pages(z, b, x):
  match a:
    case None{}:
      K.ff(F.Pages(z, b, x), h)
    case Some{+d}:
      (K.and.l(U32.is_lt(x, 65536), U32.is_eq(Mm.Buffer.size(d), U32.mul(x, 16384)), h), (%Equal.sym(Mbu(), Mm.Buffers.at(z, b), Some{d}, e) : {W.Size.of(_) == Some{U32.mul(x, 16384)} : Mu()};
        (%Q.eq.of(Mm.Buffer.size(d), U32.mul(x, 16384), K.and.r(U32.is_lt(x, 65536), U32.is_eq(Mm.Buffer.size(d), U32.mul(x, 16384)), h)) : {Some{Mm.Buffer.size(d)} == Some{_} : Mu()}; {==})))

def untold.not(-G: Type, +z: Mm.Buffers, +i: U32, e: F.Untold(z, i), l: Yes(U32.is_lt(Sv.Spirv.control(z, i), 65536))) -> G:
  K.ff(G, (%Lo.control(z, i, 65536, e) : Yes(U32.is_lt(_, 65536)); l))

def told.in(+z: Mm.Buffers, +i: U32, r: Sigma<&2, &2, U32, y => S.Control.is(z, i, y)>) -> S.Control.is(z, i, Sv.Spirv.control(z, i)):
  (+y, +h) = r
  %Equal.sym(U32, Sv.Spirv.control(z, i), y, Lo.control(z, i, y, h)) : S.Control.is(z, i, _)
  h

# LEMMA
def told(+z: Mm.Buffers, +i: U32, b: Lo.Big(z), +l: Yes(U32.is_lt(i, 127))) -> S.Control.is(z, i, Sv.Spirv.control(z, i)):
  told.in(z, i, Sa.in.some(z, 0, i, Lo.big.in(z, i, b, l)))

def counts.same(+z: Mm.Buffers, +v: Mm.Buffers, +b: Lo.Big(z), +p: F.Pages(z, 2, Sv.Spirv.control(z, 38)), s: F.Size.same(z, v, 2), h: Rel38(z, v)) -> Sa.Is(z, v, 0, 38):
  match h:
    case Inl{e}:
      Equal.sym(Mu(), Me.Read(v, 0, 38), Me.Read(z, 0, 38), e)
    case Inr{Inl{Tuple{+x, Tuple{px, e}}}}:
      Equal.trans(Mu(), Me.Read(z, 0, 38), Some{x}, Me.Read(v, 0, 38), (%Lr.pages.same(z, 2, Sv.Spirv.control(z, 38), x, p, Lr.pages.move(v, z, 2, x, px, Equal.sym(Mu(), W.Size(v, 2), W.Size(z, 2), s))) : S.Control.is(z, 38, _); told(z, 38, b, {==})), Equal.sym(Mu(), Me.Read(v, 0, 38), Some{x}, e))
    case Inr{Inr{e}}:
      untold.not(Sa.Is(z, v, 0, 38), z, 38, e, K.p2.fst(Yes(U32.is_lt(Sv.Spirv.control(z, 38), 65536)), {W.Size(z, 2) == Some{U32.mul(Sv.Spirv.control(z, 38), 16384)} : Mu()}, p))

def counts.if(a: Bool, +vs: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +most: U32, +ea: {Ls.Touches.arrays(F.Turn.touches(vs, z)) == a : Bool}, +eg: Yes(Md.Gives(most)), +b: Lo.Big(z), c: Yes(Bool.not(a && Md.Gives(most)) || Su.Counted(Mm.Buffers.at(z, 2), Sv.Spirv.control(z, 38))), s: F.Size.same(z, v, 2), h: Rel38(z, v)) ->
  Sa.Alt(Sa.Is(z, v, 0, 38), Off(Ls.Touches.arrays(F.Turn.touches(vs, z)))):
  match a:
    case False{}:
      Inr{ea}
    case True{}:
      Inl{counts.same(z, v, b, counted.at(Mm.Buffers.at(z, 2), z, 2, Sv.Spirv.control(z, 38), {==}, (%eg : Yes(Bool.not(_) || Su.Counted(Mm.Buffers.at(z, 2), Sv.Spirv.control(z, 38))); c)), s, h)}

# The pages that the model knows
# ------------------------------

def Tell(+m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, p => Sigma<&2, &2, U32, q => Sigma<&2, &2, U32, x => K.P2(K.P2(F.Pages(m, 1, p), K.P2(S.Control.is(m, 34, p), S.Control.is(m, 35, 0))), K.P2(K.P2(F.Pages(v, 1, q), S.Control.is(v, 34, x)), K.P2(Yes(U32.is_le(p, q)), K.P2(Yes(U32.is_le(p, x)), Yes(U32.is_le(x, q))))))>>>

def told.pages(a: Mbu(), +m: Mm.Buffers, +x: U32, +y: U32, +e: {Mm.Buffers.at(m, 1) == a : Mbu()}, +h: Yes(Su.Told.at(a, x, y))) -> K.P2(F.Pages(m, 1, x), Yes(U32.is_eq(y, 0))):
  match a:
    case None{}:
      K.ff(K.P2(F.Pages(m, 1, x), Yes(U32.is_eq(y, 0))), h)
    case Some{+d}:
      +g = {K.and.r(U32.is_lt(x, 65536), U32.is_eq(Mm.Buffer.size(d), U32.mul(x, 16384)) && U32.is_eq(y, 0), h) : Yes(U32.is_eq(Mm.Buffer.size(d), U32.mul(x, 16384)) && U32.is_eq(y, 0))}
      (counted.at(Some{d}, m, 1, x, e, K.and.i(U32.is_lt(x, 65536), U32.is_eq(Mm.Buffer.size(d), U32.mul(x, 16384)), K.and.l(U32.is_lt(x, 65536), U32.is_eq(Mm.Buffer.size(d), U32.mul(x, 16384)) && U32.is_eq(y, 0), h), K.and.l(U32.is_eq(Mm.Buffer.size(d), U32.mul(x, 16384)), U32.is_eq(y, 0), g))),
        K.and.r(U32.is_eq(Mm.Buffer.size(d), U32.mul(x, 16384)), U32.is_eq(y, 0), g))

def told.lt(+m: Mm.Buffers, +x: U32, p: F.Pages(m, 1, x)) -> Yes(U32.is_lt(x, 65536)):
  (l, _) = p
  l

def tell.at(+m: Mm.Buffers, +v: Mm.Buffers, +x: U32, +q: U32, +pm: F.Pages(m, 1, x), +m4: S.Control.is(m, 34, x), +m5: S.Control.is(m, 35, 0), pv: F.Pages(v, 1, q), v0: S.Control.is(v, 0, 0), +l: Yes(U32.is_le(x, q)), h: Rel34(x, q, m, v)) -> Tell(m, v):
  match h:
    case Inl{s}:
      (x, (q, (x, ((pm, (m4, m5)), ((pv, Equal.trans(Mu(), Me.Read(v, 0, 34), Me.Read(m, 0, 34), Some{x}, s, m4)), (l, (Lr.le.same(x), l)))))))
    case Inr{Inl{w}}:
      wants.not(Tell(m, v), v, v0, w)
    case Inr{Inr{Inl{Tuple{+y, Tuple{e, Tuple{a, b}}}}}}:
      (x, (q, (y, ((pm, (m4, m5)), ((pv, e), (l, (a, b)))))))
    case Inr{Inr{Inr{e}}}:
      K.ff(Tell(m, v), (%Lr.val(m, 34, x, 65536, m4, e) : Yes(U32.is_lt(_, 65536)); told.lt(m, x, pm)))

def tell.in(+m: Mm.Buffers, +v: Mm.Buffers, +x: U32, +pm: F.Pages(m, 1, x), +m4: S.Control.is(m, 34, x), +m5: S.Control.is(m, 35, 0), v0: S.Control.is(v, 0, 0), h: F.Pages.like(True{}, m, v)) -> Tell(m, v):
  (_, h1) = h
  (+p, h2) = h1
  (+q, h3) = h2
  (l, h4) = h3
  (h5, t) = h4
  (pz, pv) = h5
  +e = {Lr.pages.same(m, 1, p, x, pz, pm) : {p == x : U32}}
  tell.at(m, v, x, q, pm, m4, m5, pv, v0, (%e : Yes(U32.is_le(_, q)); l), (%e : Rel34(_, q, m, v); t))

def tell.two(+m: Mm.Buffers, +v: Mm.Buffers, +b: Lo.Big(m), v0: S.Control.is(v, 0, 0), h: F.Pages.like(True{}, m, v), t: K.P2(F.Pages(m, 1, Sv.Spirv.control(m, 34)), Yes(U32.is_eq(Sv.Spirv.control(m, 35), 0)))) -> Tell(m, v):
  (pm, e) = t
  tell.in(m, v, Sv.Spirv.control(m, 34), pm, told(m, 34, b, {==}), read(m, 35, 0, b, {==}, e), v0, h)

# LEMMA
def tell(+m: Mm.Buffers, +v: Mm.Buffers, +b: Lo.Big(m), v0: S.Control.is(v, 0, 0), h: F.Pages.like(True{}, m, v), t: Yes(Su.Told(m))) -> Tell(m, v):
  tell.two(m, v, b, v0, h, told.pages(Mm.Buffers.at(m, 1), m, Sv.Spirv.control(m, 34), Sv.Spirv.control(m, 35), {==}, t))
