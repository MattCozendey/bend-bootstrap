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
import ../../Machine/proofs/group_turn.bend as Gv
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
import ./lanes_follow_grant.bend as Gt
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

# The likeness in front of the turn and behind it
# -----------------------------------------------

def weak.talk(b0: Bool, b3: Bool, b4: Bool, +i: U32, +e0: {U32.is_eq(i, 0) == b0 : Bool}, +e3: {U32.is_eq(i, 3) == b3 : Bool}, +e4: {U32.is_eq(i, 4) == b4 : Bool}, t: Yes(b0 || (b3 || (b4 || U32.is_eq(i, 5)))), h: Yes(F.Free(i, False{}, True{}))) -> Yes(F.Free(i, False{}, False{})):
  match b0 b3 b4:
    case True{} _ _:
      K.ff(Yes(F.Free(i, False{}, False{})), (%Q.eq.of(i, 0, e0) : Yes(F.Free(_, False{}, True{})); h))
    case False{} True{} _:
      %Equal.sym(U32, i, 3, Q.eq.of(i, 3, e3)) : Yes(F.Free(_, False{}, False{}))
      {==}
    case False{} False{} True{}:
      %Equal.sym(U32, i, 4, Q.eq.of(i, 4, e4)) : Yes(F.Free(_, False{}, False{}))
      {==}
    case False{} False{} False{}:
      %Equal.sym(U32, i, 5, Q.eq.of(i, 5, t)) : Yes(F.Free(_, False{}, False{}))
      {==}

def weak.if(t: Bool, +i: U32, +e: {Fr.Talk(i) == t : Bool}, h: Yes(F.Free(i, False{}, True{}))) -> Yes(F.Free(i, False{}, False{})):
  match t:
    case True{}:
      weak.talk(U32.is_eq(i, 0), U32.is_eq(i, 3), U32.is_eq(i, 4), i, {==}, {==}, {==}, e, h)
    case False{}:
      (%Fr.free.any(i, False{}, True{}, False{}, False{}, e) : Yes(_); h)

def weak(waits: Bool, +i: U32, h: Yes(F.Free(i, False{}, waits))) -> Yes(F.Free(i, False{}, False{})):
  match waits:
    case True{}:
      weak.if(Fr.Talk(i), i, {==}, h)
    case False{}:
      h

def weak.word(+waits: Bool, +i: U32, +z: Mm.Buffers, +y: Mm.Buffers, h: L.Wd(L.Pt{z, y, False{}, waits}, i)) -> L.Wd(L.Pt{z, y, False{}, False{}}, i):
  match h:
    case Inl{f}:
      Inl{weak(waits, i, f)}
    case Inr{e}:
      Inr{e}

def weak.words(n: Nat, +waits: Bool, +z: Mm.Buffers, +y: Mm.Buffers, h: Sa.All(~L.Pt, ~L.Wd, L.Pt{z, y, False{}, waits}, n)) -> Sa.All(~L.Pt, ~L.Wd, L.Pt{z, y, False{}, False{}}, n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (a, b) = h
      (weak.word(waits, Gr.U(p), z, y, a), weak.words(p, waits, z, y, b))

# LEMMA
def alike(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +z: Mm.Buffers, +y: Mm.Buffers, b: Fn.Near(two, n, waits, hs, z, y), pg: F.Pages.like(Md.Has.host(most), z, y)) -> F.Alike(two, most, False{}, z, y):
  (ws, b1) = b
  (mt, b2) = b1
  (fx, b3) = b2
  (_, +y0) = b3
  +e = {Lr.asked.is(y, 0, y0) : {F.Asked(y) == False{} : Bool}}
  L.alike(two, most, n, False{}, hs, z, y, ((%Equal.sym(Bool, F.Asked(y), False{}, e) : L.Words(two, _, False{}, z, y); weak.words(Sl.Slice.size(two), waits, z, y, ws)), ((pg, Lr.even.no(Md.Has.host(most), z, y, e)), (mt, fx))))

def sim.of(+host: Bool, +two: Nat, +n: Nat, +hs: L.Hs(), +z: Mm.Buffers, +y: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, p: Fn.Post(two, n, hs, z, y, ws, m2, u), pg: F.Pages.like(host, m2, u), ev: L.Even(host, m2, u)) -> L.Sim(host, two, n, False{}, hs, m2, u):
  (w, p1) = p
  (mf, _) = p1
  (w, ((pg, ev), mf))

def fixed.big(+two: Nat, +n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, h: L.Fixed(two, n, m, v)) -> Lo.Big(m):
  Lr.fixed.big(two, n, m, v, h)

def near.parts(+two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +z: Mm.Buffers, +y: Mm.Buffers, b: Fn.Near(two, n, waits, hs, z, y)) -> K.P2(K.P2(Lo.Big(z), Lo.Big(y)), S.Control.is(y, 0, 0)):
  (_, b1) = b
  (mt, b2) = b1
  (_, mt1) = mt
  (_, ls) = mt1
  (l0, _) = ls
  (fx, b3) = b2
  (_, y0) = b3
  +g = fixed.big(two, n, z, y, fx)
  ((g, Fh.big.lane(z, y, g, l0)), y0)

def post.bigs(+two: Nat, +n: Nat, +hs: L.Hs(), +z: Mm.Buffers, +y: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, p: Fn.Post(two, n, hs, z, y, ws, m2, u)) -> K.P2(Lo.Big(m2), Lo.Big(u)):
  (_, p1) = p
  (mf, _) = p1
  (mt, fx) = mf
  (_, mt1) = mt
  (_, ls) = mt1
  (l0, _) = ls
  +g = fixed.big(two, n, m2, u, fx)
  (g, Fh.big.lane(m2, u, g, l0))

def post.sizes(+two: Nat, +n: Nat, +hs: L.Hs(), +z: Mm.Buffers, +y: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, p: Fn.Post(two, n, hs, z, y, ws, m2, u)) -> K.P2(Sa.Sizes(z, m2), Sa.Sizes(y, u)):
  (_, p1) = p
  (_, p2) = p1
  (s, _) = p2
  s

def post.ctl(+two: Nat, +n: Nat, +hs: L.Hs(), +z: Mm.Buffers, +y: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, p: Fn.Post(two, n, hs, z, y, ws, m2, u)) -> K.P2(Sa.Ctl(V(z, y, m2, u), 34), Sa.Ctl(V(z, y, m2, u), 38)):
  (_, p1) = p
  (_, p2) = p1
  (_, p3) = p2
  (c, _) = p3
  c

def post.ask(+two: Nat, +n: Nat, +hs: L.Hs(), +z: Mm.Buffers, +y: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, p: Fn.Post(two, n, hs, z, y, ws, m2, u)) -> K.P2(Lt.Ask(False{}, ws, m2, u), Sa.Is(m2, u, 0, 0)):
  (_, p1) = p
  (_, p2) = p1
  (_, p3) = p2
  (_, p4) = p3
  p4

def back.ask(+ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, b: K.P2(Lo.Big(m2), Lo.Big(u)), a: K.P2(Lt.Ask(False{}, ws, m2, u), Sa.Is(m2, u, 0, 0)), q: Yes(Su.Question(u))) -> Both(ws, m2, u):
  (_, g) = b
  (k, z) = a
  asked.back(ws, m2, u, g, z, k, q)

def there.ask(+ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, b: K.P2(Lo.Big(m2), Lo.Big(u)), a: K.P2(Lt.Ask(False{}, ws, m2, u), Sa.Is(m2, u, 0, 0)), q: Yes(Su.Asks.of(Some{Me.St{ws, m2}}))) -> Both(ws, m2, u):
  (g, _) = b
  (k, z) = a
  asked.there(ws, m2, u, g, z, k, q)

def both.asks(+ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, h: Both(ws, m2, u)) -> Yes(Su.Asks.of(Some{Me.St{ws, m2}})):
  (a, _) = h
  a

def both.lane(+ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, h: Both(ws, m2, u)) -> Asked(u):
  (_, h1) = h
  (_, a) = h1
  a

def pages.sizes(+z: Mm.Buffers, +v: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, v0: S.Control.is(v, 0, 0), s: K.P2(Sa.Sizes(z, m2), Sa.Sizes(v, u)), c: K.P2(Sa.Ctl(V(z, v, m2, u), 34), Sa.Ctl(V(z, v, m2, u), 38)), h: F.Pages.like(True{}, z, v)) -> F.Pages.like(True{}, m2, u):
  (a, b) = s
  (c4, c8) = c
  pages.after(z, v, m2, u, v0, a, b, c4, c8, h)

# What the turn gives
# -------------------

def Turned(+vs: Tr.Vs(), +v: Mm.Buffers, +ws: Tr.Vs(), +u: Mm.Buffers) -> Data:
  {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}

def Out(+host: Bool, +two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, u => K.P2(Turned(us, v, ws, u), K.P2({F.Turn.touches(us, v) == F.Turn.touches(us, z) : T.Touches()}, K.P2(L.Sim(host, two, n, False{}, hs, m2, u), F.Sights(two, most, us, z, v))))>

def even.quiet(q: Bool, +ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, +e: {Su.Question(u) == q : Bool}, b: K.P2(Lo.Big(m2), Lo.Big(u)), a: K.P2(Lt.Ask(False{}, ws, m2, u), Sa.Is(m2, u, 0, 0)), f: @+c: Yes(Su.Asks.of(Some{Me.St{ws, m2}})) -> Empty) -> L.Even(True{}, m2, u):
  match q:
    case False{}:
      Inr{e}
    case True{}:
      Empty.absurd(L.Even(True{}, m2, u), f(both.asks(ws, m2, u, back.ask(ws, m2, u, b, a, e))))

def sights.same(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, b: Fn.Near(two, n, waits, hs, z, v), pg: F.Pages.like(Md.Has.host(most), z, v)) -> F.Sights(two, most, us, z, v):
  (v, (Inl{{==}}, alike(two, most, n, waits, hs, z, v, b, pg)))

# the turn may ask for pages only when c is a contradiction
def still(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +eh: {Md.Has.host(most) == True{} : Bool}, +b: Fn.Near(two, n, waits, hs, z, v), +v0: S.Control.is(v, 0, 0), +pg: F.Pages.like(True{}, z, v), c: @+q: Yes(Su.Asks.of(Some{Me.St{ws, m2}})) -> Empty, g: Fn.Goes(two, n, hs, z, v, us, ws, m2)) -> Out(True{}, two, most, n, hs, us, z, v, ws, m2):
  (+u, g1) = g
  (r, g2) = g1
  (t, +p) = g2
  (u, (r, (t, (sim.of(True{}, two, n, hs, z, v, ws, m2, u, p, pages.sizes(z, v, m2, u, v0, post.sizes(two, n, hs, z, v, ws, m2, u, p), post.ctl(two, n, hs, z, v, ws, m2, u, p), pg), even.quiet(Su.Question(u), ws, m2, u, {==}, post.bigs(two, n, hs, z, v, ws, m2, u, p), post.ask(two, n, hs, z, v, ws, m2, u, p), c)),
    sights.same(two, most, n, waits, hs, us, z, v, b, (%Equal.sym(Bool, Md.Has.host(most), True{}, eh) : F.Pages.like(_, z, v); pg))))))

# The number that the round says
# ------------------------------

def Pv.of(a: Mbu()) -> U32:
  match a:
    case None{}:
      0
    case Some{d}:
      Sv.Spirv.pages(d)

def Pv(+v: Mm.Buffers) -> U32:
  Pv.of(Mm.Buffers.at(v, 1))

def pv.of(+v: Mm.Buffers, +q: U32, h: Gt.There(v, 1, q)) -> {Pv(v) == q : U32}:
  (+d, h1) = h
  (a, b) = h1
  %Equal.sym(Mbu(), Mm.Buffers.at(v, 1), Some{d}, a) : {Pv.of(_) == q : U32}
  b

def pv(+v: Mm.Buffers, +q: U32, h: F.Pages(v, 1, q)) -> {Pv(v) == q : U32}:
  pv.of(v, q, Gt.there(v, 1, q, h))

def Answer(e: R.End()) -> Bool:
  match e:
    case Some{Me.St{_, +u}}:
      Su.Question(u)
    case None{}:
      False{}

# whether the lane asks when its word 34 is q
def Wish(+vs: Tr.Vs(), +v: Mm.Buffers, +q: U32) -> Bool:
  Answer(R.Run(Ma.Turn(), 0, 0, vs, Fh.With(v, q)))

def Goal(+vs: Tr.Vs(), +v: Mm.Buffers) -> U32:
  Bool.pick(U32, Wish(vs, v, Pv(v)), Pv(v), Sv.Spirv.control(v, 34))

def moved.of(+vs: Tr.Vs(), +y: Mm.Buffers, +ws: Tr.Vs(), +u: Mm.Buffers, h: Ts.Same(Tr.More(), R.Run(Ma.Turn(), 0, 0, vs, y), Me.St{ws, u})) -> {Answer(R.Run(Ma.Turn(), 0, 0, vs, y)) == Su.Question(u) : Bool}:
  match h:
    case Tuple{+xs, Tuple{r, _}}:
      %Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, y), Some{Me.St{xs, u}}, r) : {Answer(_) == Su.Question(u) : Bool}
      {==}

def agree(+two: Nat, +vs: Tr.Vs(), +us: Tr.Vs(), +d: S.Cpu, f: Tr.From(two, vs, d), g: Tr.From(two, us, d)) -> {Ts.Only(vs, Ts.Kept()) == Ts.Only(us, Ts.Kept()) : Tr.Vs()}:
  (f1, f2) = f
  (c1, t1) = f2
  (g1, g2) = g
  (c2, t2) = g2
  Wm.agree(vs, us, d, Gr.U(two), f1, g1, c1, c2, t1, t2)

def full.of(+two: Nat, +vs: Tr.Vs(), +d: S.Cpu, f: Tr.From(two, vs, d)) -> Gv.Full(vs):
  (a, _) = f
  a

# LEMMA
def moved(+two: Nat, +vs: Tr.Vs(), +us: Tr.Vs(), +d: S.Cpu, +f: Tr.From(two, vs, d), +g: Tr.From(two, us, d), +y: Mm.Buffers, +ws: Tr.Vs(), +u: Mm.Buffers, run: Turned(us, y, ws, u)) -> {Answer(R.Run(Ma.Turn(), 0, 0, vs, y)) == Su.Question(u) : Bool}:
  moved.of(vs, y, ws, u, Tr.turn.all(us, vs, y, Me.St{ws, u}, agree(two, us, vs, d, g, f), full.of(two, us, d, g), full.of(two, vs, d, f), run))

# the lane that has the pages in the word 34 too asks when the model does
def wish.at(+two: Nat, +n: Nat, +hs: L.Hs(), +vs: Tr.Vs(), +us: Tr.Vs(), +d: S.Cpu, +f: Tr.From(two, vs, d), +g: Tr.From(two, us, d), +z: Mm.Buffers, +v: Mm.Buffers, +q: U32, +ws: Tr.Vs(), +m2: Mm.Buffers, k: Yes(Su.Asks.of(Some{Me.St{ws, m2}})), h: Fn.Goes(two, n, hs, z, Fh.With(v, q), us, ws, m2)) -> Yes(Wish(vs, v, q)):
  (+u, h1) = h
  (r, h2) = h1
  (_, +p) = h2
  Equal.trans(Bool, Wish(vs, v, q), Su.Question(u), True{}, moved(two, vs, us, d, f, g, Fh.With(v, q), ws, u, r), asked.to(u, both.lane(ws, m2, u, there.ask(ws, m2, u, post.bigs(two, n, hs, z, Fh.With(v, q), ws, m2, u, p), post.ask(two, n, hs, z, Fh.With(v, q), ws, m2, u, p), k))))

def wish.back(+two: Nat, +n: Nat, +hs: L.Hs(), +vs: Tr.Vs(), +us: Tr.Vs(), +d: S.Cpu, +f: Tr.From(two, vs, d), +g: Tr.From(two, us, d), +z: Mm.Buffers, +v: Mm.Buffers, +q: U32, +ws: Tr.Vs(), +m2: Mm.Buffers, k: Yes(Wish(vs, v, q)), h: Fn.Goes(two, n, hs, z, Fh.With(v, q), us, ws, m2)) -> Yes(Su.Asks.of(Some{Me.St{ws, m2}})):
  (+u, h1) = h
  (r, h2) = h1
  (_, +p) = h2
  both.asks(ws, m2, u, back.ask(ws, m2, u, post.bigs(two, n, hs, z, Fh.With(v, q), ws, m2, u, p), post.ask(two, n, hs, z, Fh.With(v, q), ws, m2, u, p), Equal.trans(Bool, Su.Question(u), Wish(vs, v, q), True{}, Equal.sym(Bool, Wish(vs, v, q), Su.Question(u), moved(two, vs, us, d, f, g, Fh.With(v, q), ws, u, r)), k)))

# the two with other pages
def wrote(+v: Mm.Buffers, +q: U32, b: Lo.Big(v)) -> Fv.Wrote(v, 34, q, Fh.With(v, q)):
  Lo.wrote(v, 34, q, b, {==})

def other.word(+v: Mm.Buffers, +q: U32, +i: U32, +n: Off(U32.is_eq(i, 34)), w: Fv.Wrote(v, 34, q, Fh.With(v, q))) -> Sa.Is(Fh.With(v, q), v, 0, i):
  W.other(v, 0, 34, q, Fh.With(v, q), 0, i, w, Fv.apart(34, i, n))

def rel38.with(+z: Mm.Buffers, +v: Mm.Buffers, +q: U32, +w: Fv.Wrote(v, 34, q, Fh.With(v, q)), h: Rel38(z, v)) -> Rel38(z, Fh.With(v, q)):
  match h:
    case Inl{e}:
      Inl{Equal.trans(Mu(), Me.Read(Fh.With(v, q), 0, 38), Me.Read(v, 0, 38), Me.Read(z, 0, 38), other.word(v, q, 38, {==}, w), e)}
    case Inr{Inl{Tuple{+x, Tuple{p, e}}}}:
      Inr{Inl{(x, (Lr.pages.move(v, Fh.With(v, q), 2, x, p, W.size(v, 0, 34, q, Fh.With(v, q), 2, w)), Equal.trans(Mu(), Me.Read(Fh.With(v, q), 0, 38), Me.Read(v, 0, 38), Some{x}, other.word(v, q, 38, {==}, w), e)))}}
    case Inr{Inr{e}}:
      Inr{Inr{e}}

def like.with(+z: Mm.Buffers, +v: Mm.Buffers, +q: U32, +w: Fv.Wrote(v, 34, q, Fh.With(v, q)), z4: S.Control.is(z, 34, q), pz: F.Pages(z, 1, q), pv: F.Pages(v, 1, q), s2: F.Size.same(z, v, 2), h: Rel38(z, v)) -> F.Pages.like(True{}, z, Fh.With(v, q)):
  ((Equal.trans(Mu(), W.Size(Fh.With(v, q), 2), W.Size(v, 2), W.Size(z, 2), W.size(v, 0, 34, q, Fh.With(v, q), 2, w), s2), rel38.with(z, v, q, w, h)), (q, (q, (Lr.le.same(q), ((pz, Lr.pages.move(v, Fh.With(v, q), 1, q, pv, W.size(v, 0, 34, q, Fh.With(v, q), 1, w))), Inl{Equal.trans(Mu(), Me.Read(Fh.With(v, q), 0, 34), Some{q}, Me.Read(z, 0, 34), W.there(v, 0, 34, q, Fh.With(v, q), w), Equal.sym(Mu(), Me.Read(z, 0, 34), Some{q}, z4))})))))

def like.same(+z: Mm.Buffers, +v: Mm.Buffers, +x: U32, +q: U32, +l: Yes(U32.is_le(x, q)), z4: S.Control.is(z, 34, x), v4: S.Control.is(v, 34, x), pz: F.Pages(z, 1, x), pv: F.Pages(v, 1, q), s2: F.Size.same(z, v, 2), h: Rel38(z, v)) -> F.Pages.like(True{}, z, v):
  ((s2, h), (x, (q, (l, ((pz, pv), Inl{Equal.trans(Mu(), Me.Read(v, 0, 34), Some{x}, Me.Read(z, 0, 34), v4, Equal.sym(Mu(), Me.Read(z, 0, 34), Some{x}, z4))})))))

def open38.with(+ts: T.Touches(), +z: Mm.Buffers, +v: Mm.Buffers, +q: U32, +w: Fv.Wrote(v, 34, q, Fh.With(v, q)), h: Sa.Alt(Sa.Is(z, v, 0, 38), Off(Ls.Touches.arrays(ts)))) -> Sa.Alt(Sa.Is(z, Fh.With(v, q), 0, 38), Off(Ls.Touches.arrays(ts))):
  match h:
    case Inl{e}:
      Inl{Equal.trans(Mu(), Me.Read(z, 0, 38), Me.Read(v, 0, 38), Me.Read(Fh.With(v, q), 0, 38), e, Equal.sym(Mu(), Me.Read(Fh.With(v, q), 0, 38), Me.Read(v, 0, 38), other.word(v, q, 38, {==}, w)))}
    case Inr{e}:
      Inr{e}

# the facts of the turn of the model, for both numbers
def Known(+two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers) -> Data:
  K.P2(Fn.Near(two, n, waits, hs, z, v), K.P2(Yes(Ls.Touches.may(Gr.U(two), F.Turn.touches(us, z))), K.P2(Turned(us, z, ws, m2), K.P2(Sa.Alt(Yes(waits), Off(Fn.Answers(F.Turn.touches(us, z)))), Sa.Alt(Sa.Is(z, v, 0, 38), Off(Ls.Touches.arrays(F.Turn.touches(us, z))))))))

def known.goes(+two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, k: Known(two, n, waits, hs, us, z, v, ws, m2), o: Sa.Alt(Sa.Is(z, v, 0, 34), Off(Ls.Touches.pages(F.Turn.touches(us, z))))) -> Fn.Goes(two, n, hs, z, v, us, ws, m2):
  (b, k1) = k
  (m, k2) = k1
  (r, k3) = k2
  (a, c) = k3
  Fn.goes(two, n, waits, hs, z, v, us, ws, m2, b, m, (a, (o, c)), r)

def known.with(+two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +q: U32, +w: Fv.Wrote(v, 34, q, Fh.With(v, q)), k: Known(two, n, waits, hs, us, z, v, ws, m2)) -> Known(two, n, waits, hs, us, z, Fh.With(v, q), ws, m2):
  (b, k1) = k
  (m, k2) = k1
  (r, k3) = k2
  (a, c) = k3
  (Fh.put(two, n, waits, hs, z, v, q, w, b), (m, (r, (a, open38.with(F.Turn.touches(us, z), z, v, q, w, c)))))

def known.near(+two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, k: Known(two, n, waits, hs, us, z, v, ws, m2)) -> Fn.Near(two, n, waits, hs, z, v):
  (b, _) = k
  b

# no turn asks and reads the word 34 (Turn.dry)
def Dry(+us: Tr.Vs(), +z: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers) -> Data:
  Sa.Alt(Off(Su.Asks.of(Some{Me.St{ws, m2}})), Off(Ls.Touches.pages(F.Turn.touches(us, z))))

def dry.use(+us: Tr.Vs(), +z: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, h: Dry(us, z, ws, m2), +a: Yes(Su.Asks.of(Some{Me.St{ws, m2}}))) -> Off(Ls.Touches.pages(F.Turn.touches(us, z))):
  match h:
    case Inl{e}:
      K.ft(Off(Ls.Touches.pages(F.Turn.touches(us, z))), Equal.trans(Bool, True{}, Su.Asks.of(Some{Me.St{ws, m2}}), False{}, Equal.sym(Bool, Su.Asks.of(Some{Me.St{ws, m2}}), True{}, a), e))
    case Inr{e}:
      e

# The lane does not ask: the number is its word 34
def calm(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +vs: Tr.Vs(), +us: Tr.Vs(), +d: S.Cpu, +f: Tr.From(two, vs, d), +g: Tr.From(two, us, d), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +q: U32, +x: U32, +eh: {Md.Has.host(most) == True{} : Bool}, +k: Known(two, n, waits, hs, us, z, v, ws, m2), +v0: S.Control.is(v, 0, 0), +w: Fv.Wrote(v, 34, q, Fh.With(v, q)),
  +l: Yes(U32.is_le(x, q)), +z4: S.Control.is(z, 34, x), +v4: S.Control.is(v, 34, x), pz: F.Pages(z, 1, x), pv: F.Pages(v, 1, q), s2: F.Size.same(z, v, 2), h8: Rel38(z, v), +dry: Dry(us, z, ws, m2), +no: Off(Wish(vs, v, q))) -> Out(True{}, two, most, n, hs, us, z, v, ws, m2):
  still(two, most, n, waits, hs, us, z, v, ws, m2, eh, known.near(two, n, waits, hs, us, z, v, ws, m2, k), v0, like.same(z, v, x, q, l, z4, v4, pz, pv, s2, h8), +a => K.ft(Empty, Equal.trans(Bool, True{}, Wish(vs, v, q), False{}, Equal.sym(Bool, Wish(vs, v, q), True{}, wish.at(two, n, hs, vs, us, d, f, g, z, v, q, ws, m2, a, known.goes(two, n, waits, hs, us, z, Fh.With(v, q), ws, m2, known.with(two, n, waits, hs, us, z, v, ws, m2, q, w, k), Inr{dry.use(us, z, ws, m2, dry, a)}))), no)),
    known.goes(two, n, waits, hs, us, z, v, ws, m2, k, Inl{Equal.trans(Mu(), Me.Read(z, 0, 34), Some{x}, Me.Read(v, 0, 34), z4, Equal.sym(Mu(), Me.Read(v, 0, 34), Some{x}, v4))}))

def pages.both(+z: Mm.Buffers, +v: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +q: U32, s: K.P2(Sa.Sizes(z, m2), Sa.Sizes(v, u)), c: K.P2(Sa.Ctl(V(z, v, m2, u), 34), Sa.Ctl(V(z, v, m2, u), 38)), s2: F.Size.same(z, v, 2), r: Rel38(z, v), pz: F.Pages(z, 1, q), pv: F.Pages(v, 1, q), w: F.Wants(u)) -> F.Pages.like(True{}, m2, u):
  (a, b) = s
  (_, c8) = c
  pages.ask(z, v, m2, u, q, a, b, c8, s2, r, pz, pv, w)

def even.both(+z: Mm.Buffers, +v: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, s: K.P2(Sa.Sizes(z, m2), Sa.Sizes(v, u)), e: F.Size.same(z, v, 1)) -> L.Even(True{}, m2, u):
  (a, b) = s
  (_, a0) = a
  (a1, _) = a0
  (_, b0) = b
  (b1, _) = b0
  Inl{size.after(z, v, m2, u, 1, a1, b1, e)}

def size.pages(+z: Mm.Buffers, +v: Mm.Buffers, +q: U32, h: F.Pages(z, 1, q), g: F.Pages(v, 1, q)) -> F.Size.same(z, v, 1):
  (_, a) = h
  (_, c) = g
  Equal.trans(Mu(), W.Size(v, 1), Some{U32.mul(q, 16384)}, W.Size(z, 1), c, Equal.sym(Mu(), W.Size(z, 1), Some{U32.mul(q, 16384)}, a))

def asks.go(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +q: U32, +w: Fv.Wrote(v, 34, q, Fh.With(v, q)), b: Fn.Near(two, n, waits, hs, z, Fh.With(v, q)), pg: F.Pages.like(Md.Has.host(most), z, Fh.With(v, q)), +pz: F.Pages(z, 1, q), +pv: F.Pages(v, 1, q), s2: F.Size.same(z, v, 2), h8: Rel38(z, v), +a: Yes(Su.Asks.of(Some{Me.St{ws, m2}})), +off: Off(Ls.Touches.pages(F.Turn.touches(us, z))), g: Fn.Goes(two, n, hs, z, v, us, ws, m2)) -> Out(True{}, two, most, n, hs, us, z, v, ws, m2):
  (+u, g1) = g
  (r, g2) = g1
  (+t, +p) = g2
  +s = {post.sizes(two, n, hs, z, v, ws, m2, u, p) : K.P2(Sa.Sizes(z, m2), Sa.Sizes(v, u))}
  (u, (r, (t, (sim.of(True{}, two, n, hs, z, v, ws, m2, u, p, pages.both(z, v, m2, u, q, s, post.ctl(two, n, hs, z, v, ws, m2, u, p), s2, h8, pz, pv, both.lane(ws, m2, u, there.ask(ws, m2, u, post.bigs(two, n, hs, z, v, ws, m2, u, p), post.ask(two, n, hs, z, v, ws, m2, u, p), a))), even.both(z, v, m2, u, s, size.pages(z, v, q, pz, pv))),
    (Fh.With(v, q), (Inr{(q, ({==}, (%Equal.sym(T.Touches(), F.Turn.touches(us, v), F.Turn.touches(us, z), t) : Off(Ls.Touches.pages(_)); off)))}, alike(two, most, n, waits, hs, z, Fh.With(v, q), b, pg)))))))

# The lane asks: the number is that of its pages
def asks(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +vs: Tr.Vs(), +us: Tr.Vs(), +d: S.Cpu, +f: Tr.From(two, vs, d), +g: Tr.From(two, us, d), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +q: U32, +eh: {Md.Has.host(most) == True{} : Bool}, +k: Known(two, n, waits, hs, us, z, v, ws, m2), +w: Fv.Wrote(v, 34, q, Fh.With(v, q)),
  +z4: S.Control.is(z, 34, q), +pz: F.Pages(z, 1, q), +pv: F.Pages(v, 1, q), +s2: F.Size.same(z, v, 2), +h8: Rel38(z, v), +dry: Dry(us, z, ws, m2), yes: Yes(Wish(vs, v, q))) -> Out(True{}, two, most, n, hs, us, z, v, ws, m2):
  +v2 = Fh.With(v, q)
  +k2 = {known.with(two, n, waits, hs, us, z, v, ws, m2, q, w, k) : Known(two, n, waits, hs, us, z, v2, ws, m2)}
  +a = {wish.back(two, n, hs, vs, us, d, f, g, z, v, q, ws, m2, yes, known.goes(two, n, waits, hs, us, z, v2, ws, m2, k2, Inl{Equal.trans(Mu(), Me.Read(z, 0, 34), Some{q}, Me.Read(v2, 0, 34), z4, Equal.sym(Mu(), Me.Read(v2, 0, 34), Some{q}, W.there(v, 0, 34, q, v2, w)))})) : Yes(Su.Asks.of(Some{Me.St{ws, m2}}))}
  +off = {dry.use(us, z, ws, m2, dry, a) : Off(Ls.Touches.pages(F.Turn.touches(us, z)))}
  asks.go(two, most, n, waits, hs, us, z, v, ws, m2, q, w, known.near(two, n, waits, hs, us, z, v2, ws, m2, k2), (%Equal.sym(Bool, Md.Has.host(most), True{}, eh) : F.Pages.like(_, z, v2); like.with(z, v, q, w, z4, pz, pv, s2, h8)), pz, pv, s2, h8, a, off, known.goes(two, n, waits, hs, us, z, v, ws, m2, k, Inr{off}))
