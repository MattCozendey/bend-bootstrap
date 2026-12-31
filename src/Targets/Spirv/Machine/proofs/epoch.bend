import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

import ./areas_then.bend as T
import ./epoch_text.bend as Y

# A new epoch is a computation
# ============================

def begins() -> Y.Begins():
  +vs => +bs => +links => +s => +n => +c => +ep => +st => +i => +j => +fi => +r => +ha => +al => +mi =>
    T.until(G.Epoch.next(Ma.End()), c, R.State{[V.Fact{Ma.Run(), A.Num{0}}], Y.Next.words(U32.add(ep, 1), U32.add(st, 1))}, n, Nil{}, vs, Y.Facts(s), bs, Y.Areas(links), s, i, j, {==},
      R.go(G.Epoch.next(Ma.End()), n, Nil{}, vs, Y.Facts(s), Y.Next.words(ep, st), bs, R.State{[V.Fact{Ma.Run(), A.Num{0}}], Y.Next.words(U32.add(ep, 1), U32.add(st, 1))}, Y.Areas(links), s, i, j, r, fi, (ha, ({==}, (V.known(Y.Facts(s), vs, G.Base(), A.Num{s}, Y.Areas(links), ha, {==}), al))), mi, {==}))

def Forgets() -> Sh.Code:
  G.Hold(G.K(G.At.epoch()), G.V(G.T()), G.Hold(G.K(G.At.follow()), G.K(0), G.Hold(G.K(G.At.copy()), G.K(0), G.Hold(G.K(G.At.full()), G.K(0), Ma.Let(G.Ent(), G.K(0), G.Seq(G.Forget(), G.Hold(G.K(17), G.K(0), Ma.End())))))))

def Test() -> Sh.Code:
  G.When(Ma.Ne(G.V(G.T()), G.M(G.K(G.At.epoch()))), Forgets())

def parts() -> {G.Epoch.see() == Ma.Let(G.T(), Y.Said(), Test()) : Sh.Code}:
  {==}

def one(q: Bool, +links: Nat, +s: U32, +e: U32, +work: U32, +ep: U32, +us: U32, +fu: U32, +aw: U32, +ec: U32, +fo: U32, +co: U32, +fl: U32) -> {R.Go(Bool.pick(Sh.Code, q, Forgets(), Ma.End()), [V.Fact{G.T(), A.Num{e}}], Y.Facts(s), Y.Words(work, ep, us, fu, aw, ec, fo, co, fl), Y.Areas(links)) == Some{Y.After(q, e, work, ep, us, fu, aw, ec, fo, co, fl)} : Maybe<&2, R.State>}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def end(z: R.State, +fs: V.Facts(), +rs: A.Areas()) -> {R.Go(Ma.End(), R.State.us(z), fs, R.State.ps(z), rs) == Some{z} : Maybe<&2, R.State>}:
  match z:
    case R.State{_, _}:
      {==}

def test(+links: Nat, +s: U32, +e: U32, +work: U32, +ep: U32, +us: U32, +fu: U32, +aw: U32, +ec: U32, +fo: U32, +co: U32, +fl: U32) -> {R.Go(Test(), [V.Fact{G.T(), A.Num{e}}], Y.Facts(s), Y.Words(work, ep, us, fu, aw, ec, fo, co, fl), Y.Areas(links)) == Some{Y.After(U32.is_ne(e, ep), e, work, ep, us, fu, aw, ec, fo, co, fl)} : Maybe<&2, R.State>}:
  +q = U32.is_ne(e, ep)
  +z = Y.After(q, e, work, ep, us, fu, aw, ec, fo, co, fl)
  T.go.if(q, Ma.Ne(G.V(G.T()), G.M(G.K(G.At.epoch()))), Forgets(), Ma.End(), Ma.End(), [V.Fact{G.T(), A.Num{e}}], Y.Facts(s), Y.Words(work, ep, us, fu, aw, ec, fo, co, fl), Y.Areas(links), A.Num{Me.Bit(q)}, z, z, {==}, T.bit(q), one(q, links, s, e, work, ep, us, fu, aw, ec, fo, co, fl), end(z, Y.Facts(s), Y.Areas(links)))

def sees() -> Y.Sees():
  +vs => +bs => +links => +s => +n => +e => +work => +ep => +us => +fu => +aw => +ec => +fo => +co => +fl => +i => +j => +h => +fi => +r => +ha => +al => +mi =>
    T.on.end(Me.Code.run(G.Group.slice(G.Epoch.see()), n, 0, 0, vs, bs), Test(), R.State{[V.Fact{G.T(), A.Num{e}}], Y.Words(work, ep, us, fu, aw, ec, fo, co, fl)}, Y.After(U32.is_ne(e, ep), e, work, ep, us, fu, aw, ec, fo, co, fl), n, vs, Y.Facts(s), bs, Y.Areas(links), s, i, j, r, fi, test(links, s, e, work, ep, us, fu, aw, ec, fo, co, fl),
      T.reads(G.T(), Y.Said(), Test(), n, vs, Y.Facts(s), Y.Words(work, ep, us, fu, aw, ec, fo, co, fl), bs, Y.Areas(links), s, i, j, e, h, {==}, ha, V.known(Y.Facts(s), vs, G.Base(), A.Num{s}, Y.Areas(links), ha, {==}), al, mi))
