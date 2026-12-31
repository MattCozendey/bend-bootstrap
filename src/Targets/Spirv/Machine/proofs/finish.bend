import Base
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
import ../../../../Shared/proofs/kit.bend as K
import ./finish_text.bend as X

# Finish is a computation, up to Show
# ===================================

def Reads() -> Sh.Code:
  Ma.Let(G.U0(), Ma.Shl(G.V(Ma.Alt()), 1), Ma.Let(G.KL(), Sh.Exp.at{0, G.V(G.U0())}, Ma.Let(G.KH(), Sh.Exp.at{0, Ma.Add(G.V(G.U0()), G.K(1))}, Ma.End())))

def Left() -> Sh.Exp:
  G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank())))

def Gives() -> Sh.Code:
  G.Rec.put(G.M(G.K(G.At.own())), G.K(4), G.V(G.KL()), G.Rec.put(G.M(G.K(G.At.own())), G.K(5), G.V(G.KH()), G.Say(G.K(2), Ma.Let(G.Ent(), G.K(0), Ma.Let(G.Taken(), G.K(1), Ma.Let(Ma.Run(), G.K(0), Ma.End()))))))

def parts() -> {G.Finish() == T.Then(Reads(), Sh.Code.if{Left(), G.Adopt(), T.Then(Gives(), X.Rest()), Sh.Code.end{}}) : Sh.Code}:
  {==}

def goes.reads(+b: Bool, +s: U32, +links: Nat, +o: Nat, +alt: Nat, +d: U32, +ec: A.Val, +ev: U32, +u0: U32, +u1: U32, +x: A.Val, +y: A.Val, +t0: U32, +t1: U32, +kl: A.Val, +kh: A.Val) -> {R.Go(Reads(), Nil{}, X.Facts(s, b), X.Words(d, ec, ev, u0, u1, x, y, t0, t1, kl, kh), X.Areas(links, o, alt)) == Some{R.State{X.Read(kl, kh), X.Words(d, ec, ev, u0, u1, x, y, t0, t1, kl, kh)}} : Maybe<&2, R.State>}:
  {==}

def flag(b: Bool, +s: U32, +links: Nat, +o: Nat, +alt: Nat, +d: U32, +ec: A.Val, +ev: U32, +u0: U32, +u1: U32, +x: A.Val, +y: A.Val, +t0: U32, +t1: U32, +kl: A.Val, +kh: A.Val) -> {V.Sx(Left(), X.Read(kl, kh), X.Facts(s, b), X.Words(d, ec, ev, u0, u1, x, y, t0, t1, kl, kh), X.Areas(links, o, alt)) == Some{A.Num{Bool.pick(U32, b, t1, t0)}} : Maybe<&2, A.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def goes.gives(b: Bool, +s: U32, +links: Nat, +o: Nat, +alt: Nat, +d: U32, +ec: A.Val, +ev: U32, +u0: U32, +u1: U32, +x: A.Val, +y: A.Val, +t0: U32, +t1: U32, +kl: A.Val, +kh: A.Val) -> {R.Go(Gives(), X.Read(kl, kh), X.Facts(s, b), X.Words(d, ec, ev, u0, u1, x, y, t0, t1, kl, kh), X.Areas(links, o, alt)) == Some{X.Given(u0, u1, t0, t1, kl, kh, b)} : Maybe<&2, R.State>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the lane has read the value, and asks whether the other one has left
def asked(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +alt: Nat, +s: U32, +l: U32, +b: Bool, +d: U32, +ec: A.Val, +ev: U32, +u0: U32, +u1: U32, +x: A.Val, +y: A.Val, +t0: U32, +t1: U32, +kl: A.Val, +kh: A.Val, +i: U32, +j: U32, +fi: A.Areas.fine(X.Areas(links, o, alt)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X.Facts(s, b), X.Areas(links, o, alt)), vs), +al: V.All(X.Words(d, ec, ev, u0, u1, x, y, t0, t1, kl, kh), X.Areas(links, o, alt), s, bs), +mi: R.Miss(X.Words(d, ec, ev, u0, u1, x, y, t0, t1, kl, kh), X.Areas(links, o, alt), s, i, j), +f: U32, +e: {Bool.pick(U32, b, t1, t0) == f : U32}) ->
    T.Until(Me.Code.run(G.Group.slice(G.Finish()), l, 0, 0, vs, bs), Bool.pick(Sh.Code, U32.is_ne(f, 0), G.Adopt(), T.Then(Gives(), X.Rest())), R.State{X.Read(kl, kh), X.Words(d, ec, ev, u0, u1, x, y, t0, t1, kl, kh)}, l, vs, X.Facts(s, b), bs, X.Areas(links, o, alt), s, i, j):
  %Equal.sym(Sh.Code, G.Finish(), T.Then(Reads(), Sh.Code.if{Left(), G.Adopt(), T.Then(Gives(), X.Rest()), Sh.Code.end{}}), parts()) : T.Until(Me.Code.run(G.Group.slice(_), l, 0, 0, vs, bs), Bool.pick(Sh.Code, U32.is_ne(f, 0), G.Adopt(), T.Then(Gives(), X.Rest())), R.State{X.Read(kl, kh), X.Words(d, ec, ev, u0, u1, x, y, t0, t1, kl, kh)}, l, vs, X.Facts(s, b), bs, X.Areas(links, o, alt), s, i, j)
  T.after(R.State{X.Read(kl, kh), X.Words(d, ec, ev, u0, u1, x, y, t0, t1, kl, kh)}, Reads(), Left(), G.Adopt(), T.Then(Gives(), X.Rest()), l, Nil{}, vs, X.Facts(s, b), bs, X.Areas(links, o, alt), s, i, j, A.Num{f}, r, fi, {==},
    (%e : {V.Sx(Left(), X.Read(kl, kh), X.Facts(s, b), X.Words(d, ec, ev, u0, u1, x, y, t0, t1, kl, kh), X.Areas(links, o, alt)) == Some{A.Num{_}} : Maybe<&2, A.Val>}; flag(b, s, links, o, alt, d, ec, ev, u0, u1, x, y, t0, t1, kl, kh)),
    R.go(Reads(), l, Nil{}, vs, X.Facts(s, b), X.Words(d, ec, ev, u0, u1, x, y, t0, t1, kl, kh), bs, R.State{X.Read(kl, kh), X.Words(d, ec, ev, u0, u1, x, y, t0, t1, kl, kh)}, X.Areas(links, o, alt), s, i, j, r, fi, (ha, ({==}, (V.known(X.Facts(s, b), vs, G.Base(), A.Num{s}, X.Areas(links, o, alt), ha, {==}), al))), mi, goes.reads(b, s, links, o, alt, d, ec, ev, u0, u1, x, y, t0, t1, kl, kh)))

def takes() -> X.Takes():
  +vs => +bs => +links => +o => +alt => +s => +l => +b => +d => +ec => +ev => +u0 => +u1 => +x => +y => +t0 => +t1 => +kl => +kh => +i => +j => +e => +fi => +r => +ha => +al => +mi =>
    asked(vs, bs, links, o, alt, s, l, b, d, ec, ev, u0, u1, x, y, t0, t1, kl, kh, i, j, fi, r, ha, al, mi, 1, e)

def gives() -> X.Gives():
  +vs => +bs => +links => +o => +alt => +s => +l => +b => +d => +ec => +ev => +u0 => +u1 => +x => +y => +t0 => +t1 => +kl => +kh => +i => +j => +e => +fi => +r => +ha => +al => +mi =>
    T.on(Me.Code.run(G.Group.slice(G.Finish()), l, 0, 0, vs, bs), Gives(), X.Rest(), R.State{X.Read(kl, kh), X.Words(d, ec, ev, u0, u1, x, y, t0, t1, kl, kh)}, X.Given(u0, u1, t0, t1, kl, kh, b), l, vs, X.Facts(s, b), bs, X.Areas(links, o, alt), s, i, j, r, fi, {==}, goes.gives(b, s, links, o, alt, d, ec, ev, u0, u1, x, y, t0, t1, kl, kh), asked(vs, bs, links, o, alt, s, l, b, d, ec, ev, u0, u1, x, y, t0, t1, kl, kh, i, j, fi, r, ha, al, mi, 0, e))
