import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./operand.bend as O
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

import ./areas_then.bend as T
import ./halt_text.bend as Y

# Halt is a computation, after two questions
# ==========================================

def All() -> Sh.Code:
  G.Hold(G.K(G.At.last()), G.K(1), G.Hold(G.K(G.At.hole()), Ma.Add(G.M(G.K(G.At.hole())), G.K(U32.sub(G.Old.bytes(), G.Start.bytes()))), Ma.End()))

def Twice() -> Sh.Code:
  G.Hold(G.K(G.At.last()), G.K(2), Ma.End())

def How() -> Sh.Code:
  Sh.Code.if{Ma.Join(G.M(G.K(G.At.last())), G.Last.fits()), All(), Twice(), Ma.End()}

def Asks() -> Sh.Code:
  G.When(Ma.And(Ma.Eq(G.V(G.Wish()), G.K(2)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0))), How())

def Stops() -> Sh.Code:
  Ma.Put(0, G.K(G.Reg.gaps()), Ma.Shr(G.Gaps(), 3), G.Epoch.next(G.Mode.put(G.Mode.stop(), Ma.Let(G.Allowed(), G.K(0), Ma.Let(G.Wish(), G.K(0),
      Ma.Put(0, G.K(G.Reg.slide()), Ma.Pick(G.Grounded(), Ma.Add(G.M(G.K(G.At.ground())), G.Nursery.bytes()), G.K(G.Old.bytes())),
        Ma.Put(0, G.K(G.Reg.old()), G.Ground(), Ma.Put(0, G.K(20), G.Ground(), G.Ends.put(G.K(0), G.K(0),
          G.Seq(G.Forget(), G.Seq(G.Tops(), Ma.End())))))))))))

def parts(+f: Sh.Exp) -> {G.Halt(f) == T.Then(G.Seq(Asks(), Stops()), G.Collect(f, Sh.Exp.at{3, f})) : Sh.Code}:
  {==}

def how.one(k: Bool, +links: Nat, +s: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, +la: U32, +gd: U32, +ho: U32, +many: U32, +us: U32, +fu: U32, +aw: U32, +ep: U32, +md: U32, +ec: U32, +cl: U32, +r24: U32, +pg: U32, +r16: U32, +r18: U32, +r20: U32, +r22: U32, +r26: U32, +r23: U32, +r27: U32, +sa: U32, +li: U32, +ol: U32, +ga: U32, +sl: U32, +st: U32) -> {R.Go(Bool.pick(Sh.Code, k, All(), Twice()), Nil{}, Y.Facts(s, me, m, pc, wi), Y.Words(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), Y.Areas(links)) == Some{R.State{Nil{}, Y.Words(Bool.pick(U32, k, 1, 2), gd, Bool.pick(U32, k, U32.add(ho, U32.sub(G.Old.bytes(), G.Start.bytes())), ho), many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st)}} : Maybe<&2, R.State>}:
  match k:
    case True{}:
      {==}
    case False{}:
      {==}

def how(+links: Nat, +s: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, +la: U32, +gd: U32, +ho: U32, +many: U32, +us: U32, +fu: U32, +aw: U32, +ep: U32, +md: U32, +ec: U32, +cl: U32, +r24: U32, +pg: U32, +r16: U32, +r18: U32, +r20: U32, +r22: U32, +r26: U32, +r23: U32, +r27: U32, +sa: U32, +li: U32, +ol: U32, +ga: U32, +sl: U32, +st: U32) -> {R.Go(How(), Nil{}, Y.Facts(s, me, m, pc, wi), Y.Words(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), Y.Areas(links)) == Some{R.State{Nil{}, Y.Words(Bool.pick(U32, Y.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), 1, 2), gd, Bool.pick(U32, Y.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), U32.add(ho, U32.sub(G.Old.bytes(), G.Start.bytes())), ho), many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st)}} : Maybe<&2, R.State>}:
  +k = Y.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)
  +z = {R.State{Nil{}, Y.Words(Bool.pick(U32, k, 1, 2), gd, Bool.pick(U32, k, U32.add(ho, U32.sub(G.Old.bytes(), G.Start.bytes())), ho), many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st)} : R.State}
  T.go.if(k, Ma.Join(G.M(G.K(G.At.last())), G.Last.fits()), All(), Twice(), Ma.End(), Nil{}, Y.Facts(s, me, m, pc, wi), Y.Words(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), Y.Areas(links), A.Num{U32.or(la, Me.Bit(Y.Fits(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)))}, z, z, {==}, {==}, how.one(k, links, s, me, m, pc, wi, la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), {==})

def and.is(a: Bool, b: Bool) -> {U32.is_ne(U32.and(Me.Bit(a), Me.Bit(b)), 0) == a && b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def asks.one(q: Bool, +links: Nat, +s: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, +la: U32, +gd: U32, +ho: U32, +many: U32, +us: U32, +fu: U32, +aw: U32, +ep: U32, +md: U32, +ec: U32, +cl: U32, +r24: U32, +pg: U32, +r16: U32, +r18: U32, +r20: U32, +r22: U32, +r26: U32, +r23: U32, +r27: U32, +sa: U32, +li: U32, +ol: U32, +ga: U32, +sl: U32, +st: U32) -> {R.Go(Bool.pick(Sh.Code, q, How(), Ma.End()), Nil{}, Y.Facts(s, me, m, pc, wi), Y.Words(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), Y.Areas(links)) == Some{R.State{Nil{}, Y.Words(Y.Last(q, Y.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), gd, Y.Hole(q, Y.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st)}} : Maybe<&2, R.State>}:
  match q:
    case True{}:
      how(links, s, me, m, pc, wi, la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st)
    case False{}:
      {==}

def asks(+links: Nat, +s: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, +la: U32, +gd: U32, +ho: U32, +many: U32, +us: U32, +fu: U32, +aw: U32, +ep: U32, +md: U32, +ec: U32, +cl: U32, +r24: U32, +pg: U32, +r16: U32, +r18: U32, +r20: U32, +r22: U32, +r26: U32, +r23: U32, +r27: U32, +sa: U32, +li: U32, +ol: U32, +ga: U32, +sl: U32, +st: U32) -> {R.Go(Asks(), Nil{}, Y.Facts(s, me, m, pc, wi), Y.Words(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), Y.Areas(links)) == Some{R.State{Nil{}, Y.Words(Y.Last(Y.Is.last(wi, gd), Y.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), gd, Y.Hole(Y.Is.last(wi, gd), Y.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st)}} : Maybe<&2, R.State>}:
  +q = Y.Is.last(wi, gd)
  +z = {R.State{Nil{}, Y.Words(Y.Last(q, Y.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), gd, Y.Hole(q, Y.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st)} : R.State}
  T.go.if(q, Ma.And(Ma.Eq(G.V(G.Wish()), G.K(2)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0))), How(), Ma.End(), Ma.End(), Nil{}, Y.Facts(s, me, m, pc, wi), Y.Words(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), Y.Areas(links), A.Num{U32.and(Me.Bit(U32.is_eq(wi, 2)), Me.Bit(U32.is_ne(gd, 0)))}, z, z, {==}, and.is(U32.is_eq(wi, 2), U32.is_ne(gd, 0)), asks.one(q, links, s, me, m, pc, wi, la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), {==})

# ln, hn: what the first part gives
def stops(+ln: U32, +hn: U32, +links: Nat, +s: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, +la: U32, +gd: U32, +ho: U32, +many: U32, +us: U32, +fu: U32, +aw: U32, +ep: U32, +md: U32, +ec: U32, +cl: U32, +r24: U32, +pg: U32, +r16: U32, +r18: U32, +r20: U32, +r22: U32, +r26: U32, +r23: U32, +r27: U32, +sa: U32, +li: U32, +ol: U32, +ga: U32, +sl: U32, +st: U32) -> {R.Go(Stops(), Nil{}, Y.Facts(s, me, m, pc, wi), Y.Words(ln, gd, hn, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), Y.Areas(links)) == Some{Y.Stopped(ln, hn, la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)} : Maybe<&2, R.State>}:
  {==}

def goes(+links: Nat, +s: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, +la: U32, +gd: U32, +ho: U32, +many: U32, +us: U32, +fu: U32, +aw: U32, +ep: U32, +md: U32, +ec: U32, +cl: U32, +r24: U32, +pg: U32, +r16: U32, +r18: U32, +r20: U32, +r22: U32, +r26: U32, +r23: U32, +r27: U32, +sa: U32, +li: U32, +ol: U32, +ga: U32, +sl: U32, +st: U32) -> {R.Go(G.Seq(Asks(), Stops()), Nil{}, Y.Facts(s, me, m, pc, wi), Y.Words(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), Y.Areas(links)) == Some{Y.Stopped(Y.Last(Y.Is.last(wi, gd), Y.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Y.Hole(Y.Is.last(wi, gd), Y.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)} : Maybe<&2, R.State>}:
  +z = {R.State{Nil{}, Y.Words(Y.Last(Y.Is.last(wi, gd), Y.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), gd, Y.Hole(Y.Is.last(wi, gd), Y.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st)} : R.State}
  T.go.if(True{}, G.K(1), Asks(), Ma.End(), Stops(), Nil{}, Y.Facts(s, me, m, pc, wi), Y.Words(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), Y.Areas(links), A.Num{1}, z, Y.Stopped(Y.Last(Y.Is.last(wi, gd), Y.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Y.Hole(Y.Is.last(wi, gd), Y.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), {==}, {==}, asks(links, s, me, m, pc, wi, la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), stops(Y.Last(Y.Is.last(wi, gd), Y.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Y.Hole(Y.Is.last(wi, gd), Y.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), links, s, me, m, pc, wi, la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st))

def halts() -> Y.Halts():
  +vs => +bs => +links => +s => +n => +f => +me => +m => +pc => +wi => +la => +gd => +ho => +many => +us => +fu => +aw => +ep => +md => +ec => +cl => +r24 => +pg => +r16 => +r18 => +r20 => +r22 => +r26 => +r23 => +r27 => +sa => +li => +ol => +ga => +sl => +st => +i => +j => +fi => +r => +ha => +al => +mi =>
    T.on(Me.Code.run(G.Group.slice(G.Halt(f)), n, 0, 0, vs, bs), G.Seq(Asks(), Stops()), G.Collect(f, Sh.Exp.at{3, f}), R.State{Nil{}, Y.Words(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st)}, Y.Stopped(Y.Last(Y.Is.last(wi, gd), Y.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Y.Hole(Y.Is.last(wi, gd), Y.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), n, vs, Y.Facts(s, me, m, pc, wi), bs, Y.Areas(links), s, i, j, r, fi, {==}, goes(links, s, me, m, pc, wi, la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st),
      (bs, ((%parts(f) : {Me.Code.run(G.Group.slice(G.Halt(f)), n, 0, 0, vs, bs) == T.Code(_, n, vs, bs) : Maybe<&2, Me.St>}; {==}), ((ha, ({==}, (V.known(Y.Facts(s, me, m, pc, wi), vs, G.Base(), A.Num{s}, Y.Areas(links), ha, {==}), al))), (mi, ({==}, {==}))))))
