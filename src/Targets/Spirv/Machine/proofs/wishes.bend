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
import ./still.bend as St
import ./wishes_text.bend as Y

# Wishes sets three variables
# ===========================

def parts() -> {G.Wishes() == Ma.Let(G.T(), Ma.Add(Ma.Sub(G.Behind(), G.Nursery.bytes()), Ma.Shl(G.M(G.K(G.At.used())), 16)), Ma.Let(G.T2(), G.M(G.K(G.At.live())), Ma.Let(G.Wish(), Ma.Join(Ma.Lt(Ma.Add(Ma.Add(Ma.Shr(G.V(G.T2()), 1), G.K(U32.shrn(G.Stop.bytes(), 2n))), Ma.Shl(G.M(G.K(G.At.many())), 17)), Ma.Shr(G.V(G.T()), 2)), Ma.And(Ma.Join(Ma.Ne(Ma.Add(G.M(G.K(G.At.full())), G.Used.full()), G.K(0)), Ma.Lt(G.M(G.K(G.At.many())), G.Pieces.most())), Ma.Lt(Ma.Shr(G.V(G.T2()), 1), G.V(G.T())))), G.Early()))) : Sh.Code}:
  {==}

def bits(a: Bool, c: Bool, d: Bool, e: Bool) -> {U32.or(Me.Bit(a), U32.and(U32.or(Me.Bit(c), Me.Bit(d)), Me.Bit(e))) == Me.Bit(a || ((c || d) && e)) : U32}:
  match a c d e:
    case True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

def wants.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +s: U32, +n: U32, +me: U32, +pc: U32, +w: U32, +r24: U32, +bp: U32, +many: U32, +us: U32, +fu: U32, +fl: U32, +lv: U32, +cl: U32, +ls: U32, +ep: U32, +fi: A.Areas.fine(Y.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(s, me, pc, w), Y.Areas(links)), vs), +al: V.All(Y.Words(r24, bp, many, us, fu, fl, lv, cl, ls, ep), Y.Areas(links), s, bs)) ->
    Sigma<&2, &2, U32, x => Sigma<&2, &2, Bool, q => {Me.Code.run(G.Group.slice(G.Wishes()), n, 0, 0, vs, bs) == T.Code(G.Early(), n, L.Puts([L.Known{G.Wish(), Me.Bit(q)}, L.Known{G.T2(), lv}, L.Known{G.T(), x}], vs), bs) : Maybe<&2, Me.St>}>>:
  +x = U32.add(U32.sub(U32.sub(r24, O.Left(U32.add(bp, U32.mul(many, pc)), 16n)), Me.Pick(me, U32.shln(G.Helper.nursery(), 3n), O.Right(U32.shln(G.Nursery(), 3n), U32.to_nat(U32.and(cl, 31))))), O.Left(us, 16n))
  (x, (U32.is_lt(U32.add(U32.add(O.Right(lv, 1n), U32.shrn(G.Stop.bytes(), 2n)), O.Left(many, 17n)), O.Right(x, 2n)) || ((U32.is_ne(U32.add(fl, fu), 0) || U32.is_lt(many, Me.Pick(Me.Bit(U32.is_lt(ep, 4294967288)), U32.and(U32.sub(w, 1), O.Right(U32.sub(G.Lanes(), 1), U32.to_nat(U32.and(ls, 31)))), 0))) && U32.is_lt(O.Right(lv, 1n), x)),
    (%Equal.sym(Sh.Code, G.Wishes(), Ma.Let(G.T(), Ma.Add(Ma.Sub(G.Behind(), G.Nursery.bytes()), Ma.Shl(G.M(G.K(G.At.used())), 16)), Ma.Let(G.T2(), G.M(G.K(G.At.live())), Ma.Let(G.Wish(), Ma.Join(Ma.Lt(Ma.Add(Ma.Add(Ma.Shr(G.V(G.T2()), 1), G.K(U32.shrn(G.Stop.bytes(), 2n))), Ma.Shl(G.M(G.K(G.At.many())), 17)), Ma.Shr(G.V(G.T()), 2)), Ma.And(Ma.Join(Ma.Ne(Ma.Add(G.M(G.K(G.At.full())), G.Used.full()), G.K(0)), Ma.Lt(G.M(G.K(G.At.many())), G.Pieces.most())), Ma.Lt(Ma.Shr(G.V(G.T2()), 1), G.V(G.T())))), G.Early()))), parts()) : {T.Code(_, n, vs, bs) == R.Run(G.Early(), n, Con{V.Fact{G.Wish(), A.Num{Me.Bit(U32.is_lt(U32.add(U32.add(O.Right(lv, 1n), U32.shrn(G.Stop.bytes(), 2n)), O.Left(many, 17n)), O.Right(x, 2n)) || ((U32.is_ne(U32.add(fl, fu), 0) || U32.is_lt(many, Me.Pick(Me.Bit(U32.is_lt(ep, 4294967288)), U32.and(U32.sub(w, 1), O.Right(U32.sub(G.Lanes(), 1), U32.to_nat(U32.and(ls, 31)))), 0))) && U32.is_lt(O.Right(lv, 1n), x)))}}, [V.Fact{G.T2(), A.Num{lv}}, V.Fact{G.T(), A.Num{x}}]}, vs, bs, Y.Areas(links)) : Maybe<&2, Me.St>};
     Equal.trans(Maybe<&2, Me.St>, R.Run(Ma.Let(G.T(), Ma.Add(Ma.Sub(G.Behind(), G.Nursery.bytes()), Ma.Shl(G.M(G.K(G.At.used())), 16)), Ma.Let(G.T2(), G.M(G.K(G.At.live())), Ma.Let(G.Wish(), Ma.Join(Ma.Lt(Ma.Add(Ma.Add(Ma.Shr(G.V(G.T2()), 1), G.K(U32.shrn(G.Stop.bytes(), 2n))), Ma.Shl(G.M(G.K(G.At.many())), 17)), Ma.Shr(G.V(G.T()), 2)), Ma.And(Ma.Join(Ma.Ne(Ma.Add(G.M(G.K(G.At.full())), G.Used.full()), G.K(0)), Ma.Lt(G.M(G.K(G.At.many())), G.Pieces.most())), Ma.Lt(Ma.Shr(G.V(G.T2()), 1), G.V(G.T())))), G.Early()))), n, Nil{}, vs, bs, Y.Areas(links)), R.Run(Ma.Let(G.T2(), G.M(G.K(G.At.live())), Ma.Let(G.Wish(), Ma.Join(Ma.Lt(Ma.Add(Ma.Add(Ma.Shr(G.V(G.T2()), 1), G.K(U32.shrn(G.Stop.bytes(), 2n))), Ma.Shl(G.M(G.K(G.At.many())), 17)), Ma.Shr(G.V(G.T()), 2)), Ma.And(Ma.Join(Ma.Ne(Ma.Add(G.M(G.K(G.At.full())), G.Used.full()), G.K(0)), Ma.Lt(G.M(G.K(G.At.many())), G.Pieces.most())), Ma.Lt(Ma.Shr(G.V(G.T2()), 1), G.V(G.T())))), G.Early())), n, [V.Fact{G.T(), A.Num{x}}], vs, bs, Y.Areas(links)), R.Run(G.Early(), n, Con{V.Fact{G.Wish(), A.Num{Me.Bit(U32.is_lt(U32.add(U32.add(O.Right(lv, 1n), U32.shrn(G.Stop.bytes(), 2n)), O.Left(many, 17n)), O.Right(x, 2n)) || ((U32.is_ne(U32.add(fl, fu), 0) || U32.is_lt(many, Me.Pick(Me.Bit(U32.is_lt(ep, 4294967288)), U32.and(U32.sub(w, 1), O.Right(U32.sub(G.Lanes(), 1), U32.to_nat(U32.and(ls, 31)))), 0))) && U32.is_lt(O.Right(lv, 1n), x)))}}, [V.Fact{G.T2(), A.Num{lv}}, V.Fact{G.T(), A.Num{x}}]}, vs, bs, Y.Areas(links)), St.set(G.T(), Ma.Add(Ma.Sub(G.Behind(), G.Nursery.bytes()), Ma.Shl(G.M(G.K(G.At.used())), 16)), Ma.Let(G.T2(), G.M(G.K(G.At.live())), Ma.Let(G.Wish(), Ma.Join(Ma.Lt(Ma.Add(Ma.Add(Ma.Shr(G.V(G.T2()), 1), G.K(U32.shrn(G.Stop.bytes(), 2n))), Ma.Shl(G.M(G.K(G.At.many())), 17)), Ma.Shr(G.V(G.T()), 2)), Ma.And(Ma.Join(Ma.Ne(Ma.Add(G.M(G.K(G.At.full())), G.Used.full()), G.K(0)), Ma.Lt(G.M(G.K(G.At.many())), G.Pieces.most())), Ma.Lt(Ma.Shr(G.V(G.T2()), 1), G.V(G.T())))), G.Early())), n, Nil{}, vs, Y.Facts(s, me, pc, w), Y.Words(r24, bp, many, us, fu, fl, lv, cl, ls, ep), bs, Y.Areas(links), s, A.Num{x}, r, fi, (ha, ({==}, (V.known(Y.Facts(s, me, pc, w), vs, G.Base(), A.Num{s}, Y.Areas(links), ha, {==}), al))), {==}),
       Equal.trans(Maybe<&2, Me.St>, R.Run(Ma.Let(G.T2(), G.M(G.K(G.At.live())), Ma.Let(G.Wish(), Ma.Join(Ma.Lt(Ma.Add(Ma.Add(Ma.Shr(G.V(G.T2()), 1), G.K(U32.shrn(G.Stop.bytes(), 2n))), Ma.Shl(G.M(G.K(G.At.many())), 17)), Ma.Shr(G.V(G.T()), 2)), Ma.And(Ma.Join(Ma.Ne(Ma.Add(G.M(G.K(G.At.full())), G.Used.full()), G.K(0)), Ma.Lt(G.M(G.K(G.At.many())), G.Pieces.most())), Ma.Lt(Ma.Shr(G.V(G.T2()), 1), G.V(G.T())))), G.Early())), n, [V.Fact{G.T(), A.Num{x}}], vs, bs, Y.Areas(links)), R.Run(Ma.Let(G.Wish(), Ma.Join(Ma.Lt(Ma.Add(Ma.Add(Ma.Shr(G.V(G.T2()), 1), G.K(U32.shrn(G.Stop.bytes(), 2n))), Ma.Shl(G.M(G.K(G.At.many())), 17)), Ma.Shr(G.V(G.T()), 2)), Ma.And(Ma.Join(Ma.Ne(Ma.Add(G.M(G.K(G.At.full())), G.Used.full()), G.K(0)), Ma.Lt(G.M(G.K(G.At.many())), G.Pieces.most())), Ma.Lt(Ma.Shr(G.V(G.T2()), 1), G.V(G.T())))), G.Early()), n, [V.Fact{G.T2(), A.Num{lv}}, V.Fact{G.T(), A.Num{x}}], vs, bs, Y.Areas(links)), R.Run(G.Early(), n, Con{V.Fact{G.Wish(), A.Num{Me.Bit(U32.is_lt(U32.add(U32.add(O.Right(lv, 1n), U32.shrn(G.Stop.bytes(), 2n)), O.Left(many, 17n)), O.Right(x, 2n)) || ((U32.is_ne(U32.add(fl, fu), 0) || U32.is_lt(many, Me.Pick(Me.Bit(U32.is_lt(ep, 4294967288)), U32.and(U32.sub(w, 1), O.Right(U32.sub(G.Lanes(), 1), U32.to_nat(U32.and(ls, 31)))), 0))) && U32.is_lt(O.Right(lv, 1n), x)))}}, [V.Fact{G.T2(), A.Num{lv}}, V.Fact{G.T(), A.Num{x}}]}, vs, bs, Y.Areas(links)), St.set(G.T2(), G.M(G.K(G.At.live())), Ma.Let(G.Wish(), Ma.Join(Ma.Lt(Ma.Add(Ma.Add(Ma.Shr(G.V(G.T2()), 1), G.K(U32.shrn(G.Stop.bytes(), 2n))), Ma.Shl(G.M(G.K(G.At.many())), 17)), Ma.Shr(G.V(G.T()), 2)), Ma.And(Ma.Join(Ma.Ne(Ma.Add(G.M(G.K(G.At.full())), G.Used.full()), G.K(0)), Ma.Lt(G.M(G.K(G.At.many())), G.Pieces.most())), Ma.Lt(Ma.Shr(G.V(G.T2()), 1), G.V(G.T())))), G.Early()), n, [V.Fact{G.T(), A.Num{x}}], vs, Y.Facts(s, me, pc, w), Y.Words(r24, bp, many, us, fu, fl, lv, cl, ls, ep), bs, Y.Areas(links), s, A.Num{lv}, r, fi, (ha, ({==}, (V.known(Y.Facts(s, me, pc, w), vs, G.Base(), A.Num{s}, Y.Areas(links), ha, {==}), al))), {==}),
         St.set(G.Wish(), Ma.Join(Ma.Lt(Ma.Add(Ma.Add(Ma.Shr(G.V(G.T2()), 1), G.K(U32.shrn(G.Stop.bytes(), 2n))), Ma.Shl(G.M(G.K(G.At.many())), 17)), Ma.Shr(G.V(G.T()), 2)), Ma.And(Ma.Join(Ma.Ne(Ma.Add(G.M(G.K(G.At.full())), G.Used.full()), G.K(0)), Ma.Lt(G.M(G.K(G.At.many())), G.Pieces.most())), Ma.Lt(Ma.Shr(G.V(G.T2()), 1), G.V(G.T())))), G.Early(), n, [V.Fact{G.T2(), A.Num{lv}}, V.Fact{G.T(), A.Num{x}}], vs, Y.Facts(s, me, pc, w), Y.Words(r24, bp, many, us, fu, fl, lv, cl, ls, ep), bs, Y.Areas(links), s, A.Num{Me.Bit(U32.is_lt(U32.add(U32.add(O.Right(lv, 1n), U32.shrn(G.Stop.bytes(), 2n)), O.Left(many, 17n)), O.Right(x, 2n)) || ((U32.is_ne(U32.add(fl, fu), 0) || U32.is_lt(many, Me.Pick(Me.Bit(U32.is_lt(ep, 4294967288)), U32.and(U32.sub(w, 1), O.Right(U32.sub(G.Lanes(), 1), U32.to_nat(U32.and(ls, 31)))), 0))) && U32.is_lt(O.Right(lv, 1n), x)))}, r, fi, (ha, ({==}, (V.known(Y.Facts(s, me, pc, w), vs, G.Base(), A.Num{s}, Y.Areas(links), ha, {==}), al))), (%bits(U32.is_lt(U32.add(U32.add(O.Right(lv, 1n), U32.shrn(G.Stop.bytes(), 2n)), O.Left(many, 17n)), O.Right(x, 2n)), U32.is_ne(U32.add(fl, fu), 0), U32.is_lt(many, Me.Pick(Me.Bit(U32.is_lt(ep, 4294967288)), U32.and(U32.sub(w, 1), O.Right(U32.sub(G.Lanes(), 1), U32.to_nat(U32.and(ls, 31)))), 0)), U32.is_lt(O.Right(lv, 1n), x)) : {V.Sx(Ma.Join(Ma.Lt(Ma.Add(Ma.Add(Ma.Shr(G.V(G.T2()), 1), G.K(U32.shrn(G.Stop.bytes(), 2n))), Ma.Shl(G.M(G.K(G.At.many())), 17)), Ma.Shr(G.V(G.T()), 2)), Ma.And(Ma.Join(Ma.Ne(Ma.Add(G.M(G.K(G.At.full())), G.Used.full()), G.K(0)), Ma.Lt(G.M(G.K(G.At.many())), G.Pieces.most())), Ma.Lt(Ma.Shr(G.V(G.T2()), 1), G.V(G.T())))), [V.Fact{G.T2(), A.Num{lv}}, V.Fact{G.T(), A.Num{x}}], Y.Facts(s, me, pc, w), Y.Words(r24, bp, many, us, fu, fl, lv, cl, ls, ep), Y.Areas(links)) == Some{A.Num{_}} : Maybe<&2, A.Val>}; {==})))))))

def wants() -> Y.Wants():
  +vs => +bs => +links => +s => +n => +me => +pc => +w => +r24 => +bp => +many => +us => +fu => +fl => +lv => +cl => +ls => +ep => +fi => +r => +ha => +al => wants.of(vs, bs, links, s, n, me, pc, w, r24, bp, many, us, fu, fl, lv, cl, ls, ep, fi, r, ha, al)
