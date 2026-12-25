import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../store.bend as S
import ../eval.bend as E
import ../live.bend as L
import ./meaning.bend as Mg
import ./array.bend as Ar
import ./places.bend as P
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./spine.bend as Sp
import ./live_theory.bend as Lt
import ./live_rel.bend as R
import ./live_comp.bend as Cp
import ./live_ref.bend as Rf
import ./live_walk.bend as W
import ./live2_tree.bend as Tt
import ./store_keep.bend as Sk

# The walk of the live check, from its turns
# ==========================================

def ask(b: Bool, -c: St.Ctx, +i: Nat, +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +k: Nat, +l: U32, +hu: R.Under(g, k, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)), +fa: R.Tr(N.fits(32n, List.length(&2, Bool, L.Guard.cols(g)))),
  -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +self: U32, +ps: St.Placed(St.Ctx.ds(c), self, i), +t: U32, +T: Bk.Term, +pt: St.Is(c, w, t, T), nb: R.Tr(Mg.Term.below(T, 0n))
) -> St.Said<c, w, m, L.Called.of(b, St.st(m), t, g, l, self), W.Asked(b, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), T, Rf.Tk(t))>:
  match b:
    case True{}:
      Rf.called_of(c, i, hc, no, g, k, l, hu, ho, fa, w, m, ok, self, ps, t, T, pt, nb)
    case False{}:
      St.Said{w, m, True{}, {==}, ok, Sl.later_refl(w, m), St.If.yes{St.May.yes{Unit{}}}}

# a turn of a later state is one of this state
def turn_up(-c: St.Ctx, -d: Nat, -most: Nat, -i: Nat, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, la: St.Later<w, m, w2, m2>, -p: Nat, -r: L.Walk, -us: Ar.Tree<U32>, -es: W.Ens, z: W.Step<c, d, most, i, w2, m2, p, r, us, es>) -> W.Step<c, d, most, i, w, m, p, r, us, es>:
  match z:
    case W.Turn.go{w3, +m3, us2, es2, e, ok, la2, fu, g2, k}:
      W.Turn.go{w3, m3, us2, es2, e, ok, Sl.later_trans(w, m, w2, m2, w3, m3, la, la2), fu, g2, k}
    case W.Turn.end{w3, +m3, e, ok, la2, q}:
      W.Turn.end{w3, m3, e, ok, Sl.later_trans(w, m, w2, m2, w3, m3, la, la2), q}
    case W.Turn.no{w3, +m3, e, ok, la2}:
      W.Turn.no{w3, m3, e, ok, Sl.later_trans(w, m, w2, m2, w3, m3, la, la2)}

# the call at t was asked for
def turn_asked(b: Bool, -c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: W.Ens, +gg: W.GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: W.Rest(c, d, most, w, p, U32.to_nat(l), rest), +no: St.NamesOk<St.Ctx.N(c)>, +T: Bk.Term, +pt: St.Is(c, w, t, T), +gt: W.TermOk<T, U32.to_nat(l)>, +lok: W.Leaf.ok(leaf, top, t), q: St.If<b, St.May<m, W.Asked(Bool.and(top, L.Ref.may_call(t)), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), T, Rf.Tk(t))>>) -> W.Step<c, d, most, i, w, m, p, L.Term.if(b, St.st(m), Ar.arr(U32, us), l, g, t, W.td(rest)), us, Con{W.En.term{l, g, kk, top, leaf, t, T}, rest}>:
  match b q:
    case False{} q:
      W.Turn.no{w, m, {==}, ok, Sl.later_refl(w, m)}
    case True{} St.If.no{e}:
      K.ft(W.Step<c, d, most, i, w, m, p, L.Term.if(True{}, St.st(m), Ar.arr(U32, us), l, g, t, W.td(rest)), us, Con{W.En.term{l, g, kk, top, leaf, t, T}, rest}>, e)
    case True{} St.If.yes{q}:
      W.term_at(Mg.Knd(t), c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, no, T, R.u_to(S.Ref.kind(t)), Mg.Is.view.at(St.Ctx.N(c), w, t, T, pt), gt, lok, q)

def turn_said(-c: St.Ctx, +d: Nat, +most: Nat, +i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, +fm: R.Tr(N.fits(32n, most)), +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +self: U32, +ps: St.Placed(St.Ctx.ds(c), self, i), -w: Mg.Rows, -m: St.M, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +T: Bk.Term, +rest: W.Ens,
  +pt: St.Is(c, w, t, T), +gt: W.TermOk<T, U32.to_nat(l)>, +gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, kk, l>, +lok: W.Leaf.ok(leaf, top, t), +le: R.Tr(W.Es.le(rest, U32.to_nat(l))), +gr: W.EsOk(c, d, most, w, 1n+p, rest),
  -r: S.St & Bool, z: St.Said<c, w, m, r, W.Asked(Bool.and(top, L.Ref.may_call(t)), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), T, Rf.Tk(t))>
) -> W.Step<c, d, most, i, w, m, p, L.Term.called(r, Ar.arr(U32, us), l, g, t, W.td(rest)), us, Con{W.En.term{l, g, kk, top, leaf, t, T}, rest}>:
  match z:
    case St.Said{w2, +m2, +b, e, +ok2, +la, q}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), b), e) : W.Step<c, d, most, i, w, m, p, L.Term.called(_, Ar.arr(U32, us), l, g, t, W.td(rest)), us, Con{W.En.term{l, g, kk, top, leaf, t, T}, rest}>
      turn_up(c, d, most, i, w, m, w2, m2, la, p, L.Term.if(b, St.st(m2), Ar.arr(U32, us), l, g, t, W.td(rest)), us, Con{W.En.term{l, g, kk, top, leaf, t, T}, rest},
        turn_asked(b, c, d, most, i, hd, ud, w2, m2, ok2, p, us, fu, l, g, kk, top, leaf, t, rest, W.guard_less(St.Ctx.N(c), d, most, p, g, kk, l, gg), Ar.Both{le, W.es_on(c, d, most, w, m, w2, m2, la, p, rest, gr)}, no, T,
          Sl.is_later(c, w, m, w2, m2, la, t, T, pt), gt, lok, q))

def cols_fit(+most: Nat, +g: L.Guard, +p: Nat, h: R.Tr(Nat.is_le(Nat.add(List.length(&2, Bool, L.Guard.cols(g)), p), most)), fm: R.Tr(N.fits(32n, most))) -> R.Tr(N.fits(32n, List.length(&2, Bool, L.Guard.cols(g)))):
  +n = List.length(&2, Bool, L.Guard.cols(g))
  N.fits.le(32n, n, most, K.le.trans(n, Nat.add(n, p), most, K.le.add(n, p), h), fm)

# a turn at a term
def turn_term(-c: St.Ctx, +d: Nat, +most: Nat, +i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, +fm: R.Tr(N.fits(32n, most)), +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +self: U32, +ps: St.Placed(St.Ctx.ds(c), self, i), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +T: Bk.Term, +rest: W.Ens,
  +pt: St.Is(c, w, t, T), +gt: W.TermOk<T, U32.to_nat(l)>, gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, kk, l>, +lok: W.Leaf.ok(leaf, top, t), +le: R.Tr(W.Es.le(rest, U32.to_nat(l))), +gr: W.EsOk(c, d, most, w, 1n+p, rest)
) -> W.Step<c, d, most, i, w, m, p, L.Walk.next(W.td(Con{W.En.term{l, g, kk, top, leaf, t, T}, rest}), St.st(m), Ar.arr(U32, us), self), us, Con{W.En.term{l, g, kk, top, leaf, t, T}, rest}>:
  match gg:
    case W.GuardOk{+hu, +ho, +hn, +hm, +hl}:
      turn_said(c, d, most, i, hd, ud, fm, hc, no, self, ps, w, m, p, us, fu, l, g, kk, top, leaf, t, T, rest, pt, gt, W.GuardOk{hu, ho, hn, hm, hl}, lok, le, gr, L.Called.of(Bool.and(top, L.Ref.may_call(t)), St.st(m), t, g, l, self),
        ask(Bool.and(top, L.Ref.may_call(t)), c, i, hc, no, g, kk, l, hu, ho, cols_fit(most, g, 1n+p, hm, fm), w, m, ok, self, ps, t, T, pt, W.term_be(T, U32.to_nat(l), gt)))

# a turn at the front of a todo
def turn(en: W.En, +rest: W.Ens, -c: St.Ctx, +d: Nat, +most: Nat, +i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, +fm: R.Tr(N.fits(32n, most)), +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +self: U32, +ps: St.Placed(St.Ctx.ds(c), self, i), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), ge: W.EsOk(c, d, most, w, 1n+p, Con{en, rest})) -> W.Step<c, d, most, i, w, m, p, L.Walk.next(W.td(Con{en, rest}), St.st(m), Ar.arr(U32, us), self), us, Con{en, rest}>:
  match en ge:
    case W.En.tree{+l, +g, +ps0, +t, +T} Ar.Both{Ar.Both{pt, Ar.Both{gt, gg}}, Ar.Both{le, gr}}:
      Tt.tree_go(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps0, t, T, rest, no, fm, pt, gt, gg, Ar.Both{le, W.es_on(c, d, most, w, m, w, m, Sl.later_refl(w, m), p, rest, gr)})
    case W.En.term{+l, +g, +kk, +top, +leaf, +t, +T} Ar.Both{Ar.Both{pt, Ar.Both{gt, Ar.Both{gg, lok}}}, Ar.Both{le, gr}}:
      turn_term(c, d, most, i, hd, ud, fm, hc, no, self, ps, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, T, rest, pt, gt, gg, lok, le, gr)

def run_turn(+p: Nat, -c: St.Ctx, -d: Nat, -most: Nat, -i: Nat, +self: U32, -w: Mg.Rows, -m: St.M, us: Ar.Tree<U32>, fu: P.Full(U32, d, us), -r: L.Walk, -es: W.Ens, z: W.Step<c, d, most, i, w, m, p, r, us, es>,
  rec: @-w2: Mg.Rows -> @m2: St.M -> @ok: St.Ok<c, w2, m2> -> @us2: Ar.Tree<U32> -> @fu: P.Full(U32, d, us2) -> @es2: W.Ens -> @ge: W.EsOk(c, d, most, w2, p, es2) ->
    W.Run<c, d, w2, m2, L.Walk.go(p, L.Walk{0n, St.st(m2), Ar.arr(U32, us2), W.td(es2)}, self), W.Trail(c, d, i, us2, es2)>
) -> W.Run<c, d, w, m, L.Walk.go(p, r, self), W.Trail(c, d, i, us, es)>:
  match z:
    case W.Turn.go{w2, +m2, +us2, +es2, e, ok, la, fu2, g2, k}:
      %Equal.sym(L.Walk, r, L.Walk{0n, St.st(m2), Ar.arr(U32, us2), W.td(es2)}, e) : W.Run<c, d, w, m, L.Walk.go(p, _, self), W.Trail(c, d, i, us, es)>
      W.run_up(c, d, w, m, w2, m2, la, L.Walk.go(p, L.Walk{0n, St.st(m2), Ar.arr(U32, us2), W.td(es2)}, self), W.Trail(c, d, i, us2, es2), W.Trail(c, d, i, us, es), k, rec(w2, m2, ok, us2, fu2, es2, g2))
    case W.Turn.end{w2, +m2, e, ok, la, q}:
      %Equal.sym(L.Walk, r, L.Walk{1n, St.st(m2), Ar.arr(U32, us), L.Todo.nil{}}, e) : W.Run<c, d, w, m, L.Walk.go(p, _, self), W.Trail(c, d, i, us, es)>
      W.run_up(c, d, w, m, w2, m2, la, L.Walk.go(p, L.Walk{1n, St.st(m2), Ar.arr(U32, us), L.Todo.nil{}}, self), W.Trail(c, d, i, us, es), W.Trail(c, d, i, us, es), x => St.May.yes{x},
        W.run_end(p, True{}, c, d, w2, m2, ok, us, fu, self, W.Trail(c, d, i, us, es), St.If.yes{St.May.yes{q}}))
    case W.Turn.no{w2, +m2, e, ok, la}:
      %Equal.sym(L.Walk, r, L.Walk{2n, St.st(m2), Ar.arr(U32, us), L.Todo.nil{}}, e) : W.Run<c, d, w, m, L.Walk.go(p, _, self), W.Trail(c, d, i, us, es)>
      W.run_up(c, d, w, m, w2, m2, la, L.Walk.go(p, L.Walk{2n, St.st(m2), Ar.arr(U32, us), L.Todo.nil{}}, self), W.Trail(c, d, i, us, es), W.Trail(c, d, i, us, es), x => St.May.yes{x},
        W.run_end(p, False{}, c, d, w2, m2, ok, us, fu, self, W.Trail(c, d, i, us, es), St.If.no{{==}}))

# the walk of es in n turns
def walk(n: Nat, es: W.Ens, -c: St.Ctx, +d: Nat, +most: Nat, +i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, +fm: R.Tr(N.fits(32n, most)), +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +self: U32, +ps: St.Placed(St.Ctx.ds(c), self, i), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), ge: W.EsOk(c, d, most, w, n, es)) -> W.Run<c, d, w, m, L.Walk.go(n, L.Walk{0n, St.st(m), Ar.arr(U32, us), W.td(es)}, self), W.Trail(c, d, i, us, es)>:
  match n es:
    case 0n es:
      W.run_halt(c, d, w, m, us, fu, W.Trail(c, d, i, us, es), S.St.halt(St.st(m)), Sl.halt(c, w, m, ok))
    case 1n+p Nil{}:
      W.run_end(p, True{}, c, d, w, m, ok, us, fu, self, W.Trail(c, d, i, us, Nil{}), St.If.yes{St.May.yes{Ar.Both{Lt.Tr.nil{{==}}, Unit{}}}})
    case 1n++p Con{+en, +rest}:
      run_turn(p, c, d, most, i, self, w, m, us, fu, L.Walk.next(W.td(Con{en, rest}), St.st(m), Ar.arr(U32, us), self), Con{en, rest}, turn(en, rest, c, d, most, i, hd, ud, fm, hc, no, self, ps, w, m, ok, p, us, fu, ge),
        w2 => +m2 => +ok2 => +us2 => +fu2 => +es2 => ge2 => walk(p, es2, c, d, most, i, hd, ud, fm, hc, no, self, ps, w2, m2, ok2, us2, fu2, ge2))

# The start
# ---------

def Shl(d: Nat) -> U32:
  match d:
    case 0n:
      1
    case 1n+p:
      U32.shl(Shl(p))

def pow_u(d: Nat) -> {U.U(P.Pow(d)) == Shl(d) : U32}:
  match d:
    case 0n:
      {==}
    case 1n++p:
      %pow_u(p) : {U.U(P.Pow(1n+p)) == U32.shl(_) : U32}
      Equal.sym(U32, U32.shl(U.U(P.Pow(p))), U.U(Nat.double(P.Pow(p))), P.shl_u(P.Pow(p)))

# an array of 2^d uses. A check does not count to 2^d while the two facts are of one type
type Sized<-d: Nat> is Data:
  Sized{hd: R.Tr(N.fits(32n, P.Pow(d))), ud: {U.U(P.Pow(d)) == L.USES() : U32}}

def sized(+d: Nat, h: R.Tr(Nat.is_le(d, 24n)), e: {Shl(d) == L.USES() : U32}) -> Sized<d>:
  Sized{Sk.pow_fits(d, h), Equal.trans(U32, U.U(P.Pow(d)), Shl(d), L.USES(), pow_u(d), e)}

def First(v: U32, V: Bk.Term) -> W.Ens:
  Con{W.En.tree{0, L.Guard{0, Nil{}, Nil{}, 0, L.Hits.nil{}}, Nil{}, v, V}, Nil{}}

def closed_ok(+V: Bk.Term, +h: R.Tr(St.Closed(V))) -> W.TermOk<V, 0n>:
  W.TermOk{(%Equal.sym(Nat, Mg.Term.loose(V), 0n, K.eq.nat(Mg.Term.loose(V), 0n, K.and.l(Nat.is_eq(Mg.Term.loose(V), 0n), Mg.Term.below(V, 0n), h))) : R.Tr(Nat.is_le(_, 0n)); {==}),
    K.and.r(Nat.is_eq(Mg.Term.loose(V), 0n), Mg.Term.below(V, 0n), h)}

def is_live(-c: St.Ctx, -i: Nat, +d: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), -v: U32, -V: Bk.Term, x: W.Trail(c, d, i, us, First(v, V))) -> R.Tr(Lv.Def.is_live(St.Ctx.ds(c), i, V)):
  R.fst(R.Tr(Lv.Def.is_live(St.Ctx.ds(c), i, V)), Unit,
    Lt.lives(d, us, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, First(v, V)), R.fst(Lt.Trace<d, us, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, First(v, V))>, Unit, x), d, {==}, hd, us, {==}, fu))

def run_live(-c: St.Ctx, -i: Nat, +d: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), -w: Mg.Rows, -m: St.M, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), -v: U32, -V: Bk.Term, -r: L.Lived, z: W.Run<c, d, w, m, r, W.Trail(c, d, i, us, First(v, V))>) ->
  W.Run<c, d, w, m, r, R.Tr(Lv.Def.is_live(St.Ctx.ds(c), i, V))>:
  match z:
    case W.Run{w2, +m2, us2, +b, e, ok, la, fu2, q}:
      W.Run{w2, m2, us2, b, e, ok, la, fu2, Rf.said_yes(w2, m2, W.Trail(c, d, i, us, First(v, V)), R.Tr(Lv.Def.is_live(St.Ctx.ds(c), i, V)), x => is_live(c, i, d, hd, us, fu, v, V, x), b, q)}

# the live check of the def at the index i
def live_d(-c: St.Ctx, +d: Nat, +i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +self: U32, +ps: St.Placed(St.Ctx.ds(c), self, i), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +v: U32, +V: Bk.Term, pv: St.Is(c, w, v, V), cv: R.Tr(St.Closed(V))) ->
  W.Run<c, d, w, m, L.Live.of(St.st(m), Ar.arr(U32, us), self, v), R.Tr(Lv.Def.is_live(St.Ctx.ds(c), i, V))>:
  +n = S.Steps.of(v)
  run_live(c, i, d, hd, w, m, us, fu, v, V, L.Live.of(St.st(m), Ar.arr(U32, us), self, v),
    walk(n, First(v, V), c, d, n, i, hd, ud, A.fits.u32(U32.or(v, 4294967295)), hc, no, self, ps, w, m, ok, us, fu,
      Ar.Both{Ar.Both{pv, Ar.Both{closed_ok(V, cv), W.GuardOk{{==}, Unit{}, {==}, K.le.refl(n), K.le.of_zero(P.Pow(d))}}}, Ar.Both{{==}, Unit{}}}))

def live_names(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> St.NamesOk<St.Ctx.N(c)>:
  match ok:
    case St.Ok{no, x0, dn, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      no

def live_at(-c: St.Ctx, +d: Nat, z: Sized<d>, +i: Nat, +hc: Su.Checks(c), +self: U32, +ps: St.Placed(St.Ctx.ds(c), self, i), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +v: U32, +V: Bk.Term, pv: St.Is(c, w, v, V), cv: R.Tr(St.Closed(V))) ->
  W.Run<c, d, w, m, L.Live.of(St.st(m), Ar.arr(U32, us), self, v), R.Tr(Lv.Def.is_live(St.Ctx.ds(c), i, V))>:
  match z:
    case Sized{hd, ud}:
      live_d(c, d, i, hd, ud, hc, live_names(c, w, m, ok), self, ps, w, m, ok, us, fu, v, V, pv, cv)
