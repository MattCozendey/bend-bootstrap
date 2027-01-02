import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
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
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/split.bend as By

# The walk of the live check, from its turns
# ==========================================

# a turn of a later state is one of this state

# a turn at the front of a todo
def turn(en: W.En, +rest: W.Ens, -c: St.Ctx, +d: Nat, +most: Nat, +i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +fm: R.Tr(N.fits(32n, most)), +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +self: U32, +ps: St.Placed(St.Ctx.ds(c), self, i), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), ge: W.EsOk(c, d, most, w, 1n+p, Con{en, rest})) -> W.Step<c, d, most, i, w, m, p, L.Walk.next(W.td(Con{en, rest}), St.st(m), Ar.arr(U32, us), self), us, Con{en, rest}>:
  match en ge:
    case W.En.tree{+l, +g, +ps0, +t, +T} Ar.Both{Ar.Both{pt, Ar.Both{gt, gg}}, Ar.Both{le, gr}}:
      Tt.tree_go(c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps0, t, T, rest, no, fm, pt, gt, gg, Ar.Both{le, W.es_on(c, d, most, w, m, w, m, Sl.later_refl(w, m), p, rest, gr)})
    case W.En.term{+l, +g, +kk, +top, +leaf, +t, +T} Ar.Both{Ar.Both{+pt, Ar.Both{+gt, Ar.Both{gg, lok}}}, Ar.Both{le, gr}}:
      {\{W.GuardOk: +hu => +ho => +hn => +hm => +hl => {\{St.Said: w2 => +m2 => +b3 => e => +ok2 => +la => q => (%Equal.sym(S.St & Bool, L.Called.of(Bool.and(top, L.Ref.may_call(t)), St.st(m), t, g, l, self), (St.st(m2), b3), e) : W.Step<c, d, most, i, w, m, p, L.Term.called(_, Ar.arr(U32, us), l, g, t, W.td(rest)), us, Con{W.En.term{l, g, kk, top, leaf, t, T}, rest}>; {\{W.Turn.go: w3 => +m3 => us2 => es2 => e2 => ok3 => la2 => fu2 => g2 => k => W.Turn.go{w3, m3, us2, es2, e2, ok3, Sl.later_trans(w, m, w2, m2, w3, m3, la, la2), fu2, g2, k}; \{W.Turn.end: w3 => +m3 => e2 => ok3 => la2 => q2 => W.Turn.end{w3, m3, e2, ok3, Sl.later_trans(w, m, w2, m2, w3, m3, la, la2), q2}; \{W.Turn.no: w3 => +m3 => e2 => ok3 => la2 => W.Turn.no{w3, m3, e2, ok3, Sl.later_trans(w, m, w2, m2, w3, m3, la, la2)}; \{}}}} : @z2: W.Step<c, d, most, i, w2, m2, p, L.Term.if(b3, St.st(m2), Ar.arr(U32, us), l, g, t, W.td(rest)), us, Con{W.En.term{l, g, kk, top, leaf, t, T}, rest}> -> W.Step<c, d, most, i, w, m, p, L.Term.if(b3, St.st(m2), Ar.arr(U32, us), l, g, t, W.td(rest)), us, Con{W.En.term{l, g, kk, top, leaf, t, T}, rest}>}({\{False: q3 => W.Turn.no{w2, m2, {==}, ok2, Sl.later_refl(w2, m2)}; \{True: \{St.If.no: e3 => K.ft(W.Step<c, d, most, i, w2, m2, p, L.Term.if(True{}, St.st(m2), Ar.arr(U32, us), l, g, t, W.td(rest)), us, Con{W.En.term{l, g, kk, top, leaf, t, T}, rest}>, e3); \{St.If.yes: q3 => W.term_at(Mg.Knd(t), c, d, most, i, hd, w2, m2, ok2, p, us, fu, l, g, kk, top, leaf, t, rest, W.guard_less(St.Ctx.N(c), d, most, p, g, kk, l, W.GuardOk{hu, ho, hn, hm, hl}), Ar.Both{le, W.es_on(c, d, most, w, m, w2, m2, la, p, rest, gr)}, no, T, R.u_to(S.Ref.kind(t)), Mg.Is.view.at(St.Ctx.N(c), w2, t, T, Sl.is_later(c, w, m, w2, m2, la, t, T, pt)), gt, lok, q3); \{}}}; \{}}} : @b2: Bool -> @q4: St.If<b2, St.May<m2, W.Asked(Bool.and(top, L.Ref.may_call(t)), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), T, Rf.Tk(t))>> -> W.Step<c, d, most, i, w2, m2, p, L.Term.if(b2, St.st(m2), Ar.arr(U32, us), l, g, t, W.td(rest)), us, Con{W.En.term{l, g, kk, top, leaf, t, T}, rest}>}(b3, q))); \{}} : @z3: St.Said<c, w, m, L.Called.of(Bool.and(top, L.Ref.may_call(t)), St.st(m), t, g, l, self), W.Asked(Bool.and(top, L.Ref.may_call(t)), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), T, Rf.Tk(t))> -> W.Step<c, d, most, i, w, m, p, L.Term.called(L.Called.of(Bool.and(top, L.Ref.may_call(t)), St.st(m), t, g, l, self), Ar.arr(U32, us), l, g, t, W.td(rest)), us, Con{W.En.term{l, g, kk, top, leaf, t, T}, rest}>}(By.bool(Bool.and(top, L.Ref.may_call(t)), b => St.Said<c, w, m, L.Called.of(b, St.st(m), t, g, l, self), W.Asked(b, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), T, Rf.Tk(t))>, Rf.called_of(c, i, hc, no, g, kk, l, hu, ho, (+n = List.length(&2, Bool, L.Guard.cols(g)); N.fits.le(32n, n, most, K.le.trans(n, Nat.add(n, 1n+p), most, K.le.add(n, 1n+p), hm), fm)), w, m, ok, self, ps, t, T, pt, W.term_be(T, U32.to_nat(l), gt)), St.Said{w, m, True{}, {==}, ok, Sl.later_refl(w, m), St.If.yes{St.May.yes{Unit{}}}})); \{}} : @gg2: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, kk, l> -> W.Step<c, d, most, i, w, m, p, L.Walk.next(W.td(Con{W.En.term{l, g, kk, top, leaf, t, T}, rest}), St.st(m), Ar.arr(U32, us), self), us, Con{W.En.term{l, g, kk, top, leaf, t, T}, rest}>}(gg)

# the walk of es in n turns
def walk(n: Nat, es: W.Ens, -c: St.Ctx, +d: Nat, +most: Nat, +i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +fm: R.Tr(N.fits(32n, most)), +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +self: U32, +ps: St.Placed(St.Ctx.ds(c), self, i), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), ge: W.EsOk(c, d, most, w, n, es)) -> W.Run<c, d, w, m, L.Walk.go(n, L.Walk{0n, St.st(m), Ar.arr(U32, us), W.td(es)}, self), W.Trail(c, d, i, us, es)>:
  match n es:
    case 0n es:
      W.run_halt(c, d, w, m, us, fu, W.Trail(c, d, i, us, es), S.St.halt(St.st(m)), Sl.halt(c, w, m, ok))
    case 1n+p Nil{}:
      W.run_end(p, True{}, c, d, w, m, ok, us, fu, self, W.Trail(c, d, i, us, es), St.If.yes{St.May.yes{Ar.Both{Lt.Tr.nil{{==}}, Unit{}}}})
    case 1n++p Con{+en, +rest}:
      {\{W.Turn.go: w22 => +m22 => +us22 => +es22 => e => ok3 => la => fu22 => g2 => k => (%Equal.sym(L.Walk, L.Walk.next(W.td(es), St.st(m), Ar.arr(U32, us), self), L.Walk{0n, St.st(m22), Ar.arr(U32, us22), W.td(es22)}, e) : W.Run<c, d, w, m, L.Walk.go(p, _, self), W.Trail(c, d, i, us, es)>; W.run_up(c, d, w, m, w22, m22, la, L.Walk.go(p, L.Walk{0n, St.st(m22), Ar.arr(U32, us22), W.td(es22)}, self), W.Trail(c, d, i, us22, es22), W.Trail(c, d, i, us, es), k, walk(p, es22, c, d, most, i, hd, fm, hc, no, self, ps, w22, m22, ok3, us22, fu22, g2))); \{W.Turn.end: w22 => +m22 => e => ok3 => la => q => (%Equal.sym(L.Walk, L.Walk.next(W.td(es), St.st(m), Ar.arr(U32, us), self), L.Walk{1n, St.st(m22), Ar.arr(U32, us), L.Todo.nil{}}, e) : W.Run<c, d, w, m, L.Walk.go(p, _, self), W.Trail(c, d, i, us, es)>; W.run_up(c, d, w, m, w22, m22, la, L.Walk.go(p, L.Walk{1n, St.st(m22), Ar.arr(U32, us), L.Todo.nil{}}, self), W.Trail(c, d, i, us, es), W.Trail(c, d, i, us, es), x => St.May.yes{x}, W.run_end(p, True{}, c, d, w22, m22, ok3, us, fu, self, W.Trail(c, d, i, us, es), St.If.yes{St.May.yes{q}}))); \{W.Turn.no: w22 => +m22 => e => ok3 => la => (%Equal.sym(L.Walk, L.Walk.next(W.td(es), St.st(m), Ar.arr(U32, us), self), L.Walk{2n, St.st(m22), Ar.arr(U32, us), L.Todo.nil{}}, e) : W.Run<c, d, w, m, L.Walk.go(p, _, self), W.Trail(c, d, i, us, es)>; W.run_up(c, d, w, m, w22, m22, la, L.Walk.go(p, L.Walk{2n, St.st(m22), Ar.arr(U32, us), L.Todo.nil{}}, self), W.Trail(c, d, i, us, es), W.Trail(c, d, i, us, es), x => St.May.yes{x}, W.run_end(p, False{}, c, d, w22, m22, ok3, us, fu, self, W.Trail(c, d, i, us, es), St.If.no{{==}}))); \{}}}} : @z2: W.Step<c, d, most, i, w, m, p, L.Walk.next(W.td(es), St.st(m), Ar.arr(U32, us), self), us, es> -> W.Run<c, d, w, m, L.Walk.go(p, L.Walk.next(W.td(es), St.st(m), Ar.arr(U32, us), self), self), W.Trail(c, d, i, us, es)>}(turn(en, rest, c, d, most, i, hd, fm, hc, no, self, ps, w, m, ok, p, us, fu, ge))

# The start
# ---------

def First(v: U32, V: Bk.Term) -> W.Ens:
  Con{W.En.tree{0, L.Guard{0, Nil{}, Nil{}, 0, L.Hits.nil{}}, Nil{}, v, V}, Nil{}}

def live_at(-c: St.Ctx, +d: Nat, +h: R.Tr(Nat.is_le(d, 24n)), +i: Nat, +hc: Su.Checks(c), +self: U32, +ps: St.Placed(St.Ctx.ds(c), self, i), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +v: U32, +V: Bk.Term, pv: St.Is(c, w, v, V), +cv: R.Tr(St.Closed(V))) ->
  W.Run<c, d, w, m, L.Live.of(St.st(m), Ar.arr(U32, us), self, v), R.Tr(Lv.Def.is_live(St.Ctx.ds(c), i, V))>:
  +n = S.Steps.of(v)
  {\{W.Run: w2 => +m2 => us2 => +b => e => ok2 => la => fu2 => q => W.Run{w2, m2, us2, b, e, ok2, la, fu2, Rf.said_yes(w2, m2, W.Trail(c, d, i, us, First(v, V)), R.Tr(Lv.Def.is_live(St.Ctx.ds(c), i, V)), x => R.fst(R.Tr(Lv.Def.is_live(St.Ctx.ds(c), i, V)), Unit, Lt.lives(d, us, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, First(v, V)), R.fst(Lt.Trace<d, us, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, First(v, V))>, Unit, x), d, {==}, Sk.pow_fits(d, h), us, {==}, fu)), b, q)}; \{}} : @z2: W.Run<c, d, w, m, L.Live.of(St.st(m), Ar.arr(U32, us), self, v), W.Trail(c, d, i, us, First(v, V))> -> W.Run<c, d, w, m, L.Live.of(St.st(m), Ar.arr(U32, us), self, v), R.Tr(Lv.Def.is_live(St.Ctx.ds(c), i, V))>}(walk(n, First(v, V), c, d, n, i, Sk.pow_fits(d, h), Dou.fits.u32(U32.or(v, 4294967295)), hc, {\{St.Ok: no => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => no; \{}} : @ok3: St.Ok<c, w, m> -> St.NamesOk<St.Ctx.N(c)>}(ok), self, ps, w, m, ok, us, fu, Ar.Both{Ar.Both{pv, Ar.Both{W.TermOk{(%Equal.sym(Nat, Mg.Term.loose(V), 0n, K.eq.nat(Mg.Term.loose(V), 0n, K.and.l(Nat.is_eq(Mg.Term.loose(V), 0n), Mg.Term.below(V, 0n), cv))) : R.Tr(Nat.is_le(_, 0n)); {==}), K.and.r(Nat.is_eq(Mg.Term.loose(V), 0n), Mg.Term.below(V, 0n), cv)}, W.GuardOk{{==}, Unit{}, {==}, K.le.refl(n), K.le.of_zero(P.Pow(d))}}}, Ar.Both{{==}, Unit{}}}))
