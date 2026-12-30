import Base
import ../../Book/impl.bend as Bk
import ../../Book/Same/proof.bend as Ps
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../claims.bend as Cl
import ../swaps.bend as Sw
import ./typed_data.bend as TD

# A rule that passes the test holds
# =================================

def term.eq(x: Bk.Term, y: Bk.Term, +h: {Sw.Term.is_eq(x, y) == True{} : Bool}) -> {x == y : Bk.Term}:
  Ps.term.eq(x, y, h)

def has.of(m: Maybe<Bk.Def>, -ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, +T: Bk.Term, h: {Sw.Def.is_of(m, T) == True{} : Bool}, e: {Ev.Book.get(ds, k) == m : Maybe<Bk.Def>}) -> Sw.Has(ds, k, T):
  match m:
    case Some{Bk.Def{+n, +U, +v, +o}}:
      %term.eq(U, T, h) : Sw.Has(ds, k, _)
      (n, (v, (o, e)))
    case None{}:
      K.ff(Sw.Has(ds, k, T), h)

def rule.parts(+ds: List<&2, Bk.Def>, +o: Bool, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +bs: List<&2, Sw.Bind>, +b: Bk.Term, +A: Bk.Term, +R: Bk.Term, +h: {Bool.and(Bool.and(Bool.and(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R)), Sw.Binds.fit(bs)), Cl.Term.is_live(ds, Sw.Binds.lam(bs, b))) == True{} : Bool}) -> Sw.Rule.Holds(ds, Sw.Rule{o, k, n, bs, b, A, R}):
  (has.of(Ev.Book.get(ds, k), ds, k, Sw.Binds.fun(bs, R), K.and.l(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A))), K.and.l(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R), K.and.l(Bool.and(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R)), Sw.Binds.fit(bs), K.and.l(Bool.and(Bool.and(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R)), Sw.Binds.fit(bs)), Cl.Term.is_live(ds, Sw.Binds.lam(bs, b)), h)))), {==}),
    (has.of(Ev.Book.get(ds, n), ds, n, Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)), K.and.r(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A))), K.and.l(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R), K.and.l(Bool.and(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R)), Sw.Binds.fit(bs), K.and.l(Bool.and(Bool.and(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R)), Sw.Binds.fit(bs)), Cl.Term.is_live(ds, Sw.Binds.lam(bs, b)), h)))), {==}),
      ((%term.eq(A, R, K.and.r(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R), K.and.l(Bool.and(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R)), Sw.Binds.fit(bs), K.and.l(Bool.and(Bool.and(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R)), Sw.Binds.fit(bs)), Cl.Term.is_live(ds, Sw.Binds.lam(bs, b)), h)))) : TD.ConvD<ds, A, _>; TD.ConvD.refl(ds, A)), (K.and.r(Bool.and(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R)), Sw.Binds.fit(bs), K.and.l(Bool.and(Bool.and(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R)), Sw.Binds.fit(bs)), Cl.Term.is_live(ds, Sw.Binds.lam(bs, b)), h)), K.and.r(Bool.and(Bool.and(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R)), Sw.Binds.fit(bs)), Cl.Term.is_live(ds, Sw.Binds.lam(bs, b)), h)))))

def rule.held(+ds: List<&2, Bk.Def>, r: Sw.Rule, h: {Sw.Rule.is_held(ds, r) == True{} : Bool}) -> Sw.Rule.Holds(ds, r):
  match r:
    case Sw.Rule{+o, +k, +n, +bs, +b, +A, +R}:
      rule.parts(ds, o, k, n, bs, b, A, R, h)

def held(+ds: List<&2, Bk.Def>, rs: List<&2, Sw.Rule>, +h: {Sw.Rules.are_held(ds, rs) == True{} : Bool}) -> Sw.Rules.Hold(ds, rs):
  match rs:
    case Nil{}:
      Unit{}
    case Con{+r, +rest}:
      (rule.held(ds, r, K.and.l(Sw.Rule.is_held(ds, r), Sw.Rules.are_held(ds, rest), h)), held(ds, rest, K.and.r(Sw.Rule.is_held(ds, r), Sw.Rules.are_held(ds, rest), h)))

def rules_held() -> Sw.Claim.held():
  ds => rs => h => held(ds, rs, h)
