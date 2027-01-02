import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ../eval.bend as E
import ./meaning.bend as Mg
import ./known_terms.bend as K
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./spine.bend as Sp
import ./eval_runs.bend as Rn
import ./eval_num.bend as Nu
import ./eval_nat.bend as Cn
import ./eval_u32.bend as W
import ./eval_store.bend as Es
import ./eval_job.bend as J
import ./eval_at.bend as A
import ./eval_tree.bend as T
import ./eval_need.bend as Ne
import ./eval_rest.bend as Re
import ../../../Shared/proofs/divide.bend as Dd
import ./array.bend as Ar
import ./eval_ask.bend as As
import ./eval_pair.bend as Pr
import ./eval_div.bend as Dv
import ../../../Shared/proofs/lin.bend as Li
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/divide.bend as Di
import ./store_suc.bend as Stor
import ../../../Shared/proofs/lin.bend as Lin
import ./top_nums.bend as To
import ../../../Shared/shared.bend as Sd
import ./conv_ask.bend as Sconv_a
import ./store_labels.bend as Sstore_
import ./subst_join.bend as Ssubst_
import ./terms.bend as Te

# The defs of numbers
# ===================

# The rule and its name
# ---------------------

type Rule<-c: St.Ctx, -ds: Rn.Ds, -f: Nat, -k: Mg.Name> is Data:
  Rule.add{e: {f == 1n : Nat}, ek: {k == Nu.An() : Mg.Name}, h: Nu.Has<ds, Nu.An(), K.Kt.add()>}
  Rule.double{e: {f == 2n : Nat}, ek: {k == Nu.Dn() : Mg.Name}, h: Nu.Has<ds, Nu.Dn(), K.Kt.double()>}
  Rule.cmp{e: {f == 3n : Nat}, ek: {k == Nu.Cn() : Mg.Name}, h: Nu.Has<ds, Nu.Cn(), K.Kt.cmp()>}
  Rule.sub{e: {f == 4n : Nat}, ek: {k == Nu.Bn() : Mg.Name}, h: Nu.Has<ds, Nu.Bn(), K.Kt.sub()>}
  Rule.mul{e: {f == 5n : Nat}, ek: {k == Nu.Mn() : Mg.Name}, h: Nu.Has<ds, Nu.Mn(), K.Kt.mul()>, ha: Nu.Has<ds, Nu.An(), K.Kt.add()>}
  Rule.nat{e: {f == 6n : Nat}, ek: {k == Cn.Fn() : Mg.Name}, h: J.Nats<c>}
  Rule.wnat{e: {f == 7n : Nat}, ek: {k == Cn.Wf() : Mg.Name}, h: J.WNats<c>}
  Rule.dm{e: {f == 8n : Nat}, ek: {k == Dv.Vn() : Mg.Name}, h: Nu.Has<ds, Dv.Vn(), K.Kt.divmod()>, hg: St.Dep<St.Ctx.N(c), ds, Mg.Names.go(K.Kt.names(), 23n), K.Kt.divgo()>}

type Ruled<-c: St.Ctx, -f: Nat, -H: Bk.Term> is Data:
  Ruled{k: Mg.Name, eH: {H == Bk.Term.Ref{k} : Bk.Term}, r: Rule<c, St.Ctx.ds(c), f, k>}

def has_of(-ds: Rn.Ds, -k: Mg.Name, -j: Mg.Name, n: Mg.Name, T: Bk.Term, -V: Bk.Term, -B: Bk.Term, o: Bool, g: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, V, o}} : Maybe<Bk.Def>}, ek: {k == j : Mg.Name}, ev: {V == B : Bk.Term}) -> Nu.Has<ds, j, B>:
  Nu.Has{n, T, o, (%ek : {Ev.Book.get(ds, _) == Some{Bk.Def{n, T, B, o}} : Maybe<Bk.Def>}; (%ev : {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, _, o}} : Maybe<Bk.Def>}; g))}

def f_of(-f: Nat, -fw: U32, -n: U32, ef: {f == U32.to_nat(fw) : Nat}, e: {fw == n : U32}) -> {f == U32.to_nat(n) : Nat}:
  %e : {f == U32.to_nat(_) : Nat}
  ef

def ruled(-c: St.Ctx, -w: Mg.Rows, -h: U32, +f: Nat, -body: U32, -H: Bk.Term, fa: J.Fast<c, w, h, f, body, H>) -> Ruled<c, f, H>:
  match fa:
    case J.Fast{_, _, T, V, _, _, _, _, _, _, _, nz, St.RuleOk.none{e}}:
      Kt.ft(Ruled<c, f, H>, (%e : Kt.No(U32.is_zero(_)); nz))
    case J.Fast{+k, n, T, V, o, +fw, eH, g, _, _, ef, _, St.RuleOk.add{e, +ek, ev}}:
      Ruled{k, eH, Rule.add{f_of(f, fw, 1, ef, e), ek, has_of(St.Ctx.ds(c), k, Nu.An(), n, T, V, K.Kt.add(), o, g, ek, ev)}}
    case J.Fast{+k, n, T, V, o, +fw, eH, g, _, _, ef, _, St.RuleOk.double{e, +ek, ev}}:
      Ruled{k, eH, Rule.double{f_of(f, fw, 2, ef, e), ek, has_of(St.Ctx.ds(c), k, Nu.Dn(), n, T, V, K.Kt.double(), o, g, ek, ev)}}
    case J.Fast{+k, n, T, V, o, +fw, eH, g, _, _, ef, _, St.RuleOk.cmp{e, +ek, ev}}:
      Ruled{k, eH, Rule.cmp{f_of(f, fw, 3, ef, e), ek, has_of(St.Ctx.ds(c), k, Nu.Cn(), n, T, V, K.Kt.cmp(), o, g, ek, ev)}}
    case J.Fast{+k, n, T, V, o, +fw, eH, g, _, _, ef, _, St.RuleOk.sub{e, +ek, ev}}:
      Ruled{k, eH, Rule.sub{f_of(f, fw, 4, ef, e), ek, has_of(St.Ctx.ds(c), k, Nu.Bn(), n, T, V, K.Kt.sub(), o, g, ek, ev)}}
    case J.Fast{+k, n, T, V, o, +fw, eH, g, _, _, ef, _, St.RuleOk.mul{e, +ek, ev, n2, T2, ea}}:
      Ruled{k, eH, Rule.mul{f_of(f, fw, 5, ef, e), ek, has_of(St.Ctx.ds(c), k, Nu.Mn(), n, T, V, K.Kt.mul(), o, g, ek, ev), Nu.Has{n2, T2, False{}, ea}}}
    case J.Fast{+k, n, T, V, o, +fw, eH, g, _, _, ef, _, St.RuleOk.nat{e, +ek, ev, e1, e2, e3}}:
      Ruled{k, eH, Rule.nat{f_of(f, fw, 6, ef, e), ek, J.Nats{has_of(St.Ctx.ds(c), k, Cn.Fn(), n, T, V, K.Kt.nat(), o, g, ek, ev), e1, e2, e3}}}
    case J.Fast{+k, n, T, V, o, +fw, eH, g, _, _, ef, _, St.RuleOk.wnat{e, +ek, ev, e1, e2}}:
      Ruled{k, eH, Rule.wnat{f_of(f, fw, 7, ef, e), ek, J.WNats{has_of(St.Ctx.ds(c), k, Cn.Wf(), n, T, V, K.Kt.wnat(), o, g, ek, ev), e1, e2}}}
    case J.Fast{+k, n, T, V, o, +fw, eH, g, _, _, ef, _, St.RuleOk.divmod{e, +ek, ev, e1}}:
      Ruled{k, eH, Rule.dm{f_of(f, fw, 8, ef, e), ek, has_of(St.Ctx.ds(c), k, Dv.Vn(), n, T, V, K.Kt.divmod(), o, g, ek, ev), e1}}

def fast_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, la: St.Later<w, m, w2, m2>, -h: U32, -f: Nat, -body: U32, -H: Bk.Term, fa: J.Fast<c, w, h, f, body, H>) -> J.Fast<c, w2, h, f, body, H>:
  match fa:
    case J.Fast{k, n, T, V, o, fw, eH, g, pb, tb, ef, nz, ru}:
      J.Fast{k, n, T, V, o, fw, eH, g, Sl.is_later(c, w, m, w2, m2, la, body, V, pb), tb, ef, nz, ru}

# the def with no rule
def none(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, +he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, -f: Nat, +body: U32, fa: J.Fast<c, w, h, f, body, H>
) -> J.Stepped<c, w, m, T0, E.Fast.none(St.st(m), t0, h, xs, body)>:
  match fa:
    case J.Fast{+k, +n, +T, +V, +o, _, eH, g, pb, tb, _, _, _}:
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.tree{t0, h, xs, body, Nil{}, xs, H, XS, V, Nil{}, XS, {==}, he,
        (%Equal.sym(Bk.Term, H, Bk.Term.Ref{k}, eH) : A.Start(c, w, m, _, XS, body, V); A.start_body(c, w, m, XS, body, k, n, T, V, o, g, pb, tb)), A.here_args(c, w, m, T0, t0, h, xs, H, XS, he)}}

# New calls
# ---------

def app_same(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +q: U32, +F: Bk.Term, +T: Bk.Term, +X: Bk.Term, -r: S.St & U32, qt: St.May<m, {T == F : Bk.Term}>, tt: Sl.Tight(Mg.App.of(q, T, X)), g: Sl.made(c, w, m, r, Mg.App.of(q, T, X))) -> J.Gives(c, w, m, Bk.Term.App{Mg.Quan.of(q), F, X}, r):
  match g:
    case St.Ran{w2, m2, t, +Y, e, ok, +la, pt, ol, kd, qy}:
      St.Ran{w2, m2, t, Y, e, ok, la, pt, ol, Ne.made_tight(Y, Mg.App.of(q, T, X), kd, tt),
        Sconv_a.may_zip(m2, {T == F : Bk.Term}, {Y == Mg.App.of(q, T, X) : Bk.Term}, {Y == Bk.Term.App{Mg.Quan.of(q), F, X} : Bk.Term}, Sl.may_later(w, m, w2, m2, {T == F : Bk.Term}, la, qt), qy, a => b => (%a : {Y == Bk.Term.App{Mg.Quan.of(q), _, X} : Bk.Term}; b))}

def gives_app(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +q: U32, +x: U32, +F: Bk.Term, +X: Bk.Term, -r: S.St & U32, hq: {S.Mask.keep(q) == q : U32}, px: St.Is(c, w, x, X), tx: Sl.Tight(X), g: J.Gives(c, w, m, F, r)) -> J.Gives(c, w, m, Bk.Term.App{Mg.Quan.of(q), F, X}, E.Fast.call2(r, q, x)):
  match g:
    case St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, _, tt, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, Bk.Term.App{Mg.Quan.of(q), F, X}, E.Fast.call2(_, q, x))
      J.ran_later(c, w, m, w2, m2, S.Mk.app(St.st(m2), q, t, x), Y => Sl.Tight(Y), Y => {Y == Bk.Term.App{Mg.Quan.of(q), F, X} : Bk.Term}, la,
        app_same(c, w2, m2, q, F, T, X, S.Mk.app(St.st(m2), q, t, x), qt, Re.tight_two(Mg.Term.loose(T), Mg.Term.loose(X), tt, tx),
          Sl.mk_app(c, w2, m2, ok, q, t, x, T, X, hq, pt, Sl.is_later(c, w, m, w2, m2, la, x, X, px), J.older(c, t, hc), J.older(c, x, hc))))

# n successors of r, on arguments

def sucs_same(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +f: Ne.Five<St.Ctx.N(c)>, +n: U32, +nn: Nat, +en: {U32.to_nat(n) == nn : Nat}, +F: Bk.Term, +T: Bk.Term, +tt: Sl.Tight(T), -r: S.St & U32, qt: St.May<m, {T == F : Bk.Term}>, g: Sl.made(c, w, m, r, Sl.Suced(c, n, T))
) -> J.Gives(c, w, m, Nu.Sucs(nn, F), r):
  match g:
    case St.Ran{w2, m2, t, +Y, e, ok, +la, pt, ol, kd, qy}:
      St.Ran{w2, m2, t, Y, e, ok, la, pt, ol, Ne.made_tight(Y, Sl.Suced(c, n, T), kd, Ne.suced_tight(c, f, n, T, tt)),
        Sconv_a.may_zip(m2, {T == F : Bk.Term}, {Y == Sl.Suced(c, n, T) : Bk.Term}, {Y == Nu.Sucs(nn, F) : Bk.Term}, Sl.may_later(w, m, w2, m2, {T == F : Bk.Term}, la, qt), qy, a => b => (%a : {Y == Nu.Sucs(nn, _) : Bk.Term}; (%en : {Y == Nu.Sucs(_, T) : Bk.Term}; (%Ne.suced(c, f, n, T) : {Y == _ : Bk.Term}; b))))}

def Suc.of(r: S.St & U32, +n: U32) -> S.St & U32:
  E.Prod.suc(r, n)

def gives_sucs(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +f: Ne.Five<St.Ctx.N(c)>, +n: U32, +nn: Nat, +en: {U32.to_nat(n) == nn : Nat}, ln: Kt.Yes.of4(n), +F: Bk.Term, -r: S.St & U32, g: J.Gives(c, w, m, F, r)
) -> J.Gives(c, w, m, Nu.Sucs(nn, F), Suc.of(r, n)):
  match g:
    case St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, _, +tt, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, Nu.Sucs(nn, F), Suc.of(_, n))
      J.ran_later(c, w, m, w2, m2, S.Mk.suc(St.st(m2), n, t), Y => Sl.Tight(Y), Y => {Y == Nu.Sucs(nn, F) : Bk.Term}, la,
        sucs_same(c, w2, m2, f, n, nn, en, F, T, tt, S.Mk.suc(St.st(m2), n, t), qt, Sl.mk_suc(c, w2, m2, ok, n, t, T, ln, pt, J.older(c, t, hc))))

def sum_of(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +f: Ne.Five<St.Ctx.N(c)>, +T0: Bk.Term, +t0: U32, +n: U32, +nn: Nat, +en: {U32.to_nat(n) == nn : Nat}, ln: Kt.Yes.of4(n), +rest: E.Args, +RS: List<&2, Sp.Call>,
  p0: St.Is(c, w, t0, T0), ps: Sp.Args.Is(c, w, rest, RS), +F: Bk.Term, q: St.May<m, J.Runs(c, T0, Sp.Calls(RS, Nu.Sucs(nn, F)))>, -r: S.St & U32, g: J.Gives(c, w, m, F, r)
) -> J.Stepped<c, w, m, T0, E.Fast.sum.of(r, t0, n, rest)>:
  match g:
    case St.Ran{w2, m2, t, T, e, ok, la, pt, ol, tt, qt}:
      +m2 = m2
      +t = t
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Stepped<c, w, m, T0, E.Fast.sum.of(_, t0, n, rest)>
      T.at_made(c, w, m, T0, t0, rest, RS, Nu.Sucs(nn, F), Suc.of((St.st(m2), t), n), p0, ps, q, gives_sucs(c, w, m, hc, f, n, nn, en, ln, F, (St.st(m2), t), St.Ran{w2, m2, t, T, {==}, ok, la, pt, ol, tt, qt}))

# n successors of h on x and y
def sum(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +H: Bk.Term, ph: St.Is(c, w, h, H), th: Sl.Tight(H), +n: U32, +nn: Nat, +en: {U32.to_nat(n) == nn : Nat}, ln: Kt.Yes.of4(n),
  +x: U32, +X: Bk.Term, px: St.Is(c, w, x, X), tx: Sl.Tight(X), +qq: U32, hq: {S.Mask.keep(qq) == qq : U32}, +y: U32, +Y: Bk.Term, py: St.Is(c, w, y, Y), ty: Sl.Tight(Y), +rest: E.Args, +RS: List<&2, Sp.Call>,
  p0: St.Is(c, w, t0, T0), ps: Sp.Args.Is(c, w, rest, RS), q: St.May<m, J.Runs(c, T0, Sp.Calls(RS, Nu.Sucs(nn, Nu.On(Nu.Q1(), Mg.Quan.of(qq), H, X, Y))))>
) -> J.Stepped<c, w, m, T0, E.Fast.sum(St.st(m), t0, h, n, x, qq, y, rest)>:
  +f = Ne.five.N(c, w, m, ok)
  sum_of(c, w, m, hc, f, T0, t0, n, nn, en, ln, rest, RS, p0, ps, Nu.On(Nu.Q1(), Mg.Quan.of(qq), H, X, Y), q, E.Fast.call2(S.Mk.app(St.st(m), 1, h, x), qq, y),
    gives_app(c, w, m, hc, qq, y, Bk.Term.App{Nu.Q1(), H, X}, Y, S.Mk.app(St.st(m), 1, h, x), hq, py, ty,
      gives_app(c, w, m, hc, 1, x, H, X, (St.st(m), h), {==}, px, tx, J.gives(c, w, m, ok, hc, h, H, ph, th))))
# A run of successors
# -------------------

# X is k successors of R, whose number is rr
type Above<-c: St.Ctx, -w: Mg.Rows, -X: Bk.Term, -k: U32, -rr: U32, -R: Bk.Term> is Data:
  Above{
    p: Nat, ek: {U32.to_nat(k) == 1n+p : Nat}, lk: Kt.Yes(U32.is_lt(k, 2147483648)), nz: Kt.No(U32.is_zero(k)),
    eX: {X == Nu.Sucs(1n+p, R) : Bk.Term}, pr: St.Is(c, w, rr, R), tr: Sl.Tight(R)}

type Rowd<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -x: U32, -X: Bk.Term> is Data:
  Rowd{mm: U32, k: U32, rr: U32, cc: U32, R: Bk.Term, ev: {S.Row.view(St.st(m), x) == S.View{St.st(m), mm, k, rr, cc} : S.View}, su: Above<c, w, X, k, rr, R>}

def rowd_go(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +x: U32, +X: Bk.Term, tx: Sl.Tight(X), v: Mg.View1b<St.Ctx.N(c), w, x, 14n, X>) -> Rowd<c, w, m, x, X>:
  match v:
    case Mg.View1b{+mm, +k, +rr, +cc, +R, r, pr, +o, +eq}:
      +nz = Kt.and.l(Bool.not(U32.is_zero(k)), U32.is_lt(k, 2147483648), o)
      Rowd{mm, k, rr, cc, R, St.view_is(c, w, m, ok, x, mm, k, rr, cc, X, r),
        {\{Ne.More: p => +ek => Above{p, ek, Kt.and.r(Bool.not(U32.is_zero(k)), U32.is_lt(k, 2147483648), o), Kt.not.t(U32.is_zero(k), nz), (%ek : {X == Nu.Sucs(_, R) : Bk.Term}; (%Ne.suced(c, Ne.five.N(c, w, m, ok), k, R) : {X == _ : Bk.Term}; eq)), pr, (%Stor.loose_sucs(U32.to_nat(k), Nu.Sn(), Nu.Un(), R) : {_ == 0n : Nat}; (%Ne.suced(c, Ne.five.N(c, w, m, ok), k, R) : Sl.Tight(_); %eq : Sl.Tight(_); tx))}; \{}} : @mo2: Ne.More<U32.to_nat(k)> -> Above<c, w, X, k, rr, R>}(Ne.not_zero(k, nz))}

def rowd(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +x: U32, +X: Bk.Term, px: St.Is(c, w, x, X), tx: Sl.Tight(X), eb: Kt.Yes(S.Ref.is(x, S.K.SUC()))) -> Rowd<c, w, m, x, X>:
  rowd_go(c, w, m, ok, x, X, tx, Mg.Is.view(St.Ctx.N(c), w, x, X, px, 14n, T.kind_of(x, S.K.SUC(), eb)))

# The arguments
# -------------

type Firsts<-c: St.Ctx, -w: Mg.Rows, -xs: E.Args, -XS: List<&2, Sp.Call>, -Z: Bk.Term> is Data:
  Firsts.nil{e: {xs == E.Args.nil{} : E.Args}}
  Firsts.one{q: U32, z: U32, e: {xs == E.Args.arg{q, z, E.Args.nil{}} : E.Args}, eX: {XS == J.Con1(q, Z, Nil{}) : List<&2, Sp.Call>}, hq: {S.Mask.keep(q) == q : U32}, pz: St.Is(c, w, z, Z), tz: Sl.Tight(Z)}
  Firsts.two{
    q: U32, z: U32, q2: U32, y: U32, rest: E.Args, Y: Bk.Term, RS: List<&2, Sp.Call>, e: {xs == E.Args.arg{q, z, E.Args.arg{q2, y, rest}} : E.Args}, eX: {XS == J.Con1(q, Z, J.Con1(q2, Y, RS)) : List<&2, Sp.Call>},
    hq: {S.Mask.keep(q) == q : U32}, pz: St.Is(c, w, z, Z), tz: Sl.Tight(Z), hq2: {S.Mask.keep(q2) == q2 : U32}, py: St.Is(c, w, y, Y), ty: Sl.Tight(Y), ps: Sp.Args.Is(c, w, rest, RS)}

type First<-c: St.Ctx, -w: Mg.Rows, -xs: E.Args, -XS: List<&2, Sp.Call>> is Data:
  First{Z: Bk.Term, pf: St.Is(c, w, E.Args.first(xs), Z), tf: Sl.Tight(Z), fi: Firsts<c, w, xs, XS, Z>}

def first_one(-c: St.Ctx, -w: Mg.Rows, -xs: E.Args, -XS: List<&2, Sp.Call>, +q: U32, +z: U32, +more: E.Args, +Z: Bk.Term, +MS: List<&2, Sp.Call>, e: {xs == E.Args.arg{q, z, more} : E.Args}, eX: {XS == J.Con1(q, Z, MS) : List<&2, Sp.Call>},
  hq: {S.Mask.keep(q) == q : U32}, pz: St.Is(c, w, z, Z), tz: Sl.Tight(Z), pm: Sp.Args.Is(c, w, more, MS)) -> Firsts<c, w, xs, XS, Z>:
  match pm:
    case Sp.Args.nil{e2, h2}:
      Firsts.one{q, z, (%e2 : {xs == E.Args.arg{q, z, _} : E.Args}; e), (%h2 : {XS == J.Con1(q, Z, _) : List<&2, Sp.Call>}; eX), hq, pz, tz}
    case Sp.Args.arg{+q2, +y, +rest, +Y, +RS, e2, py, ty, hq2, ps, eY}:
      Firsts.two{q, z, q2, y, rest, Y, RS, (%e2 : {xs == E.Args.arg{q, z, _} : E.Args}; e), (%eY : {XS == J.Con1(q, Z, _) : List<&2, Sp.Call>}; eX), hq, pz, tz, hq2, py, ty, ps}

def first(-c: St.Ctx, -w: Mg.Rows, +xs: E.Args, +XS: List<&2, Sp.Call>, px: Sp.Args.Is(c, w, xs, XS)) -> First<c, w, xs, XS>:
  match px:
    case Sp.Args.nil{+e, _}:
      First{Bk.Term.Rfl{}, (%Equal.sym(E.Args, xs, E.Args.nil{}, e) : St.Is(c, w, E.Args.first(_), Bk.Term.Rfl{}); Sl.is_rfl(c, w)), {==}, Firsts.nil{e}}
    case Sp.Args.arg{+q, +z, +more, +Z, +MS, +e, +pz, +tz, hq, pm, eY}:
      First{Z, (%Equal.sym(E.Args, xs, E.Args.arg{q, z, more}, e) : St.Is(c, w, E.Args.first(_), Z); pz), tz, first_one(c, w, xs, XS, q, z, more, Z, MS, e, eY, hq, pz, tz, pm)}

def firsts_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, -xs: E.Args, -XS: List<&2, Sp.Call>, -Z: Bk.Term, fi: Firsts<c, w, xs, XS, Z>) -> Firsts<c, w2, xs, XS, Z>:
  match fi:
    case Firsts.nil{_}:
      fi
    case Firsts.one{q, z, e, eX, hq, pz, tz}:
      +z = z
      Firsts.one{q, z, e, eX, hq, Sl.is_later(c, w, m, w2, m2, la, z, Z, pz), tz}
    case Firsts.two{+q, +z, +q2, +y, +rest, +Y, +RS, e, eX, hq, pz, tz, hq2, py, ty, ps}:
      Firsts.two{q, z, q2, y, rest, Y, RS, e, eX, hq, Sl.is_later(c, w, m, w2, m2, la, z, Z, pz), tz, hq2, Sl.is_later(c, w, m, w2, m2, la, y, Y, py), ty, Sp.args_later(c, w, m, w2, m2, la, True{}, rest, RS, ps)}

# T0 comes to f on Z and Y, and Z to X: then T0 comes to what f on X and Y comes to
def on_first(-c: St.Ctx, -m: St.M, -T0: Bk.Term, +q: U32, +q2: U32, +f: Bk.Term, +Z: Bk.Term, +X: Bk.Term, +Y: Bk.Term, +RS: List<&2, Sp.Call>, +O: Bk.Term, a: St.May<m, J.Runs(c, T0, Sp.Calls(J.Con1(q, Z, J.Con1(q2, Y, RS)), f))>, b: St.May<m, J.Runs(c, Z, X)>, r: J.Runs(c, Nu.On(Mg.Quan.of(q), Mg.Quan.of(q2), f, X, Y), O)) -> St.May<m, J.Runs(c, T0, Sp.Calls(RS, O))>:
  -t2 = Sp.Calls(J.Con1(q, Z, J.Con1(q2, Y, RS)), f)
  +t1 = Nu.On(Mg.Quan.of(q), Mg.Quan.of(q2), f, Z, Y)
  J.may_run(c, m, T0, t2, Sp.Calls(RS, O), a,
    Ssubst_.may_one(m, J.Runs(c, Z, X), J.Runs(c, t2, Sp.Calls(RS, O)), u => J.run_calls(St.Ctx.ds(c), RS, t1, O, Rn.trans(St.Ctx.ds(c), t1, Nu.On(Mg.Quan.of(q), Mg.Quan.of(q2), f, X, Y), O, Rn.app_f(St.Ctx.ds(c), Mg.Quan.of(q2), Mg.App.of(q, f, Z), Mg.App.of(q, f, X), Y, Rn.app_x(St.Ctx.ds(c), Mg.Quan.of(q), f, Z, X, u)), r)), b))

def zero_is(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, ba: Sl.Base<c>) -> St.Is(c, w, S.ZERO(), Nu.Zero()):
  match ba:
    case Sl.Base{_, _, _, _, ze}:
      {\{Ne.Five: e4 => _ => e6 => _ => (%e6 : St.Is(c, w, S.ZERO(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Lab{Nu.Un()}}); %e4 : St.Is(c, w, S.ZERO(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 6)}, Bk.Term.Lab{_}}); Mg.Is.up(St.Ctx.N(c), St.Ctx.w0(c), w, Es.ok_ext(c, w, m, ok), S.ZERO(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 6)}, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 4)}}, ze)); \{}} : @f2: Ne.Five<St.Ctx.N(c)> -> St.Is(c, w, S.ZERO(), Nu.Zero())}(Ne.five.N(c, w, m, ok))

# Nat.double
# ----------

def on_one(-c: St.Ctx, -m: St.M, -T0: Bk.Term, +q: U32, +f: Bk.Term, +Z: Bk.Term, +X: Bk.Term, +RS: List<&2, Sp.Call>, +O: Bk.Term, a: St.May<m, J.Runs(c, T0, Sp.Calls(J.Con1(q, Z, RS), f))>, b: St.May<m, J.Runs(c, Z, X)>, r: J.Runs(c, Mg.App.of(q, f, X), O)) -> St.May<m, J.Runs(c, T0, Sp.Calls(RS, O))>:
  J.may_run(c, m, T0, Sp.Calls(J.Con1(q, Z, RS), f), Sp.Calls(RS, O), a,
    Ssubst_.may_one(m, J.Runs(c, Z, X), J.Runs(c, Sp.Calls(J.Con1(q, Z, RS), f), Sp.Calls(RS, O)), u => J.run_calls(St.Ctx.ds(c), RS, Mg.App.of(q, f, Z), O, Rn.trans(St.Ctx.ds(c), Mg.App.of(q, f, Z), Mg.App.of(q, f, X), O, Rn.app_x(St.Ctx.ds(c), Mg.Quan.of(q), f, Z, X, u), r)), b))

def u_at(+k: U32, +n: Nat, e: {U32.to_nat(k) == n : Nat}) -> {k == U.U(n) : U32}:
  %e : {k == U.U(_) : U32}
  Equal.sym(U32, U.U(U32.to_nat(k)), k, U321.back(k))

def fits_at(+k: U32, +n: Nat, e: {U32.to_nat(k) == n : Nat}) -> Kt.Yes(N.fits(32n, n)):
  %e : Kt.Yes(N.fits(32n, _))
  Dou.fits.u32(k)

def big(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +f: Ne.Five<St.Ctx.N(c)>, +T0: Bk.Term, +t0: U32, +h: U32, ph: St.Is(c, w, h, Bk.Term.Ref{Nu.Dn()}), +rest: E.Args, +RS: List<&2, Sp.Call>, p0: St.Is(c, w, t0, T0), ps: Sp.Args.Is(c, w, rest, RS),
  +F: Bk.Term, a: St.May<m, J.Runs(c, T0, Sp.Calls(RS, Nu.Sucs(2n, Nu.Half(F))))>, -r: S.St & U32, g: J.Gives(c, w, m, F, r)
) -> J.Stepped<c, w, m, T0, E.Fast.double.big(r, t0, h, rest)>:
  match g:
    case St.Ran{w2, +m2, +x, +X, e, +ok, +la, +px, _, +tx, +qx}:
      -t1 = J.Runs(c, T0, Sp.Calls(RS, Nu.Sucs(2n, Nu.Half(F))))
      %Equal.sym(S.St & U32, r, (St.st(m2), x), e) : J.Stepped<c, w, m, T0, E.Fast.double.big(_, t0, h, rest)>
      J.stepped_later(c, w, m, w2, m2, T0, E.Fast.double.big((St.st(m2), x), t0, h, rest), la,
        sum_of(c, w2, m2, hc, f, T0, t0, 2, 2n, {==}, {==}, rest, RS, Sl.is_later(c, w, m, w2, m2, la, t0, T0, p0), Sp.args_later(c, w, m, w2, m2, la, True{}, rest, RS, ps), Nu.Half(X),
          Sconv_a.may_zip(m2, t1, {X == F : Bk.Term}, J.Runs(c, T0, Sp.Calls(RS, Nu.Sucs(2n, Nu.Half(X)))), Sl.may_later(w, m, w2, m2, t1, la, a), qx, u => v => (%Equal.sym(Bk.Term, X, F, v) : J.Runs(c, T0, Sp.Calls(RS, Nu.Sucs(2n, Nu.Half(_)))); u)),
          S.Mk.app(St.st(m2), 1, h, x),
          gives_app(c, w2, m2, hc, 1, x, Bk.Term.Ref{Nu.Dn()}, X, (St.st(m2), h), {==}, px, tx, J.gives(c, w2, m2, ok, hc, h, Bk.Term.Ref{Nu.Dn()}, Sl.is_later(c, w, m, w2, m2, la, h, Bk.Term.Ref{Nu.Dn()}, ph), {==}))))

def double_go(
  -c: St.Ctx, -w: Mg.Rows, small: Bool, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +rest: E.Args, +Z: Bk.Term, +RS: List<&2, Sp.Call>,
  p0: St.Is(c, w, t0, T0), +ph: St.Is(c, w, h, Bk.Term.Ref{Nu.Dn()}), a: St.May<m, J.Runs(c, T0, Sp.Calls(J.Con1(q, Z, RS), Bk.Term.Ref{Nu.Dn()}))>, ps: Sp.Args.Is(c, w, rest, RS),
  ha: Nu.Has<St.Ctx.ds(c), Nu.Dn(), K.Kt.double()>, +X: Bk.Term, qx: St.May<m, J.Runs(c, Z, X)>, +k: U32, +rr: U32, +R: Bk.Term, su: Above<c, w, X, k, rr, R>, +es: {U32.is_lt(k, 1073741824) == small : Bool}
) -> J.Stepped<c, w, m, T0, E.Fast.double(small, St.st(m), t0, h, k, rr, rest)>:
  match small su:
    case True{} Above{+p, +ek, _, _, eX, pr, tr}:
      -t1 = U.U(Nat.double(1n+p))
      +f = Ne.five.N(c, w, m, ok)
      +eu = u_at(k, 1n+p, ek)
      +f31 = Q.fits.double(1n+p, 30n, W.small(30n, 1n+p, 1073741824, {==}, fits_at(k, 1n+p, ek), (%eu : {U32.is_lt(_, 1073741824) == small : Bool}; es)))
      +es2: {U32.shl(k) == t1 : U32} = (%Equal.sym(U32, k, U.U(1n+p), eu) : {U32.shl(_) == t1 : U32}; U321.shl(1n+p))
      sum_of(c, w, m, hc, f, T0, t0, U32.shl(k), Nat.double(1n+p), (%Equal.sym(U32, U32.shl(k), t1, es2) : {U32.to_nat(_) == Nat.double(1n+p) : Nat}; To.nat_u(Nat.double(1n+p), N.fits.more(31n, 1n, Nat.double(1n+p), f31))),
        (%Equal.sym(U32, U32.shl(k), t1, es2) : {U32.is_lt(_, 2147483648) == small : Bool}; W.small_lt(31n, Nat.double(1n+p), 2147483648, {==}, {==}, f31)), rest, RS, p0, ps, Nu.Half(R),
        on_one(c, m, T0, q, Bk.Term.Ref{Nu.Dn()}, Z, Nu.Sucs(1n+p, R), RS, Nu.Sucs(Nat.double(1n+p), Nu.Half(R)), a, (%eX : St.May<m, J.Runs(c, Z, _)>; qx), Nu.double(St.Ctx.ds(c), p, ha, Mg.Quan.of(q), R)),
        S.Mk.app(St.st(m), 1, h, rr),
        gives_app(c, w, m, hc, 1, rr, Bk.Term.Ref{Nu.Dn()}, R, (St.st(m), h), {==}, pr, tr, J.gives(c, w, m, ok, hc, h, Bk.Term.Ref{Nu.Dn()}, ph, {==})))
    case False{} Above{+p, +ek, lk, _, eX, pr, tr}:
      +f = Ne.five.N(c, w, m, ok)
      +eu = u_at(k, 1n+p, ek)
      +hk = fits_at(k, 1n+p, ek)
      +hp = N.fits.pred(32n, p, hk)
      +el: {U32.sub(k, 1) == U.U(p) : U32} = Ne.left_u(1n, p, 1n+p, k, {==}, eu)
      big(c, w, m, hc, f, T0, t0, h, ph, rest, RS, p0, ps, Nu.Sucs(p, R),
        on_one(c, m, T0, q, Bk.Term.Ref{Nu.Dn()}, Z, Nu.Suc(Nu.Sucs(p, R)), RS, Nu.Suc(Nu.Suc(Nu.Half(Nu.Sucs(p, R)))), a, (%eX : St.May<m, J.Runs(c, Z, _)>; qx), Nu.double_one(St.Ctx.ds(c), ha, Mg.Quan.of(q), Nu.Sucs(p, R))),
        S.Mk.suc(St.st(m), U32.sub(k, 1), rr),
        gives_sucs(c, w, m, hc, f, U32.sub(k, 1), p, (%Equal.sym(U32, U32.sub(k, 1), U.U(p), el) : {U32.to_nat(_) == p : Nat}; To.nat_u(p, hp)),
          (%Equal.sym(U32, U32.sub(k, 1), U.U(p), el) : Kt.Yes(U32.is_lt(_, 2147483648)); Ne.less_u(p, 1n+p, 2147483648, hp, hk, Kt.succ.refl2(p), (%eu : Kt.Yes(U32.is_lt(_, 2147483648)); lk))),
          R, (St.st(m), rr), J.gives(c, w, m, ok, hc, rr, R, pr, tr)))
# The weak head of the first argument is there
# --------------------------------------------

def here_at(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, -t0: U32, -h: U32, -xs: E.Args, -H: Bk.Term, -XS: List<&2, Sp.Call>, -xs2: E.Args, -H2: Bk.Term, -XS2: List<&2, Sp.Call>, e: {xs == xs2 : E.Args}, eH: {H == H2 : Bk.Term}, eX: {XS == XS2 : List<&2, Sp.Call>}, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>) -> J.Here<c, w, m, T0, t0, h, xs2, H2, XS2>:
  %e : J.Here<c, w, m, T0, t0, h, _, H2, XS2>
  %eH : J.Here<c, w, m, T0, t0, h, xs, _, XS2>
  %eX : J.Here<c, w, m, T0, t0, h, xs, H, _>
  he

def ref_at(-H: Bk.Term, +k: Mg.Name, +j: Mg.Name, eH: {H == Bk.Term.Ref{k} : Bk.Term}, ek: {k == j : Mg.Name}) -> {H == Bk.Term.Ref{j} : Bk.Term}:
  %ek : {H == Bk.Term.Ref{_} : Bk.Term}
  eH

def head_is(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, -t0: U32, -h: U32, -xs: E.Args, -H: Bk.Term, -XS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>) -> St.Is(c, w, h, H):
  match he:
    case J.Here{_, ph, _, _, _}:
      ph

def whole_is(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, -t0: U32, -h: U32, -xs: E.Args, -H: Bk.Term, -XS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>) -> St.Is(c, w, t0, T0):
  match he:
    case J.Here{p0, _, _, _, _}:
      p0

def whole_run(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T0: Bk.Term, -t0: U32, -h: U32, -xs: E.Args, -H: Bk.Term, -XS: List<&2, Sp.Call>, he: J.Here<c, w, m, T0, t0, h, xs, H, XS>) -> St.May<m, J.Runs(c, T0, Sp.Calls(XS, H))>:
  match he:
    case J.Here{_, _, _, _, q}:
      q

def to_suced(-c: St.Ctx, f: Ne.Five<St.Ctx.N(c)>, -m: St.M, -Z: Bk.Term, +X: Bk.Term, +k: U32, +R: Bk.Term, +p: Nat, ek: {U32.to_nat(k) == 1n+p : Nat}, eX: {X == Nu.Sucs(1n+p, R) : Bk.Term}, qx: St.May<m, J.Runs(c, Z, X)>) -> St.May<m, J.Runs(c, Z, Sl.Suced(c, k, R))>:
  %Equal.sym(Bk.Term, Sl.Suced(c, k, R), Nu.Sucs(U32.to_nat(k), R), Ne.suced(c, f, k, R)) : St.May<m, J.Runs(c, Z, _)>
  %Equal.sym(Nat, U32.to_nat(k), 1n+p, ek) : St.May<m, J.Runs(c, Z, Nu.Sucs(_, R))>
  %eX : St.May<m, J.Runs(c, Z, _)>
  qx

# a rule with two numbers asks for the second one
def two_step(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y: U32, +rest: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +RS: List<&2, Sp.Call>,
  he: J.Here<c, w, m, T0, t0, h, Te.arg.arg(q, z, q2, y, rest), H, J.Con1(q, Z, J.Con1(q2, Y, RS))>, +f: Nat, +body: U32, fa: J.Fast<c, w, h, f, body, H>, hf: Kt.Yes(J.Two(f)),
  pz: St.Is(c, w, z, Z), tz: Sl.Tight(Z), hq: {S.Mask.keep(q) == q : U32}, py: St.Is(c, w, y, Y), ty: Sl.Tight(Y), hq2: {S.Mask.keep(q2) == q2 : U32}, ps: Sp.Args.Is(c, w, rest, RS),
  +X: Bk.Term, qx: St.May<m, J.Runs(c, Z, X)>, +k: U32, +rr: U32, +R: Bk.Term, su: Above<c, w, X, k, rr, R>
) -> J.Stepped<c, w, m, T0, E.Job.fast2{St.st(m), t0, h, Te.arg.arg(q, z, q2, y, rest), f, body, k, rr}>:
  match su:
    case Above{+p, ek, lk, nz, eX, pr, tr}:
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.fast2{t0, h, f, body, k, rr, H, q, z, q2, y, rest, Z, Y, R, RS, {==}, he, fa, hf, pz, tz, hq, py, ty, hq2, ps, pr, tr, nz, lk,
        to_suced(c, Ne.five.N(c, w, m, ok), m, Z, X, k, R, p, ek, eX, qx)}}

# the rule of U32.from_nat asks for the rest of its number
def count_step(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +ys: E.Args, +H: Bk.Term, +Z: Bk.Term, +YS: List<&2, Sp.Call>,
  he: J.Here<c, w, m, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS)>, +body: U32, fa: J.Fast<c, w, h, 6n, body, H>, eH: {H == Bk.Term.Ref{Cn.Fn()} : Bk.Term}, bs: J.Nats<c>, ps: Sp.Args.Is(c, w, ys, YS),
  +X: Bk.Term, qx: St.May<m, J.Runs(c, Z, X)>, +k: U32, +rr: U32, +R: Bk.Term, su: Above<c, w, X, k, rr, R>
) -> J.Stepped<c, w, m, T0, E.Job.count{St.st(m), t0, h, E.Args.arg{q, z, ys}, body, k, rr}>:
  match su:
    case Above{+p, ek, _, _, eX, pr, tr}:
      +f = Ne.five.N(c, w, m, ok)
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.count{t0, h, body, k, rr, H, q, z, ys, Z, R, YS, {==}, he, fa, eH, bs, ps, pr, tr, U32.to_nat(k), u_at(k, U32.to_nat(k), {==}),
        (%Ne.suced(c, f, k, R) : St.May<m, J.Runs(c, Z, _)>; to_suced(c, f, m, Z, X, k, R, p, ek, eX, qx))}}

def one_suc(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, +he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +f: Nat, +body: U32, +fa: J.Fast<c, w, h, f, body, H>,
  +Z: Bk.Term, +X: Bk.Term, +qx: St.May<m, J.Runs(c, Z, X)>, +k: U32, +rr: U32, +R: Bk.Term, +su: Above<c, w, X, k, rr, R>, ru: Ruled<c, f, H>, fi: Firsts<c, w, xs, XS, Z>
) -> J.Stepped<c, w, m, T0, E.Fast.one.suc(f, St.st(m), t0, h, xs, body, k, rr)>:
  match ru fi:
    case Ruled{_, _, Rule.add{+e, _, _}} Firsts.nil{+ex}:
      %Equal.sym(Nat, f, 1n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, E.Args.nil{}, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(1n, St.st(m), t0, h, _, body, k, rr)>
      (%ex : J.Stepped<c, w, m, T0, E.Fast.none(St.st(m), t0, h, _, body)>; none(c, w, m, ok, T0, t0, h, xs, H, XS, he, f, body, fa))
    case Ruled{_, _, Rule.add{+e, _, _}} Firsts.one{+q, +z, +ex, _, _, _, _}:
      %Equal.sym(Nat, f, 1n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, E.Args.arg{q, z, E.Args.nil{}}, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(1n, St.st(m), t0, h, _, body, k, rr)>
      (%ex : J.Stepped<c, w, m, T0, E.Fast.none(St.st(m), t0, h, _, body)>; none(c, w, m, ok, T0, t0, h, xs, H, XS, he, f, body, fa))
    case Ruled{+kk, eH, Rule.add{+e, ek, ha}} Firsts.two{+q, +z, +q2, +y, +rest, +Y, +RS, +ex, +eX, _, _, _, _, py, ty, ps}:
      -t2 = Te.arg.arg(q, z, q2, y, rest)
      +t1: Bk.Term = Bk.Term.Ref{Nu.An()}
      %Equal.sym(Nat, f, 1n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, t2, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(1n, St.st(m), t0, h, _, body, k, rr)>
      {\{True: \{J.Here: p0 => _ => _ => _ => a => \{Above: +p => ek2 => lk => _ => eX2 => pr => _ => eb2 => (+e0: {R == Nu.Zero() : Bk.Term} = Sl.is_one(c, w, m, ok, rr, R, Nu.Zero(), pr, (%Equal.sym(U32, rr, S.ZERO(), Q.eq.of(rr, S.ZERO(), eb2)) : St.Is(c, w, _, Nu.Zero()); zero_is(c, w, m, ok, ba))); +f2 = Ne.five.N(c, w, m, ok); sum_of(c, w, m, hc, f2, T0, t0, k, 1n+p, ek2, lk, rest, RS, p0, ps, Y, on_first(c, m, T0, q, q2, t1, Z, Nu.Sucs(1n+p, Nu.Zero()), Y, RS, Nu.Sucs(1n+p, Y), a, (%e0 : St.May<m, J.Runs(c, Z, Nu.Sucs(1n+p, _))>; (%eX2 : St.May<m, J.Runs(c, Z, _)>; qx)), Nu.add_num(St.Ctx.ds(c), 1n+p, ha, Mg.Quan.of(q), Mg.Quan.of(q2), Y)), (St.st(m), y), J.gives(c, w, m, ok, hc, y, Y, py, ty))); \{}}; \{}}; \{False: \{J.Here: p0 => ph => th => _ => a => \{Above: +p => ek2 => lk => _ => eX2 => pr => tr => eb2 => sum(c, w, m, ok, hc, T0, t0, h, t1, ph, th, k, 1n+p, ek2, lk, rr, R, pr, tr, 1, {==}, y, Y, py, ty, rest, RS, p0, ps, on_first(c, m, T0, q, q2, t1, Z, Nu.Sucs(1n+p, R), Y, RS, Nu.Sucs(1n+p, Nu.Rec(Nu.An(), Nu.Q1(), R, Y)), a, (%eX2 : St.May<m, J.Runs(c, Z, _)>; qx), Nu.add(St.Ctx.ds(c), p, ha, Mg.Quan.of(q), Mg.Quan.of(q2), R, Y))); \{}}; \{}}; \{}}} : @b2: Bool -> @he22: J.Here<c, w, m, T0, t0, h, t2, t1, J.Con1(q, Z, J.Con1(q2, Y, RS))> -> @su2: Above<c, w, X, k, rr, R> -> @eb2: {U32.is_eq(rr, S.ZERO()) == b2 : Bool} -> J.Stepped<c, w, m, T0, E.Fast.add(b2, St.st(m), t0, h, k, rr, y, rest)>}(U32.is_eq(rr, S.ZERO()), here_at(c, w, m, T0, t0, h, xs, H, XS, t2, t1, J.Con1(q, Z, J.Con1(q2, Y, RS)), ex, ref_at(H, kk, Nu.An(), eH, ek), eX, he), su, {==})
    case Ruled{_, _, Rule.double{+e, _, _}} Firsts.nil{+ex}:
      %Equal.sym(Nat, f, 2n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, E.Args.nil{}, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(2n, St.st(m), t0, h, _, body, k, rr)>
      (%ex : J.Stepped<c, w, m, T0, E.Fast.none(St.st(m), t0, h, _, body)>; none(c, w, m, ok, T0, t0, h, xs, H, XS, he, f, body, fa))
    case Ruled{+kk, eH, Rule.double{+e, ek, ha}} Firsts.one{+q, +z, +ex, eX, _, _, _}:
      -t5: Bk.Term = Bk.Term.Ref{Nu.Dn()}
      -t4 = J.Con1(q, Z, Nil{})
      -t3: E.Args = E.Args.arg{q, z, E.Args.nil{}}
      %Equal.sym(Nat, f, 2n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, t3, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(2n, St.st(m), t0, h, _, body, k, rr)>
      +he2 = here_at(c, w, m, T0, t0, h, xs, H, XS, t3, t5, t4, ex, ref_at(H, kk, Nu.Dn(), eH, ek), eX, he)
      double_go(c, w, U32.is_lt(k, 1073741824), m, ok, hc, T0, t0, h, q, E.Args.nil{}, Z, Nil{}, whole_is(c, w, m, T0, t0, h, t3, t5, t4, he2), head_is(c, w, m, T0, t0, h, t3, t5, t4, he2),
        whole_run(c, w, m, T0, t0, h, t3, t5, t4, he2), Sp.Args.nil{{==}, {==}}, ha, X, qx, k, rr, R, su, {==})
    case Ruled{+kk, eH, Rule.double{+e, ek, ha}} Firsts.two{+q, +z, +q2, +y, +rest, +Y, +RS, +ex, +eX, _, _, _, hq2, py, ty, ps}:
      -t8: Bk.Term = Bk.Term.Ref{Nu.Dn()}
      -t7 = J.Con1(q, Z, J.Con1(q2, Y, RS))
      -t6 = Te.arg.arg(q, z, q2, y, rest)
      %Equal.sym(Nat, f, 2n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, t6, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(2n, St.st(m), t0, h, _, body, k, rr)>
      +he2 = here_at(c, w, m, T0, t0, h, xs, H, XS, t6, t8, t7, ex, ref_at(H, kk, Nu.Dn(), eH, ek), eX, he)
      double_go(c, w, U32.is_lt(k, 1073741824), m, ok, hc, T0, t0, h, q, E.Args.arg{q2, y, rest}, Z, J.Con1(q2, Y, RS), whole_is(c, w, m, T0, t0, h, t6, t8, t7, he2), head_is(c, w, m, T0, t0, h, t6, t8, t7, he2),
        whole_run(c, w, m, T0, t0, h, t6, t8, t7, he2), Sp.Args.arg{q2, y, rest, Y, RS, {==}, py, ty, hq2, ps, {==}}, ha, X, qx, k, rr, R, su, {==})
    case Ruled{_, _, Rule.cmp{+e, _, _}} Firsts.nil{+ex}:
      %Equal.sym(Nat, f, 3n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, E.Args.nil{}, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(3n, St.st(m), t0, h, _, body, k, rr)>
      (%ex : J.Stepped<c, w, m, T0, E.Fast.none(St.st(m), t0, h, _, body)>; none(c, w, m, ok, T0, t0, h, xs, H, XS, he, f, body, fa))
    case Ruled{_, _, Rule.cmp{+e, _, _}} Firsts.one{+q, +z, +ex, _, _, _, _}:
      %Equal.sym(Nat, f, 3n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, E.Args.arg{q, z, E.Args.nil{}}, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(3n, St.st(m), t0, h, _, body, k, rr)>
      (%ex : J.Stepped<c, w, m, T0, E.Fast.none(St.st(m), t0, h, _, body)>; none(c, w, m, ok, T0, t0, h, xs, H, XS, he, f, body, fa))
    case Ruled{_, _, Rule.cmp{+e, _, _}} Firsts.two{+q, +z, +q2, +y, +rest, +Y, +RS, +ex, +eX, hq, pz, tz, hq2, py, ty, ps}:
      -t9 = Te.arg.arg(q, z, q2, y, rest)
      %Equal.sym(Nat, f, 3n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, t9, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(3n, St.st(m), t0, h, _, body, k, rr)>
      (%e : J.Stepped<c, w, m, T0, E.Job.fast2{St.st(m), t0, h, t9, _, body, k, rr}>;
       two_step(c, w, m, ok, T0, t0, h, q, z, q2, y, rest, H, Z, Y, RS, here_at(c, w, m, T0, t0, h, xs, H, XS, t9, H, J.Con1(q, Z, J.Con1(q2, Y, RS)), ex, {==}, eX, he), f, body, fa, (%Equal.sym(Nat, f, 3n, e) : Kt.Yes(J.Two(_)); {==}), pz, tz, hq, py, ty, hq2, ps, X, qx, k, rr, R, su))
    case Ruled{_, _, Rule.sub{+e, _, _}} Firsts.nil{+ex}:
      %Equal.sym(Nat, f, 4n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, E.Args.nil{}, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(4n, St.st(m), t0, h, _, body, k, rr)>
      (%ex : J.Stepped<c, w, m, T0, E.Fast.none(St.st(m), t0, h, _, body)>; none(c, w, m, ok, T0, t0, h, xs, H, XS, he, f, body, fa))
    case Ruled{_, _, Rule.sub{+e, _, _}} Firsts.one{+q, +z, +ex, _, _, _, _}:
      %Equal.sym(Nat, f, 4n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, E.Args.arg{q, z, E.Args.nil{}}, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(4n, St.st(m), t0, h, _, body, k, rr)>
      (%ex : J.Stepped<c, w, m, T0, E.Fast.none(St.st(m), t0, h, _, body)>; none(c, w, m, ok, T0, t0, h, xs, H, XS, he, f, body, fa))
    case Ruled{_, _, Rule.sub{+e, _, _}} Firsts.two{+q, +z, +q2, +y, +rest, +Y, +RS, +ex, +eX, hq, pz, tz, hq2, py, ty, ps}:
      -t10 = Te.arg.arg(q, z, q2, y, rest)
      %Equal.sym(Nat, f, 4n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, t10, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(4n, St.st(m), t0, h, _, body, k, rr)>
      (%e : J.Stepped<c, w, m, T0, E.Job.fast2{St.st(m), t0, h, t10, _, body, k, rr}>;
       two_step(c, w, m, ok, T0, t0, h, q, z, q2, y, rest, H, Z, Y, RS, here_at(c, w, m, T0, t0, h, xs, H, XS, t10, H, J.Con1(q, Z, J.Con1(q2, Y, RS)), ex, {==}, eX, he), f, body, fa, (%Equal.sym(Nat, f, 4n, e) : Kt.Yes(J.Two(_)); {==}), pz, tz, hq, py, ty, hq2, ps, X, qx, k, rr, R, su))
    case Ruled{_, _, Rule.mul{+e, _, _, _}} Firsts.nil{+ex}:
      %Equal.sym(Nat, f, 5n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, E.Args.nil{}, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(5n, St.st(m), t0, h, _, body, k, rr)>
      (%ex : J.Stepped<c, w, m, T0, E.Fast.none(St.st(m), t0, h, _, body)>; none(c, w, m, ok, T0, t0, h, xs, H, XS, he, f, body, fa))
    case Ruled{_, _, Rule.mul{+e, _, _, _}} Firsts.one{+q, +z, +ex, _, _, _, _}:
      %Equal.sym(Nat, f, 5n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, E.Args.arg{q, z, E.Args.nil{}}, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(5n, St.st(m), t0, h, _, body, k, rr)>
      (%ex : J.Stepped<c, w, m, T0, E.Fast.none(St.st(m), t0, h, _, body)>; none(c, w, m, ok, T0, t0, h, xs, H, XS, he, f, body, fa))
    case Ruled{_, _, Rule.mul{+e, _, _, _}} Firsts.two{+q, +z, +q2, +y, +rest, +Y, +RS, +ex, +eX, hq, pz, tz, hq2, py, ty, ps}:
      -t11 = Te.arg.arg(q, z, q2, y, rest)
      %Equal.sym(Nat, f, 5n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, t11, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(5n, St.st(m), t0, h, _, body, k, rr)>
      (%e : J.Stepped<c, w, m, T0, E.Job.fast2{St.st(m), t0, h, t11, _, body, k, rr}>;
       two_step(c, w, m, ok, T0, t0, h, q, z, q2, y, rest, H, Z, Y, RS, here_at(c, w, m, T0, t0, h, xs, H, XS, t11, H, J.Con1(q, Z, J.Con1(q2, Y, RS)), ex, {==}, eX, he), f, body, fa, (%Equal.sym(Nat, f, 5n, e) : Kt.Yes(J.Two(_)); {==}), pz, tz, hq, py, ty, hq2, ps, X, qx, k, rr, R, su))
    case Ruled{_, _, Rule.nat{+e, _, _}} Firsts.nil{+ex}:
      %Equal.sym(Nat, f, 6n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, E.Args.nil{}, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(6n, St.st(m), t0, h, _, body, k, rr)>
      (%ex : J.Stepped<c, w, m, T0, E.Fast.none(St.st(m), t0, h, _, body)>; none(c, w, m, ok, T0, t0, h, xs, H, XS, he, f, body, fa))
    case Ruled{+kk, eH, Rule.nat{+e, ek, ha}} Firsts.one{+q, +z, +ex, eX, _, _, _}:
      %Equal.sym(Nat, f, 6n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, E.Args.arg{q, z, E.Args.nil{}}, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(6n, St.st(m), t0, h, _, body, k, rr)>
      count_step(c, w, m, ok, T0, t0, h, q, z, E.Args.nil{}, H, Z, Nil{}, here_at(c, w, m, T0, t0, h, xs, H, XS, E.Args.arg{q, z, E.Args.nil{}}, H, J.Con1(q, Z, Nil{}), ex, {==}, eX, he), body, (%e : J.Fast<c, w, h, _, body, H>; fa), ref_at(H, kk, Cn.Fn(), eH, ek), ha, Sp.Args.nil{{==}, {==}}, X, qx, k, rr, R, su)
    case Ruled{+kk, eH, Rule.nat{+e, ek, ha}} Firsts.two{+q, +z, +q2, +y, +rest, +Y, +RS, +ex, +eX, _, _, _, hq2, py, ty, ps}:
      %Equal.sym(Nat, f, 6n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, Te.arg.arg(q, z, q2, y, rest), ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(6n, St.st(m), t0, h, _, body, k, rr)>
      count_step(c, w, m, ok, T0, t0, h, q, z, E.Args.arg{q2, y, rest}, H, Z, J.Con1(q2, Y, RS), here_at(c, w, m, T0, t0, h, xs, H, XS, Te.arg.arg(q, z, q2, y, rest), H, J.Con1(q, Z, J.Con1(q2, Y, RS)), ex, {==}, eX, he), body, (%e : J.Fast<c, w, h, _, body, H>; fa), ref_at(H, kk, Cn.Fn(), eH, ek), ha, Sp.Args.arg{q2, y, rest, Y, RS, {==}, py, ty, hq2, ps, {==}}, X, qx, k, rr, R, su)
    case Ruled{_, _, Rule.wnat{+e, _, _}} Firsts.nil{+ex}:
      %Equal.sym(Nat, f, 7n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, E.Args.nil{}, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(7n, St.st(m), t0, h, _, body, k, rr)>
      (%ex : J.Stepped<c, w, m, T0, E.Fast.none(St.st(m), t0, h, _, body)>; none(c, w, m, ok, T0, t0, h, xs, H, XS, he, f, body, fa))
    case Ruled{_, _, Rule.wnat{+e, _, _}} Firsts.one{+q, +z, +ex, _, _, _, _}:
      %Equal.sym(Nat, f, 7n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, E.Args.arg{q, z, E.Args.nil{}}, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(7n, St.st(m), t0, h, _, body, k, rr)>
      (%ex : J.Stepped<c, w, m, T0, E.Fast.none(St.st(m), t0, h, _, body)>; none(c, w, m, ok, T0, t0, h, xs, H, XS, he, f, body, fa))
    case Ruled{+kk, eH, Rule.wnat{+e, ek, ha}} Firsts.two{+q, +z, +q2, +y, +rest, +Y, +RS, +ex, +eX, _, _, _, +_, py, ty, ps}:
      +t13 = J.Con1(q, Z, J.Con1(q2, Y, RS))
      +t12 = Te.arg.arg(q, z, q2, y, rest)
      %Equal.sym(Nat, f, 7n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, t12, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(7n, St.st(m), t0, h, _, body, k, rr)>
      {\{False: _ => eb22 => none(c, w, m, ok, T0, t0, h, t12, H, t13, here_at(c, w, m, T0, t0, h, xs, H, XS, t12, H, t13, ex, {==}, eX, he), 7n, body, (%e : J.Fast<c, w, h, _, body, H>; fa)); \{True: \{Above: +p2 => ek3 => _ => _ => eX3 => pr2 => _ => eb22 => (+e02: {R == Nu.Zero() : Bk.Term} = Sl.is_one(c, w, m, ok, rr, R, Nu.Zero(), pr2, (%Equal.sym(U32, rr, S.ZERO(), Q.eq.of(rr, S.ZERO(), Kt.and.l(U32.is_eq(rr, S.ZERO()), U32.is_lt(k, 1025), eb22))) : St.Is(c, w, _, Nu.Zero()); zero_is(c, w, m, ok, ba))); J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.wcount{t0, h, body, k, 0, y, H, q, z, q2, y, rest, Z, Y, Y, RS, {==}, here_at(c, w, m, T0, t0, h, xs, H, XS, t12, H, t13, ex, {==}, eX, he), (%e : J.Fast<c, w, h, _, body, H>; fa), ref_at(H, kk, Cn.Wf(), eH, ek), ha, ps, py, ty, (%Equal.sym(Nat, U32.to_nat(k), 1n+p2, ek3) : St.May<m, J.Runs(c, Z, Nu.Sucs(_, Nu.Zero()))>; %e02 : St.May<m, J.Runs(c, Z, Nu.Sucs(1n+p2, _))>; %eX3 : St.May<m, J.Runs(c, Z, _)>; qx), St.May.yes{Rn.same(St.Ctx.ds(c), Y)}}}); \{}}; \{}}} : @b22: Bool -> @su22: Above<c, w, X, k, rr, R> -> @eb22: {Bool.and(U32.is_eq(rr, S.ZERO()), U32.is_lt(k, 1025)) == b22 : Bool} -> J.Stepped<c, w, m, T0, E.Fast.wnat(b22, St.st(m), t0, h, t12, body, k, y)>}(Bool.and(U32.is_eq(rr, S.ZERO()), U32.is_lt(k, 1025)), su, {==})
    case Ruled{_, _, Rule.dm{+e, _, _, _}} Firsts.nil{+ex}:
      %Equal.sym(Nat, f, 8n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, E.Args.nil{}, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(8n, St.st(m), t0, h, _, body, k, rr)>
      (%ex : J.Stepped<c, w, m, T0, E.Fast.none(St.st(m), t0, h, _, body)>; none(c, w, m, ok, T0, t0, h, xs, H, XS, he, f, body, fa))
    case Ruled{_, _, Rule.dm{+e, _, _, _}} Firsts.one{+q, +z, +ex, _, _, _, _}:
      %Equal.sym(Nat, f, 8n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, E.Args.arg{q, z, E.Args.nil{}}, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(8n, St.st(m), t0, h, _, body, k, rr)>
      (%ex : J.Stepped<c, w, m, T0, E.Fast.none(St.st(m), t0, h, _, body)>; none(c, w, m, ok, T0, t0, h, xs, H, XS, he, f, body, fa))
    case Ruled{_, _, Rule.dm{+e, _, _, _}} Firsts.two{+q, +z, +q2, +y, +rest, +Y, +RS, +ex, +eX, hq, pz, tz, hq2, py, ty, ps}:
      -t14 = Te.arg.arg(q, z, q2, y, rest)
      %Equal.sym(Nat, f, 8n, e) : J.Stepped<c, w, m, T0, E.Fast.one.suc(_, St.st(m), t0, h, xs, body, k, rr)>
      %Equal.sym(E.Args, xs, t14, ex) : J.Stepped<c, w, m, T0, E.Fast.one.suc(8n, St.st(m), t0, h, _, body, k, rr)>
      (%e : J.Stepped<c, w, m, T0, E.Job.fast2{St.st(m), t0, h, t14, _, body, k, rr}>;
       two_step(c, w, m, ok, T0, t0, h, q, z, q2, y, rest, H, Z, Y, RS, here_at(c, w, m, T0, t0, h, xs, H, XS, t14, H, J.Con1(q, Z, J.Con1(q2, Y, RS)), ex, {==}, eX, he), f, body, fa, (%Equal.sym(Nat, f, 8n, e) : Kt.Yes(J.Two(_)); {==}), pz, tz, hq, py, ty, hq2, ps, X, qx, k, rr, R, su))

def one_rowd(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, +he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +f: Nat, +body: U32, +fa: J.Fast<c, w, h, f, body, H>,
  +Z: Bk.Term, +x: U32, +X: Bk.Term, +qx: St.May<m, J.Runs(c, Z, X)>, fi: Firsts<c, w, xs, XS, Z>, rd: Rowd<c, w, m, x, X>
) -> J.Stepped<c, w, m, T0, E.Fast.one.view(S.Row.view(St.st(m), x), f, t0, h, xs, body)>:
  match rd:
    case Rowd{mm, +k, +rr, cc, +R, ev, +su}:
      %Equal.sym(S.View, S.Row.view(St.st(m), x), St.View.st(m, mm, k, rr, cc), ev) : J.Stepped<c, w, m, T0, E.Fast.one.view(_, f, t0, h, xs, body)>
      one_suc(c, w, m, ok, hc, ba, T0, t0, h, xs, H, XS, he, f, body, fa, Z, X, qx, k, rr, R, su, ruled(c, w, h, f, body, H, fa), fi)

def after_fast(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, +he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +f: Nat, +body: U32, +fa: J.Fast<c, w, h, f, body, H>,
  +Z: Bk.Term, fi: Firsts<c, w, xs, XS, Z>, -r: S.St & U32, g: J.Got(c, w, m, Z, r)
) -> J.Stepped<c, w, m, T0, E.After.fast(r, t0, h, xs, f, body)>:
  match g:
    case St.Ran{+w2, +m2, +x, +X, e, +ok, +la, +px, _, +tx, +qx}:
      %Equal.sym(S.St & U32, r, (St.st(m2), x), e) : J.Stepped<c, w, m, T0, E.After.fast(_, t0, h, xs, f, body)>
      J.stepped_later(c, w, m, w2, m2, T0, E.After.fast((St.st(m2), x), t0, h, xs, f, body), la,
        By.bool.of(S.Ref.is(x, S.K.SUC()), b => J.Stepped<c, w2, m2, T0, E.Fast.one(b, St.st(m2), x, f, t0, h, xs, body)>, eb => one_rowd(c, w2, m2, ok, hc, ba, T0, t0, h, xs, H, XS, J.here_later(c, w, m, w2, m2, T0, t0, h, xs, H, XS, la, he), f, body, fast_later(c, w, m, w2, m2, la, h, f, body, H, fa), Z, x, X, qx, firsts_later(c, w, m, w2, m2, la, xs, XS, Z, fi), rowd(c, w2, m2, ok, x, X, px, tx, eb)), eb => none(c, w2, m2, ok, T0, t0, h, xs, H, XS, J.here_later(c, w, m, w2, m2, T0, t0, h, xs, H, XS, la, he), f, body, fast_later(c, w, m, w2, m2, la, h, f, body, H, fa))))
# Nat.cmp and Nat.sub
# -------------------

type Lesses<-ds: Rn.Ds, -k: Mg.Name> is Data:
  Lesses.cmp{ek: {k == Nu.Cn() : Mg.Name}, h: Nu.Has<ds, Nu.Cn(), K.Kt.cmp()>}
  Lesses.sub{ek: {k == Nu.Bn() : Mg.Name}, h: Nu.Has<ds, Nu.Bn(), K.Kt.sub()>}

def less_run(-ds: Rn.Ds, +k: Mg.Name, l: Lesses<ds, k>, +n: Nat, +p: Bk.Quan, +q: Bk.Quan, +x: Bk.Term, +y: Bk.Term) -> Rn.Run(ds, Nu.On(p, q, Bk.Term.Ref{k}, Nu.Sucs(1n+n, x), Nu.Sucs(1n+n, y)), Nu.Rec(k, Nu.Q1(), x, y)):
  match l:
    case Lesses.cmp{ek, h}:
      %Equal.sym(Mg.Name, k, Nu.Cn(), ek) : Rn.Run(ds, Nu.On(p, q, Bk.Term.Ref{_}, Nu.Sucs(1n+n, x), Nu.Sucs(1n+n, y)), Nu.Rec(_, Nu.Q1(), x, y))
      Nu.two(ds, n, Nu.Cn(), Nu.Q1(), Nu.Case(Nu.Tag(K.Nm([69, 81])), Nu.Arm(Nu.Q1(), Nu.Tag(K.Nm([76, 84])))), Nu.Tag(K.Nm([71, 84])), h, {==}, p, q, x, y)
    case Lesses.sub{ek, h}:
      %Equal.sym(Mg.Name, k, Nu.Bn(), ek) : Rn.Run(ds, Nu.On(p, q, Bk.Term.Ref{_}, Nu.Sucs(1n+n, x), Nu.Sucs(1n+n, y)), Nu.Rec(_, Nu.Q1(), x, y))
      Nu.two(ds, n, Nu.Bn(), Bk.Quan.Q2{}, Bk.Term.Lam{Nu.Q1(), Nu.Zero()}, Nu.Suc(Bk.Term.Var{0n}), h, {==}, p, q, x, y)

# T0 comes to f on Z and Y, Z to X and Y to V
def on_both(-c: St.Ctx, -m: St.M, -T0: Bk.Term, +q: U32, +q2: U32, +f: Bk.Term, +Z: Bk.Term, +X: Bk.Term, +Y: Bk.Term, +V: Bk.Term, +RS: List<&2, Sp.Call>, +O: Bk.Term,
  a: St.May<m, J.Runs(c, T0, Sp.Calls(J.Con1(q, Z, J.Con1(q2, Y, RS)), f))>, b: St.May<m, J.Runs(c, Z, X)>, b2: St.May<m, J.Runs(c, Y, V)>, r: J.Runs(c, Nu.On(Mg.Quan.of(q), Mg.Quan.of(q2), f, X, V), O)) -> St.May<m, J.Runs(c, T0, Sp.Calls(RS, O))>:
  +t1 = Nu.On(Mg.Quan.of(q), Mg.Quan.of(q2), f, X, Y)
  J.may_run(c, m, T0, Sp.Calls(RS, t1), Sp.Calls(RS, O),
    on_first(c, m, T0, q, q2, f, Z, X, Y, RS, t1, a, b, Rn.same(St.Ctx.ds(c), t1)),
    Ssubst_.may_one(m, J.Runs(c, Y, V), J.Runs(c, Sp.Calls(RS, t1), Sp.Calls(RS, O)), u => J.run_calls(St.Ctx.ds(c), RS, t1, O, Rn.trans(St.Ctx.ds(c), t1, Nu.On(Mg.Quan.of(q), Mg.Quan.of(q2), f, X, V), O, Rn.app_x(St.Ctx.ds(c), Mg.Quan.of(q2), Mg.App.of(q, f, X), Y, V, u), r)), b2))

def less_b(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +T0: Bk.Term, +t0: U32, +h: U32, +k: Mg.Name, ph: St.Is(c, w, h, Bk.Term.Ref{k}), +rest: E.Args, +RS: List<&2, Sp.Call>, p0: St.Is(c, w, t0, T0), ps: Sp.Args.Is(c, w, rest, RS),
  +x: U32, +F: Bk.Term, px: St.Is(c, w, x, F), tx: Sl.Tight(F), +G: Bk.Term, a: St.May<m, J.Runs(c, T0, Sp.Calls(RS, Nu.Rec(k, Nu.Q1(), F, G)))>, -r: S.St & U32, g: J.Gives(c, w, m, G, r)
) -> J.Stepped<c, w, m, T0, E.Fast.less.b(r, t0, h, x, rest)>:
  match g:
    case St.Ran{w2, +m2, +y, +Y, e, +ok, +la, +py, _, +ty, +qy}:
      -t1 = J.Runs(c, T0, Sp.Calls(RS, Nu.Rec(k, Nu.Q1(), F, G)))
      %Equal.sym(S.St & U32, r, (St.st(m2), y), e) : J.Stepped<c, w, m, T0, E.Fast.less.b(_, t0, h, x, rest)>
      J.Stepped{w2, m2, ok, la, J.Jobs.at{t0, h, E.Args.arg{1, x, E.Args.arg{1, y, rest}}, Bk.Term.Ref{k}, J.Con1(1, F, J.Con1(1, Y, RS)), {==},
        J.Here{Sl.is_later(c, w, m, w2, m2, la, t0, T0, p0), Sl.is_later(c, w, m, w2, m2, la, h, Bk.Term.Ref{k}, ph), {==},
          Sp.Args.arg{1, x, E.Args.arg{1, y, rest}, F, J.Con1(1, Y, RS), {==}, Sl.is_later(c, w, m, w2, m2, la, x, F, px), tx, {==}, Sp.Args.arg{1, y, rest, Y, RS, {==}, py, ty, {==}, Sp.args_later(c, w, m, w2, m2, la, True{}, rest, RS, ps), {==}}, {==}},
          Sconv_a.may_zip(m2, t1, {Y == G : Bk.Term}, J.Runs(c, T0, Sp.Calls(RS, Nu.Rec(k, Nu.Q1(), F, Y))), Sl.may_later(w, m, w2, m2, t1, la, a), qy, u => v => (%Equal.sym(Bk.Term, Y, G, v) : J.Runs(c, T0, Sp.Calls(RS, Nu.Rec(k, Nu.Q1(), F, _))); u))}}}

def less_a(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +f: Ne.Five<St.Ctx.N(c)>, +T0: Bk.Term, +t0: U32, +h: U32, +k: Mg.Name, ph: St.Is(c, w, h, Bk.Term.Ref{k}), +rest: E.Args, +RS: List<&2, Sp.Call>, p0: St.Is(c, w, t0, T0), ps: Sp.Args.Is(c, w, rest, RS),
  +n: U32, +nn: Nat, +en: {U32.to_nat(n) == nn : Nat}, ln: Kt.Yes.of4(n), +y: U32, +Y: Bk.Term, py: St.Is(c, w, y, Y), ty: Sl.Tight(Y),
  +F: Bk.Term, a: St.May<m, J.Runs(c, T0, Sp.Calls(RS, Nu.Rec(k, Nu.Q1(), F, Nu.Sucs(nn, Y))))>, -r: S.St & U32, g: J.Gives(c, w, m, F, r)
) -> J.Stepped<c, w, m, T0, E.Fast.less.a(r, t0, h, n, y, rest)>:
  match g:
    case St.Ran{w2, +m2, +x, +X, e, +ok, +la, +px, _, +tx, +qx}:
      %Equal.sym(S.St & U32, r, (St.st(m2), x), e) : J.Stepped<c, w, m, T0, E.Fast.less.a(_, t0, h, n, y, rest)>
      +G = Nu.Sucs(nn, Y)
      -t1 = J.Runs(c, T0, Sp.Calls(RS, Nu.Rec(k, Nu.Q1(), F, G)))
      J.stepped_later(c, w, m, w2, m2, T0, E.Fast.less.a((St.st(m2), x), t0, h, n, y, rest), la,
        less_b(c, w2, m2, T0, t0, h, k, Sl.is_later(c, w, m, w2, m2, la, h, Bk.Term.Ref{k}, ph), rest, RS, Sl.is_later(c, w, m, w2, m2, la, t0, T0, p0), Sp.args_later(c, w, m, w2, m2, la, True{}, rest, RS, ps),
          x, X, px, tx, G,
          Sconv_a.may_zip(m2, t1, {X == F : Bk.Term}, J.Runs(c, T0, Sp.Calls(RS, Nu.Rec(k, Nu.Q1(), X, G))), Sl.may_later(w, m, w2, m2, t1, la, a), qx, u => v => (%Equal.sym(Bk.Term, X, F, v) : J.Runs(c, T0, Sp.Calls(RS, Nu.Rec(k, Nu.Q1(), _, G))); u)),
          S.Mk.suc(St.st(m2), n, y),
          gives_sucs(c, w2, m2, hc, f, n, nn, en, ln, Y, (St.st(m2), y), J.gives(c, w2, m2, ok, hc, y, Y, Sl.is_later(c, w, m, w2, m2, la, y, Y, py), ty))))

type Rest<-k: U32, -c: U32, -a: Nat> is Data:
  Rest{en: {U32.to_nat(U32.sub(k, c)) == a : Nat}, ln: Kt.Yes(U32.is_lt(U32.sub(k, c), 2147483648))}

def rest_of(+k: U32, +c: U32, +n: Nat, +a: Nat, +kk: Nat, +ek: {k == U.U(kk) : U32}, ec: {c == U.U(n) : U32}, +ea: {Nat.add(n, a) == kk : Nat}, +fk: Kt.Yes(N.fits(32n, kk)), lk: Kt.Yes.of4(k)) -> Rest<k, c, a>:
  +es = {(%Equal.sym(U32, c, U.U(n), ec) : {U32.sub(k, _) == U.U(a) : U32}; Ne.left_u(n, a, kk, k, ea, ek)) : {U32.sub(k, c) == U.U(a) : U32}}
  +le: Kt.Yes(Nat.is_le(a, kk)) = (%ea : Kt.Yes(Nat.is_le(a, _)); Li.le.up(n, a))
  +fa = N.fits.le(32n, a, kk, le, fk)
  Rest{(%Equal.sym(U32, U32.sub(k, c), U.U(a), es) : {U32.to_nat(_) == a : Nat}; To.nat_u(a, fa)),
    (%Equal.sym(U32, U32.sub(k, c), U.U(a), es) : Kt.Yes(U32.is_lt(_, 2147483648)); Ne.less_u(a, kk, 2147483648, fa, fk, le, (%ek : Kt.Yes(U32.is_lt(_, 2147483648)); lk)))}

def cut(+n: Nat, +a: Nat, +kk: Nat, +X: Bk.Term, ea: {Nat.add(n, a) == kk : Nat}) -> {Nu.Sucs(kk, X) == Nu.Sucs(n, Nu.Sucs(a, X)) : Bk.Term}:
  %ea : {Nu.Sucs(_, X) == Nu.Sucs(n, Nu.Sucs(a, X)) : Bk.Term}
  Equal.sym(Bk.Term, Nu.Sucs(n, Nu.Sucs(a, X)), Nu.Sucs(Nat.add(n, a), X), Nu.sucs_add(n, a, X))

def less(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +q2: U32, +rest: E.Args, +kn: Mg.Name, +Z: Bk.Term, +Y: Bk.Term, +RS: List<&2, Sp.Call>,
  p0: St.Is(c, w, t0, T0), ph: St.Is(c, w, h, Bk.Term.Ref{kn}), a: St.May<m, J.Runs(c, T0, Sp.Calls(J.Con1(q, Z, J.Con1(q2, Y, RS)), Bk.Term.Ref{kn}))>, ps: Sp.Args.Is(c, w, rest, RS), l: Lesses<St.Ctx.ds(c), kn>,
  +k: U32, +rr: U32, +R: Bk.Term, +p: Nat, +ek: {k == U.U(1n+p) : U32}, +fk: Kt.Yes(N.fits(32n, 1n+p)), lk: Kt.Yes.of4(k), pr: St.Is(c, w, rr, R), tr: Sl.Tight(R), qz: St.May<m, J.Runs(c, Z, Nu.Sucs(1n+p, R))>,
  +n: U32, +vv: U32, +V: Bk.Term, +j: Nat, +en: {n == U.U(1n+j) : U32}, +fn: Kt.Yes(N.fits(32n, 1n+j)), ln: Kt.Yes.of4(n), pv: St.Is(c, w, vv, V), tv: Sl.Tight(V), qy: St.May<m, J.Runs(c, Y, Nu.Sucs(1n+j, V))>,
  co: W.Common<1n+p, 1n+j, U32.min(U.U(1n+p), U.U(1n+j))>
) -> J.Stepped<c, w, m, T0, E.Fast.less.a(S.Mk.suc(St.st(m), U32.sub(k, U32.min(k, n)), rr), t0, h, U32.sub(n, U32.min(k, n)), vv, rest)>:
  match co:
    case W.Common{+d, +a2, +b2, e0, +ea, +eb}:
      -t1 = S.Mk.suc(St.st(m), U32.sub(k, U32.min(k, n)), rr)
      +f = Ne.five.N(c, w, m, ok)
      +ec: {U32.min(k, n) == U.U(1n+d) : U32} = (%Equal.sym(U32, k, U.U(1n+p), ek) : {U32.min(_, n) == U.U(1n+d) : U32}; (%Equal.sym(U32, n, U.U(1n+j), en) : {U32.min(U.U(1n+p), _) == U.U(1n+d) : U32}; e0))
      {\{Rest: e1 => l1 => \{Rest: e2 => l2 => less_a(c, w, m, hc, f, T0, t0, h, kn, ph, rest, RS, p0, ps, U32.sub(n, U32.min(k, n)), b2, e2, l2, vv, V, pv, tv, Nu.Sucs(a2, R), on_both(c, m, T0, q, q2, Bk.Term.Ref{kn}, Z, Nu.Sucs(1n+d, Nu.Sucs(a2, R)), Y, Nu.Sucs(1n+d, Nu.Sucs(b2, V)), RS, Nu.Rec(kn, Nu.Q1(), Nu.Sucs(a2, R), Nu.Sucs(b2, V)), a, (%cut(1n+d, a2, 1n+p, R, ea) : St.May<m, J.Runs(c, Z, _)>; qz), (%cut(1n+d, b2, 1n+j, V, eb) : St.May<m, J.Runs(c, Y, _)>; qy), less_run(St.Ctx.ds(c), kn, l, d, Mg.Quan.of(q), Mg.Quan.of(q2), Nu.Sucs(a2, R), Nu.Sucs(b2, V))), t1, gives_sucs(c, w, m, hc, f, U32.sub(k, U32.min(k, n)), a2, e1, l1, R, (St.st(m), rr), J.gives(c, w, m, ok, hc, rr, R, pr, tr))); \{}}; \{}} : @ra2: Rest<k, U32.min(k, n), a2> -> @rb2: Rest<n, U32.min(k, n), b2> -> J.Stepped<c, w, m, T0, E.Fast.less.a(t1, t0, h, U32.sub(n, U32.min(k, n)), vv, rest)>}(rest_of(k, U32.min(k, n), 1n+d, a2, 1n+p, ek, ec, ea, fk, lk), rest_of(n, U32.min(k, n), 1n+d, b2, 1n+j, en, ec, eb, fn, ln))

# Nat.mul
# -------

def mul_at(+k: U32, +n: U32, +a: Nat, +b: Nat, ek: {k == U.U(a) : U32}, en: {n == U.U(b) : U32}, fa: Kt.Yes(N.fits(32n, a))) -> {U32.mul(k, n) == U.U(Nat.mul(a, b)) : U32}:
  -t1 = U.U(Nat.mul(a, b))
  %Equal.sym(U32, k, U.U(a), ek) : {U32.mul(_, n) == t1 : U32}
  %Equal.sym(U32, n, U.U(b), en) : {U32.mul(U.U(a), _) == t1 : U32}
  %Equal.sym(U32, U.U(a), U32{N.from(32n, a)}, N.u32.from(a)) : {U32.mul(_, U.U(b)) == t1 : U32}
  %Equal.sym(U32, U.U(b), U32{N.from(32n, b)}, N.u32.from(b)) : {U32.mul(U32{N.from(32n, a)}, _) == t1 : U32}
  %Equal.sym(U32, t1, U32{N.from(32n, Nat.mul(a, b))}, N.u32.from(Nat.mul(a, b))) : {U32.mul(U32{N.from(32n, a)}, U32{N.from(32n, b)}) == _ : U32}
  %U.mul(32n, a, b, fa) : {U32{Word.mul(32n, N.from(32n, a), N.from(32n, b))} == U32{_} : U32}
  {==}

def sucs_three(+a: Nat, +b: Nat, +d: Nat, +F: Bk.Term) -> {Nu.Sucs(a, Nu.Sucs(b, Nu.Sucs(d, F))) == Nu.Sucs(Nat.add(a, Nat.add(b, d)), F) : Bk.Term}:
  %Nu.sucs_add(a, Nat.add(b, d), F) : {Nu.Sucs(a, Nu.Sucs(b, Nu.Sucs(d, F))) == _ : Bk.Term}
  %Nu.sucs_add(b, d, F) : {Nu.Sucs(a, Nu.Sucs(b, Nu.Sucs(d, F))) == Nu.Sucs(a, _) : Bk.Term}
  {==}

# k is 0 or 1: the product is no more than m
def one_or_zero(kn: Nat, +mn: Nat, h: Kt.Yes(Nat.is_lt(kn, 2n)), hm: Kt.Yes(N.fits(31n, mn))) -> Kt.Yes(N.fits(31n, Nat.mul(kn, mn))):
  match kn:
    case 0n:
      {==}
    case 1n:
      %Equal.sym(Nat, Nat.add(mn, 0n), mn, Kt.add.zero(mn)) : Kt.Yes(N.fits(31n, _))
      hm
    case 2n+x:
      Empty.absurd(Kt.Yes(N.fits(31n, Nat.mul(kn, mn))), By.nat(x, x2 => @h2: Kt.Yes(Nat.is_lt(2n+x2, 2n)) -> Empty, h2 => Kt.ff(Empty, h2), _ => h2 => Kt.ff(Empty, h2))(h))

def prod_gives(
  n: Nat, -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +f: Ne.Five<St.Ctx.N(c)>, b: Bool, +k: U32, +mm: U32, +kn: Nat, +mn: Nat,
  +ek: {k == U.U(kn) : U32}, +em: {mm == U.U(mn) : U32}, +hk: Kt.Yes(N.fits(n, kn)), +hk32: Kt.Yes(N.fits(32n, kn)), +hm: Kt.Yes(N.fits(31n, mn)), +eb: {E.Prod.fits(k, mm) == b : Bool},
  +F: Bk.Term, -r: S.St & U32, g: J.Gives(c, w, m, F, r)
) -> J.Gives(c, w, m, Nu.Sucs(Nat.mul(kn, mn), F), E.Prod.of(n, b, r, k, mm)):
  match n b:
    case _ True{}:
      +hm32 = N.fits.more(31n, 1n, mn, hm)
      +nn = Nat.mul(kn, mn)
      +em2 = mul_at(k, mm, kn, mn, ek, em, hk32)
      +f31 : {N.fits(31n, nn) == b : Bool} = W.or_of(U32.is_lt(k, 2), E.Fast.fits(k, mm), {N.fits(31n, nn) == b : Bool}, eb,
        e1 => one_or_zero(kn, mn, (%U321.lt.nat(kn, 2n, hk32, {==}) : {_ == b : Bool}; (%ek : {U32.is_lt(_, 2) == b : Bool}; e1)), hm),
        e2 => N.fits.more(30n, 1n, nn, W.mul_fits(kn, mn, hk32, hm32, (%ek : {E.Fast.fits(_, U.U(mn)) == b : Bool}; (%em : {E.Fast.fits(k, _) == b : Bool}; e2)))))
      gives_sucs(c, w, m, hc, f, U32.mul(k, mm), nn, (%Equal.sym(U32, U32.mul(k, mm), U.U(nn), em2) : {U32.to_nat(_) == nn : Nat}; To.nat_u(nn, N.fits.more(31n, 1n, nn, f31))),
        (%Equal.sym(U32, U32.mul(k, mm), U.U(nn), em2) : {U32.is_lt(_, 2147483648) == b : Bool}; W.small_lt(31n, nn, 2147483648, {==}, {==}, f31)), F, r, g)
    case 0n False{}:
      +e0 = W.zero_of(kn, hk)
      +ez: {U32.mul(k, mm) == 0 : U32} = (%e0 : {U32.mul(k, mm) == U.U(Nat.mul(_, mn)) : U32}; mul_at(k, mm, kn, mn, ek, em, hk32))
      %Equal.sym(Nat, kn, 0n, e0) : J.Gives(c, w, m, Nu.Sucs(Nat.mul(_, mn), F), E.Prod.of(0n, b, r, k, mm))
      %Equal.sym(U32, U32.mul(k, mm), 0, ez) : J.Gives(c, w, m, F, Suc.of(r, _))
      gives_sucs(c, w, m, hc, f, 0, 0n, {==}, {==}, F, r, g)
    case 1n++p False{}:
      -t3 = E.Prod.of(1n+p, b, r, k, mm)
      +hn = Q.half(kn)
      -t2 = Nat.mul(Nat.double(hn), mn)
      +o = Q.odd(kn)
      +t1 = Nu.Sucs(Sd.Nat.only_if(o, mn), F)
      +h = U32.shr(k)
      +eh: {h == U.U(hn) : U32} = (%Equal.sym(U32, k, U.U(kn), ek) : {U32.shr(_) == U.U(hn) : U32}; U321.shr.half(kn, hk32))
      +hp = Q.fits.half(kn, p, hk)
      +hh32 = Q.half.fits(kn, 31n, hk32)
      +od = Bool.pick(U32, U32.is_eq(U32.and(k, 1), 1), mm, 0)
      +eo: {od == Bool.pick(U32, o, mm, 0) : U32} = (%Equal.sym(U32, k, U.U(kn), ek) : {Bool.pick(U32, U32.is_eq(U32.and(_, 1), 1), mm, 0) == Bool.pick(U32, o, mm, 0) : U32}; (%Equal.sym(Bool, U32.is_eq(U32.and(U.U(kn), 1), 1), Q.odd(kn), (%Equal.sym(U32, U32.and(U.U(kn), 1), Bool.to_u32(U321.Bit(U.U(kn))), U321.and.one(U.U(kn))) : {U32.is_eq(_, 1) == Q.odd(kn) : Bool}; %Equal.sym(Bool, U321.Bit(U.U(kn)), Q.odd(kn), (%Equal.sym(U32, U.U(kn), U32{N.from(32n, kn)}, N.u32.from(kn)) : {U321.Bit(_) == Q.odd(kn) : Bool}; %Equal.sym(Word(32n), N.from(32n, kn), WCon{Q.odd(kn), N.from(31n, Q.half(kn))}, Q.from.half(kn, 31n)) : {U321.Bit(U32{_}) == Q.odd(kn) : Bool}; {==})) : {U32.is_eq(Bool.to_u32(_), 1) == Q.odd(kn) : Bool}; By.bool(Q.odd(kn), b3 => {U32.is_eq(Bool.to_u32(b3), 1) == b3 : Bool}, {==}, {==}))) : {Bool.pick(U32, _, mm, 0) == Bool.pick(U32, o, mm, 0) : U32}; {==}))
      +g1 : J.Gives(c, w, m, t1, Suc.of(r, od)) = (%Equal.sym(U32, od, Bool.pick(U32, o, mm, 0), eo) : J.Gives(c, w, m, t1, Suc.of(r, _));
        gives_sucs(c, w, m, hc, f, Bool.pick(U32, o, mm, 0), Sd.Nat.only_if(o, mn), By.bool(o, o2 => {U32.to_nat(Bool.pick(U32, o2, mm, 0)) == Sd.Nat.only_if(o2, mn) : Nat}, (%Equal.sym(U32, mm, U.U(mn), em) : {U32.to_nat(_) == mn : Nat}; To.nat_u(mn, N.fits.more(31n, 1n, mn, hm))), {==}), By.bool(o, o3 => Kt.Yes(U32.is_lt(Bool.pick(U32, o3, mm, 0), 2147483648)), (%Equal.sym(U32, mm, U.U(mn), em) : Kt.Yes(U32.is_lt(_, 2147483648)); W.small_lt(31n, mn, 2147483648, {==}, {==}, hm)), {==}), F, r, g))
      +b2 = E.Prod.fits(h, mm)
      +g2 = prod_gives(p, c, w, m, hc, f, b2, h, mm, hn, mn, eh, em, hp, hh32, hm, {==}, t1, Suc.of(r, od), g1)
      +g3 = prod_gives(p, c, w, m, hc, f, b2, h, mm, hn, mn, eh, em, hp, hh32, hm, {==}, Nu.Sucs(Nat.mul(hn, mn), t1), E.Prod.of(p, b2, Suc.of(r, od), h, mm), g2)
      %Q.halves(kn) : J.Gives(c, w, m, Nu.Sucs(Nat.mul(_, mn), F), t3)
      %By.bool(o, o4 => {Nat.add(Nat.mul(hn, mn), Nat.add(Nat.mul(hn, mn), Sd.Nat.only_if(o4, mn))) == Nat.mul(Q.bit(o4, hn), mn) : Nat}, (+x = Nat.mul(hn, mn); (%Kt.add.assoc(x, x, mn) : {_ == Nat.add(mn, t2) : Nat}; %Equal.sym(Nat, t2, Nat.double(x), Dou.mul.even(hn, mn)) : {Nat.add(Nat.add(x, x), mn) == Nat.add(mn, _) : Nat}; %Equal.sym(Nat, Nat.double(x), Nat.add(x, x), Q.twice(x)) : {Nat.add(Nat.add(x, x), mn) == Nat.add(mn, _) : Nat}; Kt.add.comm(Nat.add(x, x), mn))), (+x = Nat.mul(hn, mn); (%Equal.sym(Nat, t2, Nat.double(x), Dou.mul.even(hn, mn)) : {Nat.add(x, Nat.add(x, 0n)) == _ : Nat}; %Equal.sym(Nat, Nat.double(x), Nat.add(x, x), Q.twice(x)) : {Nat.add(x, Nat.add(x, 0n)) == _ : Nat}; Equal.cong(Nat, Nat, a => Nat.add(x, a), Nat.add(x, 0n), x, Kt.add.zero(x))))) : J.Gives(c, w, m, Nu.Sucs(_, F), t3)
      %sucs_three(Nat.mul(hn, mn), Nat.mul(hn, mn), Sd.Nat.only_if(o, mn), F) : J.Gives(c, w, m, _, t3)
      g3
# the second argument is n successors of vv: a literal when vv is zero
# A product by rows
# -----------------

# the base, on which the runs of a product by rows are: zero, or the product of the rest X of the first number
type MBase<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -X: Bk.Term, -W: Bk.Term> is Data:
  MBase{B: Bk.Term, g: J.Gives(c, w, m, B, r), rb: St.May<m, J.Runs(c, Nu.Rec(Nu.Mn(), Nu.Q2(), X, W), B)>}

# the job, with the product of the next row that r gives: 1 + i more successors of the second number, before yr
def mulc_next(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y0: U32, +rest: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +RS: List<&2, Sp.Call>,
  +he: J.Here<c, w, m, T0, t0, h, Te.arg.arg(q, z, q2, y0, rest), H, J.Con1(q, Z, J.Con1(q2, Y, RS))>, +body: U32, +fa: J.Fast<c, w, h, 5n, body, H>, +eH: {H == Bk.Term.Ref{Nu.Mn()} : Bk.Term}, +hm: Nu.Has<St.Ctx.ds(c), Nu.Mn(), K.Kt.mul()>, +ha: Nu.Has<St.Ctx.ds(c), Nu.An(), K.Kt.add()>,
  +ps: Sp.Args.Is(c, w, rest, RS), +k: U32, +p: Nat, +ek: {k == U.U(1n+p) : U32}, +fk: Kt.Yes(N.fits(31n, 1n+p)), +X: Bk.Term, +W: Bk.Term, +B: Bk.Term, +rb: St.May<m, J.Runs(c, Nu.Rec(Nu.Mn(), Nu.Q2(), X, W), B)>,
  +qz: St.May<m, J.Runs(c, Z, Nu.Sucs(1n+p, X))>, +qy: St.May<m, J.Runs(c, Y, W)>, +t: Nat, +A: Bk.Term, +qa: St.May<m, {A == Nu.Sucs(Nat.mul(1n+p, t), B) : Bk.Term}>, +i: Nat, +yr: U32, +Yr: Bk.Term, +pyr: St.Is(c, w, yr, Yr), +tyr: Sl.Tight(Yr),
  +qw2: St.May<m, J.Runs(c, W, Nu.Sucs(Nat.add(t, 1n+i), Yr))>, -r: S.St & U32, g: J.Gives(c, w, m, Nu.Sucs(Nat.mul(1n+p, 1n+i), A), r)
) -> J.Stepped<c, w, m, T0, E.Mulc.next(r, t0, h, Te.arg.arg(q, z, q2, y0, rest), body, k, yr)>:
  match g:
    case St.Ran{w2, +m2, +a2, +A2, e, +ok2, +la, pa2, _, ta2, qa2}:
      %Equal.sym(S.St & U32, r, (St.st(m2), a2), e) : J.Stepped<c, w, m, T0, E.Mulc.next(_, t0, h, Te.arg.arg(q, z, q2, y0, rest), body, k, yr)>
      J.Stepped{w2, m2, ok2, la, J.Jobs.mulc{t0, h, body, k, a2, yr, H, q, z, q2, y0, rest, Z, Y, X, W, B, A2, Yr, RS, {==}, J.here_later(c, w, m, w2, m2, T0, t0, h, Te.arg.arg(q, z, q2, y0, rest), H, J.Con1(q, Z, J.Con1(q2, Y, RS)), la, he),
        fast_later(c, w, m, w2, m2, la, h, 5n, body, H, fa), eH, hm, ha, Sp.args_later(c, w, m, w2, m2, la, True{}, rest, RS, ps), Sl.is_later(c, w, m, w2, m2, la, yr, Yr, pyr), tyr, pa2, ta2,
        p, ek, fk, Nat.add(t, 1n+i),
        Sconv_a.may_zip(m2, {A2 == Nu.Sucs(Nat.mul(1n+p, 1n+i), A) : Bk.Term}, {A == Nu.Sucs(Nat.mul(1n+p, t), B) : Bk.Term}, {A2 == Nu.Sucs(Nat.mul(1n+p, Nat.add(t, 1n+i)), B) : Bk.Term}, qa2, Sl.may_later(w, m, w2, m2, {A == Nu.Sucs(Nat.mul(1n+p, t), B) : Bk.Term}, la, qa), u => v => (+x = Nat.mul(1n+p, t); +y = Nat.mul(1n+p, 1n+i); %Equal.sym(Nat, Nat.mul(1n+p, Nat.add(t, 1n+i)), Nat.add(x, y), Lin.mul.sum(1n+p, t, 1n+i)) : {A2 == Nu.Sucs(_, B) : Bk.Term}; %Kt.add.comm(y, x) : {A2 == Nu.Sucs(_, B) : Bk.Term}; %Nu.sucs_add(y, x, B) : {A2 == _ : Bk.Term}; %v : {A2 == Nu.Sucs(y, _) : Bk.Term}; u)),
        Sl.may_later(w, m, w2, m2, J.Runs(c, Nu.Rec(Nu.Mn(), Nu.Q2(), X, W), B), la, rb), Sl.may_later(w, m, w2, m2, J.Runs(c, Z, Nu.Sucs(1n+p, X)), la, qz),
        Sl.may_later(w, m, w2, m2, J.Runs(c, Y, W), la, qy), Sl.may_later(w, m, w2, m2, J.Runs(c, W, Nu.Sucs(Nat.add(t, 1n+i), Yr)), la, qw2)}}

def mulc_view(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y0: U32, +rest: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +RS: List<&2, Sp.Call>,
  +he: J.Here<c, w, m, T0, t0, h, Te.arg.arg(q, z, q2, y0, rest), H, J.Con1(q, Z, J.Con1(q2, Y, RS))>, +body: U32, +fa: J.Fast<c, w, h, 5n, body, H>, +eH: {H == Bk.Term.Ref{Nu.Mn()} : Bk.Term}, +hm: Nu.Has<St.Ctx.ds(c), Nu.Mn(), K.Kt.mul()>, +ha: Nu.Has<St.Ctx.ds(c), Nu.An(), K.Kt.add()>,
  +ps: Sp.Args.Is(c, w, rest, RS), +k: U32, +p: Nat, +ek: {k == U.U(1n+p) : U32}, +fk: Kt.Yes(N.fits(31n, 1n+p)), +X: Bk.Term, +W: Bk.Term, +B: Bk.Term, +rb: St.May<m, J.Runs(c, Nu.Rec(Nu.Mn(), Nu.Q2(), X, W), B)>,
  +qz: St.May<m, J.Runs(c, Z, Nu.Sucs(1n+p, X))>, +qy: St.May<m, J.Runs(c, Y, W)>, +t: Nat, +a: U32, +A: Bk.Term, +pa: St.Is(c, w, a, A), +ta: Sl.Tight(A), +qa: St.May<m, {A == Nu.Sucs(Nat.mul(1n+p, t), B) : Bk.Term}>, +v: U32, +VV: Bk.Term, +qw1: St.May<m, J.Runs(c, W, Nu.Sucs(t, VV))>, rd: Rowd<c, w, m, v, VV>) ->
  J.Stepped<c, w, m, T0, E.Mulc.view(S.Row.view(St.st(m), v), t0, h, Te.arg.arg(q, z, q2, y0, rest), body, k, a)>:
  match rd:
    case Rowd{mr, +mi, +yr, cc, +Yr, ev, su}:
      +t1 = Te.arg.arg(q, z, q2, y0, rest)
      %Equal.sym(S.View, S.Row.view(St.st(m), v), St.View.st(m, mr, mi, yr, cc), ev) : J.Stepped<c, w, m, T0, E.Mulc.view(_, t0, h, t1, body, k, a)>
      {\{Above: +i => +ei => lk => _ => eV => py => ty => By.bool.of(E.Mulc.few(k, mi), few => J.Stepped<c, w, m, T0, E.Mulc.row(few, St.st(m), t0, h, t1, body, k, a, mi, yr)>, eb => (+f5 = Ne.five.N(c, w, m, ok); mulc_next(c, w, m, ok, hc, ba, T0, t0, h, q, z, q2, y0, rest, H, Z, Y, RS, he, body, fa, eH, hm, ha, ps, k, p, ek, fk, X, W, B, rb, qz, qy, t, A, qa, i, yr, Yr, py, ty, (%Nu.sucs_add(t, 1n+i, Yr) : St.May<m, J.Runs(c, W, _)>; (%eV : St.May<m, J.Runs(c, W, Nu.Sucs(t, _))>; qw1)), E.Prod.of(31n, E.Prod.fits(k, mi), (St.st(m), a), k, mi), prod_gives(31n, c, w, m, hc, f5, E.Prod.fits(k, mi), k, mi, 1n+p, 1n+i, ek, u_at(mi, 1n+i, ei), fk, N.fits.more(31n, 1n, 1n+p, fk), W.small(31n, 1n+i, 2147483648, {==}, fits_at(mi, 1n+i, ei), (%u_at(mi, 1n+i, ei) : Kt.Yes(U32.is_lt(_, 2147483648)); lk)), {==}, A, (St.st(m), a), J.gives(c, w, m, ok, hc, a, A, pa, ta)))), eb => none(c, w, m, ok, T0, t0, h, t1, H, J.Con1(q, Z, J.Con1(q2, Y, RS)), he, 5n, body, fa)); \{}} : @su2: Above<c, w, VV, mi, yr, Yr> -> J.Stepped<c, w, m, T0, E.Mulc.row(E.Mulc.few(k, mi), St.st(m), t0, h, t1, body, k, a, mi, yr)>}(su)

# the weak head of the rest is there
def after_mulc(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y0: U32, +rest: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +RS: List<&2, Sp.Call>,
  +he: J.Here<c, w, m, T0, t0, h, Te.arg.arg(q, z, q2, y0, rest), H, J.Con1(q, Z, J.Con1(q2, Y, RS))>, +body: U32, +fa: J.Fast<c, w, h, 5n, body, H>, +eH: {H == Bk.Term.Ref{Nu.Mn()} : Bk.Term}, +hm: Nu.Has<St.Ctx.ds(c), Nu.Mn(), K.Kt.mul()>, +ha: Nu.Has<St.Ctx.ds(c), Nu.An(), K.Kt.add()>,
  +ps: Sp.Args.Is(c, w, rest, RS), +k: U32, +p: Nat, +ek: {k == U.U(1n+p) : U32}, +fk: Kt.Yes(N.fits(31n, 1n+p)), +X: Bk.Term, +W: Bk.Term, +B: Bk.Term, +rb: St.May<m, J.Runs(c, Nu.Rec(Nu.Mn(), Nu.Q2(), X, W), B)>,
  +qz: St.May<m, J.Runs(c, Z, Nu.Sucs(1n+p, X))>, +qy: St.May<m, J.Runs(c, Y, W)>, +t: Nat, +a: U32, +A: Bk.Term, +pa: St.Is(c, w, a, A), +ta: Sl.Tight(A), +qa: St.May<m, {A == Nu.Sucs(Nat.mul(1n+p, t), B) : Bk.Term}>, +y: U32, +YR: Bk.Term, +qw: St.May<m, J.Runs(c, W, Nu.Sucs(t, YR))>, -r0: S.St & U32, g: J.Got(c, w, m, YR, r0)) ->
  J.Stepped<c, w, m, T0, E.After.mulc(r0, t0, h, Te.arg.arg(q, z, q2, y0, rest), body, k, a)>:
  match g:
    case St.Ran{+w2, +m2, +v, +VV, e, +ok, +la, +pv, _, +tv, +qv}:
      -t5 = Nu.Sucs(t, YR)
      +t4 = Nu.Sucs(Nat.mul(1n+p, t), B)
      +t3 = Nu.Rec(Nu.Mn(), Nu.Q2(), X, W)
      +t2 = J.Con1(q, Z, J.Con1(q2, Y, RS))
      +t1 = Te.arg.arg(q, z, q2, y0, rest)
      %Equal.sym(S.St & U32, r0, (St.st(m2), v), e) : J.Stepped<c, w, m, T0, E.After.mulc(_, t0, h, t1, body, k, a)>
      J.stepped_later(c, w, m, w2, m2, T0, E.After.mulc((St.st(m2), v), t0, h, t1, body, k, a), la,
        {\{True: _ => e02 => e22 => (+eZ: {VV == Nu.Zero() : Bk.Term} = Sl.is_one(c, w2, m2, ok, v, VV, Nu.Zero(), pv, (%Equal.sym(U32, v, S.ZERO(), Q.eq.of(v, S.ZERO(), e02)) : St.Is(c, w2, _, Nu.Zero()); zero_is(c, w2, m2, ok, ba))); T.at_made(c, w2, m2, T0, t0, rest, RS, A, (St.st(m2), a), whole_is(c, w2, m2, T0, t0, h, t1, H, t2, J.here_later(c, w, m, w2, m2, T0, t0, h, t1, H, t2, la, he)), Sp.args_later(c, w, m, w2, m2, la, True{}, rest, RS, ps), {\{St.May.dead: w3194 => St.May.dead{w3194}; \{St.May.yes: rw => (+O = Nu.Sucs(Nat.mul(1n+p, t), t3); J.may_run(c, m2, T0, Sp.Calls(RS, O), Sp.Calls(RS, A), on_both(c, m2, T0, q, q2, Bk.Term.Ref{Nu.Mn()}, Z, Nu.Sucs(1n+p, X), Y, W, RS, O, (%eH : St.May<m2, J.Runs(c, T0, Sp.Calls(t2, _))>; whole_run(c, w2, m2, T0, t0, h, t1, H, t2, J.here_later(c, w, m, w2, m2, T0, t0, h, t1, H, t2, la, he))), Sl.may_later(w, m, w2, m2, J.Runs(c, Z, Nu.Sucs(1n+p, X)), la, qz), Sl.may_later(w, m, w2, m2, J.Runs(c, Y, W), la, qy), Nu.mul_chain(St.Ctx.ds(c), p, ha, hm, Mg.Quan.of(q), Mg.Quan.of(q2), X, W, t, rw)), Sconv_a.may_zip(m2, J.Runs(c, t3, B), {A == t4 : Bk.Term}, J.Runs(c, Sp.Calls(RS, O), Sp.Calls(RS, A)), Sl.may_later(w, m, w2, m2, J.Runs(c, t3, B), la, rb), Sl.may_later(w, m, w2, m2, {A == t4 : Bk.Term}, la, qa), u2 => v2 => (%Equal.sym(Bk.Term, A, t4, v2) : J.Runs(c, Sp.Calls(RS, O), Sp.Calls(RS, _)); J.run_calls(St.Ctx.ds(c), RS, O, t4, Nu.sucs_run(St.Ctx.ds(c), Nat.mul(1n+p, t), t3, B, u2)))))); \{}}} : @+qw02: St.May<m2, J.Runs(c, W, Dv.Num(t))> -> St.May<m2, J.Runs(c, T0, Sp.Calls(RS, A))>}((%eZ : St.May<m2, J.Runs(c, W, Nu.Sucs(t, _))>; J.may_run(c, m2, W, t5, Nu.Sucs(t, VV), Sl.may_later(w, m, w2, m2, J.Runs(c, W, t5), la, qw), Ssubst_.may_one(m2, J.Runs(c, YR, VV), J.Runs(c, t5, Nu.Sucs(t, VV)), u => Nu.sucs_run(St.Ctx.ds(c), t, YR, VV, u), qv)))), J.gives(c, w2, m2, ok, hc, a, A, Sl.is_later(c, w, m, w2, m2, la, a, A, pa), ta))); \{False: \{True: e02 => e22 => mulc_view(c, w2, m2, ok, hc, ba, T0, t0, h, q, z, q2, y0, rest, H, Z, Y, RS, J.here_later(c, w, m, w2, m2, T0, t0, h, t1, H, t2, la, he), body, fast_later(c, w, m, w2, m2, la, h, 5n, body, H, fa), eH, hm, ha, Sp.args_later(c, w, m, w2, m2, la, True{}, rest, RS, ps), k, p, ek, fk, X, W, B, Sl.may_later(w, m, w2, m2, J.Runs(c, t3, B), la, rb), Sl.may_later(w, m, w2, m2, J.Runs(c, Z, Nu.Sucs(1n+p, X)), la, qz), Sl.may_later(w, m, w2, m2, J.Runs(c, Y, W), la, qy), t, a, A, Sl.is_later(c, w, m, w2, m2, la, a, A, pa), ta, Sl.may_later(w, m, w2, m2, {A == t4 : Bk.Term}, la, qa), v, VV, J.may_run(c, m2, W, t5, Nu.Sucs(t, VV), Sl.may_later(w, m, w2, m2, J.Runs(c, W, t5), la, qw), Ssubst_.may_one(m2, J.Runs(c, YR, VV), J.Runs(c, t5, Nu.Sucs(t, VV)), u => Nu.sucs_run(St.Ctx.ds(c), t, YR, VV, u), qv)), rowd(c, w2, m2, ok, v, VV, pv, tv, e22)); \{False: e02 => e22 => none(c, w2, m2, ok, T0, t0, h, t1, H, t2, J.here_later(c, w, m, w2, m2, T0, t0, h, t1, H, t2, la, he), 5n, body, fast_later(c, w, m, w2, m2, la, h, 5n, body, H, fa)); \{}}}; \{}}} : @b02: Bool -> @b12: Bool -> @e02: {U32.is_eq(v, S.ZERO()) == b02 : Bool} -> @e22: {S.Ref.is(v, S.K.SUC()) == b12 : Bool} -> J.Stepped<c, w2, m2, T0, E.Mulc.of(Bool.pick(Nat, b02, 0n, Bool.pick(Nat, b12, 1n, 2n)), St.st(m2), v, t0, h, t1, body, k, a)>}(U32.is_eq(v, S.ZERO()), S.Ref.is(v, S.K.SUC()), {==}, {==}))

# the base and the first row
def mulc_start(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y0: U32, +rest: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +RS: List<&2, Sp.Call>,
  +he: J.Here<c, w, m, T0, t0, h, Te.arg.arg(q, z, q2, y0, rest), H, J.Con1(q, Z, J.Con1(q2, Y, RS))>, +body: U32, +fa: J.Fast<c, w, h, 5n, body, H>, +eH: {H == Bk.Term.Ref{Nu.Mn()} : Bk.Term}, +hm: Nu.Has<St.Ctx.ds(c), Nu.Mn(), K.Kt.mul()>, +ha: Nu.Has<St.Ctx.ds(c), Nu.An(), K.Kt.add()>,
  +ps: Sp.Args.Is(c, w, rest, RS), +k: U32, +p: Nat, +ek: {k == U.U(1n+p) : U32}, +fk: Kt.Yes(N.fits(31n, 1n+p)), +X: Bk.Term, +W: Bk.Term, 
  +qz: St.May<m, J.Runs(c, Z, Nu.Sucs(1n+p, X))>, +qy: St.May<m, J.Runs(c, Y, W)>, +mi: U32, +j: Nat, +emi: {mi == U.U(1n+j) : U32}, +fmi: Kt.Yes(N.fits(32n, 1n+j)), +lmi: Kt.Yes.of4(mi),
  +vv: U32, +V: Bk.Term, +pv: St.Is(c, w, vv, V), +tv: Sl.Tight(V), +eV: {W == Nu.Sucs(1n+j, V) : Bk.Term}, -r: S.St & U32, mb: MBase<c, w, m, r, X, W>
) -> J.Stepped<c, w, m, T0, E.Mulc.next(E.Prod.of(31n, E.Prod.fits(k, mi), r, k, mi), t0, h, Te.arg.arg(q, z, q2, y0, rest), body, k, vv)>:
  match mb:
    case MBase{+B, g, +rb}:
      +f5 = Ne.five.N(c, w, m, ok)
      mulc_next(c, w, m, ok, hc, ba, T0, t0, h, q, z, q2, y0, rest, H, Z, Y, RS, he, body, fa, eH, hm, ha, ps, k, p, ek, fk, X, W, B, rb, qz, qy, 0n, B, St.May.yes{(%Equal.sym(Nat, Nat.mul(1n+p, 0n), 0n, Lin.mul.zero(1n+p)) : {B == Nu.Sucs(_, B) : Bk.Term}; {==})}, j, vv, V, pv, tv,
        St.May.yes{(%Equal.sym(Bk.Term, W, Nu.Sucs(1n+j, V), eV) : J.Runs(c, _, Nu.Sucs(1n+j, V)); Rn.same(St.Ctx.ds(c), Nu.Sucs(1n+j, V)))}, E.Prod.of(31n, E.Prod.fits(k, mi), r, k, mi),
        prod_gives(31n, c, w, m, hc, f5, E.Prod.fits(k, mi), k, mi, 1n+p, 1n+j, ek, emi, fk, N.fits.more(31n, 1n, 1n+p, fk),
          W.small(31n, 1n+j, 2147483648, {==}, fmi, (%emi : Kt.Yes(U32.is_lt(_, 2147483648)); lmi)), {==}, B, r, g))

def mul_lit(
  -c: St.Ctx, -w: Mg.Rows, b0: Bool, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y: U32, +rest: E.Args, +Z: Bk.Term, +Y: Bk.Term, +RS: List<&2, Sp.Call>,
  +he: J.Here<c, w, m, T0, t0, h, Te.arg.arg(q, z, q2, y, rest), Bk.Term.Ref{Nu.Mn()}, J.Con1(q, Z, J.Con1(q2, Y, RS))>, +f: Nat, +body: U32, +fa: J.Fast<c, w, h, f, body, Bk.Term.Ref{Nu.Mn()}>, +ps: Sp.Args.Is(c, w, rest, RS),
  +hm: Nu.Has<St.Ctx.ds(c), Nu.Mn(), K.Kt.mul()>, +ha: Nu.Has<St.Ctx.ds(c), Nu.An(), K.Kt.add()>,
  +k: U32, +rr: U32, +R: Bk.Term, +p: Nat, +ek: {k == U.U(1n+p) : U32}, +fk: Kt.Yes(N.fits(32n, 1n+p)), +lk: Kt.Yes.of4(k), +pr: St.Is(c, w, rr, R), +tr: Sl.Tight(R), +qz: St.May<m, J.Runs(c, Z, Nu.Sucs(1n+p, R))>,
  +v: U32, +VV: Bk.Term, +pvv: St.Is(c, w, v, VV), +tvv: Sl.Tight(VV), +qy: St.May<m, J.Runs(c, Y, VV)>,
  +n: U32, +vv: U32, +V: Bk.Term, +j: Nat, +en: {n == U.U(1n+j) : U32}, +fn: Kt.Yes(N.fits(32n, 1n+j)), +ln: Kt.Yes.of4(n), +eV: {VV == Nu.Sucs(1n+j, V) : Bk.Term}, +pv: St.Is(c, w, vv, V), +tv: Sl.Tight(V),
  +ef: {f == 5n : Nat}, +e0: {U32.is_eq(vv, S.ZERO()) == b0 : Bool}
) -> J.Stepped<c, w, m, T0, E.Fast.mul.lit(b0, St.st(m), t0, h, q, z, q2, y, rest, body, k, rr, n, v, vv)>:
  match b0:
    case False{}:
      +t1: Bk.Term = Bk.Term.Ref{Nu.Mn()}
      By.bool.of(E.Mulc.few(k, n), few => J.Stepped<c, w, m, T0, E.Fast.mul.rows(few, St.st(m), t0, h, q, z, q2, y, rest, body, k, rr, n, v, vv)>, eb3 => (+fk31 = W.small(31n, 1n+p, 2147483648, {==}, fk, (%ek : Kt.Yes(U32.is_lt(_, 2147483648)); lk)); +ph2 = head_is(c, w, m, T0, t0, h, Te.arg.arg(q, z, q2, y, rest), t1, J.Con1(q, Z, J.Con1(q2, Y, RS)), he); mulc_start(c, w, m, ok, hc, ba, T0, t0, h, q, z, q2, y, rest, t1, Z, Y, RS, he, body, (%ef : J.Fast<c, w, h, _, body, t1>; fa), {==}, hm, ha, ps, k, p, ek, fk31, R, VV, qz, qy, n, j, en, fn, ln, vv, V, pv, tv, eV, E.Mulc.base(U32.is_eq(rr, S.ZERO()), St.st(m), h, rr, v), By.bool.of(U32.is_eq(rr, S.ZERO()), b3 => MBase<c, w, m, E.Mulc.base(b3, St.st(m), h, rr, v), R, VV>, eb22 => (+eR: {R == Nu.Zero() : Bk.Term} = Sl.is_one(c, w, m, ok, rr, R, Nu.Zero(), pr, (%Equal.sym(U32, rr, S.ZERO(), Q.eq.of(rr, S.ZERO(), eb22)) : St.Is(c, w, _, Nu.Zero()); zero_is(c, w, m, ok, ba))); MBase{Nu.Zero(), J.gives(c, w, m, ok, hc, S.ZERO(), Nu.Zero(), zero_is(c, w, m, ok, ba), {==}), St.May.yes{(%Equal.sym(Bk.Term, R, Nu.Zero(), eR) : J.Runs(c, Nu.Rec(Nu.Mn(), Nu.Q2(), _, VV), Nu.Zero()); Nu.mul_zero(St.Ctx.ds(c), hm, Nu.Q1(), Nu.Q2(), VV))}}), eb22 => MBase{Nu.On(Nu.Q1(), Mg.Quan.of(2), t1, R, VV), gives_app(c, w, m, hc, 2, v, Bk.Term.App{Nu.Q1(), t1, R}, VV, S.Mk.app(St.st(m), 1, h, rr), {==}, pvv, tvv, gives_app(c, w, m, hc, 1, rr, t1, R, (St.st(m), h), {==}, pr, tr, J.gives(c, w, m, ok, hc, h, t1, ph2, {==}))), St.May.yes{Rn.same(St.Ctx.ds(c), Nu.Rec(Nu.Mn(), Nu.Q2(), R, VV))}}))), eb3 => none(c, w, m, ok, T0, t0, h, Te.arg.arg(q, z, q2, y, rest), t1, J.Con1(q, Z, J.Con1(q2, Y, RS)), he, 5n, body, (%ef : J.Fast<c, w, h, _, body, t1>; fa)))
    case True{}:
      +t13 = Nu.Sucs(1n+p, R)
      +t12 = E.Prod.fits(k, n)
      -t10 = S.Mk.app(St.st(m), 1, h, rr)
      +t5 = Te.arg.arg(q, z, q2, y, rest)
      +t4 = J.Con1(q, Z, J.Con1(q2, Y, RS))
      +t3 = Nu.Sucs(1n+j, Nu.Zero())
      +t7 = Nu.Rec(Nu.Mn(), Nu.Q2(), R, t3)
      +t2: Bk.Term = Bk.Term.Ref{Nu.Mn()}
      +t11 = Nu.On(Nu.Q1(), Mg.Quan.of(2), t2, Nu.Zero(), VV)
      +t6 = Nu.On(Nu.Q1(), Mg.Quan.of(2), t2, R, VV)
      +ez: {V == Nu.Zero() : Bk.Term} = Sl.is_one(c, w, m, ok, vv, V, Nu.Zero(), pv, (%Equal.sym(U32, vv, S.ZERO(), Q.eq.of(vv, S.ZERO(), e0)) : St.Is(c, w, _, Nu.Zero()); zero_is(c, w, m, ok, ba)))
      By.bool.of(E.Fast.fits(k, n), b => J.Stepped<c, w, m, T0, E.Fast.mul(b, St.st(m), t0, h, q, z, q2, y, rest, body, k, rr, n, v)>, +eb => (+eZ: {VV == t3 : Bk.Term} = (%ez : {VV == Nu.Sucs(1n+j, _) : Bk.Term}; eV); +nn = Nat.mul(1n+p, 1n+j); +t9 = Nu.Sucs(nn, Nu.Zero()); +em = mul_at(k, n, 1n+p, 1n+j, ek, en, fk); +f30 = W.mul_fits(1n+p, 1n+j, fk, fn, (%ek : Kt.Yes(E.Fast.fits(_, U.U(1n+j))); (%en : Kt.Yes(E.Fast.fits(k, _)); eb))); +ee: {U32.to_nat(U32.mul(k, n)) == nn : Nat} = (%Equal.sym(U32, U32.mul(k, n), U.U(nn), em) : {U32.to_nat(_) == nn : Nat}; To.nat_u(nn, N.fits.more(30n, 2n, nn, f30))); +ll: Kt.Yes(U32.is_lt(U32.mul(k, n), 2147483648)) = (%Equal.sym(U32, U32.mul(k, n), U.U(nn), em) : Kt.Yes(U32.is_lt(_, 2147483648)); W.small_lt(31n, nn, 2147483648, {==}, {==}, N.fits.more(30n, 1n, nn, f30))); By.bool.of(U32.is_eq(rr, S.ZERO()), b2 => J.Stepped<c, w, m, T0, E.Fast.mul.of(b2, St.st(m), t0, h, U32.mul(k, n), rr, v, rest)>, eb2 => (+e02: {R == Nu.Zero() : Bk.Term} = Sl.is_one(c, w, m, ok, rr, R, Nu.Zero(), pr, (%Equal.sym(U32, rr, S.ZERO(), Q.eq.of(rr, S.ZERO(), eb2)) : St.Is(c, w, _, Nu.Zero()); zero_is(c, w, m, ok, ba))); +f2 = Ne.five.N(c, w, m, ok); +A = Nu.Sucs(nn, t6); sum_of(c, w, m, hc, f2, T0, t0, U32.mul(k, n), nn, ee, ll, rest, RS, whole_is(c, w, m, T0, t0, h, t5, t2, t4, he), ps, Nu.Zero(), Ssubst_.may_one(m, J.Runs(c, T0, Sp.Calls(RS, A)), J.Runs(c, T0, Sp.Calls(RS, t9)), u => Rn.trans(St.Ctx.ds(c), T0, Sp.Calls(RS, A), Sp.Calls(RS, t9), u, J.run_calls(St.Ctx.ds(c), RS, A, t9, (%Equal.sym(Bk.Term, R, Nu.Zero(), e02) : Rn.Run(St.Ctx.ds(c), Nu.Sucs(nn, Nu.On(Nu.Q1(), Mg.Quan.of(2), t2, _, VV)), t9); Nu.sucs_run(St.Ctx.ds(c), nn, t11, Nu.Zero(), Nu.mul_zero(St.Ctx.ds(c), hm, Nu.Q1(), Mg.Quan.of(2), VV))))), (%Equal.sym(Bk.Term, VV, t3, eZ) : St.May<m, J.Runs(c, T0, Sp.Calls(RS, Nu.Sucs(nn, Nu.On(Nu.Q1(), Mg.Quan.of(2), t2, R, _))))>; on_both(c, m, T0, q, q2, t2, Z, t13, Y, t3, RS, Nu.Sucs(nn, t7), whole_run(c, w, m, T0, t0, h, t5, t2, t4, he), qz, (%eZ : St.May<m, J.Runs(c, Y, _)>; qy), Nu.mul(St.Ctx.ds(c), p, ha, hm, Mg.Quan.of(q), Mg.Quan.of(q2), R, 1n+j)))), (St.st(m), S.ZERO()), J.gives(c, w, m, ok, hc, S.ZERO(), Nu.Zero(), zero_is(c, w, m, ok, ba), {==}))), eb2 => sum(c, w, m, ok, hc, T0, t0, h, t2, head_is(c, w, m, T0, t0, h, t5, t2, t4, he), {==}, U32.mul(k, n), nn, ee, ll, rr, R, pr, tr, 2, {==}, v, VV, pvv, tvv, rest, RS, whole_is(c, w, m, T0, t0, h, t5, t2, t4, he), ps, (%Equal.sym(Bk.Term, VV, t3, eZ) : St.May<m, J.Runs(c, T0, Sp.Calls(RS, Nu.Sucs(nn, Nu.On(Nu.Q1(), Mg.Quan.of(2), t2, R, _))))>; on_both(c, m, T0, q, q2, t2, Z, t13, Y, t3, RS, Nu.Sucs(nn, t7), whole_run(c, w, m, T0, t0, h, t5, t2, t4, he), qz, (%eZ : St.May<m, J.Runs(c, Y, _)>; qy), Nu.mul(St.Ctx.ds(c), p, ha, hm, Mg.Quan.of(q), Mg.Quan.of(q2), R, 1n+j)))))), eb => (+eZ: {VV == t3 : Bk.Term} = (%ez : {VV == Nu.Sucs(1n+j, _) : Bk.Term}; eV); By.bool.of(E.Mulc.few(k, n), sm => J.Stepped<c, w, m, T0, E.Fast.mul.big(sm, St.st(m), t0, h, q, z, q2, y, rest, body, k, rr, n, v)>, es => (+hk = W.small(31n, 1n+p, 2147483648, {==}, fk, (%ek : Kt.Yes(U32.is_lt(_, 2147483648)); lk)); +hn = W.small(31n, 1n+j, 2147483648, {==}, fn, (%en : Kt.Yes(U32.is_lt(_, 2147483648)); ln)); By.bool.of(U32.is_eq(rr, S.ZERO()), zb => J.Stepped<c, w, m, T0, E.Fast.mul.runs(zb, St.st(m), t0, h, k, rr, n, v, rest)>, +ez2 => (+f22 = Ne.five.N(c, w, m, ok); +nn2 = Nat.mul(1n+p, 1n+j); +t8 = Nu.Sucs(nn2, Nu.Zero()); +xs = {t5 : E.Args}; +XS = t4; +A = Nu.Sucs(nn2, t6); +qa : St.May<m, J.Runs(c, T0, Sp.Calls(RS, A))> = (%Equal.sym(Bk.Term, VV, t3, eZ) : St.May<m, J.Runs(c, T0, Sp.Calls(RS, Nu.Sucs(nn2, Nu.On(Nu.Q1(), Mg.Quan.of(2), t2, R, _))))>; on_both(c, m, T0, q, q2, t2, Z, t13, Y, t3, RS, Nu.Sucs(nn2, t7), whole_run(c, w, m, T0, t0, h, xs, t2, XS, he), qz, (%eZ : St.May<m, J.Runs(c, Y, _)>; qy), Nu.mul(St.Ctx.ds(c), p, ha, hm, Mg.Quan.of(q), Mg.Quan.of(q2), R, 1n+j))); +e03: {R == Nu.Zero() : Bk.Term} = Sl.is_one(c, w, m, ok, rr, R, Nu.Zero(), pr, (%Equal.sym(U32, rr, S.ZERO(), Q.eq.of(rr, S.ZERO(), ez2)) : St.Is(c, w, _, Nu.Zero()); zero_is(c, w, m, ok, ba))); T.at_made(c, w, m, T0, t0, rest, RS, t8, E.Prod.of(31n, t12, (St.st(m), S.ZERO()), k, n), whole_is(c, w, m, T0, t0, h, xs, t2, XS, he), ps, Ssubst_.may_one(m, J.Runs(c, T0, Sp.Calls(RS, A)), J.Runs(c, T0, Sp.Calls(RS, t8)), u2 => Rn.trans(St.Ctx.ds(c), T0, Sp.Calls(RS, A), Sp.Calls(RS, t8), u2, J.run_calls(St.Ctx.ds(c), RS, A, t8, (%Equal.sym(Bk.Term, R, Nu.Zero(), e03) : Rn.Run(St.Ctx.ds(c), Nu.Sucs(nn2, Nu.On(Nu.Q1(), Mg.Quan.of(2), t2, _, VV)), t8); Nu.sucs_run(St.Ctx.ds(c), nn2, t11, Nu.Zero(), Nu.mul_zero(St.Ctx.ds(c), hm, Nu.Q1(), Mg.Quan.of(2), VV))))), qa), prod_gives(31n, c, w, m, hc, f22, t12, k, n, 1n+p, 1n+j, ek, en, hk, fk, hn, {==}, Nu.Zero(), (St.st(m), S.ZERO()), J.gives(c, w, m, ok, hc, S.ZERO(), Nu.Zero(), zero_is(c, w, m, ok, ba), {==})))), ez2 => (+f22 = Ne.five.N(c, w, m, ok); +nn2 = Nat.mul(1n+p, 1n+j); +xs = {t5 : E.Args}; +XS = t4; +A = Nu.Sucs(nn2, t6); +qa : St.May<m, J.Runs(c, T0, Sp.Calls(RS, A))> = (%Equal.sym(Bk.Term, VV, t3, eZ) : St.May<m, J.Runs(c, T0, Sp.Calls(RS, Nu.Sucs(nn2, Nu.On(Nu.Q1(), Mg.Quan.of(2), t2, R, _))))>; on_both(c, m, T0, q, q2, t2, Z, t13, Y, t3, RS, Nu.Sucs(nn2, t7), whole_run(c, w, m, T0, t0, h, xs, t2, XS, he), qz, (%eZ : St.May<m, J.Runs(c, Y, _)>; qy), Nu.mul(St.Ctx.ds(c), p, ha, hm, Mg.Quan.of(q), Mg.Quan.of(q2), R, 1n+j))); +ph = head_is(c, w, m, T0, t0, h, xs, t2, XS, he); +F = t6; T.at_made(c, w, m, T0, t0, rest, RS, Nu.Sucs(nn2, F), E.Prod.of(31n, t12, E.Fast.call2(t10, 2, v), k, n), whole_is(c, w, m, T0, t0, h, xs, t2, XS, he), ps, qa, prod_gives(31n, c, w, m, hc, f22, t12, k, n, 1n+p, 1n+j, ek, en, hk, fk, hn, {==}, F, E.Fast.call2(t10, 2, v), gives_app(c, w, m, hc, 2, v, Bk.Term.App{Nu.Q1(), t2, R}, VV, t10, {==}, pvv, tvv, gives_app(c, w, m, hc, 1, rr, t2, R, (St.st(m), h), {==}, pr, tr, J.gives(c, w, m, ok, hc, h, t2, ph, {==})))))))), es => none(c, w, m, ok, T0, t0, h, t5, t2, t4, he, f, body, fa))))

# Nat.divmod on two literals
# --------------------------

type DLabs<-N: Mg.Names> is Data:
  DLabs{
    e4: {Mg.Names.get(N, 4) == Nu.Un() : Mg.Name}, h4: Kt.Yes(Mg.Names.has(N, 4)), e23: {Mg.Names.get(N, 23) == Dv.Tn() : Mg.Name}, h23: Kt.Yes(Mg.Names.has(N, 23)),
    e24: {Mg.Names.get(N, 24) == Dv.Gn() : Mg.Name}, h24: Kt.Yes(Mg.Names.has(N, 24))}

def dlabs(-N: Mg.Names, no: St.NamesOk<N>) -> DLabs<N>:
  match no:
    case St.NamesOk{k0, more, eq, _, _}:
      %Equal.sym(Mg.Names, N, Con{k0, K.append.of2(more)}, eq) : DLabs<_>
      DLabs{{==}, {==}, {==}, {==}, {==}, {==}}

# (.Tuple, X)
def dm_end(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), l: DLabs<St.Ctx.N(c)>, +X: Bk.Term, -r: S.St & U32, g: J.Gives(c, w, m, X, r)) -> J.Gives(c, w, m, K.Kt.pair(Bk.Term.Lab{Dv.Tn()}, X), E.Dm.end(r)):
  match l g:
    case DLabs{_, _, e23, h23, _, _} St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, _, tt, qt}:
      +t1: Bk.Term = Bk.Term.Lab{Dv.Tn()}
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, K.Kt.pair(t1, X), E.Dm.end(_))
      J.ran_later(c, w, m, w2, m2, S.Mk.tup(St.st(m2), 1, S.Lab.tuple(), t), Y => Sl.Tight(Y), Y => {Y == K.Kt.pair(t1, X) : Bk.Term}, la,
        Pr.pair(c, w2, m2, ok, hc, S.Lab.tuple(), t, t1, T, t1, X, Pr.lab_is(c, w2, 23, Dv.Tn(), e23, h23, {==}), pt, {==}, tt, Pr.yes(m2, t1), qt))

# (A, B) after the label, where t is B
def dm_a(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +l: DLabs<St.Ctx.N(c)>, +A: Bk.Term, +t: U32, +T: Bk.Term, +B: Bk.Term, +pt: St.Is(c, w, t, T), tt: Sl.Tight(T), +qb: St.May<m, {T == B : Bk.Term}>, -r: S.St & U32, g: J.Gives(c, w, m, A, r)) ->
  J.Gives(c, w, m, K.Kt.pair(Bk.Term.Lab{Dv.Tn()}, K.Kt.pair(A, B)), E.Dm.a(r, t)):
  match g:
    case St.Ran{w2, +m2, +x, +X, e, +ok, +la, px, _, tx, qx}:
      -t1 = K.Kt.pair(Bk.Term.Lab{Dv.Tn()}, K.Kt.pair(A, B))
      %Equal.sym(S.St & U32, r, (St.st(m2), x), e) : J.Gives(c, w, m, t1, E.Dm.a(_, t))
      J.ran_later(c, w, m, w2, m2, E.Dm.end(S.Mk.tup(St.st(m2), 1, x, t)), Y => Sl.Tight(Y), Y => {Y == t1 : Bk.Term}, la,
        dm_end(c, w2, m2, hc, l, K.Kt.pair(A, B), S.Mk.tup(St.st(m2), 1, x, t),
          Pr.pair(c, w2, m2, ok, hc, x, t, X, T, A, B, px, Sl.is_later(c, w, m, w2, m2, la, t, T, pt), tx, tt, qx, Sl.may_later(w, m, w2, m2, {T == B : Bk.Term}, la, qb))))

# the quotient a, before what r gives
def dm_q(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +l: DLabs<St.Ctx.N(c)>, +a: U32, +A: Bk.Term, +pa: St.Is(c, w, a, A), +ta: Sl.Tight(A), +QA: Bk.Term, +qa: St.May<m, {A == QA : Bk.Term}>,
  +B: Bk.Term, -r: S.St & U32, g: J.Gives(c, w, m, B, r)) -> J.Gives(c, w, m, K.Kt.pair(Bk.Term.Lab{Dv.Tn()}, K.Kt.pair(QA, B)), E.Dm.q(r, a)):
  match g:
    case St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, _, tt, qt}:
      -t1 = K.Kt.pair(Bk.Term.Lab{Dv.Tn()}, K.Kt.pair(QA, B))
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, t1, E.Dm.q(_, a))
      J.ran_later(c, w, m, w2, m2, E.Dm.a((St.st(m2), a), t), Y => Sl.Tight(Y), Y => {Y == t1 : Bk.Term}, la,
        dm_a(c, w2, m2, hc, l, QA, t, T, B, pt, tt, qt, (St.st(m2), a),
          St.Ran{w2, m2, a, A, {==}, ok, Sl.later_refl(w2, m2), Sl.is_later(c, w, m, w2, m2, la, a, A, pa), J.older(c, a, hc), ta, Sl.may_later(w, m, w2, m2, {A == QA : Bk.Term}, la, qa)}))

# (B, ()), and the quotient a before it
def dm_r(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +l: DLabs<St.Ctx.N(c)>, +a: U32, +A: Bk.Term, +pa: St.Is(c, w, a, A), +ta: Sl.Tight(A), +QA: Bk.Term, +qa: St.May<m, {A == QA : Bk.Term}>,
  +B: Bk.Term, -r: S.St & U32, g: J.Gives(c, w, m, B, r)) -> J.Gives(c, w, m, Dv.Res(QA, B), E.Dm.r(r, a)):
  match l g:
    case DLabs{+e4, +h4, +e23, +h23, +e24, +h24} St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, _, tt, qt}:
      +U = {Bk.Term.Lab{Nu.Un()} : Bk.Term}
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, Dv.Res(QA, B), E.Dm.r(_, a))
      J.ran_later(c, w, m, w2, m2, E.Dm.q(S.Mk.tup(St.st(m2), 1, t, S.Lab.unit()), a), Y => Sl.Tight(Y), Y => {Y == Dv.Res(QA, B) : Bk.Term}, la,
        dm_q(c, w2, m2, hc, l, a, A, Sl.is_later(c, w, m, w2, m2, la, a, A, pa), ta, QA, Sl.may_later(w, m, w2, m2, {A == QA : Bk.Term}, la, qa), K.Kt.pair(B, U), S.Mk.tup(St.st(m2), 1, t, S.Lab.unit()),
          Pr.pair(c, w2, m2, ok, hc, t, S.Lab.unit(), T, U, B, U, pt, Pr.lab_is(c, w2, 4, Nu.Un(), e4, h4, {==}), tt, {==}, qt, Pr.yes(m2, U))))

# the job, with the new quotient that r gives
def dmc_next(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y: U32, +rest: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +RS: List<&2, Sp.Call>,
  +he: J.Here<c, w, m, T0, t0, h, Te.arg.arg(q, z, q2, y, rest), H, J.Con1(q, Z, J.Con1(q2, Y, RS))>, +body: U32, +fa: J.Fast<c, w, h, 8n, body, H>, +eH: {H == Bk.Term.Ref{Dv.Vn()} : Bk.Term}, +hv: Nu.Has<St.Ctx.ds(c), Dv.Vn(), K.Kt.divmod()>,
  +e1: St.Dep<St.Ctx.N(c), St.Ctx.ds(c), Mg.Names.go(K.Kt.names(), 23n), K.Kt.divgo()>, +ps: Sp.Args.Is(c, w, rest, RS),
  +mm: U32, +dj: Nat, +em: {mm == U.U(1n+dj) : U32}, +fm: Kt.Yes(N.fits(31n, 1n+dj)), +ry: St.May<m, J.Runs(c, Y, Dv.Num(1n+dj))>, +rr2: U32, +yr: U32, +Yr: Bk.Term, +py: St.Is(c, w, yr, Yr), +ty: Sl.Tight(Yr), +n2: Nat, +rn2: Nat, +er2: {rr2 == U.U(rn2) : U32}, +lr2: Kt.Yes(Nat.is_le(rn2, dj)),
  +dq: Nat, +qn: Nat, +eq2: {n2 == Nat.add(Nat.mul(Nat.add(dq, qn), 1n+dj), rn2) : Nat}, +rz2: St.May<m, J.Runs(c, Z, Nu.Sucs(n2, Yr))>, +A: Bk.Term, +qa: St.May<m, {A == Dv.Num(qn) : Bk.Term}>,
  -r: S.St & U32, g: J.Gives(c, w, m, Nu.Sucs(dq, A), r)
) -> J.Stepped<c, w, m, T0, E.Dmc.next(r, t0, h, Te.arg.arg(q, z, q2, y, rest), body, mm, rr2, yr)>:
  match g:
    case St.Ran{w2, +m2, +a2, +A2, e, +ok2, +la, pa2, _, ta2, qa2}:
      %Equal.sym(S.St & U32, r, (St.st(m2), a2), e) : J.Stepped<c, w, m, T0, E.Dmc.next(_, t0, h, Te.arg.arg(q, z, q2, y, rest), body, mm, rr2, yr)>
      J.Stepped{w2, m2, ok2, la, J.Jobs.dmc{t0, h, body, mm, a2, rr2, yr, H, q, z, q2, y, rest, Z, Y, Yr, A2, RS, {==}, J.here_later(c, w, m, w2, m2, T0, t0, h, Te.arg.arg(q, z, q2, y, rest), H, J.Con1(q, Z, J.Con1(q2, Y, RS)), la, he),
        fast_later(c, w, m, w2, m2, la, h, 8n, body, H, fa), eH, hv, e1, Sp.args_later(c, w, m, w2, m2, la, True{}, rest, RS, ps), Sl.is_later(c, w, m, w2, m2, la, yr, Yr, py), ty, pa2, ta2,
        dj, em, fm, n2, Nat.add(dq, qn), rn2, er2, lr2, eq2,
        Sconv_a.may_zip(m2, {A2 == Nu.Sucs(dq, A) : Bk.Term}, {A == Dv.Num(qn) : Bk.Term}, {A2 == Dv.Num(Nat.add(dq, qn)) : Bk.Term}, qa2, Sl.may_later(w, m, w2, m2, {A == Dv.Num(qn) : Bk.Term}, la, qa), u => v => (%Nu.sucs_add(dq, qn, Nu.Zero()) : {A2 == _ : Bk.Term}; (%v : {A2 == Nu.Sucs(dq, _) : Bk.Term}; u))),
        Sl.may_later(w, m, w2, m2, J.Runs(c, Z, Nu.Sucs(n2, Yr)), la, rz2), Sl.may_later(w, m, w2, m2, J.Runs(c, Y, Dv.Num(1n+dj)), la, ry)}}

def dmc_step(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y: U32, +rest: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +RS: List<&2, Sp.Call>,
  +he: J.Here<c, w, m, T0, t0, h, Te.arg.arg(q, z, q2, y, rest), H, J.Con1(q, Z, J.Con1(q2, Y, RS))>, +body: U32, +fa: J.Fast<c, w, h, 8n, body, H>, +eH: {H == Bk.Term.Ref{Dv.Vn()} : Bk.Term}, +hv: Nu.Has<St.Ctx.ds(c), Dv.Vn(), K.Kt.divmod()>,
  +e1: St.Dep<St.Ctx.N(c), St.Ctx.ds(c), Mg.Names.go(K.Kt.names(), 23n), K.Kt.divgo()>, +ps: Sp.Args.Is(c, w, rest, RS),
  +mm: U32, +dj: Nat, +em: {mm == U.U(1n+dj) : U32}, +fm: Kt.Yes(N.fits(31n, 1n+dj)), +ry: St.May<m, J.Runs(c, Y, Dv.Num(1n+dj))>, +n: Nat, +qn: Nat, +rn: Nat, +a: U32, +A: Bk.Term, +pa: St.Is(c, w, a, A), +ta: Sl.Tight(A), +qa: St.May<m, {A == Dv.Num(qn) : Bk.Term}>, +r: U32, +er: {r == U.U(rn) : U32},
  +lr: Kt.Yes(Nat.is_le(rn, dj)), +eq: {n == Nat.add(Nat.mul(qn, 1n+dj), rn) : Nat}, +nr: U32, +i: Nat, +enr: {nr == U.U(1n+i) : U32}, +fnr: Kt.Yes(N.fits(32n, 1n+i)), +yr: U32, +Yr: Bk.Term, +py: St.Is(c, w, yr, Yr), +ty: Sl.Tight(Yr),
  +rz: St.May<m, J.Runs(c, Z, Nu.Sucs(n, Nu.Sucs(1n+i, Yr)))>
) -> J.Stepped<c, w, m, T0, E.Dmc.step(St.st(m), t0, h, Te.arg.arg(q, z, q2, y, rest), body, mm, a, r, nr, yr)>:
  -t1 = U32.add(U.U(rn), U.U(1n+i))
  By.bool.of(Bool.and(U32.is_ge(U32.add(r, nr), nr), U32.is_lt(U32.div(U32.add(r, nr), mm), 2147483648)), b => J.Stepped<c, w, m, T0, E.Dmc.row(b, St.st(m), t0, h, Te.arg.arg(q, z, q2, y, rest), body, mm, a, U32.add(r, nr), yr)>, +eb => (+t = U32.add(r, nr); +tn = Nat.add(rn, 1n+i); +f5 = Ne.five.N(c, w, m, ok); +fm32 = N.fits.more(31n, 1n, 1n+dj, fm); +fr32 = N.fits.more(31n, 1n, rn, N.fits.le(31n, rn, dj, lr, N.fits.pred(31n, dj, fm))); +c0 = Kt.and.l(U32.is_ge(t, nr), U32.is_lt(U32.div(t, mm), 2147483648), eb); +lq = Kt.and.r(U32.is_ge(t, nr), U32.is_lt(U32.div(t, mm), 2147483648), eb); +c1 : Kt.Yes(U32.is_ge(U32.add(U.U(rn), nr), nr)) = (%er : Kt.Yes(U32.is_ge(U32.add(_, nr), nr)); c0); +c2 : Kt.Yes(U32.is_ge(t1, nr)) = (%enr : Kt.Yes(U32.is_ge(U32.add(U.U(rn), _), nr)); c1); +c3 : Kt.Yes(U32.is_ge(t1, U.U(1n+i))) = (%enr : Kt.Yes(U32.is_ge(t1, _)); c2); +ft = By.bool(N.fits(32n, Nat.add(rn, 1n+i)), b2 => @h2: Kt.Yes(Bool.not(Bool.not(b2))) -> Kt.Yes(b2), h2 => {==}, h2 => h2)((%U.carry(rn, 1n+i, fr32, fnr) : Kt.Yes(Bool.not(_)); (%U.over(U.U(rn), U.U(1n+i)) : Kt.Yes(_); c3))); +et : {t == U.U(tn) : U32} = (%Equal.sym(U32, r, U.U(rn), er) : {U32.add(_, nr) == U.U(tn) : U32}; %Equal.sym(U32, nr, U.U(1n+i), enr) : {U32.add(U.U(rn), _) == U.U(tn) : U32}; U.add(rn, 1n+i)); +dq = Nat.div(tn, 1n+dj); +dr = Nat.mod(tn, 1n+dj); +ud : {U32.div(t, mm) == U.U(dq) : U32} = (%Equal.sym(U32, t, U.U(tn), et) : {U32.div(_, mm) == U.U(dq) : U32}; %Equal.sym(U32, mm, U.U(1n+dj), em) : {U32.div(U.U(tn), _) == U.U(dq) : U32}; Di.u32.div(tn, 1n+dj, ft, fm32)); +um : {U32.mod(t, mm) == U.U(dr) : U32} = (%Equal.sym(U32, t, U.U(tn), et) : {U32.mod(_, mm) == U.U(dr) : U32}; %Equal.sym(U32, mm, U.U(1n+dj), em) : {U32.mod(U.U(tn), _) == U.U(dr) : U32}; Di.u32.mod(tn, 1n+dj, ft, fm32)); +di = Dd.divmod.is(tn, dj); +ei = Kt.p2.fst({tn == Nat.add(Nat.mul(dq, 1n+dj), dr) : Nat}, Kt.Yes(Nat.is_le(dr, dj)), di); +li = Kt.p2.snd({tn == Nat.add(Nat.mul(dq, 1n+dj), dr) : Nat}, Kt.Yes(Nat.is_le(dr, dj)), di); dmc_next(c, w, m, ok, hc, ba, T0, t0, h, q, z, q2, y, rest, H, Z, Y, RS, he, body, fa, eH, hv, e1, ps, mm, dj, em, fm, ry, U32.mod(t, mm), yr, Yr, py, ty, Nat.add(n, 1n+i), dr, um, li, dq, qn, (+x0 = Nat.mul(qn, 1n+dj); +x3 = Nat.mul(dq, 1n+dj); %Equal.sym(Nat, n, Nat.add(x0, rn), eq) : {Nat.add(_, 1n+i) == Nat.add(Nat.mul(Nat.add(dq, qn), 1n+dj), dr) : Nat}; %Equal.sym(Nat, Nat.mul(Nat.add(dq, qn), 1n+dj), Nat.add(x3, x0), Lin.mul.add(dq, qn, 1n+dj)) : {Nat.add(Nat.add(x0, rn), 1n+i) == Nat.add(_, dr) : Nat}; Equal.trans(Nat, Nat.add(Nat.add(x0, rn), 1n+i), Nat.add(x0, Nat.add(rn, 1n+i)), Nat.add(Nat.add(x3, x0), dr), Kt.add.assoc(x0, rn, 1n+i), (%Equal.sym(Nat, Nat.add(rn, 1n+i), Nat.add(x3, dr), ei) : {Nat.add(x0, _) == Nat.add(Nat.add(x3, x0), dr) : Nat}; Li.eq([x0, x3, dr], [], Li.p.V(), Li.p.P13(), {==})))), (%Nu.sucs_add(n, 1n+i, Yr) : St.May<m, J.Runs(c, Z, _)>; rz), A, qa, E.Prod.suc((St.st(m), a), U32.div(t, mm)), gives_sucs(c, w, m, hc, f5, U32.div(t, mm), dq, (%Equal.sym(U32, U32.div(t, mm), U.U(dq), ud) : {U32.to_nat(_) == dq : Nat}; To.nat_u(dq, Di.div.fits(32n, tn, 1n+dj, ft))), lq, A, (St.st(m), a), J.gives(c, w, m, ok, hc, a, A, pa, ta)))), eb => none(c, w, m, ok, T0, t0, h, Te.arg.arg(q, z, q2, y, rest), H, J.Con1(q, Z, J.Con1(q2, Y, RS)), he, 8n, body, fa))

def dmc_view(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y: U32, +rest: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +RS: List<&2, Sp.Call>,
  +he: J.Here<c, w, m, T0, t0, h, Te.arg.arg(q, z, q2, y, rest), H, J.Con1(q, Z, J.Con1(q2, Y, RS))>, +body: U32, +fa: J.Fast<c, w, h, 8n, body, H>, +eH: {H == Bk.Term.Ref{Dv.Vn()} : Bk.Term}, +hv: Nu.Has<St.Ctx.ds(c), Dv.Vn(), K.Kt.divmod()>,
  +e1: St.Dep<St.Ctx.N(c), St.Ctx.ds(c), Mg.Names.go(K.Kt.names(), 23n), K.Kt.divgo()>, +ps: Sp.Args.Is(c, w, rest, RS),
  +mm: U32, +dj: Nat, +em: {mm == U.U(1n+dj) : U32}, +fm: Kt.Yes(N.fits(31n, 1n+dj)), +ry: St.May<m, J.Runs(c, Y, Dv.Num(1n+dj))>, +n: Nat, +qn: Nat, +rn: Nat, +a: U32, +A: Bk.Term, +pa: St.Is(c, w, a, A), +ta: Sl.Tight(A), +qa: St.May<m, {A == Dv.Num(qn) : Bk.Term}>, +r: U32, +er: {r == U.U(rn) : U32},
  +lr: Kt.Yes(Nat.is_le(rn, dj)), +eq: {n == Nat.add(Nat.mul(qn, 1n+dj), rn) : Nat}, +v: U32, +VV: Bk.Term, +rz: St.May<m, J.Runs(c, Z, Nu.Sucs(n, VV))>, rd: Rowd<c, w, m, v, VV>) ->
  J.Stepped<c, w, m, T0, E.Dmc.view(S.Row.view(St.st(m), v), t0, h, Te.arg.arg(q, z, q2, y, rest), body, mm, a, r)>:
  match rd:
    case Rowd{mr, +nr, +yr, cc, +Yr, ev, su}:
      %Equal.sym(S.View, S.Row.view(St.st(m), v), St.View.st(m, mr, nr, yr, cc), ev) : J.Stepped<c, w, m, T0, E.Dmc.view(_, t0, h, Te.arg.arg(q, z, q2, y, rest), body, mm, a, r)>
      {\{Above: +i => +ei => _ => _ => eV => py => ty => dmc_step(c, w, m, ok, hc, ba, T0, t0, h, q, z, q2, y, rest, H, Z, Y, RS, he, body, fa, eH, hv, e1, ps, mm, dj, em, fm, ry, n, qn, rn, a, A, pa, ta, qa, r, er, lr, eq, nr, i, u_at(nr, 1n+i, ei), fits_at(nr, 1n+i, ei), yr, Yr, py, ty, (%eV : St.May<m, J.Runs(c, Z, Nu.Sucs(n, _))>; rz)); \{}} : @su2: Above<c, w, VV, nr, yr, Yr> -> J.Stepped<c, w, m, T0, E.Dmc.step(St.st(m), t0, h, Te.arg.arg(q, z, q2, y, rest), body, mm, a, r, nr, yr)>}(su)

# the weak head of the rest is there
def after_dmc(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y: U32, +rest: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +RS: List<&2, Sp.Call>,
  +he: J.Here<c, w, m, T0, t0, h, Te.arg.arg(q, z, q2, y, rest), H, J.Con1(q, Z, J.Con1(q2, Y, RS))>, +body: U32, +fa: J.Fast<c, w, h, 8n, body, H>, +eH: {H == Bk.Term.Ref{Dv.Vn()} : Bk.Term}, +hv: Nu.Has<St.Ctx.ds(c), Dv.Vn(), K.Kt.divmod()>,
  +e1: St.Dep<St.Ctx.N(c), St.Ctx.ds(c), Mg.Names.go(K.Kt.names(), 23n), K.Kt.divgo()>, +ps: Sp.Args.Is(c, w, rest, RS),
  +mm: U32, +dj: Nat, +em: {mm == U.U(1n+dj) : U32}, +fm: Kt.Yes(N.fits(31n, 1n+dj)), +ry: St.May<m, J.Runs(c, Y, Dv.Num(1n+dj))>, +n: Nat, +qn: Nat, +rn: Nat, +a: U32, +A: Bk.Term, +pa: St.Is(c, w, a, A), +ta: Sl.Tight(A), +qa: St.May<m, {A == Dv.Num(qn) : Bk.Term}>, +r: U32, +er: {r == U.U(rn) : U32},
  +lr: Kt.Yes(Nat.is_le(rn, dj)), +eq: {n == Nat.add(Nat.mul(qn, 1n+dj), rn) : Nat}, +x: U32, +X: Bk.Term, +rz: St.May<m, J.Runs(c, Z, Nu.Sucs(n, X))>, -r0: S.St & U32, g: J.Got(c, w, m, X, r0)) ->
  J.Stepped<c, w, m, T0, E.After.dmc(r0, t0, h, Te.arg.arg(q, z, q2, y, rest), body, mm, a, r)>:
  match g:
    case St.Ran{+w2, +m2, +v, +VV, e, +ok, +la, +pv, _, +tv, +qv}:
      -t5 = J.Runs(c, Y, Dv.Num(1n+dj))
      -t3 = Nu.On(Mg.Quan.of(q), Mg.Quan.of(q2), Bk.Term.Ref{Dv.Vn()}, Dv.Num(n), Dv.Num(1n+dj))
      +t2 = J.Con1(q, Z, J.Con1(q2, Y, RS))
      +t1 = Te.arg.arg(q, z, q2, y, rest)
      -t4 = E.Fast.dm.end(E.Asked.dm(St.st(m2)), t0, h, t1, body, a, r)
      %Equal.sym(S.St & U32, r0, (St.st(m2), v), e) : J.Stepped<c, w, m, T0, E.After.dmc(_, t0, h, t1, body, mm, a, r)>
      J.stepped_later(c, w, m, w2, m2, T0, E.After.dmc((St.st(m2), v), t0, h, t1, body, mm, a, r), la,
        {\{True: _ => e02 => e23 => (+eZ: {VV == Nu.Zero() : Bk.Term} = Sl.is_one(c, w2, m2, ok, v, VV, Nu.Zero(), pv, (%Equal.sym(U32, v, S.ZERO(), Q.eq.of(v, S.ZERO(), e02)) : St.Is(c, w2, _, Nu.Zero()); zero_is(c, w2, m2, ok, ba))); {\{DLabs: _ => _ => _ => _ => e24 => h24 => {\{As.Asked: +m22 => +b => e3 => +ok2 => +la2 => h3 => (%Equal.sym(S.St & Bool, E.Asked.dm(St.st(m2)), (St.st(m22), b), e3) : J.Stepped<c, w2, m2, T0, E.Fast.dm.end(_, t0, h, t1, body, a, r)>; J.stepped_later(c, w2, m2, w2, m22, T0, E.Fast.dm.of(b, St.st(m22), t0, h, t1, body, a, r), la2, {\{False: _ => none(c, w2, m22, ok2, T0, t0, h, t1, H, t2, J.here_later(c, w2, m2, w2, m22, T0, t0, h, t1, H, t2, la2, J.here_later(c, w, m, w2, m2, T0, t0, h, t1, H, t2, la, he)), 8n, body, fast_later(c, w2, m2, w2, m22, la2, h, 8n, body, H, fast_later(c, w, m, w2, m2, la, h, 8n, body, H, fa))); \{True: \{St.If.no: e22 => Kt.ft(J.Stepped<c, w2, m22, T0, E.Fast.dm.of(True{}, St.st(m22), t0, h, t1, body, a, r)>, e22); \{St.If.yes: \{Ar.Both: _ => hg => (+f5 = Ne.five.N(c, w2, m22, ok2); +l2 = dlabs(St.Ctx.N(c), Sstore_.names_ok(c, w2, m22, ok2)); +O = Dv.Res(Dv.Num(qn), Dv.Num(rn)); +fr31 = N.fits.le(31n, rn, dj, lr, N.fits.pred(31n, dj, fm)); +dd = Dd.divmod.of(n, qn, dj, rn, (eq, lr)); +ed = Kt.p2.fst({Nat.div(n, 1n+dj) == qn : Nat}, {Nat.mod(n, 1n+dj) == rn : Nat}, dd); +emd = Kt.p2.snd({Nat.div(n, 1n+dj) == qn : Nat}, {Nat.mod(n, 1n+dj) == rn : Nat}, dd); T.at_made(c, w2, m22, T0, t0, rest, RS, O, E.Dm.r(E.Prod.suc((St.st(m22), S.ZERO()), r), a), whole_is(c, w2, m22, T0, t0, h, t1, H, t2, J.here_later(c, w2, m2, w2, m22, T0, t0, h, t1, H, t2, la2, J.here_later(c, w, m, w2, m2, T0, t0, h, t1, H, t2, la, he))), Sp.args_later(c, w2, m2, w2, m22, la2, True{}, rest, RS, Sp.args_later(c, w, m, w2, m2, la, True{}, rest, RS, ps)), on_both(c, m22, T0, q, q2, Bk.Term.Ref{Dv.Vn()}, Z, Dv.Num(n), Y, Dv.Num(1n+dj), RS, O, (%eH : St.May<m22, J.Runs(c, T0, Sp.Calls(t2, _))>; whole_run(c, w2, m22, T0, t0, h, t1, H, t2, J.here_later(c, w2, m2, w2, m22, T0, t0, h, t1, H, t2, la2, J.here_later(c, w, m, w2, m2, T0, t0, h, t1, H, t2, la, he)))), Sl.may_later(w2, m2, w2, m22, J.Runs(c, Z, Dv.Num(n)), la2, (%eZ : St.May<m2, J.Runs(c, Z, Nu.Sucs(n, _))>; J.may_run(c, m2, Z, Nu.Sucs(n, X), Nu.Sucs(n, VV), Sl.may_later(w, m, w2, m2, J.Runs(c, Z, Nu.Sucs(n, X)), la, rz), Ssubst_.may_one(m2, J.Runs(c, X, VV), J.Runs(c, Nu.Sucs(n, X), Nu.Sucs(n, VV)), u => Nu.sucs_run(St.Ctx.ds(c), n, X, VV, u), qv)))), Sl.may_later(w2, m2, w2, m22, t5, la2, Sl.may_later(w, m, w2, m2, t5, la, ry)), (%ed : J.Runs(c, t3, Dv.Res(Dv.Num(_), Dv.Num(rn))); %emd : J.Runs(c, t3, Dv.Res(Dv.Num(Nat.div(n, 1n+dj)), Dv.Num(_))); Dv.divmod(St.Ctx.ds(c), hv, hg, Mg.Quan.of(q), Mg.Quan.of(q2), n, 1n+dj))), dm_r(c, w2, m22, hc, l2, a, A, Sl.is_later(c, w2, m2, w2, m22, la2, a, A, Sl.is_later(c, w, m, w2, m2, la, a, A, pa)), ta, Dv.Num(qn), Sl.may_later(w2, m2, w2, m22, {A == Dv.Num(qn) : Bk.Term}, la2, Sl.may_later(w, m, w2, m2, {A == Dv.Num(qn) : Bk.Term}, la, qa)), Dv.Num(rn), E.Prod.suc((St.st(m22), S.ZERO()), r), gives_sucs(c, w2, m22, hc, f5, r, rn, (%Equal.sym(U32, r, U.U(rn), er) : {U32.to_nat(_) == rn : Nat}; To.nat_u(rn, N.fits.more(31n, 1n, rn, fr31))), (%Equal.sym(U32, r, U.U(rn), er) : Kt.Yes(U32.is_lt(_, 2147483648)); W.small_lt(31n, rn, 2147483648, {==}, {==}, fr31)), Nu.Zero(), (St.st(m22), S.ZERO()), J.gives(c, w2, m22, ok2, hc, S.ZERO(), Nu.Zero(), zero_is(c, w2, m22, ok2, ba), {==}))))); \{}}; \{}}}; \{}}} : @b2: Bool -> @h32: St.If<b2, Ar.Both<Unit, Nu.Has<St.Ctx.ds(c), Dv.Gn(), K.Kt.divgo()>>> -> J.Stepped<c, w2, m22, T0, E.Fast.dm.of(b2, St.st(m22), t0, h, t1, body, a, r)>}(b, h3))); \{}} : @ak2: As.Asked<c, w2, m2, E.Asked.dm(St.st(m2)), Ar.Both<Unit, Nu.Has<St.Ctx.ds(c), Dv.Gn(), K.Kt.divgo()>>> -> J.Stepped<c, w2, m2, T0, t4>}(As.asked(c, w2, m2, ok, 24, True{}, Unit, St.If.yes{Unit{}}, Dv.Gn(), e24, K.Kt.divgo(), e1, h24)); \{}} : @l3: DLabs<St.Ctx.N(c)> -> J.Stepped<c, w2, m2, T0, t4>}(dlabs(St.Ctx.N(c), Sstore_.names_ok(c, w2, m2, ok)))); \{False: \{True: e02 => e23 => dmc_view(c, w2, m2, ok, hc, ba, T0, t0, h, q, z, q2, y, rest, H, Z, Y, RS, J.here_later(c, w, m, w2, m2, T0, t0, h, t1, H, t2, la, he), body, fast_later(c, w, m, w2, m2, la, h, 8n, body, H, fa), eH, hv, e1, Sp.args_later(c, w, m, w2, m2, la, True{}, rest, RS, ps), mm, dj, em, fm, Sl.may_later(w, m, w2, m2, t5, la, ry), n, qn, rn, a, A, Sl.is_later(c, w, m, w2, m2, la, a, A, pa), ta, Sl.may_later(w, m, w2, m2, {A == Dv.Num(qn) : Bk.Term}, la, qa), r, er, lr, eq, v, VV, J.may_run(c, m2, Z, Nu.Sucs(n, X), Nu.Sucs(n, VV), Sl.may_later(w, m, w2, m2, J.Runs(c, Z, Nu.Sucs(n, X)), la, rz), Ssubst_.may_one(m2, J.Runs(c, X, VV), J.Runs(c, Nu.Sucs(n, X), Nu.Sucs(n, VV)), u => Nu.sucs_run(St.Ctx.ds(c), n, X, VV, u), qv)), rowd(c, w2, m2, ok, v, VV, pv, tv, e23)); \{False: e02 => e23 => none(c, w2, m2, ok, T0, t0, h, t1, H, t2, J.here_later(c, w, m, w2, m2, T0, t0, h, t1, H, t2, la, he), 8n, body, fast_later(c, w, m, w2, m2, la, h, 8n, body, H, fa)); \{}}}; \{}}} : @b02: Bool -> @b12: Bool -> @e02: {U32.is_eq(v, S.ZERO()) == b02 : Bool} -> @e23: {S.Ref.is(v, S.K.SUC()) == b12 : Bool} -> J.Stepped<c, w2, m2, T0, E.Dmc.of(Bool.pick(Nat, b02, 0n, Bool.pick(Nat, b12, 1n, 2n)), St.st(m2), v, t0, h, t1, body, mm, a, r)>}(U32.is_eq(v, S.ZERO()), S.Ref.is(v, S.K.SUC()), {==}, {==}))

# The weak head of the second argument is there
# ---------------------------------------------

def no_rule(-f: Nat, +n: Nat, -G: Type, e: {f == n : Nat}, h: Kt.Yes(J.Two(f)), g: Kt.Yes(J.Two(n)) -> G) -> G:
  g((%e : Kt.Yes(J.Two(_)); h))

def two_suc(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y: U32, +rest: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +RS: List<&2, Sp.Call>,
  +he: J.Here<c, w, m, T0, t0, h, Te.arg.arg(q, z, q2, y, rest), H, J.Con1(q, Z, J.Con1(q2, Y, RS))>, +f: Nat, +body: U32, +fa: J.Fast<c, w, h, f, body, H>, +hf: Kt.Yes(J.Two(f)), +ps: Sp.Args.Is(c, w, rest, RS),
  +k: U32, +rr: U32, +R: Bk.Term, +p: Nat, +ek: {k == U.U(1n+p) : U32}, +fk: Kt.Yes(N.fits(32n, 1n+p)), lk: Kt.Yes.of4(k), pr: St.Is(c, w, rr, R), tr: Sl.Tight(R), +qz: St.May<m, J.Runs(c, Z, Nu.Sucs(1n+p, R))>,
  +v: U32, +VV: Bk.Term, +pvv: St.Is(c, w, v, VV), +tvv: Sl.Tight(VV), +qy: St.May<m, J.Runs(c, Y, VV)>,
  +n: U32, +vv: U32, +V: Bk.Term, su: Above<c, w, VV, n, vv, V>, ru: Ruled<c, f, H>
) -> J.Stepped<c, w, m, T0, E.Fast.two.suc(f, St.st(m), t0, h, Te.arg.arg(q, z, q2, y, rest), body, k, rr, n, vv, v)>:
  match su ru:
    case Above{_, _, _, _, _, _, _} Ruled{_, _, Rule.add{+e, _, _}}:
      -t1 = E.Fast.two.suc(f, St.st(m), t0, h, Te.arg.arg(q, z, q2, y, rest), body, k, rr, n, vv, v)
      no_rule(f, 1n, J.Stepped<c, w, m, T0, t1>, e, hf, u => Kt.ff(J.Stepped<c, w, m, T0, t1>, u))
    case Above{_, _, _, _, _, _, _} Ruled{_, _, Rule.double{+e, _, _}}:
      -t2 = E.Fast.two.suc(f, St.st(m), t0, h, Te.arg.arg(q, z, q2, y, rest), body, k, rr, n, vv, v)
      no_rule(f, 2n, J.Stepped<c, w, m, T0, t2>, e, hf, u => Kt.ff(J.Stepped<c, w, m, T0, t2>, u))
    case Above{_, _, _, _, _, _, _} Ruled{_, _, Rule.nat{+e, _, _}}:
      -t3 = E.Fast.two.suc(f, St.st(m), t0, h, Te.arg.arg(q, z, q2, y, rest), body, k, rr, n, vv, v)
      no_rule(f, 6n, J.Stepped<c, w, m, T0, t3>, e, hf, u => Kt.ff(J.Stepped<c, w, m, T0, t3>, u))
    case Above{_, _, _, _, _, _, _} Ruled{_, _, Rule.wnat{+e, _, _}}:
      -t4 = E.Fast.two.suc(f, St.st(m), t0, h, Te.arg.arg(q, z, q2, y, rest), body, k, rr, n, vv, v)
      no_rule(f, 7n, J.Stepped<c, w, m, T0, t4>, e, hf, u => Kt.ff(J.Stepped<c, w, m, T0, t4>, u))
    case Above{+j, +ej, ln, _, +eV, pv, tv} Ruled{+kk, +eH, Rule.cmp{+e, +ek2, ha}}:
      -t6 = Te.arg.arg(q, z, q2, y, rest)
      -t5 = J.Con1(q, Z, J.Con1(q2, Y, RS))
      %Equal.sym(Nat, f, 3n, e) : J.Stepped<c, w, m, T0, E.Fast.two.suc(_, St.st(m), t0, h, t6, body, k, rr, n, vv, v)>
      +en = u_at(n, 1n+j, ej)
      +fn = fits_at(n, 1n+j, ej)
      less(c, w, m, ok, hc, T0, t0, h, q, q2, rest, kk, Z, Y, RS, whole_is(c, w, m, T0, t0, h, t6, H, t5, he), (%eH : St.Is(c, w, h, _); head_is(c, w, m, T0, t0, h, t6, H, t5, he)), (%eH : St.May<m, J.Runs(c, T0, Sp.Calls(t5, _))>; whole_run(c, w, m, T0, t0, h, t6, H, t5, he)), ps, Lesses.cmp{ek2, ha},
        k, rr, R, p, ek, fk, lk, pr, tr, qz, n, vv, V, j, en, fn, ln, pv, tv, (%eV : St.May<m, J.Runs(c, Y, _)>; qy), W.common(p, j, fk, fn))
    case Above{+j, +ej, ln, _, +eV, pv, tv} Ruled{+kk, +eH, Rule.sub{+e, +ek2, ha}}:
      -t8 = Te.arg.arg(q, z, q2, y, rest)
      -t7 = J.Con1(q, Z, J.Con1(q2, Y, RS))
      %Equal.sym(Nat, f, 4n, e) : J.Stepped<c, w, m, T0, E.Fast.two.suc(_, St.st(m), t0, h, t8, body, k, rr, n, vv, v)>
      +en = u_at(n, 1n+j, ej)
      +fn = fits_at(n, 1n+j, ej)
      less(c, w, m, ok, hc, T0, t0, h, q, q2, rest, kk, Z, Y, RS, whole_is(c, w, m, T0, t0, h, t8, H, t7, he), (%eH : St.Is(c, w, h, _); head_is(c, w, m, T0, t0, h, t8, H, t7, he)), (%eH : St.May<m, J.Runs(c, T0, Sp.Calls(t7, _))>; whole_run(c, w, m, T0, t0, h, t8, H, t7, he)), ps, Lesses.sub{ek2, ha},
        k, rr, R, p, ek, fk, lk, pr, tr, qz, n, vv, V, j, en, fn, ln, pv, tv, (%eV : St.May<m, J.Runs(c, Y, _)>; qy), W.common(p, j, fk, fn))
    case Above{+j, +ej, +ln, _, +eV, +pv, _} Ruled{+kk, +eH, Rule.dm{+e, +ek2, hv, hg}}:
      +t11: Bk.Term = Bk.Term.Ref{Dv.Vn()}
      +t10 = J.Con1(q, Z, J.Con1(q2, Y, RS))
      +t9 = Te.arg.arg(q, z, q2, y, rest)
      %Equal.sym(Nat, f, 8n, e) : J.Stepped<c, w, m, T0, E.Fast.two.suc(_, St.st(m), t0, h, t9, body, k, rr, n, vv, v)>
      +eM = ref_at(H, kk, Dv.Vn(), eH, ek2)
      By.bool.of(U32.is_eq(vv, S.ZERO()), b0 => J.Stepped<c, w, m, T0, E.Fast.dm(b0, St.st(m), t0, h, t9, body, k, rr, n)>, +eb => (+eZ: {V == Nu.Zero() : Bk.Term} = Sl.is_one(c, w, m, ok, vv, V, Nu.Zero(), pv, (%Equal.sym(U32, vv, S.ZERO(), Q.eq.of(vv, S.ZERO(), eb)) : St.Is(c, w, _, Nu.Zero()); zero_is(c, w, m, ok, ba))); dmc_step(c, w, m, ok, hc, ba, T0, t0, h, q, z, q2, y, rest, t11, Z, Y, RS, here_at(c, w, m, T0, t0, h, t9, H, t10, t9, t11, t10, {==}, eM, {==}, he), body, (%e : J.Fast<c, w, h, _, body, t11>; %eM : J.Fast<c, w, h, f, body, _>; fa), {==}, hv, hg, ps, n, j, u_at(n, 1n+j, ej), W.small(31n, 1n+j, 2147483648, {==}, fits_at(n, 1n+j, ej), (%u_at(n, 1n+j, ej) : Kt.Yes(U32.is_lt(_, 2147483648)); ln)), (%eZ : St.May<m, J.Runs(c, Y, Nu.Sucs(1n+j, _))>; %eV : St.May<m, J.Runs(c, Y, _)>; qy), 0n, 0n, 0n, S.ZERO(), Nu.Zero(), zero_is(c, w, m, ok, ba), {==}, St.May.yes{{==}}, 0, {==}, Kt.le.of_zero(j), {==}, k, p, ek, fk, rr, R, pr, tr, qz)), eb => none(c, w, m, ok, T0, t0, h, t9, t11, t10, here_at(c, w, m, T0, t0, h, t9, H, t10, t9, t11, t10, {==}, eM, {==}, he), 8n, body, (%e : J.Fast<c, w, h, _, body, t11>; %eM : J.Fast<c, w, h, f, body, _>; fa)))
    case Above{+j, +ej, +ln, _, +eV, +pv, +tv} Ruled{+kk, +eH, Rule.mul{+e, +ek2, hm, ha}}:
      -t12 = Te.arg.arg(q, z, q2, y, rest)
      %Equal.sym(Nat, f, 5n, e) : J.Stepped<c, w, m, T0, E.Fast.two.suc(_, St.st(m), t0, h, t12, body, k, rr, n, vv, v)>
      +eM = ref_at(H, kk, Nu.Mn(), eH, ek2)
      mul_lit(c, w, U32.is_eq(vv, S.ZERO()), m, ok, hc, ba, T0, t0, h, q, z, q2, y, rest, Z, Y, RS, here_at(c, w, m, T0, t0, h, t12, H, J.Con1(q, Z, J.Con1(q2, Y, RS)), t12, Bk.Term.Ref{Nu.Mn()}, J.Con1(q, Z, J.Con1(q2, Y, RS)), {==}, eM, {==}, he),
        f, body, (%eM : J.Fast<c, w, h, f, body, _>; fa), ps, hm, ha, k, rr, R, p, ek, fk, lk, pr, tr, qz, v, VV, pvv, tvv, qy, n, vv, V, j, u_at(n, 1n+j, ej), fits_at(n, 1n+j, ej), ln, eV, pv, tv, e, {==})

def two_rowd(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y: U32, +rest: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +RS: List<&2, Sp.Call>,
  +he: J.Here<c, w, m, T0, t0, h, Te.arg.arg(q, z, q2, y, rest), H, J.Con1(q, Z, J.Con1(q2, Y, RS))>, +f: Nat, +body: U32, +fa: J.Fast<c, w, h, f, body, H>, +hf: Kt.Yes(J.Two(f)), +ps: Sp.Args.Is(c, w, rest, RS),
  +k: U32, +rr: U32, +R: Bk.Term, +p: Nat, +ek: {k == U.U(1n+p) : U32}, +fk: Kt.Yes(N.fits(32n, 1n+p)), lk: Kt.Yes.of4(k), pr: St.Is(c, w, rr, R), tr: Sl.Tight(R), +qz: St.May<m, J.Runs(c, Z, Nu.Sucs(1n+p, R))>,
  +v: U32, +VV: Bk.Term, +pvv: St.Is(c, w, v, VV), +tvv: Sl.Tight(VV), +qy: St.May<m, J.Runs(c, Y, VV)>, rd: Rowd<c, w, m, v, VV>
) -> J.Stepped<c, w, m, T0, E.Fast.two.view(S.Row.view(St.st(m), v), v, f, t0, h, Te.arg.arg(q, z, q2, y, rest), body, k, rr)>:
  match rd:
    case Rowd{mm, +n, +vv, cc, +V, ev, su}:
      %Equal.sym(S.View, S.Row.view(St.st(m), v), St.View.st(m, mm, n, vv, cc), ev) : J.Stepped<c, w, m, T0, E.Fast.two.view(_, v, f, t0, h, Te.arg.arg(q, z, q2, y, rest), body, k, rr)>
      two_suc(c, w, m, ok, hc, ba, T0, t0, h, q, z, q2, y, rest, H, Z, Y, RS, he, f, body, fa, hf, ps, k, rr, R, p, ek, fk, lk, pr, tr, qz, v, VV, pvv, tvv, qy, n, vv, V, su, ruled(c, w, h, f, body, H, fa))

def after_fast2(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y: U32, +rest: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +RS: List<&2, Sp.Call>,
  +he: J.Here<c, w, m, T0, t0, h, Te.arg.arg(q, z, q2, y, rest), H, J.Con1(q, Z, J.Con1(q2, Y, RS))>, +f: Nat, +body: U32, +fa: J.Fast<c, w, h, f, body, H>, +hf: Kt.Yes(J.Two(f)), +ps: Sp.Args.Is(c, w, rest, RS),
  +k: U32, +rr: U32, +R: Bk.Term, pr: St.Is(c, w, rr, R), tr: Sl.Tight(R), lk: Kt.Yes.of4(k), +rz: St.May<m, J.Runs(c, Z, Sl.Suced(c, k, R))>, mo: Ne.More<U32.to_nat(k)>, -r: S.St & U32, g: J.Got(c, w, m, Y, r)
) -> J.Stepped<c, w, m, T0, E.After.fast2(r, t0, h, Te.arg.arg(q, z, q2, y, rest), f, body, k, rr)>:
  match mo g:
    case Ne.More{+p, +ek} St.Ran{+w2, +m2, +v, +VV, e, +ok, +la, +pv, _, +tv, +qy}:
      +t2 = J.Con1(q, Z, J.Con1(q2, Y, RS))
      +t1 = Te.arg.arg(q, z, q2, y, rest)
      %Equal.sym(S.St & U32, r, (St.st(m2), v), e) : J.Stepped<c, w, m, T0, E.After.fast2(_, t0, h, t1, f, body, k, rr)>
      J.stepped_later(c, w, m, w2, m2, T0, E.After.fast2((St.st(m2), v), t0, h, t1, f, body, k, rr), la,
        By.bool.of(S.Ref.is(v, S.K.SUC()), b => J.Stepped<c, w2, m2, T0, E.Fast.two(b, St.st(m2), v, f, t0, h, t1, body, k, rr)>, eb => two_rowd(c, w2, m2, ok, hc, ba, T0, t0, h, q, z, q2, y, rest, H, Z, Y, RS, J.here_later(c, w, m, w2, m2, T0, t0, h, t1, H, t2, la, he), f, body, fast_later(c, w, m, w2, m2, la, h, f, body, H, fa), hf, Sp.args_later(c, w, m, w2, m2, la, True{}, rest, RS, ps), k, rr, R, p, u_at(k, 1n+p, ek), fits_at(k, 1n+p, ek), lk, Sl.is_later(c, w, m, w2, m2, la, rr, R, pr), tr, (%ek : St.May<m2, J.Runs(c, Z, Nu.Sucs(_, R))>; %Ne.suced(c, Ne.five.N(c, w2, m2, ok), k, R) : St.May<m2, J.Runs(c, Z, _)>; Sl.may_later(w, m, w2, m2, J.Runs(c, Z, Sl.Suced(c, k, R)), la, rz)), v, VV, pv, tv, qy, rowd(c, w2, m2, ok, v, VV, pv, tv, eb)), eb => none(c, w2, m2, ok, T0, t0, h, t1, H, t2, J.here_later(c, w, m, w2, m2, T0, t0, h, t1, H, t2, la, he), f, body, fast_later(c, w, m, w2, m2, la, h, f, body, H, fa))))
