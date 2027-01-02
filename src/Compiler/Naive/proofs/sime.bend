# Naive: a term runs
# ==================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ../spec.bend as Sp
import ./kit.bend as K
import ./walk.bend as W
import ./kind.bend as Kd
import ./arity.bend as Ar
import ./pick.bend as P
import ./nodes.bend as N
import ./ghost.bend as Gh
import ./weight.bend as Wt
import ./eval.bend as E
import ./ctx.bend as Cx
import ./evn.bend as Ev
import ./pend.bend as Pd
import ./kwt.bend as Kt
import ./mask.bend as Mk
import ./kwb.bend as Kb
import ./rawk.bend as Rk
import ./sigs.bend as Sg
import ./state.bend as S
import ./peak.bend as Pk
import ./bound.bend as Bd
import ./words.bend as Wd
import ./state3.bend as S3
import ./simk.bend as Sk
import ../../../Shared/proofs/split.bend as By
import ../../../Theory/proofs/run_live_steps.bend as Ru
import ../../../Shared/proofs/kit.bend as Ki
import ./size.bend as Siz
import ./terms.bend as Te

# A state that has the machine of the next one
# --------------------------------------------

# s has the machine of s2, and Eval gets from s to s2
def res.pre(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +s2: S.Cf, nf: Ki.No(S.isfin(s)), nf2: Ki.No(S.isfin(s2)), ek: {S.kst(ds, s2, kf) == S.kst(ds, s, kf) : Cd.Step}, +ea: {S.als(s2) == S.als(s) : Bool},
  +p: S.Rv(S.als(s2), S.als(s2), ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2)), r: S.Res<ds, kf, s2>) -> S.Res<ds, kf, s>:
  match r:
    case S.Res.go{+s3, _, ok, +w, b, k, r1}:
      S.Res.go{s3, nf, ok, w, (%ea : Gh.Imp(_ && S.als(s3), S.Rm(w, ds, S.tms(s), kf)); Bd.pre(S.als(s2), S.als(s3), w, ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2), kf, p, b) : Gh.Imp(S.als(s) && S.als(s3), S.Rm(w, ds, S.tms(s), kf))), (%ek : K.KE(Nv.Book.code(ds), _, S.kst(ds, s3, kf), w); k : K.KE(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s3, kf), w)),
        (%ea : S.Rv(_, S.als(s3), ds, S.tms(s), S.mw(s), S.tms(s3), S.mw(s3)); {\{True: \{True: p3 => q2 => Cx.pg.trans(ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2), S.tms(s3), S.mw(s3), p3, q2); \{False: p3 => q2 => Kt.stk.pg(ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2), p3, q2); \{}}}; \{False: \{True: p3 => q2 => q2; \{False: p3 => q2 => {==}; \{}}}; \{}}} : @b3: Bool -> @c2: Bool -> @p3: S.Rv(b3, b3, ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2)) -> @q2: S.Rv(b3, c2, ds, S.tms(s2), S.mw(s2), S.tms(s3), S.mw(s3)) -> S.Rv(b3, c2, ds, S.tms(s), S.mw(s), S.tms(s3), S.mw(s3))}(S.als(s2), S.als(s3), p, r1) : S.Rv(S.als(s), S.als(s3), ds, S.tms(s), S.mw(s), S.tms(s3), S.mw(s3)))}
    case S.Res.stuck{+w, k, r1}:
      S.Res.stuck{w, (%ek : K.KP(Nv.Book.code(ds), _, Cd.Step.stuck{}, w); k : K.KP(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.stuck{}, w)),
        (%ea : Gh.Imp(_, Ev.Stk(ds, S.tms(s))); By.bool(S.als(s2), b2 => @p2: S.Rv(b2, b2, ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2)) -> @q: Gh.Imp(b2, Ev.Stk(ds, S.tms(s2))) -> Gh.Imp(b2, Ev.Stk(ds, S.tms(s))), p2 => q => Kt.stk.pg(ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2), p2, q), p2 => q => {==})(p)(r1) : Gh.Imp(S.als(s), Ev.Stk(ds, S.tms(s))))}
    case S.Res.fin{+g, _, _, e}:
      Ki.ff(S.Res<ds, kf, s>, (%nf2 : {_ == True{} : Bool}; %e : {S.isfin(s2) == S.isfin(_) : Bool}; {==}))

# Variables
# ---------

def var.eq(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +i: Nat, +es: Gh.G, +fs: List<&2, S.Fr>, -t: Maybe<&2, Bool>, e: {List.get(&2, Bool, Gh.tns(es), i) == t : Maybe<&2, Bool>}) ->
  {N.St(Nv.Out.code(Nv.Var.out(i, t)), P.en1(P.pick(N.ms(Nv.Var.out(i, t)), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)) == S.kst(ds, S.Cf.ev{Bk.Term.Var{i}, es, fs}, kf) : Cd.Step}:
  %e : {N.St(Nv.Out.code(Nv.Var.out(i, _)), P.en1(P.pick(N.ms(Nv.Var.out(i, _)), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)) == S.kst(ds, S.Cf.ev{Bk.Term.Var{i}, es, fs}, kf) : Cd.Step}
  {==}

# the variable's value goes to the code c
def var.open(+i: Nat, +es: Gh.G, +sg: Nm.Trie<Nv.Sig>, +c: Cd.Code, -kd: List<&2, Cd.Def>, -fs: List<&2, Cd.Frame>) -> K.KR(kd, N.St(Cd.Code.open{Nv.Atom.e(), c}, P.en1(P.pick(Nv.Mask.one(i), Gh.val(sg, es))), fs), N.St(c, Cd.Val.con{Cd.Val.con{Gh.val(sg, Gh.ng(es, i)), Cd.Val.nil{}}, Cd.Val.con{Gh.val(sg, Gh.ng(es, i)), Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}}, fs)):
  -t2 = Gh.val(sg, Gh.ng(es, i))
  +t1 = Gh.val(sg, es)
  %Equal.sym(Cd.Val, P.pick(Nv.Mask.one(i), t1), Cd.Val.con{P.nthv(i, t1), Cd.Val.nil{}}, P.pick.one(i, t1)) :
    K.KR(kd, N.St(Cd.Code.open{Nv.Atom.e(), c}, P.en1(_), fs), N.St(c, Cd.Val.con{Cd.Val.con{t2, Cd.Val.nil{}}, Cd.Val.con{t2, Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}}, fs))
  %Equal.sym(Cd.Val, t2, P.nthv(i, t1), Gh.ng.val(es, i, sg)) :
    K.KR(kd, N.St(Cd.Code.open{Nv.Atom.e(), c}, P.en1(Cd.Val.con{P.nthv(i, t1), Cd.Val.nil{}}), fs), N.St(c, Cd.Val.con{Cd.Val.con{_, Cd.Val.nil{}}, Cd.Val.con{_, Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}}, fs))
  (1n, {==})

def ev.var(t: Maybe<&2, Bool>, +i: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +e: {List.get(&2, Bool, Gh.tns(es), i) == t : Maybe<&2, Bool>}) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Var{i}, es, fs}>:
  match t:
    case Some{False{}}:
      +t5 = Nv.Book.code(ds)
      +t3 = El.Env.sub(Gh.te(es), i)
      +t1 = Nv.Sigs.of(ds)
      +t4 = S.kfs(t1, fs, kf)
      +g = Gh.ng(es, i)
      -t2 = Cd.Step.ret(Gh.val(t1, g), t4)
      +s = {S.Cf.ev{Bk.Term.Var{i}, es, fs} : S.Cf}
      S.Res.go{S.Cf.ret{g, fs}, {==}, (Gh.ng.full(es, i, ds, hs, e), Gh.ng.wf(es, i, ds, hs), hf),
        S.rw.val(ds, g, fs, kf),
        Bd.bl(S.rw.val(ds, g, fs, kf), ds, s, S.Cf.ret{g, fs}, kf, Bd.ret(fs, ds, kf, Gh.val(t1, g), t3, hf, (%Gh.ng.tm(es, i) : Wd.Vb(Gh.val(t1, g), _); Wd.val(g, ds, t1, Gh.ng.wf(es, i, ds, hs)) : Wd.Vb(Gh.val(t1, g), t3)))),
        (%var.eq(ds, kf, i, es, fs, t, e) : K.KE(t5, _, t2, S.rw.val(ds, g, fs, kf));
          K.ke.pre(t5, N.St(Cd.Code.open{Nv.Atom.e(), Cd.Code.ret{Cd.Atom.loc{1n}}}, P.en1(P.pick(Nv.Mask.one(i), Gh.val(t1, es))), t4), N.St(Cd.Code.ret{Cd.Atom.loc{1n}}, Cd.Val.con{Cd.Val.con{Gh.val(t1, g), Cd.Val.nil{}}, Cd.Val.con{Gh.val(t1, g), Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}}, t4), t2, S.rw.val(ds, g, fs, kf),
            var.open(i, es, t1, Cd.Code.ret{Cd.Atom.loc{1n}}, t5, t4), (0n, {==})) : K.KE(t5, S.kst(ds, s, kf), t2, S.rw.val(ds, g, fs, kf))),
        S3.rv.lift(ds, fs, hf, t3, S.mw(s), Gh.tm(g), S.fw(fs), Cx.Pg.same{Equal.sym(Bk.Term, Gh.tm(g), t3, Gh.ng.tm(es, i)), Wt.nw(Wt.gws(es), i), {==}})}
    case Some{True{}}:
      +t11: Cd.Code = Cd.Code.eval{Cd.Atom.loc{1n}}
      +t10 = Nv.Book.code(ds)
      +t8 = El.Env.sub(Gh.te(es), i)
      +t6 = Nv.Sigs.of(ds)
      +t9 = S.kfs(t6, fs, kf)
      +g = Gh.ng(es, i)
      -t7 = Cd.Step.eval(Gh.val(t6, g), t9)
      +s = {S.Cf.ev{Bk.Term.Var{i}, es, fs} : S.Cf}
      S3.go.raw(ds, kf, s, g, fs, {==}, Gh.ng.wf(es, i, ds, hs), hf,
        S.rw.val(ds, g, fs, kf),
        Bd.ret(fs, ds, kf, Gh.val(t6, g), t8, hf, (%Gh.ng.tm(es, i) : Wd.Vb(Gh.val(t6, g), _); Wd.val(g, ds, t6, Gh.ng.wf(es, i, ds, hs)) : Wd.Vb(Gh.val(t6, g), t8))),
        (%var.eq(ds, kf, i, es, fs, t, e) : K.KE(t10, _, t7, S.rw.val(ds, g, fs, kf));
          K.ke.pre(t10, N.St(Cd.Code.open{Nv.Atom.e(), t11}, P.en1(P.pick(Nv.Mask.one(i), Gh.val(t6, es))), t9), N.St(t11, Cd.Val.con{Cd.Val.con{Gh.val(t6, g), Cd.Val.nil{}}, Cd.Val.con{Gh.val(t6, g), Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}}, t9), t7, S.rw.val(ds, g, fs, kf),
            var.open(i, es, t6, t11, t10, t9), (0n, {==})) : K.KE(t10, S.kst(ds, s, kf), t7, S.rw.val(ds, g, fs, kf))),
        S3.rv.lift(ds, fs, hf, t8, S.mw(s), Gh.tm(g), Nat.add(Wt.gw(g), S.fw(fs)), Cx.Pg.same{Equal.sym(Bk.Term, Gh.tm(g), t8, Gh.ng.tm(es, i)), 0n, (%Equal.sym(Nat, Wt.gw(Gh.ng(es, i)), Wt.nw(Wt.gws(es), i), Wt.ng.w(es, i)) : {1n+Nat.add(Wt.nw(Wt.gws(es), i), S.fw(fs)) == 1n+Nat.add(_, S.fw(fs)) : Nat}; {==})}))
    case None{}:
      +t12 = El.Env.sub(Gh.te(es), i)
      +s = {S.Cf.ev{Bk.Term.Var{i}, es, fs} : S.Cf}
      S.Res.stuck{0n, (%var.eq(ds, kf, i, es, fs, t, e) : K.KR(Nv.Book.code(ds), _, Cd.Step.stuck{}); (1n, {==}) : K.KR(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.stuck{})),
        S3.st.lift(ds, fs, hf, t12, S3.no.stk(ds, t12, {\{Tuple: j => e2 => (%Gh.ng.tm(es, i) : E.No(ds, _); %Equal.sym(Gh.G, Gh.ng(es, i), Gh.G.bad{j}, e2) : E.No(ds, Gh.tm(_)); ({==}, {==})); \{}} : @h2: Sigma<&2, &2, Nat, j2 => {Gh.ng(es, i) == Gh.G.bad{j2} : Gh.G}> -> E.No(ds, t12)}(Gh.ng.none(es, i, e))))}

# Names
# -----

def ref.eq(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, +es: Gh.G, +fs: List<&2, S.Fr>, -t: Maybe<&2, Nv.Sig>, e: {Te.get.of(k, ds) == t : Maybe<&2, Nv.Sig>}) ->
  {N.St(Nv.Out.code(Nv.Ref.out(k, t)), P.en1(P.pick(N.ms(Nv.Ref.out(k, t)), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)) == S.kst(ds, S.Cf.ev{Bk.Term.Ref{k}, es, fs}, kf) : Cd.Step}:
  %e : {N.St(Nv.Out.code(Nv.Ref.out(k, _)), P.en1(P.pick(N.ms(Nv.Ref.out(k, _)), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)) == S.kst(ds, S.Cf.ev{Bk.Term.Ref{k}, es, fs}, kf) : Cd.Step}
  {==}

# the walk of a def that is no function, which is one step of Eval
def run.t(-s0: Cd.Step, -t0: Bk.Term, -w0: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +k: List<&2, Word(8n)>, +v: Bk.Term, +fs: List<&2, S.Fr>, +nf: Ki.No(S.isfin(s)), +hf: S.FsOk(fs, ds),
  +hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, ht: Ki.No(Nv.Term.is_fun(v)), +w: Nat, b0: Pk.Hw(w, S.Bo(S.tms(s), kf)), k0: K.KE(Nv.Book.code(ds), S.kst(ds, s, kf), s0, w),
  +ea: {S.al(fs) == S.als(s) : Bool}, +et: {Cx.plugs(S.cx(fs), Bk.Term.Ref{k}) == S.tms(s) : Bk.Term},
  r: Kt.KW<ds, Nv.Sigs.of(ds), Nv.Book.code(ds), Some{k}, Cd.Val.nil{}, s0, t0, w0, W.WP(v, Nil{}, Nil{}), S.kfs(Nv.Sigs.of(ds), fs, kf), S.fw(fs)>) -> S.Res<ds, kf, s>:
  match r:
    case Kt.KW.leaf{+u, +es, +xs, hs, hx, k1, e}:
      -t1 = El.Term.spine(Pd.agx(xs), Gh.subst.te(u, es))
      Sk.to.leaf(xs, ds, kf, s, fs, nf, hf, u, es, True{}, hs, hx, w, b0, K.ke.trans(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Pd.stE(Nv.Sigs.of(ds), u, es, Pd.apf(Nv.Sigs.of(ds), xs, S.kfs(Nv.Sigs.of(ds), fs, kf))), w, 0n, k0, k1),
        Sk.rv.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), Bk.Term.Ref{k}), S.mw(s), Cx.plugs(S.cx(fs), t1), Wt.uw(u, Wt.gws(es), Pd.wX(xs, S.fw(fs))), S.al(fs), ea, et,
          S3.rv.lift(ds, fs, hf, Bk.Term.Ref{k}, S.mw(s), t1, Wt.uw(u, Wt.gws(es), Pd.wX(xs, S.fw(fs))),
            Cx.Pg.steps{0n, Sk.leaf.ref(ds, k, v, hb, u, Gh.te(es), Pd.agx(xs), e)})))
    case Kt.KW.wait{+u, +es, _, _, _, e}:
      Ki.ff(S.Res<ds, kf, s>, (%Kd.run.waits(v, ht) : {_ == True{} : Bool}; %e : {Ar.is_wait(W.WP(v, Nil{}, Nil{})) == Ar.is_wait(_) : Bool}; {==}))
    case Kt.KW.none{k1, e}:
      S.Res.stuck{w, K.kp.trans(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Cd.Step.stuck{}, w, 0n, K.ke.kp(Nv.Book.code(ds), S.kst(ds, s, kf), s0, w, k0), k1),
        Sk.st.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), Bk.Term.Ref{k}), ea, et, S3.st.lift(ds, fs, hf, Bk.Term.Ref{k}, S3.no.stk(ds, Bk.Term.Ref{k}, Sk.none.ref(ds, k, v, hb, e))))}

def ev.ref(m: Maybe<Bk.Term>, +k: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +e: {Gh.bod(El.Book.get(ds, k)) == m : Maybe<Bk.Term>}) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Ref{k}, es, fs}>:
  match m:
    case Some{+v}:
      -t9 = Te.get.of(k, ds)
      +t6 = Nv.Term.arity(v)
      +t5: Bk.Term = Bk.Term.Ref{k}
      +t3 = Nv.Book.code(ds)
      +t2 = Nv.Sigs.of(ds)
      +t4 = S.kfs(t2, fs, kf)
      By.bool.of(Nv.Term.is_fun(v), tk => S.Res<ds, kf, S.Cf.ev{t5, es, fs}>, +ht => (+t1 = Rk.glo.k(t3, k, P.en1(Cd.Val.nil{}), t4, Gh.val(t2, Gh.G.ref{k, v}), Sg.glo.val(ds, k, v, e, ht)); (+s2 = {S.Cf.ev{t5, es, fs} : S.Cf}; +g = {Gh.G.ref{k, v} : Gh.G}; S3.go.x(ds, kf, s2, S.Cf.ret{g, fs}, {==}, ({==}, (e, ht), hf), Pk.kb.kv(t3, S.kst(ds, s2, kf), Gh.val(t2, g), t4, S.Bo(S.tms(s2), kf), (%ref.eq(ds, kf, k, es, fs, Some{Nv.Sig.of(True{}, t6)}, (%ht : {t9 == Some{Nv.Sig.of(_, t6)} : Maybe<&2, Nv.Sig>}; Rk.sig.at(ds, k, Some{v}, e) : {t9 == Some{Nv.Sig.of(True{}, t6)} : Maybe<&2, Nv.Sig>})) : K.KV(t3, _, Gh.val(t2, g), t4); {\{Some: \{Succ: _ => t1; \{Zero: t1; \{}}}; \{None: t1; \{}}} : @n2: Maybe<&2, Nat> -> K.KV(t3, N.St(Nv.Out.code(Nv.Ref.out(k, Some{Nv.Sig.of(True{}, n2)})), P.en1(P.pick(N.ms(Nv.Ref.out(k, Some{Nv.Sig.of(True{}, n2)})), Gh.val(t2, es))), t4), Gh.val(t2, Gh.G.ref{k, v}), t4)}(t6) : K.KV(t3, S.kst(ds, s2, kf), Gh.val(t2, g), t4)), Bd.ret(fs, ds, kf, Gh.val(t2, g), t5, hf, {==})), S3.rv.lift(ds, fs, hf, t5, S.mw(s2), t5, S.fw(fs), Cx.Pg.same{{==}, 0n, {==}})))), +ht => (+s2 = {S.Cf.ev{t5, es, fs} : S.Cf}; +kf2 = t4; -t7 = N.St(Cd.Code.jump{k}, P.en1(Cd.Val.nil{}), kf2); +p = {Pd.Pn.args{Nil{}} : Pd.Pn}; +w0 = Kt.uwP(v, Gh.G.nil{}, p, Nil{}, S.fw(fs)); +s0 = Pd.stP(t2, v, Gh.G.nil{}, Some{k}, Cd.Val.nil{}, Nil{}, p, kf2); run.t(s0, El.Term.subst(v, Nil{}, 0n), w0, ds, kf, s2, k, v, fs, {==}, hf, e, ht, Sp.Frames.words(kf2), Bd.room(fs, ds, t2, kf, 0n, t5, hf, Ki.le.of_zero(Nat.mul(5n, Siz.sz(t5)))), (%ref.eq(ds, kf, k, es, fs, Some{Nv.Sig.run{}}, (%Equal.sym(Maybe<&2, Nv.Sig>, t9, Some{Te.of.is_fun(v)}, Rk.sig.at(ds, k, Some{v}, e)) : {_ == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>}; (%Equal.sym(Bool, Nv.Term.is_fun(v), False{}, ht) : {Some{Nv.Sig.of(_, t6)} == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>}; {==} : {Some{Te.of.is_fun(v)} == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>}) : {t9 == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>})) : K.KE(t3, _, s0, Sp.Frames.words(kf2)); (+o = Pd.OU(t2, v, Gh.G.nil{}, Some{k}, Nil{}); +E = {Cd.Val.con{Cd.Val.nil{}, Cd.Val.con{Cd.Val.nil{}, Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}} : Cd.Val}; -t8: K.At = K.At{N.St(Nv.Out.code(o), E, kf2), Sp.Frames.words(kf2)}; %Equal.sym(Cd.Val, P.pick(N.ms(o), Cd.Val.nil{}), Cd.Val.nil{}, Mk.le.pick(N.ms(o), Mk.ms.le(v, t2, Nil{}, Some{k}, None{}, Nil{}))) : K.KE(t3, t7, N.St(Nv.Out.code(o), P.env2(Nil{}, Some{k}, Cd.Val.nil{}, _, Cd.Val.nil{}), kf2), Sp.Frames.words(kf2)); (1n, (%Equal.sym(Maybe<&2, Cd.Def>, Te.find.code(ds, k), Some{Cd.Def.run{k, Sg.rcode(t2, k, v)}}, Sg.find.run(ds, k, v, e, ht)) : {K.At.add(Some{Sp.Frames.words(kf2)}, K.path(1n, t3, Cd.Step.jump(_, kf2))) == t8 : K.At}; {==} : {K.path(2n, t3, t7) == t8 : K.At}))) : K.KE(t3, S.kst(ds, s2, kf), s0, Sp.Frames.words(kf2))), {==}, {==}, Kb.kw(v, ds, t2, t3, Some{k}, Cd.Val.nil{}, Nil{}, kf2, S.fw(fs), w0, Gh.G.nil{}, p, {==}, {==}, {==}, Kb.mw.is(v, Gh.G.nil{}, p, Nil{}, S.fw(fs)), {==}, {==}))))
    case None{}:
      +t11: Bk.Term = Bk.Term.Ref{k}
      -t10 = El.Eval.callWalk(ds, t11)
      +s = {S.Cf.ev{t11, es, fs} : S.Cf}
      S.Res.stuck{0n, (%ref.eq(ds, kf, k, es, fs, m, Rk.sig.at(ds, k, m, e)) : K.KR(Nv.Book.code(ds), _, Cd.Step.stuck{}); (1n, {==}) : K.KR(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.stuck{})),
        S3.st.lift(ds, fs, hf, t11, S3.no.stk(ds, t11, (+w = {{\{None: e2 => h2 => (%Equal.sym(Maybe<Bk.Def>, El.Book.get(ds, k), None{}, e2) : {El.Eval.callWalk.def(_, Nil{}) == None{} : Maybe<Maybe<Bk.Term>>}; {==}); \{Some: \{Bk.Def: _ => _ => v2 => _ => e2 => h2 => Ru.no_step({t10 == None{} : Maybe<Maybe<Bk.Term>>}, v2, Equal.sym(Maybe<Bk.Term>, Some{v2}, None{}, h2)); \{}}; \{}}} : @m2: Maybe<Bk.Def> -> @e2: {El.Book.get(ds, k) == m2 : Maybe<Bk.Def>} -> @h2: {Gh.bod(m2) == None{} : Maybe<Bk.Term>} -> {t10 == None{} : Maybe<Maybe<Bk.Term>>}}(El.Book.get(ds, k), {==}, e) : {t10 == None{} : Maybe<Maybe<Bk.Term>>}}; ((%Equal.sym(Maybe<Maybe<Bk.Term>>, t10, None{}, w) : {El.Eval.call.if(True{}, _) == None{} : Maybe<Bk.Term>}; {==} : {El.Eval.step(ds, t11) == None{} : Maybe<Bk.Term>}), (%Equal.sym(Maybe<Maybe<Bk.Term>>, t10, None{}, w) : Ki.No(El.Eval.waits(_)); {==} : Ki.No(El.Eval.vals(ds, t11, False{})))))))}
