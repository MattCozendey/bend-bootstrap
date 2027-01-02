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

# A state that has the machine of the next one
# --------------------------------------------

# s has the machine of s2, and Eval gets from s to s2
def res.pre(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +s2: S.Cf, nf: {S.isfin(s) == False{} : Bool}, nf2: {S.isfin(s2) == False{} : Bool}, ek: {S.kst(ds, s2, kf) == S.kst(ds, s, kf) : Cd.Step}, +ea: {S.als(s2) == S.als(s) : Bool},
  +p: S.Rv(S.als(s2), S.als(s2), ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2)), r: S.Res<ds, kf, s2>) -> S.Res<ds, kf, s>:
  match r:
    case S.Res.go{+s3, _, ok, +w, b, k, r1}:
      S.Res.go{s3, nf, ok, w, (%ea : Gh.Imp(_ && S.als(s3), S.Rm(w, ds, S.tms(s), kf)); Bd.pre(S.als(s2), S.als(s3), w, ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2), kf, p, b) : Gh.Imp(S.als(s) && S.als(s3), S.Rm(w, ds, S.tms(s), kf))), (%ek : K.KE(Nv.Book.code(ds), _, S.kst(ds, s3, kf), w); k : K.KE(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s3, kf), w)),
        (%ea : S.Rv(_, S.als(s3), ds, S.tms(s), S.mw(s), S.tms(s3), S.mw(s3)); {\{True: \{True: p3 => q2 => Cx.pg.trans(ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2), S.tms(s3), S.mw(s3), p3, q2); \{False: p3 => q2 => Kt.stk.pg(ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2), p3, q2); \{}}}; \{False: \{True: p3 => q2 => q2; \{False: p3 => q2 => {==}; \{}}}; \{}}} : @b3: Bool -> @c2: Bool -> @p3: S.Rv(b3, b3, ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2)) -> @q2: S.Rv(b3, c2, ds, S.tms(s2), S.mw(s2), S.tms(s3), S.mw(s3)) -> S.Rv(b3, c2, ds, S.tms(s), S.mw(s), S.tms(s3), S.mw(s3))}(S.als(s2), S.als(s3), p, r1) : S.Rv(S.als(s), S.als(s3), ds, S.tms(s), S.mw(s), S.tms(s3), S.mw(s3)))}
    case S.Res.stuck{+w, k, r1}:
      S.Res.stuck{w, (%ek : K.KP(Nv.Book.code(ds), _, Cd.Step.stuck{}, w); k : K.KP(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.stuck{}, w)),
        (%ea : Gh.Imp(_, Ev.Stk(ds, S.tms(s))); By.bool(S.als(s2), b2 => @p2: S.Rv(b2, b2, ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2)) -> @q: Gh.Imp(b2, Ev.Stk(ds, S.tms(s2))) -> Gh.Imp(b2, Ev.Stk(ds, S.tms(s))), p2 => q => Kt.stk.pg(ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2), p2, q), p2 => q => {==})(p)(r1) : Gh.Imp(S.als(s), Ev.Stk(ds, S.tms(s))))}
    case S.Res.fin{+g, _, _, e}:
      K.ff(S.Res<ds, kf, s>, Equal.trans(Bool, False{}, S.isfin(s2), True{}, Equal.sym(Bool, S.isfin(s2), False{}, nf2), Equal.cong(S.Cf, Bool, z => S.isfin(z), s2, S.Cf.ret{g, Nil{}}, e)))

# Variables
# ---------

def var.eq(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +i: Nat, +es: Gh.G, +fs: List<&2, S.Fr>, -t: Maybe<&2, Bool>, e: {List.get(&2, Bool, Gh.tns(es), i) == t : Maybe<&2, Bool>}) ->
  {N.St(Nv.Out.code(Nv.Var.out(i, t)), P.en1(P.pick(N.ms(Nv.Var.out(i, t)), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)) == S.kst(ds, S.Cf.ev{Bk.Term.Var{i}, es, fs}, kf) : Cd.Step}:
  %e : {N.St(Nv.Out.code(Nv.Var.out(i, _)), P.en1(P.pick(N.ms(Nv.Var.out(i, _)), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)) == S.kst(ds, S.Cf.ev{Bk.Term.Var{i}, es, fs}, kf) : Cd.Step}
  {==}

# the variable's value goes to the code c
def var.open(+i: Nat, +es: Gh.G, +sg: Nm.Trie<Nv.Sig>, +c: Cd.Code, -kd: List<&2, Cd.Def>, -fs: List<&2, Cd.Frame>) -> K.KR(kd, N.St(Cd.Code.open{Nv.Atom.e(), c}, P.en1(P.pick(Nv.Mask.one(i), Gh.val(sg, es))), fs), N.St(c, Cd.Val.con{Cd.Val.con{Gh.val(sg, Gh.ng(es, i)), Cd.Val.nil{}}, Cd.Val.con{Gh.val(sg, Gh.ng(es, i)), Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}}, fs)):
  %Equal.sym(Cd.Val, P.pick(Nv.Mask.one(i), Gh.val(sg, es)), Cd.Val.con{P.nthv(i, Gh.val(sg, es)), Cd.Val.nil{}}, P.pick.one(i, Gh.val(sg, es))) :
    K.KR(kd, N.St(Cd.Code.open{Nv.Atom.e(), c}, P.en1(_), fs), N.St(c, Cd.Val.con{Cd.Val.con{Gh.val(sg, Gh.ng(es, i)), Cd.Val.nil{}}, Cd.Val.con{Gh.val(sg, Gh.ng(es, i)), Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}}, fs))
  %Equal.sym(Cd.Val, Gh.val(sg, Gh.ng(es, i)), P.nthv(i, Gh.val(sg, es)), Gh.ng.val(es, i, sg)) :
    K.KR(kd, N.St(Cd.Code.open{Nv.Atom.e(), c}, P.en1(Cd.Val.con{P.nthv(i, Gh.val(sg, es)), Cd.Val.nil{}}), fs), N.St(c, Cd.Val.con{Cd.Val.con{_, Cd.Val.nil{}}, Cd.Val.con{_, Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}}, fs))
  (1n, {==})

def ev.var(t: Maybe<&2, Bool>, +i: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +e: {List.get(&2, Bool, Gh.tns(es), i) == t : Maybe<&2, Bool>}) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Var{i}, es, fs}>:
  match t:
    case Some{False{}}:
      +g = Gh.ng(es, i)
      +s = {S.Cf.ev{Bk.Term.Var{i}, es, fs} : S.Cf}
      S.Res.go{S.Cf.ret{g, fs}, {==}, (Gh.ng.full(es, i, ds, hs, e), Gh.ng.wf(es, i, ds, hs), hf),
        K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)),
        Bd.bl(K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), ds, s, S.Cf.ret{g, fs}, kf, Bd.ret(fs, ds, kf, Gh.val(Nv.Sigs.of(ds), g), El.Env.sub(Gh.te(es), i), hf, (%Gh.ng.tm(es, i) : Wd.Vb(Gh.val(Nv.Sigs.of(ds), g), _); Wd.val(g, ds, Nv.Sigs.of(ds), Gh.ng.wf(es, i, ds, hs)) : Wd.Vb(Gh.val(Nv.Sigs.of(ds), g), El.Env.sub(Gh.te(es), i))))),
        (%var.eq(ds, kf, i, es, fs, t, e) : K.KE(Nv.Book.code(ds), _, Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)));
          K.ke.pre(Nv.Book.code(ds), N.St(Cd.Code.open{Nv.Atom.e(), Cd.Code.ret{Cd.Atom.loc{1n}}}, P.en1(P.pick(Nv.Mask.one(i), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)), N.St(Cd.Code.ret{Cd.Atom.loc{1n}}, Cd.Val.con{Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), Cd.Val.nil{}}, Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}}, S.kfs(Nv.Sigs.of(ds), fs, kf)), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)),
            var.open(i, es, Nv.Sigs.of(ds), Cd.Code.ret{Cd.Atom.loc{1n}}, Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf)), (0n, {==})) : K.KE(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)))),
        S3.rv.lift(ds, fs, hf, El.Env.sub(Gh.te(es), i), S.mw(s), Gh.tm(g), S.fw(fs), Cx.Pg.same{Equal.sym(Bk.Term, Gh.tm(g), El.Env.sub(Gh.te(es), i), Gh.ng.tm(es, i)), Wt.nw(Wt.gws(es), i), {==}})}
    case Some{True{}}:
      +g = Gh.ng(es, i)
      +s = {S.Cf.ev{Bk.Term.Var{i}, es, fs} : S.Cf}
      S3.go.raw(ds, kf, s, g, fs, {==}, Gh.ng.wf(es, i, ds, hs), hf,
        K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)),
        Bd.ret(fs, ds, kf, Gh.val(Nv.Sigs.of(ds), g), El.Env.sub(Gh.te(es), i), hf, (%Gh.ng.tm(es, i) : Wd.Vb(Gh.val(Nv.Sigs.of(ds), g), _); Wd.val(g, ds, Nv.Sigs.of(ds), Gh.ng.wf(es, i, ds, hs)) : Wd.Vb(Gh.val(Nv.Sigs.of(ds), g), El.Env.sub(Gh.te(es), i)))),
        (%var.eq(ds, kf, i, es, fs, t, e) : K.KE(Nv.Book.code(ds), _, Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)));
          K.ke.pre(Nv.Book.code(ds), N.St(Cd.Code.open{Nv.Atom.e(), Cd.Code.eval{Cd.Atom.loc{1n}}}, P.en1(P.pick(Nv.Mask.one(i), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)), N.St(Cd.Code.eval{Cd.Atom.loc{1n}}, Cd.Val.con{Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), Cd.Val.nil{}}, Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}}, S.kfs(Nv.Sigs.of(ds), fs, kf)), Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)),
            var.open(i, es, Nv.Sigs.of(ds), Cd.Code.eval{Cd.Atom.loc{1n}}, Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf)), (0n, {==})) : K.KE(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)))),
        S3.rv.lift(ds, fs, hf, El.Env.sub(Gh.te(es), i), S.mw(s), Gh.tm(g), Nat.add(Wt.gw(g), S.fw(fs)), Cx.Pg.same{Equal.sym(Bk.Term, Gh.tm(g), El.Env.sub(Gh.te(es), i), Gh.ng.tm(es, i)), 0n, Equal.cong(Nat, Nat, n => 1n+Nat.add(n, S.fw(fs)), Wt.nw(Wt.gws(es), i), Wt.gw(Gh.ng(es, i)), Equal.sym(Nat, Wt.gw(Gh.ng(es, i)), Wt.nw(Wt.gws(es), i), Wt.ng.w(es, i)))}))
    case None{}:
      +s = {S.Cf.ev{Bk.Term.Var{i}, es, fs} : S.Cf}
      S.Res.stuck{0n, (%var.eq(ds, kf, i, es, fs, t, e) : K.KR(Nv.Book.code(ds), _, Cd.Step.stuck{}); (1n, {==}) : K.KR(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.stuck{})),
        S3.st.lift(ds, fs, hf, El.Env.sub(Gh.te(es), i), S3.no.stk(ds, El.Env.sub(Gh.te(es), i), {\{Tuple: +j => e2 => (%Gh.ng.tm(es, i) : E.No(ds, _); %Equal.sym(Gh.G, Gh.ng(es, i), Gh.G.bad{j}, e2) : E.No(ds, Gh.tm(_)); ({==}, {==})); \{}} : @h2: Sigma<&2, &2, Nat, j2 => {Gh.ng(es, i) == Gh.G.bad{j2} : Gh.G}> -> E.No(ds, El.Env.sub(Gh.te(es), i))}(Gh.ng.none(es, i, e))))}

# Names
# -----

def ref.eq(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, +es: Gh.G, +fs: List<&2, S.Fr>, -t: Maybe<&2, Nv.Sig>, e: {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) == t : Maybe<&2, Nv.Sig>}) ->
  {N.St(Nv.Out.code(Nv.Ref.out(k, t)), P.en1(P.pick(N.ms(Nv.Ref.out(k, t)), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)) == S.kst(ds, S.Cf.ev{Bk.Term.Ref{k}, es, fs}, kf) : Cd.Step}:
  %e : {N.St(Nv.Out.code(Nv.Ref.out(k, _)), P.en1(P.pick(N.ms(Nv.Ref.out(k, _)), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)) == S.kst(ds, S.Cf.ev{Bk.Term.Ref{k}, es, fs}, kf) : Cd.Step}
  {==}

# the walk of a def that is no function, which is one step of Eval
def run.t(-s0: Cd.Step, -t0: Bk.Term, -w0: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +k: List<&2, Word(8n)>, +v: Bk.Term, +fs: List<&2, S.Fr>, +nf: {S.isfin(s) == False{} : Bool}, +hf: S.FsOk(fs, ds),
  +hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, ht: {Nv.Term.is_fun(v) == False{} : Bool}, +w: Nat, b0: Pk.Hw(w, S.Bo(S.tms(s), kf)), k0: K.KE(Nv.Book.code(ds), S.kst(ds, s, kf), s0, w),
  +ea: {S.al(fs) == S.als(s) : Bool}, +et: {Cx.plugs(S.cx(fs), Bk.Term.Ref{k}) == S.tms(s) : Bk.Term},
  r: Kt.KW<ds, Nv.Sigs.of(ds), Nv.Book.code(ds), Some{k}, Cd.Val.nil{}, s0, t0, w0, W.WP(v, Nil{}, Nil{}), S.kfs(Nv.Sigs.of(ds), fs, kf), S.fw(fs)>) -> S.Res<ds, kf, s>:
  match r:
    case Kt.KW.leaf{+u, +es, +xs, hs, hx, k1, e}:
      Sk.to.leaf(xs, ds, kf, s, fs, nf, hf, u, es, True{}, hs, hx, w, b0, K.ke.trans(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Pd.stE(Nv.Sigs.of(ds), u, es, Pd.apf(Nv.Sigs.of(ds), xs, S.kfs(Nv.Sigs.of(ds), fs, kf))), w, 0n, k0, k1),
        Sk.rv.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), Bk.Term.Ref{k}), S.mw(s), Cx.plugs(S.cx(fs), El.Term.spine(Pd.agx(xs), El.Term.subst(u, Gh.te(es), 0n))), Wt.uw(u, Wt.gws(es), Pd.wX(xs, S.fw(fs))), S.al(fs), ea, et,
          S3.rv.lift(ds, fs, hf, Bk.Term.Ref{k}, S.mw(s), El.Term.spine(Pd.agx(xs), El.Term.subst(u, Gh.te(es), 0n)), Wt.uw(u, Wt.gws(es), Pd.wX(xs, S.fw(fs))),
            Cx.Pg.steps{0n, Sk.leaf.ref(ds, k, v, hb, u, Gh.te(es), Pd.agx(xs), e)})))
    case Kt.KW.wait{+u, +es, _, _, _, e}:
      K.ff(S.Res<ds, kf, s>, Equal.trans(Bool, False{}, Ar.is_wait(W.WP(v, Nil{}, Nil{})), True{}, Equal.sym(Bool, Ar.is_wait(W.WP(v, Nil{}, Nil{})), False{}, Kd.run.waits(v, ht)), Equal.cong(W.WR, Bool, z => Ar.is_wait(z), W.WP(v, Nil{}, Nil{}), W.WR.waits{u, Gh.te(es)}, e)))
    case Kt.KW.none{k1, e}:
      S.Res.stuck{w, K.kp.trans(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Cd.Step.stuck{}, w, 0n, K.ke.kp(Nv.Book.code(ds), S.kst(ds, s, kf), s0, w, k0), k1),
        Sk.st.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), Bk.Term.Ref{k}), ea, et, S3.st.lift(ds, fs, hf, Bk.Term.Ref{k}, S3.no.stk(ds, Bk.Term.Ref{k}, Sk.none.ref(ds, k, v, hb, e))))}

def ev.ref(m: Maybe<Bk.Term>, +k: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +e: {Gh.bod(El.Book.get(ds, k)) == m : Maybe<Bk.Term>}) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Ref{k}, es, fs}>:
  match m:
    case Some{+v}:
      By.bool.of(Nv.Term.is_fun(v), tk => S.Res<ds, kf, S.Cf.ev{Bk.Term.Ref{k}, es, fs}>, +ht => (+s2 = {S.Cf.ev{Bk.Term.Ref{k}, es, fs} : S.Cf}; +g = {Gh.G.ref{k, v} : Gh.G}; S3.go.x(ds, kf, s2, S.Cf.ret{g, fs}, {==}, ({==}, (e, ht), hf), Pk.kb.kv(Nv.Book.code(ds), S.kst(ds, s2, kf), Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf), S.Bo(S.tms(s2), kf), (%ref.eq(ds, kf, k, es, fs, Some{Nv.Sig.of(True{}, Nv.Term.arity(v))}, (%ht : {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) == Some{Nv.Sig.of(_, Nv.Term.arity(v))} : Maybe<&2, Nv.Sig>}; Rk.sig.at(ds, k, Some{v}, e) : {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) == Some{Nv.Sig.of(True{}, Nv.Term.arity(v))} : Maybe<&2, Nv.Sig>})) : K.KV(Nv.Book.code(ds), _, Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)); {\{Some: \{Succ: _ => Rk.glo.k(Nv.Book.code(ds), k, P.en1(Cd.Val.nil{}), S.kfs(Nv.Sigs.of(ds), fs, kf), Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), Sg.glo.val(ds, k, v, e, ht)); \{Zero: Rk.glo.k(Nv.Book.code(ds), k, P.en1(Cd.Val.nil{}), S.kfs(Nv.Sigs.of(ds), fs, kf), Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), Sg.glo.val(ds, k, v, e, ht)); \{}}}; \{None: Rk.glo.k(Nv.Book.code(ds), k, P.en1(Cd.Val.nil{}), S.kfs(Nv.Sigs.of(ds), fs, kf), Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), Sg.glo.val(ds, k, v, e, ht)); \{}}} : @n2: Maybe<&2, Nat> -> K.KV(Nv.Book.code(ds), N.St(Nv.Out.code(Nv.Ref.out(k, Some{Nv.Sig.of(True{}, n2)})), P.en1(P.pick(N.ms(Nv.Ref.out(k, Some{Nv.Sig.of(True{}, n2)})), Gh.val(Nv.Sigs.of(ds), es))), S.kfs(Nv.Sigs.of(ds), fs, kf)), Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), S.kfs(Nv.Sigs.of(ds), fs, kf))}(Nv.Term.arity(v)) : K.KV(Nv.Book.code(ds), S.kst(ds, s2, kf), Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf))), Bd.ret(fs, ds, kf, Gh.val(Nv.Sigs.of(ds), g), Bk.Term.Ref{k}, hf, {==})), S3.rv.lift(ds, fs, hf, Bk.Term.Ref{k}, S.mw(s2), Bk.Term.Ref{k}, S.fw(fs), Cx.Pg.same{{==}, 0n, {==}}))), +ht => (+s2 = {S.Cf.ev{Bk.Term.Ref{k}, es, fs} : S.Cf}; +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf); +p = {Pd.Pn.args{Nil{}} : Pd.Pn}; +w0 = Kt.uwP(v, Gh.G.nil{}, p, Nil{}, S.fw(fs)); +s0 = Pd.stP(Nv.Sigs.of(ds), v, Gh.G.nil{}, Some{k}, Cd.Val.nil{}, Nil{}, p, kf2); run.t(s0, El.Term.subst(v, Nil{}, 0n), w0, ds, kf, s2, k, v, fs, {==}, hf, e, ht, Sp.Frames.words(kf2), Bd.only(fs, ds, kf, Bk.Term.Ref{k}, hf), (%ref.eq(ds, kf, k, es, fs, Some{Nv.Sig.run{}}, (%Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))}, Rk.sig.at(ds, k, Some{v}, e)) : {_ == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>}; (%Equal.sym(Bool, Nv.Term.is_fun(v), False{}, ht) : {Some{Nv.Sig.of(_, Nv.Term.arity(v))} == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>}; {==} : {Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))} == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>}) : {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>})) : K.KE(Nv.Book.code(ds), _, s0, Sp.Frames.words(kf2)); (+o = Pd.OU(Nv.Sigs.of(ds), v, Gh.G.nil{}, Some{k}, Nil{}); +E = {Cd.Val.con{Cd.Val.nil{}, Cd.Val.con{Cd.Val.nil{}, Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}}} : Cd.Val}; %Equal.sym(Cd.Val, P.pick(N.ms(o), Cd.Val.nil{}), Cd.Val.nil{}, Mk.le.pick(N.ms(o), Mk.ms.le(v, Nv.Sigs.of(ds), Nil{}, Some{k}, None{}, Nil{}))) : K.KE(Nv.Book.code(ds), N.St(Cd.Code.jump{k}, P.en1(Cd.Val.nil{}), kf2), N.St(Nv.Out.code(o), P.env2(Nil{}, Some{k}, Cd.Val.nil{}, _, Cd.Val.nil{}), kf2), Sp.Frames.words(kf2)); (1n, (%Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Nv.Book.code(ds), k), Some{Cd.Def.run{k, Sg.rcode(Nv.Sigs.of(ds), k, v)}}, Sg.find.run(ds, k, v, e, ht)) : {K.At.add(Some{Sp.Frames.words(kf2)}, K.path(1n, Nv.Book.code(ds), Cd.Step.jump(_, kf2))) == K.At{N.St(Nv.Out.code(o), E, kf2), Sp.Frames.words(kf2)} : K.At}; {==} : {K.path(2n, Nv.Book.code(ds), N.St(Cd.Code.jump{k}, P.en1(Cd.Val.nil{}), kf2)) == K.At{N.St(Nv.Out.code(o), E, kf2), Sp.Frames.words(kf2)} : K.At}))) : K.KE(Nv.Book.code(ds), S.kst(ds, s2, kf), s0, Sp.Frames.words(kf2))), {==}, {==}, Kb.kw(v, ds, Nv.Sigs.of(ds), Nv.Book.code(ds), Some{k}, Cd.Val.nil{}, Nil{}, kf2, S.fw(fs), w0, Gh.G.nil{}, p, {==}, {==}, {==}, Kb.mw.is(v, Gh.G.nil{}, p, Nil{}, S.fw(fs)), {==}, {==}))))
    case None{}:
      +s = {S.Cf.ev{Bk.Term.Ref{k}, es, fs} : S.Cf}
      S.Res.stuck{0n, (%ref.eq(ds, kf, k, es, fs, m, Rk.sig.at(ds, k, m, e)) : K.KR(Nv.Book.code(ds), _, Cd.Step.stuck{}); (1n, {==}) : K.KR(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.stuck{})),
        S3.st.lift(ds, fs, hf, Bk.Term.Ref{k}, S3.no.stk(ds, Bk.Term.Ref{k}, (+w = {{\{None: e2 => h2 => (%Equal.sym(Maybe<Bk.Def>, El.Book.get(ds, k), None{}, e2) : {El.Eval.callWalk.def(_, Nil{}) == None{} : Maybe<Maybe<Bk.Term>>}; {==}); \{Some: \{Bk.Def: _ => _ => v2 => _ => e2 => h2 => Cx.tm.no({El.Eval.callWalk(ds, Bk.Term.Ref{k}) == None{} : Maybe<Maybe<Bk.Term>>}, v2, Equal.sym(Maybe<Bk.Term>, Some{v2}, None{}, h2)); \{}}; \{}}} : @m2: Maybe<Bk.Def> -> @e2: {El.Book.get(ds, k) == m2 : Maybe<Bk.Def>} -> @h2: {Gh.bod(m2) == None{} : Maybe<Bk.Term>} -> {El.Eval.callWalk(ds, Bk.Term.Ref{k}) == None{} : Maybe<Maybe<Bk.Term>>}}(El.Book.get(ds, k), {==}, e) : {El.Eval.callWalk(ds, Bk.Term.Ref{k}) == None{} : Maybe<Maybe<Bk.Term>>}}; ((%Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.Ref{k}), None{}, w) : {El.Eval.call.if(True{}, _) == None{} : Maybe<Bk.Term>}; {==} : {El.Eval.step(ds, Bk.Term.Ref{k}) == None{} : Maybe<Bk.Term>}), (%Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.Ref{k}), None{}, w) : {El.Eval.waits(_) == False{} : Bool}; {==} : {El.Eval.vals(ds, Bk.Term.Ref{k}, False{}) == False{} : Bool})))))}
