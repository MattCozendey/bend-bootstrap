# Naive: an application runs
# ==========================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./pick.bend as P
import ./nodes.bend as N
import ./nodes4.bend as L
import ./ghost.bend as Gh
import ./weight.bend as Wt
import ./walk.bend as W
import ./ctx.bend as Cx
import ./pend.bend as Pd
import ./kwt.bend as Kt
import ./mask.bend as Mk
import ./kwb.bend as Kb
import ./raw.bend as Rw
import ./rawk.bend as Rk
import ./state.bend as S
import ./peak.bend as Pk
import ./bound.bend as Bd
import ../../../Shared/proofs/lin.bend as Li
import ./size.bend as Si
import ./state3.bend as S3
import ./simk.bend as Sk
import ./simc.bend as Sc
import ./enter.bend as En
import ./state2.bend as S2
import ./simf.bend as Sf
import ./spine.bend as Sn
import ./simsa.bend as Sz
import ../../../Shared/proofs/kit.bend as Ki
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/split.bend as Spl
import ./arity.bend as Ari
import ../../../Shared/proofs/arith.bend as Ari2
import ./sigs.bend as Sig
import ./terms.bend as Te
import ../../Prims/proofs/terms.bend as Te2
import ../../Flat/proofs/terms.bend as Te3

# The argument is a variable
# --------------------------

# one step or more of Kb.arg.k, with no argument that waits

def var.w(d: Bool, +f: Bk.Term, +ws: List<&2, Nat>, +n: Nat, +a: Nat, +b: Nat, eb: {Nat.add(n, a) == b : Nat}) ->
  Sigma<&2, &2, Nat, k => {4n+Wt.uw(f, ws, Sd.Nat.if(d, 2n+a, 2n+Nat.add(n, 2n+a))) == 1n+Nat.add(k, 1n+Wt.uw(f, ws, 3n+Sd.Nat.if(d, a, b))) : Nat}>:
  match d:
    case True{}:
      (1n, Equal.sym(Nat, 3n+Wt.uw(f, ws, 3n+a), 4n+Wt.uw(f, ws, 2n+a), (%Wt.uw.s(f, ws, 2n+a) : {3n+Wt.uw(f, ws, 3n+a) == 3n+_ : Nat}; {==})))
    case False{}:
      -t1 = Nat.add(n, 2n+a)
      (3n, (%eb : {4n+Wt.uw(f, ws, 2n+t1) == 5n+Wt.uw(f, ws, 3n+_) : Nat};
        (%Equal.sym(Nat, t1, 2n+Nat.add(n, a), (%Ki.add.succ(n, a) : {t1 == 1n+_ : Nat}; Ki.add.succ(n, 1n+a))) :
          {4n+Wt.uw(f, ws, 2n+_) == 5n+Wt.uw(f, ws, 3n+Nat.add(n, a)) : Nat};
          %Wt.uw.s(f, ws, 3n+Nat.add(n, a)) : {4n+Wt.uw(f, ws, 4n+Nat.add(n, a)) == 4n+_ : Nat}
          {==}
          : {4n+Wt.uw(f, ws, 2n+t1) == 5n+Wt.uw(f, ws, 3n+Nat.add(n, a)) : Nat})
        : {4n+Wt.uw(f, ws, 2n+t1) == 5n+Wt.uw(f, ws, 3n+b) : Nat}))

def call0(q: Bk.Quan, +x: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +k: List<&2, Word(8n)>, +v: Bk.Term, +hd: S.DefOk(ds, k, v), +em: {Nv.Call.mode(El.Term.takes(El.Term.head(Bk.Term.Ref{k})), Cd.Quan.is_dead(q), x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}, -r: Nat, +ef: {S.spn(S.xo(Nv.Sigs.of(ds), Bk.Term.Ref{k}, es)) == Nv.Spine.of{k, Nil{}, 1n+r} : Nv.Spine}) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.App{q, Bk.Term.Ref{k}, x}, es, fs}>:
  match q:
    case Bk.Quan.Q0{}:
      +t4: S.Cf = S.Cf.ev{Te2.App.Q0(k, x), es, fs}
      +t2 = Nv.Book.code(ds)
      +t1 = Nv.Sigs.of(ds)
      +f = {Bk.Term.Ref{k} : Bk.Term}
      +s = {S.Cf.ev{Bk.Term.App{q, f, x}, es, fs} : S.Cf}
      +g = Rw.RAW(ds, x, es)
      +A = {Gh.G.arg{q, g, Gh.G.nil{}} : Gh.G}
      +kf2 = S.kfs(t1, fs, kf)
      +T = Cd.Step.call(Te.find.code(ds, k), Gh.vl(t1, A), kf2)
      +F1 = {Con{Cd.Frame{Cd.Code.call{k, [Nv.Atom.flag(True{}), Cd.Atom.loc{0n}]}, Cd.Val.nil{}}, kf2} : List<&2, Cd.Frame>}
      +t3 = Rk.RS(ds, x, es, F1)
      +x0 = Gh.subst.te(x, es)
      +tt = {Bk.Term.App{q, f, x0} : Bk.Term}
      +B = S.Bo(S.tms(s), kf)
      {\{Tuple: +w => \{Tuple: k0 => b0 => (+s3 = {t4 : S.Cf}; +g2 = Rw.RAW(ds, x, es); +A = {Gh.G.arg{Bk.Quan.Q0{}, g2, Gh.G.nil{}} : Gh.G}; +kf22 = S.kfs(t1, fs, kf); +hr = {({==}, Rw.raw.wf(x, ds, es, hs), {==}) : Gh.wa(A, ds)}; Sc.cal.k(ds, kf, s3, k, v, A, fs, En.call(ds, k, v, Bk.Quan.Q0{}, g2, Gh.G.nil{}, kf22, S.fw(fs), hd, hr, S2.nl(Gh.G.nil{}, v, S2.df.f(ds, k, v, hd), {==})), {==}, hf, hd, hr, S3.ref.vl(k, v, ds, hd), w, b0, K.ke.kp(t2, S.kst(ds, s3, kf), Cd.Step.call(Te.find.code(ds, k), Gh.vl(t1, A), kf22), w, k0), {==}, Equal.cong(Bk.Term, Bk.Term, z => Cx.plugs(S.cx(fs), Te2.App.Q0(k, z)), Gh.tm(g2), Gh.subst.te(x, es), Rw.raw.tm(x, ds, es)), 6n, {==})); \{}}; \{}} : @h2: Pk.KB(t2, S.kst(ds, t4, kf), Cd.Step.call(Te.find.code(ds, k), Gh.vl(t1, Gh.G.arg{Bk.Quan.Q0{}, Rw.RAW(ds, x, es), Gh.G.nil{}}), S.kfs(t1, fs, kf)), S.Bo(S.tms(t4), kf)) -> S.Res<ds, kf, t4>}(Pk.kb.pre(t2, S.kst(ds, s, kf), t3, T, B, K.kr.of1(t2, S.kst(ds, s, kf), t3, (%Sn.app.run(t1, Gh.tns(es), q, f, x, em) : K.KR1(t2, Sf.ST(_, Gh.val(t1, es), kf2), t3); Sz.k.sp0(S.xo(t1, f, es), S.xo(t1, x, es), True{}, t2, Gh.val(t1, es), kf2, k, r, ef, Sz.ref.ms(Te.get.of(k, ds), k)) : K.KR1(t2, S.kst(ds, s, kf), t3))), Pk.kb.trans(t2, t3, Cd.Step.ret(Gh.val(t1, g), F1), T, B, Pk.kb.mono(t2, t3, Cd.Step.ret(Gh.val(t1, g), F1), Rk.RB(x, es, F1), B, Bd.under(fs, ds, kf, Si.sz(x0), 0n, tt, hf, Li.le([Si.sz(x0)], Nil{}, Li.P{Li.M{5n, Li.V{0n}}, Li.M{2n, Li.P{Li.C{2n}, Li.C{0n}}}}, Li.M{5n, Li.P{Li.C{1n}, Li.P{Li.C{1n}, Li.V{0n}}}}, {==})), Rk.raw.k(x, ds, es, F1, hs)), (K.rw(Gh.vl(t1, A), kf2), (0n, {==}), (%Rw.raw.tm(x, ds, es) : Pk.Hw(K.rw(Gh.vl(t1, A), kf2), S.Bo(Cx.plugs(S.cx(fs), Bk.Term.App{q, f, _}), kf)); Bd.call(fs, ds, kf, A, k, hf, ({==}, Rw.raw.wf(x, ds, es, hs), {==})) : Pk.Hw(K.rw(Gh.vl(t1, A), kf2), B))))))
    case Bk.Quan.Q1{}:
      +t5 = Nv.Sigs.of(ds)
      +f = {Bk.Term.Ref{k} : Bk.Term}
      +s = {S.Cf.ev{Bk.Term.App{q, f, x}, es, fs} : S.Cf}
      +s2 = {S.Cf.ev{x, es, Con{S.Fr.fun0{q, k, v}, fs}} : S.Cf}
      +kf2 = S.kfs(t5, fs, kf)
      Sf.go.same(ds, kf, s, s2, fs, hf, El.Term.subst(Bk.Term.App{q, f, x}, Gh.te(es), 0n), {==}, (hs, (({==}, hd), hf)),
        (%Sn.app.run(t5, Gh.tns(es), q, f, x, em) : K.KR1(Nv.Book.code(ds), Sf.ST(_, Gh.val(t5, es), kf2), S.kst(ds, s2, kf));
          Sz.k.sp0(S.xo(t5, f, es), S.xo(t5, x, es), False{}, Nv.Book.code(ds), Gh.val(t5, es), kf2, k, r, ef, Sz.ref.ms(Te.get.of(k, ds), k)) : K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf))),
        {==}, {==}, 5n, {==}, {==}, {==})
    case Bk.Quan.Q2{}:
      +t6 = Nv.Sigs.of(ds)
      +f = {Bk.Term.Ref{k} : Bk.Term}
      +s = {S.Cf.ev{Bk.Term.App{q, f, x}, es, fs} : S.Cf}
      +s2 = {S.Cf.ev{x, es, Con{S.Fr.fun0{q, k, v}, fs}} : S.Cf}
      +kf2 = S.kfs(t6, fs, kf)
      Sf.go.same(ds, kf, s, s2, fs, hf, El.Term.subst(Bk.Term.App{q, f, x}, Gh.te(es), 0n), {==}, (hs, (({==}, hd), hf)),
        (%Sn.app.run(t6, Gh.tns(es), q, f, x, em) : K.KR1(Nv.Book.code(ds), Sf.ST(_, Gh.val(t6, es), kf2), S.kst(ds, s2, kf));
          Sz.k.sp0(S.xo(t6, f, es), S.xo(t6, x, es), False{}, Nv.Book.code(ds), Gh.val(t6, es), kf2, k, r, ef, Sz.ref.ms(Te.get.of(k, ds), k)) : K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf))),
        {==}, {==}, 5n, {==}, {==}, {==})

def ev.app(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), c: Mk.CV<Te.takes.head(f), Cd.Quan.is_dead(q), x, Gh.tns(es)>) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.App{q, f, x}, es, fs}>:
  match c:
    case Mk.CV.run{+e, _}:
      +t8 = El.Term.subst(Bk.Term.App{q, f, x}, Gh.te(es), 0n)
      +t4: S.Cf = S.Cf.ev{Bk.Term.App{q, f, x}, es, fs}
      +t3 = Nv.Book.code(ds)
      +t2 = Cd.Quan.is_dead(q)
      +t1 = Nv.Sigs.of(ds)
      +t10 = S.xo(t1, x, es)
      +t5 = S.xo(t1, f, es)
      {\{Sn.RP.of: +k => +b => +r => +ef => _ => (-t7: Nv.Sig = Nv.Sig.fun{Nat.add(S.bln(b), 1n+r)}; (-t6 = Sz.DN(ds, k, S.bln(b)); {\{Nil: +ef2 => \{Tuple: v2 => \{Tuple: hd2 => _ => (+e2 = {Equal.sym(Bk.Term, Bk.Term.Ref{k}, f, Sz.zero.is(f, t1, Gh.tns(es), S.spn(t5), k, 1n+r, Sn.sv(f, t1, Gh.tns(es)), ef2)) : {f == Bk.Term.Ref{k} : Bk.Term}}; %Equal.sym(Bk.Term, f, Bk.Term.Ref{k}, e2) : S.Res<ds, kf, S.Cf.ev{Bk.Term.App{q, _, x}, es, fs}>; call0(q, x, ds, kf, es, fs, hs, hf, k, v2, hd2, (%e2 : {Nv.Call.mode(El.Term.takes(El.Term.head(_)), t2, x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}; e : {Nv.Call.mode(El.Term.takes(El.Term.head(Bk.Term.Ref{k})), t2, x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}), r, (%e2 : {S.spn(S.xo(t1, _, es)) == Nv.Spine.of{k, Nil{}, 1n+r} : Nv.Spine}; ef2 : {S.spn(S.xo(t1, Bk.Term.Ref{k}, es)) == Nv.Spine.of{k, Nil{}, 1n+r} : Nv.Spine}))); \{}}; \{}}; \{Con: +d0 => +b0 => +ef2 => \{Tuple: +v2 => \{Tuple: hd2 => fw => (+s32 = {t4 : S.Cf}; +rest = {[S.SI{q, x}] : List<&2, S.SI>}; +s22 = {S.Cf.sa{f, es, k, v2, rest, fs} : S.Cf}; +dd = t2; +of = t5; +ox = t10; +VS = Gh.val(t1, es); +kf22 = S.kfs(t1, fs, kf); +B = {Con{d0, b0} : List<&2, Bool>}; Sf.go.same(ds, kf, s32, s22, fs, hf, t8, {==}, (hd2, hs, hf, (d0, b0, 1n+r, ef2, (%Equal.sym(Nat, Nat.add(S.bln(b0), 1n), 1n+S.bln(b0), (%Ki.add.zero(S.bln(b0)) : {Nat.add(S.bln(b0), 1n) == 1n+_ : Nat}; Ki.add.succ(S.bln(b0), 0n))) : S.Few(_, v2); fw))), (%Sn.app.run(t1, Gh.tns(es), q, f, x, e) : K.KR1(t3, Sf.ST(_, VS, kf22), S.kst(ds, s22, kf)); (%Equal.sym(List<&2, Bool>, S.spd(S.spn(of)), B, (%ef2 : {S.spd(S.spn(of)) == S.spd(_) : List<&2, Bool>}; {==})) : K.KR1(t3, Sf.ST(Sn.AO(dd, of, ox), VS, kf22), N.St(S.ac(of), S.xe(of, VS), Con{Sz.WF(Nv.Spine.next(), dd, ox, VS), Con{Sz.CF(k, Con{dd, _}), kf22}})); Sz.k.sp1(of, ox, dd, t3, VS, kf22, k, d0, b0, r, ef2) : K.KR1(t3, Sf.ST(Sn.AO(dd, of, ox), VS, kf22), S.kst(ds, s22, kf))) : K.KR1(t3, S.kst(ds, s32, kf), S.kst(ds, s22, kf))), {==}, {==}, 1n, Sz.sa.w1(t2, f, x, Wt.gws(es), S.fw(fs)), {==}, {==})); \{}}; \{}}; \{}}} : @b2: List<&2, Bool> -> @+ef2: {S.spn(t5) == Nv.Spine.of{k, b2, 1n+r} : Nv.Spine} -> @d2: Sz.DN(ds, k, S.bln(b2)) -> S.Res<ds, kf, t4>}(b, ef, {\{Some: +v => eb2 => e5 => Spl.bool.of(Nv.Term.is_fun(v), tk => @+e3: {Some{Nv.Sig.of(tk, Nv.Term.arity(v))} == Some{t7} : Maybe<&2, Nv.Sig>} -> t6, +et => +e3 => (v, (eb2, et), Spl.nat(S.bln(b), n2 => @e2: {Some{Nv.Sig.of(True{}, Nv.Term.arity(v))} == Some{Nv.Sig.fun{Nat.add(n2, 1n+r)}} : Maybe<&2, Nv.Sig>} -> S.Few(n2, v), e2 => {==}, +p => e2 => (-t9 = Nat.add(p, 1n+r); {\{Some: \{Succ: +m2 => e4 => (+l = {1n+Nat.min(m2, 18n) : Nat}; Ki.p2.fst(Ki.Yes(Nat.is_lt(1n+p, 1n+m2)), Ki.Yes(Nat.is_lt(1n+p, 19n)), Ari.lt.min(1n+p, 1n+m2, 19n, (%Equal.sym(Nat, l, 1n+Nat.add(1n+p, r), (%Ki.add.succ(p, r) : {l == 1n+_ : Nat}; %e4 : {Sz.sg.n(Some{Nv.Sig.fun{l}}) == Sz.sg.n(_) : Nat}; {==})) : Ki.Yes(Nat.is_lt(1n+p, _)); Ari2.lt.sum(1n+p, r) : Ki.Yes(Nat.is_lt(1n+p, l)))))); \{Zero: e4 => Ki.ff(Ki.Yes(Ari.few(Some{0n}, 1n+p)), Equal.trans(Bool, False{}, Nat.is_lt(1n, 1n+t9), True{}, (%e4 : {Nat.is_lt(1n, Sz.sg.n(Some{Nv.Sig.fun{1n}})) == Nat.is_lt(1n, Sz.sg.n(_)) : Bool}; {==}), (%Equal.sym(Nat, t9, 1n+Nat.add(p, r), Ki.add.succ(p, r)) : Ki.Yes(Nat.is_lt(0n, _)); {==} : Ki.Yes(Nat.is_lt(1n, 1n+t9))))); \{}}}; \{None: e4 => {==}; \{}}} : @a2: Maybe<&2, Nat> -> @e4: {Some{Nv.Sig.of(True{}, a2)} == Some{Nv.Sig.fun{1n+t9}} : Maybe<&2, Nv.Sig>} -> Ki.Yes(Ari.few(a2, 1n+p))}(Nv.Term.arity(v), e2)))(e3)), et => e3 => Ki.ff(t6, (%e3 : {Sz.sg.is(Some{Nv.Sig.run{}}) == Sz.sg.is(_) : Bool}; {==})))(e5); \{None: eb2 => e5 => Ki.ff(t6, (%e5 : {Sz.sg.is(None{}) == Sz.sg.is(_) : Bool}; {==})); \{}}} : @m3: Maybe<Bk.Term> -> @eb2: {Gh.bod(El.Book.get(ds, k)) == m3 : Maybe<Bk.Term>} -> @e5: {Sig.sgm(m3) == Some{t7} : Maybe<&2, Nv.Sig>} -> t6}(Gh.bod(El.Book.get(ds, k)), {==}, (%Sig.sig.get(ds, k) : {_ == Some{t7} : Maybe<&2, Nv.Sig>}; Sn.spg(f, t1, Gh.tns(es), k, b, 1n+r, ef)))))); \{Sn.RP.no: h => _ => (+s4 = {t4 : S.Cf}; +s23 = {S.Cf.ev{f, es, Con{S.Fr.arg{q, x, es}, fs}} : S.Cf}; Sf.go.same(ds, kf, s4, s23, fs, hf, t8, {==}, (hs, (hs, hf)), (%Sn.app.run(t1, Gh.tns(es), q, f, x, e) : K.KR1(t3, Sf.ST(_, Gh.val(t1, es), S.kfs(t1, fs, kf)), S.kst(ds, s23, kf)); Sz.k.gen(t5, t10, t2, t3, Gh.val(t1, es), S.kfs(t1, fs, kf), h) : K.KR1(t3, S.kst(ds, s4, kf), S.kst(ds, s23, kf))), {==}, {==}, 3n, {==}, {==}, {==})); \{}}} : @w2: Sn.RP<S.spn(t5), S.spn(Sn.AO(t2, t5, t10)), t2> -> S.Res<ds, kf, t4>}(Sn.rp(t5, t10, t2))
    case Mk.CV.arg{+v, +t, +ex, _, +eg, er, e}:
      +t19 = Te.takes.head(f)
      +t15 = Cd.Quan.is_dead(q)
      -t14: Nv.Call = Nv.Call.arg{Kb.vof(v, t), Kb.tof(t)}
      +t12 = Nv.Book.code(ds)
      +t11 = Nv.Sigs.of(ds)
      -t18 = Pd.OU(t11, f, es, None{}, [Nv.Pend.arg{Kb.tof(t)}])
      %ex : S.Res<ds, kf, S.Cf.ev{Bk.Term.App{q, f, _}, es, fs}>
      +s = {S.Cf.ev{Te.App.Var(q, f, v), es, fs} : S.Cf}
      +p = {Pd.Pn.args{[Pd.AI{Kb.tof(t), q, Gh.ng(es, v)}]} : Pd.Pn}
      +kf2 = S.kfs(t11, fs, kf)
      +F = S.fw(fs)
      +g = Gh.ng(es, v)
      +f0 = Gh.subst.te(f, es)
      +t0 = El.Term.subst(Te.App.Var(q, f, v), Gh.te(es), 0n)
      +s1 = Pd.stP(t11, f, es, None{}, Cd.Val.nil{}, Nil{}, p, kf2)
      +R1 = W.WP(f, Gh.te(es), Pd.ag(p, Nil{}))
      +w1 = Kt.uwP(f, es, p, Nil{}, F)
      Sk.kw.f(s1, R1, ds, kf, s, t0, fs, {==}, hf, (+X = Nv.Term.out(t11, Bk.Term.Var{v}, Gh.tns(es), None{}, None{}, Nil{}); +hd = {Some{t19} : Maybe<&2, Bool>}; +o = Nv.Term.out(t11, f, Gh.tns(es), None{}, hd, [Nv.Pend.arg{Kb.tof(t)}]); +VS = Gh.val(t11, es); +d = t15; -t17 = Sf.ST(Nv.App.out(None{}, t14, d, Nil{}, o, X), VS, kf2); -t16 = Nv.Call.mode(t19, d, Bk.Term.Var{v}, Gh.tns(es)); +t13 = N.ar(d, L.argv(Kb.vof(v, t), VS), Cd.Val.nil{}); +T = Pd.stP(t11, f, es, None{}, Cd.Val.nil{}, Nil{}, Pd.Pn.args{[Pd.AI{Kb.tof(t), q, Gh.ng(es, v)}]}, kf2); %Equal.sym(Nv.Call, t16, t14, (%Kb.cva.eq(v, t) : {t16 == _ : Nv.Call}; (%Equal.sym(Bk.Term, Bk.Term.Var{v}, x, ex) : {Nv.Call.mode(t19, t15, _, Gh.tns(es)) == Mk.cva(v, t) : Nv.Call}; e : {Nv.Call.mode(t19, t15, Bk.Term.Var{v}, Gh.tns(es)) == Mk.cva(v, t) : Nv.Call}))) : K.KR1(t12, Sf.ST(Nv.App.out(None{}, _, d, Nil{}, Nv.Term.out(t11, f, Gh.tns(es), Nv.Call.in_tree(_, None{}), hd, Nv.Call.args(_, Nil{})), X), VS, kf2), T); %Kb.argv.ok(t, es, v, t11, eg) : K.KR1(t12, t17, N.St(Nv.Out.code(t18), N.en2(Cd.Val.nil{}, P.pick(N.ms(t18), VS), N.ar(d, _, Cd.Val.nil{})), kf2)); %Kb.out.hd(f, t11, Gh.tns(es), None{}, [Nv.Pend.arg{Kb.tof(t)}]) : K.KR1(t12, t17, N.St(Nv.Out.code(_), N.en2(Cd.Val.nil{}, P.pick(N.ms(_), VS), t13), kf2)); {\{Nv.Out: +s3 => +c3 => _ => _ => _ => (+l = P.pick(Nv.Call.arg.needs(Kb.vof(v, t), s3), VS); +c2 = Nv.Call.arg.code(None{}, Kb.vof(v, t), d, s3, Kb.tof(t), Nil{}, c3); +s12 = N.St(c2, N.en2(Cd.Val.nil{}, l, Cd.Val.nil{}), kf2); +s2 = N.St(c3, N.en2(Cd.Val.nil{}, P.pick(s3, VS), t13), kf2); K.kr.trans1(t12, N.St(Te3.cut.e(c2), P.en1(l), kf2), s12, s2, (0n, {==}), K.kr.of1(t12, s12, s2, L.arg.run(None{}, Cd.Val.nil{}, Kb.vof(v, t), d, s3, Kb.tof(t), Nil{}, c3, t12, VS, Cd.Val.nil{}, Cd.Val.nil{}, kf2, {==})))); \{}} : @o2: Nv.Out -> K.KR1(t12, Sf.ST(Nv.App.out(None{}, t14, d, Nil{}, o2, X), VS, kf2), N.St(Nv.Out.code(o2), N.en2(Cd.Val.nil{}, P.pick(N.ms(o2), VS), t13), kf2))}(o)), {==}, {==}, Kt.kw.map(t11, kf2, None{}, Cd.Val.nil{}, ds, t12, s1, t0, S.mw(s), R1, s1, El.Term.spine(Pd.ag(p, Nil{}), f0), w1, R1, F, K.kr.refl(t12, s1), Kb.app.same(ds, t0, El.Term.spine(Pd.ag(p, Nil{}), f0), S.mw(s), S.mw(s), w1, (%Equal.sym(Bk.Term, Gh.tm(g), El.Env.sub(Gh.te(es), v), Gh.ng.tm(es, v)) : {Bk.Term.App{q, f0, El.Env.sub(Gh.te(es), v)} == Bk.Term.App{q, f0, _} : Bk.Term}; {==}), {==}, var.w(t15, f, Wt.gws(es), Wt.nw(Wt.gws(es), v), F, Nat.add(Wt.gw(g), F), (%Equal.sym(Nat, Wt.gw(g), Wt.nw(Wt.gws(es), v), Wt.ng.w(es, v)) : {Nat.add(Wt.nw(Wt.gws(es), v), F) == Nat.add(_, F) : Nat}; {==}))), Kb.kw(f, ds, t11, t12, None{}, Cd.Val.nil{}, Nil{}, kf2, F, w1, es, p, hs, ((Kb.iok.arg(False{}, t15, t, Gh.full(g), er, Kb.full.sf(t, es, v, ds, hs, eg)), Gh.ng.wf(es, v, ds, hs)), {==}), {==}, Kb.mw.is(f, es, p, Nil{}, F), {==}, {==})))
