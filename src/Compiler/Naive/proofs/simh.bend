# Naive: an application runs
# ==========================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./calm.bend as Ca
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
import ./words.bend as Wd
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

# The argument is a variable
# --------------------------

# one step or more of Kb.arg.k, with no argument that waits
def arg.k1(o: Nv.Out, -X: Nv.Out, +v: Maybe<&2, Nat>, +t: Bool, +dead: Bool, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  K.KR1(kd, Sf.ST(Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Nil{}, o, X), vs, fs), N.St(Nv.Out.code(o), N.en2(Cd.Val.nil{}, P.pick(N.ms(o), vs), N.ar(dead, L.argv(v, vs), Cd.Val.nil{})), fs)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      +l = P.pick(Nv.Call.arg.needs(v, s), vs)
      +c2 = Nv.Call.arg.code(None{}, v, dead, s, t, Nil{}, c)
      +s1 = N.St(c2, N.en2(Cd.Val.nil{}, l, Cd.Val.nil{}), fs)
      +s2 = N.St(c, N.en2(Cd.Val.nil{}, P.pick(s, vs), N.ar(dead, L.argv(v, vs), Cd.Val.nil{})), fs)
      K.kr.trans1(kd, N.St(Cd.Code.cut{[Nv.Atom.e(), Cd.Atom.nil{}, Cd.Atom.nil{}], c2}, P.en1(l), fs), s1, s2, (0n, {==}),
        K.kr.of1(kd, s1, s2, L.arg.run(None{}, Cd.Val.nil{}, v, dead, s, t, Nil{}, c, kd, vs, Cd.Val.nil{}, Cd.Val.nil{}, fs, {==})))

def var.k1(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +v: Nat, +t: Maybe<&2, Bool>, +es: Gh.G, +fs: List<&2, Cd.Frame>, eg: {List.get(&2, Bool, Gh.tns(es), v) == t : Maybe<&2, Bool>}, e: {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), Bk.Term.Var{v}, Gh.tns(es)) == Mk.cva(v, t) : Nv.Call}) ->
  K.KR1(Nv.Book.code(ds), Pd.stE(Nv.Sigs.of(ds), Bk.Term.App{q, f, Bk.Term.Var{v}}, es, fs), Pd.stP(Nv.Sigs.of(ds), f, es, None{}, Cd.Val.nil{}, Nil{}, Pd.Pn.args{[Pd.AI{Kb.tof(t), q, Gh.ng(es, v)}]}, fs)):
  +X = Nv.Term.out(Nv.Sigs.of(ds), Bk.Term.Var{v}, Gh.tns(es), None{}, None{}, Nil{})
  +hd = {Some{El.Term.takes(El.Term.head(f))} : Maybe<&2, Bool>}
  +o = Nv.Term.out(Nv.Sigs.of(ds), f, Gh.tns(es), None{}, hd, [Nv.Pend.arg{Kb.tof(t)}])
  +VS = Gh.val(Nv.Sigs.of(ds), es)
  +d = Cd.Quan.is_dead(q)
  +T = Pd.stP(Nv.Sigs.of(ds), f, es, None{}, Cd.Val.nil{}, Nil{}, Pd.Pn.args{[Pd.AI{Kb.tof(t), q, Gh.ng(es, v)}]}, fs)
  %Equal.sym(Nv.Call, Nv.Call.mode(El.Term.takes(El.Term.head(f)), d, Bk.Term.Var{v}, Gh.tns(es)), Nv.Call.arg{Kb.vof(v, t), Kb.tof(t)},
      Equal.trans(Nv.Call, Nv.Call.mode(El.Term.takes(El.Term.head(f)), d, Bk.Term.Var{v}, Gh.tns(es)), Mk.cva(v, t), Nv.Call.arg{Kb.vof(v, t), Kb.tof(t)}, e, Kb.cva.eq(v, t))) :
    K.KR1(Nv.Book.code(ds), Sf.ST(Nv.App.out(None{}, _, d, Nil{}, Nv.Term.out(Nv.Sigs.of(ds), f, Gh.tns(es), Nv.Call.in_tree(_, None{}), hd, Nv.Call.args(_, Nil{})), X), VS, fs), T)
  %Kb.argv.ok(t, es, v, Nv.Sigs.of(ds), eg) : K.KR1(Nv.Book.code(ds), Sf.ST(Nv.App.out(None{}, Nv.Call.arg{Kb.vof(v, t), Kb.tof(t)}, d, Nil{}, o, X), VS, fs),
    N.St(Nv.Out.code(Pd.OU(Nv.Sigs.of(ds), f, es, None{}, [Nv.Pend.arg{Kb.tof(t)}])), N.en2(Cd.Val.nil{}, P.pick(N.ms(Pd.OU(Nv.Sigs.of(ds), f, es, None{}, [Nv.Pend.arg{Kb.tof(t)}])), VS), N.ar(d, _, Cd.Val.nil{})), fs))
  %Kb.out.hd(f, Nv.Sigs.of(ds), Gh.tns(es), None{}, [Nv.Pend.arg{Kb.tof(t)}]) : K.KR1(Nv.Book.code(ds), Sf.ST(Nv.App.out(None{}, Nv.Call.arg{Kb.vof(v, t), Kb.tof(t)}, d, Nil{}, o, X), VS, fs),
    N.St(Nv.Out.code(_), N.en2(Cd.Val.nil{}, P.pick(N.ms(_), VS), N.ar(d, L.argv(Kb.vof(v, t), VS), Cd.Val.nil{})), fs))
  arg.k1(o, X, Kb.vof(v, t), Kb.tof(t), d, Nv.Book.code(ds), VS, fs)

def var.w(d: Bool, +f: Bk.Term, +ws: List<&2, Nat>, +n: Nat, +a: Nat, +b: Nat, eb: {Nat.add(n, a) == b : Nat}) ->
  Sigma<&2, &2, Nat, k => {4n+Wt.uw(f, ws, Wt.ifw(d, 2n+a, 2n+Nat.add(n, 2n+a))) == 1n+Nat.add(k, 1n+Wt.uw(f, ws, 3n+Wt.ifw(d, a, b))) : Nat}>:
  match d:
    case True{}:
      (1n, Equal.sym(Nat, 3n+Wt.uw(f, ws, 3n+a), 4n+Wt.uw(f, ws, 2n+a), Equal.cong(Nat, Nat, n => 3n+n, Wt.uw(f, ws, 3n+a), 1n+Wt.uw(f, ws, 2n+a), Wt.uw.s(f, ws, 2n+a))))
    case False{}:
      (3n, (%eb : {4n+Wt.uw(f, ws, 2n+Nat.add(n, 2n+a)) == 5n+Wt.uw(f, ws, 3n+_) : Nat};
        (%Equal.sym(Nat, Nat.add(n, 2n+a), 2n+Nat.add(n, a), Equal.trans(Nat, Nat.add(n, 2n+a), 1n+Nat.add(n, 1n+a), 2n+Nat.add(n, a), K.add_succ(n, 1n+a), Equal.cong(Nat, Nat, n => 1n+n, Nat.add(n, 1n+a), 1n+Nat.add(n, a), K.add_succ(n, a)))) :
          {4n+Wt.uw(f, ws, 2n+_) == 5n+Wt.uw(f, ws, 3n+Nat.add(n, a)) : Nat};
          Equal.cong(Nat, Nat, n => 4n+n, Wt.uw(f, ws, 4n+Nat.add(n, a)), 1n+Wt.uw(f, ws, 3n+Nat.add(n, a)), Wt.uw.s(f, ws, 3n+Nat.add(n, a)))
          : {4n+Wt.uw(f, ws, 2n+Nat.add(n, 2n+a)) == 5n+Wt.uw(f, ws, 3n+Nat.add(n, a)) : Nat})
        : {4n+Wt.uw(f, ws, 2n+Nat.add(n, 2n+a)) == 5n+Wt.uw(f, ws, 3n+b) : Nat}))

def app.var(+q: Bk.Quan, +f: Bk.Term, +v: Nat, +t: Maybe<&2, Bool>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +eg: {List.get(&2, Bool, Gh.tns(es), v) == t : Maybe<&2, Bool>}, er: {Bool.or(Cd.Quan.is_dead(q), Mk.is_sf(t)) == True{} : Bool}, e: {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), Bk.Term.Var{v}, Gh.tns(es)) == Mk.cva(v, t) : Nv.Call}) ->
  S.Res<ds, kf, S.Cf.ev{Bk.Term.App{q, f, Bk.Term.Var{v}}, es, fs}>:
  +s = {S.Cf.ev{Bk.Term.App{q, f, Bk.Term.Var{v}}, es, fs} : S.Cf}
  +p = {Pd.Pn.args{[Pd.AI{Kb.tof(t), q, Gh.ng(es, v)}]} : Pd.Pn}
  +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
  +F = S.fw(fs)
  +g = Gh.ng(es, v)
  +f0 = El.Term.subst(f, Gh.te(es), 0n)
  +t0 = El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, Gh.te(es), 0n)
  +s1 = Pd.stP(Nv.Sigs.of(ds), f, es, None{}, Cd.Val.nil{}, Nil{}, p, kf2)
  +R1 = W.WP(f, Gh.te(es), Pd.ag(p, Nil{}))
  +w1 = Kt.uwP(f, es, p, Nil{}, F)
  Sk.kw.f(s1, R1, ds, kf, s, t0, fs, {==}, hf, var.k1(ds, q, f, v, t, es, kf2, eg, e), {==}, {==},
    Kt.kw.map(Nv.Sigs.of(ds), kf2, None{}, Cd.Val.nil{}, ds, Nv.Book.code(ds), s1, t0, S.mw(s), R1, s1, El.Term.spine(Pd.ag(p, Nil{}), f0), w1, R1, F, K.kr.refl(Nv.Book.code(ds), s1),
      Kb.app.same(ds, t0, El.Term.spine(Pd.ag(p, Nil{}), f0), S.mw(s), S.mw(s), w1, Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{q, f0, z}, El.Env.sub(Gh.te(es), v), Gh.tm(g), Equal.sym(Bk.Term, Gh.tm(g), El.Env.sub(Gh.te(es), v), Gh.ng.tm(es, v))), {==},
        var.w(Cd.Quan.is_dead(q), f, Wt.gws(es), Wt.nw(Wt.gws(es), v), F, Nat.add(Wt.gw(g), F), Equal.cong(Nat, Nat, n => Nat.add(n, F), Wt.nw(Wt.gws(es), v), Wt.gw(g), Equal.sym(Nat, Wt.gw(g), Wt.nw(Wt.gws(es), v), Wt.ng.w(es, v))))),
      Kb.kw(f, ds, Nv.Sigs.of(ds), Nv.Book.code(ds), None{}, Cd.Val.nil{}, Nil{}, kf2, F, w1, es, p, hs, ((Kb.iok.arg(False{}, Cd.Quan.is_dead(q), t, Gh.full(g), er, Kb.full.sf(t, es, v, ds, hs, eg)), Gh.ng.wf(es, v, ds, hs)), {==}), {==}, Kb.mw.is(f, es, p, Nil{}, F), {==}, {==})))

# The function runs first
# -----------------------

def app.gen(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +em: {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}, h: {Sn.goes(S.spn(S.xo(Nv.Sigs.of(ds), f, es))) == False{} : Bool}) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.App{q, f, x}, es, fs}>:
  +s = {S.Cf.ev{Bk.Term.App{q, f, x}, es, fs} : S.Cf}
  +s2 = {S.Cf.ev{f, es, Con{S.Fr.arg{q, x, es}, fs}} : S.Cf}
  Sf.go.same(ds, kf, s, s2, fs, hf, El.Term.subst(Bk.Term.App{q, f, x}, Gh.te(es), 0n), {==}, (hs, (hs, hf)),
    (%Sn.app.run(Nv.Sigs.of(ds), Gh.tns(es), q, f, x, em) : K.KR1(Nv.Book.code(ds), Sf.ST(_, Gh.val(Nv.Sigs.of(ds), es), S.kfs(Nv.Sigs.of(ds), fs, kf)), S.kst(ds, s2, kf));
      Sz.k.gen(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), Cd.Quan.is_dead(q), Nv.Book.code(ds), Gh.val(Nv.Sigs.of(ds), es), S.kfs(Nv.Sigs.of(ds), fs, kf), h) : K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf))),
    {==}, {==}, 3n, {==}, {==}, {==}, {==})

# A call of a def
# ---------------

# the machine has a raw argument, and calls k
def call0.d(+x: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +k: List<&2, Word(8n)>, +v: Bk.Term, +hd: S.DefOk(ds, k, v),
  h: Pk.KB(Nv.Book.code(ds), S.kst(ds, S.Cf.ev{Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{k}, x}, es, fs}, kf), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), Gh.G.arg{Bk.Quan.Q0{}, Rw.RAW(ds, x, es), Gh.G.nil{}}), S.kfs(Nv.Sigs.of(ds), fs, kf)), S.Bo(S.tms(S.Cf.ev{Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{k}, x}, es, fs}), kf)), p: Ca.Stays(Nv.Book.code(ds), S.kst(ds, S.Cf.ev{Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{k}, x}, es, fs}, kf), Rk.RS(ds, x, es, Con{Cd.Frame{Cd.Code.call{k, [Nv.Atom.flag(True{}), Cd.Atom.loc{0n}]}, Cd.Val.nil{}}, S.kfs(Nv.Sigs.of(ds), fs, kf)}))) ->
  S.Res<ds, kf, S.Cf.ev{Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{k}, x}, es, fs}>:
  (+w, k0, +b0) = h
  +s = {S.Cf.ev{Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{k}, x}, es, fs} : S.Cf}
  +g = Rw.RAW(ds, x, es)
  +A = {Gh.G.arg{Bk.Quan.Q0{}, g, Gh.G.nil{}} : Gh.G}
  +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
  +hr = {({==}, Rw.raw.wf(x, ds, es, hs), {==}) : Gh.wa(A, ds)}
  Sc.cal.k(ds, kf, s, k, v, A, fs, En.call(ds, k, v, Bk.Quan.Q0{}, g, Gh.G.nil{}, kf2, S.fw(fs), hd, hr, S2.nl(Gh.G.nil{}, v, S2.df.f(ds, k, v, hd), {==})), {==}, hf, hd, hr, S3.ref.vl(k, v, ds, hd),
    w, b0, K.ke.kp(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), kf2), w, k0), {==},
    Equal.cong(Bk.Term, Bk.Term, z => Cx.plugs(S.cx(fs), Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{k}, z}), Gh.tm(g), El.Term.subst(x, Gh.te(es), 0n), Rw.raw.tm(x, ds, es)), 6n, {==}, S.Pre.raw{S.Raws.of{x, es, S.Fr.fun0{Bk.Quan.Q0{}, k, v}, fs, hs, hd, hf, p}})

def call0(q: Bk.Quan, +x: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +k: List<&2, Word(8n)>, +v: Bk.Term, +hd: S.DefOk(ds, k, v), +em: {Nv.Call.mode(El.Term.takes(El.Term.head(Bk.Term.Ref{k})), Cd.Quan.is_dead(q), x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}, -r: Nat, +ef: {S.spn(S.xo(Nv.Sigs.of(ds), Bk.Term.Ref{k}, es)) == Nv.Spine.of{k, Nil{}, 1n+r} : Nv.Spine}) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.App{q, Bk.Term.Ref{k}, x}, es, fs}>:
  match q:
    case Bk.Quan.Q0{}:
      +f = {Bk.Term.Ref{k} : Bk.Term}
      +s = {S.Cf.ev{Bk.Term.App{Bk.Quan.Q0{}, f, x}, es, fs} : S.Cf}
      +g = Rw.RAW(ds, x, es)
      +A = {Gh.G.arg{Bk.Quan.Q0{}, g, Gh.G.nil{}} : Gh.G}
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      +T = Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), kf2)
      +F1 = {Con{Cd.Frame{Cd.Code.call{k, [Nv.Atom.flag(True{}), Cd.Atom.loc{0n}]}, Cd.Val.nil{}}, kf2} : List<&2, Cd.Frame>}
      +x0 = El.Term.subst(x, Gh.te(es), 0n)
      +tt = {Bk.Term.App{Bk.Quan.Q0{}, f, x0} : Bk.Term}
      +B = S.Bo(S.tms(s), kf)
      call0.d(x, ds, kf, es, fs, hs, hf, k, v, hd,
        Pk.kb.pre(Nv.Book.code(ds), S.kst(ds, s, kf), Rk.RS(ds, x, es, F1), T, B, K.kr.of1(Nv.Book.code(ds), S.kst(ds, s, kf), Rk.RS(ds, x, es, F1),
          (%Sn.app.run(Nv.Sigs.of(ds), Gh.tns(es), Bk.Quan.Q0{}, f, x, em) : K.KR1(Nv.Book.code(ds), Sf.ST(_, Gh.val(Nv.Sigs.of(ds), es), kf2), Rk.RS(ds, x, es, F1));
            Sz.k.sp0(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), True{}, Nv.Book.code(ds), Gh.val(Nv.Sigs.of(ds), es), kf2, k, r, ef, Sz.ref.ms(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), k)) : K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), Rk.RS(ds, x, es, F1)))),
          Pk.kb.trans(Nv.Book.code(ds), Rk.RS(ds, x, es, F1), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), F1), T, B,
            Pk.kb.mono(Nv.Book.code(ds), Rk.RS(ds, x, es, F1), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), F1), Rk.RB(x, es, F1), B, Bd.under(fs, ds, kf, Si.sz(x0), 0n, tt, hf, Li.lin([Si.sz(x0)], Nil{}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}, {==}, {==})), Rk.raw.k(x, ds, es, F1, hs)),
            (K.rw(Gh.vl(Nv.Sigs.of(ds), A), kf2), (0n, {==}), (%Rw.raw.tm(x, ds, es) : Pk.Hw(K.rw(Gh.vl(Nv.Sigs.of(ds), A), kf2), S.Bo(Cx.plugs(S.cx(fs), Bk.Term.App{Bk.Quan.Q0{}, f, _}), kf)); Bd.call(fs, ds, kf, A, k, hf, ({==}, Rw.raw.wf(x, ds, es, hs), {==}))
              : Pk.Hw(K.rw(Gh.vl(Nv.Sigs.of(ds), A), kf2), B))))), Ca.stays.kr(Nv.Book.code(ds), S.kst(ds, s, kf), Rk.RS(ds, x, es, F1), K.kr.of1(Nv.Book.code(ds), S.kst(ds, s, kf), Rk.RS(ds, x, es, F1),
          (%Sn.app.run(Nv.Sigs.of(ds), Gh.tns(es), Bk.Quan.Q0{}, f, x, em) : K.KR1(Nv.Book.code(ds), Sf.ST(_, Gh.val(Nv.Sigs.of(ds), es), kf2), Rk.RS(ds, x, es, F1));
            Sz.k.sp0(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), True{}, Nv.Book.code(ds), Gh.val(Nv.Sigs.of(ds), es), kf2, k, r, ef, Sz.ref.ms(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), k)) : K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), Rk.RS(ds, x, es, F1))))))
    case Bk.Quan.Q1{}:
      +f = {Bk.Term.Ref{k} : Bk.Term}
      +s = {S.Cf.ev{Bk.Term.App{Bk.Quan.Q1{}, f, x}, es, fs} : S.Cf}
      +s2 = {S.Cf.ev{x, es, Con{S.Fr.fun0{Bk.Quan.Q1{}, k, v}, fs}} : S.Cf}
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      Sf.go.same(ds, kf, s, s2, fs, hf, El.Term.subst(Bk.Term.App{Bk.Quan.Q1{}, f, x}, Gh.te(es), 0n), {==}, (hs, (({==}, hd), hf)),
        (%Sn.app.run(Nv.Sigs.of(ds), Gh.tns(es), Bk.Quan.Q1{}, f, x, em) : K.KR1(Nv.Book.code(ds), Sf.ST(_, Gh.val(Nv.Sigs.of(ds), es), kf2), S.kst(ds, s2, kf));
          Sz.k.sp0(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), False{}, Nv.Book.code(ds), Gh.val(Nv.Sigs.of(ds), es), kf2, k, r, ef, Sz.ref.ms(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), k)) : K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf))),
        {==}, {==}, 5n, {==}, {==}, {==}, {==})
    case Bk.Quan.Q2{}:
      +f = {Bk.Term.Ref{k} : Bk.Term}
      +s = {S.Cf.ev{Bk.Term.App{Bk.Quan.Q2{}, f, x}, es, fs} : S.Cf}
      +s2 = {S.Cf.ev{x, es, Con{S.Fr.fun0{Bk.Quan.Q2{}, k, v}, fs}} : S.Cf}
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      Sf.go.same(ds, kf, s, s2, fs, hf, El.Term.subst(Bk.Term.App{Bk.Quan.Q2{}, f, x}, Gh.te(es), 0n), {==}, (hs, (({==}, hd), hf)),
        (%Sn.app.run(Nv.Sigs.of(ds), Gh.tns(es), Bk.Quan.Q2{}, f, x, em) : K.KR1(Nv.Book.code(ds), Sf.ST(_, Gh.val(Nv.Sigs.of(ds), es), kf2), S.kst(ds, s2, kf));
          Sz.k.sp0(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), False{}, Nv.Book.code(ds), Gh.val(Nv.Sigs.of(ds), es), kf2, k, r, ef, Sz.ref.ms(Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), k)) : K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf))),
        {==}, {==}, 5n, {==}, {==}, {==}, {==})

def call0.f(+k: List<&2, Word(8n)>, +f: Bk.Term, e: {Bk.Term.Ref{k} == f : Bk.Term}, +q: Bk.Quan, +x: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +v: Bk.Term, +hd: S.DefOk(ds, k, v), em: {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}, -r: Nat, ef: {S.spn(S.xo(Nv.Sigs.of(ds), f, es)) == Nv.Spine.of{k, Nil{}, 1n+r} : Nv.Spine}) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.App{q, f, x}, es, fs}>:
  +e2 = {Equal.sym(Bk.Term, Bk.Term.Ref{k}, f, e) : {f == Bk.Term.Ref{k} : Bk.Term}}
  %Equal.sym(Bk.Term, f, Bk.Term.Ref{k}, e2) : S.Res<ds, kf, S.Cf.ev{Bk.Term.App{q, _, x}, es, fs}>
  call0(q, x, ds, kf, es, fs, hs, hf, k, v, hd,
    (%e2 : {Nv.Call.mode(El.Term.takes(El.Term.head(_)), Cd.Quan.is_dead(q), x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}; em : {Nv.Call.mode(El.Term.takes(El.Term.head(Bk.Term.Ref{k})), Cd.Quan.is_dead(q), x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}), r,
    (%e2 : {S.spn(S.xo(Nv.Sigs.of(ds), _, es)) == Nv.Spine.of{k, Nil{}, 1n+r} : Nv.Spine}; ef : {S.spn(S.xo(Nv.Sigs.of(ds), Bk.Term.Ref{k}, es)) == Nv.Spine.of{k, Nil{}, 1n+r} : Nv.Spine}))

def one.r(+p: Nat) -> {Nat.add(p, 1n) == 1n+p : Nat}:
  Equal.trans(Nat, Nat.add(p, 1n), 1n+Nat.add(p, 0n), 1n+p, K.add_succ(p, 0n), Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 0n), p, K.add_zero(p)))

def cnt.one(+p: Nat, -v: Bk.Term, h: S.Few(1n+p, v)) -> S.Few(Nat.add(p, 1n), v):
  %Equal.sym(Nat, Nat.add(p, 1n), 1n+p, one.r(p)) : S.Few(_, v)
  h

def call(b: List<&2, Bool>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +k: List<&2, Word(8n)>, +em: {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}, +r: Nat, +ef: {S.spn(S.xo(Nv.Sigs.of(ds), f, es)) == Nv.Spine.of{k, b, 1n+r} : Nv.Spine}, d: Sz.DN(ds, k, S.bln(b))) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.App{q, f, x}, es, fs}>:
  match b:
    case Nil{}:
      (+v, +hd, _) = d
      call0.f(k, f, Sz.zero.is(f, Nv.Sigs.of(ds), Gh.tns(es), S.spn(S.xo(Nv.Sigs.of(ds), f, es)), k, 1n+r, Sn.sv(f, Nv.Sigs.of(ds), Gh.tns(es)), ef), q, x, ds, kf, es, fs, hs, hf, v, hd, em, r, ef)
    case Con{+d0, +b0}:
      (+v, +hd, +fw) = d
      +s = {S.Cf.ev{Bk.Term.App{q, f, x}, es, fs} : S.Cf}
      +rest = {[S.SI{q, x}] : List<&2, S.SI>}
      +s2 = {S.Cf.sa{f, es, k, v, rest, fs} : S.Cf}
      +dd = Cd.Quan.is_dead(q)
      +of = S.xo(Nv.Sigs.of(ds), f, es)
      +ox = S.xo(Nv.Sigs.of(ds), x, es)
      +VS = Gh.val(Nv.Sigs.of(ds), es)
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      +B = {Con{d0, b0} : List<&2, Bool>}
      Sf.go.same(ds, kf, s, s2, fs, hf, El.Term.subst(Bk.Term.App{q, f, x}, Gh.te(es), 0n), {==}, (hd, hs, hf, (d0, b0, 1n+r, ef, cnt.one(S.bln(b0), v, fw))),
        (%Sn.app.run(Nv.Sigs.of(ds), Gh.tns(es), q, f, x, em) : K.KR1(Nv.Book.code(ds), Sf.ST(_, VS, kf2), S.kst(ds, s2, kf));
          (%Equal.sym(List<&2, Bool>, S.spd(S.spn(of)), B, Equal.cong(Nv.Spine, List<&2, Bool>, z => S.spd(z), S.spn(of), Nv.Spine.of{k, B, 1n+r}, ef)) :
              K.KR1(Nv.Book.code(ds), Sf.ST(Sn.AO(dd, of, ox), VS, kf2), N.St(S.ac(of), S.xe(of, VS), Con{Sz.WF(Nv.Spine.next(), dd, ox, VS), Con{Sz.CF(k, Con{dd, _}), kf2}}));
            Sz.k.sp1(of, ox, dd, Nv.Book.code(ds), VS, kf2, k, d0, b0, r, ef)
            : K.KR1(Nv.Book.code(ds), Sf.ST(Sn.AO(dd, of, ox), VS, kf2), S.kst(ds, s2, kf)))
          : K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf))),
        {==}, {==}, 1n, Sz.sa.w1(Cd.Quan.is_dead(q), f, x, Wt.gws(es), S.fw(fs)), {==}, {==}, {==})

# App
# ---

def app.go(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +em: {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), x, Gh.tns(es)) == Nv.Call.run{} : Nv.Call}, -p: Nv.Spine, w: Sn.RP<S.spn(S.xo(Nv.Sigs.of(ds), f, es)), p, Cd.Quan.is_dead(q)>) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.App{q, f, x}, es, fs}>:
  match w:
    case Sn.RP.of{+k, +b, +r, +ef, _}:
      call(b, q, f, x, ds, kf, es, fs, hs, hf, k, em, r, ef, Sz.def.of(ds, k, b, r, Sn.spg(f, Nv.Sigs.of(ds), Gh.tns(es), k, b, 1n+r, ef)))
    case Sn.RP.no{h, _}:
      app.gen(q, f, x, ds, kf, es, fs, hs, hf, em, h)

def ev.app(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), c: Mk.CV<El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), x, Gh.tns(es)>) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.App{q, f, x}, es, fs}>:
  match c:
    case Mk.CV.run{+e, _}:
      app.go(q, f, x, ds, kf, es, fs, hs, hf, e, S.spn(Sn.AO(Cd.Quan.is_dead(q), S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es))), Sn.rp(S.xo(Nv.Sigs.of(ds), f, es), S.xo(Nv.Sigs.of(ds), x, es), Cd.Quan.is_dead(q)))
    case Mk.CV.arg{+v, +t, +ex, _, +eg, er, e}:
      %ex : S.Res<ds, kf, S.Cf.ev{Bk.Term.App{q, f, _}, es, fs}>
      app.var(q, f, v, t, ds, kf, es, fs, hs, hf, eg, er, (%Equal.sym(Bk.Term, Bk.Term.Var{v}, x, ex) : {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), _, Gh.tns(es)) == Mk.cva(v, t) : Nv.Call}; e : {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), Bk.Term.Var{v}, Gh.tns(es)) == Mk.cva(v, t) : Nv.Call}))
