# Naive: a term runs its parts
# ============================

import Base
import ../../../Shared/proofs/kit.bend as Ktp
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../impl.bend as Nv
import ./kit.bend as K
import ./calm.bend as Ca
import ./const_kind.bend as Kn
import ./pick.bend as P
import ./nodes.bend as N
import ./ghost.bend as Gh
import ./weight.bend as Wt
import ./ctx.bend as Cx
import ./pend.bend as Pd
import ./kwt.bend as Kt
import ./raw.bend as Rw
import ./rawk.bend as Rk
import ./const.bend as Co
import ./state.bend as S
import ./peak.bend as Pk
import ./bound.bend as Bd
import ./words.bend as Wd
import ../../../Shared/proofs/lin.bend as Li
import ./size.bend as Sz
import ./state3.bend as S3
import ./sima.bend as Sa
import ./simk.bend as Sk
import ./simr2.bend as Sr2
import ./subst.bend as Ssb
import ./sime.bend as Se

def ST(+o: Nv.Out, +vs: Cd.Val, fs: List<&2, Cd.Frame>) -> Cd.Step:
  N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), fs)

# the frame of x, that goes to the code f
def XF(f: Cd.Code, dead: Bool, +o: Nv.Out, +vs: Cd.Val) -> Cd.Frame:
  Cd.Frame{Nv.Code.then(f, S.xc(dead, o)), S.xe(o, vs)}

# Ann
# ---

def ann.k(o: Nv.Out, +vs: Cd.Val, -fs: List<&2, Cd.Frame>) -> {ST(o, vs, fs) == ST(Nv.Ann.out(o), vs, fs) : Cd.Step}:
  match o:
    case Nv.Out{_, _, _, _, _}:
      {==}

def ev.ann(+x: Bk.Term, +T: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), r: S.Res<ds, kf, S.Cf.ev{x, es, fs}>) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Ann{x, T}, es, fs}>:
  +s = {S.Cf.ev{Bk.Term.Ann{x, T}, es, fs} : S.Cf}
  +s2 = {S.Cf.ev{x, es, fs} : S.Cf}
  +x0 = El.Term.subst(x, Gh.te(es), 0n)
  Se.res.pre(ds, kf, s, s2, {==}, {==}, ann.k(S.xo(Nv.Sigs.of(ds), x, es), Gh.val(Nv.Sigs.of(ds), es), S.kfs(Nv.Sigs.of(ds), fs, kf)), {==},
    S3.rv.lift(ds, fs, hf, El.Term.subst(Bk.Term.Ann{x, T}, Gh.te(es), 0n), S.mw(s), x0, S.mw(s2), Cx.Pg.steps{0n, {==}}), r)

# Let
# ---

# f does not use the variable
def pick.tail(s: List<&2, Bool>, -g: Cd.Val, -vs: Cd.Val, h: {Nv.Mask.head(s) == False{} : Bool}) -> {P.pick(s, Cd.Val.con{g, vs}) == P.pick(Nv.Mask.tail(s), vs) : Cd.Val}:
  match s:
    case Nil{}:
      {==}
    case Con{False{}, _}:
      {==}
    case Con{True{}, +r}:
      K.ft({P.pick(Con{True{}, r}, Cd.Val.con{g, vs}) == P.pick(r, vs) : Cd.Val}, h)

def let0.f(ov: Nv.Out, of: Nv.Out, +g: Cd.Val, +vs: Cd.Val, -fs: List<&2, Cd.Frame>, +h: {Nv.Mask.head(N.ms(of)) == False{} : Bool}) -> {ST(of, Cd.Val.con{g, vs}, fs) == ST(Nv.Let.out(Bk.Quan.Q0{}, ov, of), vs, fs) : Cd.Step}:
  match ov of:
    case Nv.Out{+sv, _, +rv, _, _} Nv.Out{+sf, +cf, _, _, _}:
      %Equal.sym(Bool, Nv.Mask.head(sf), False{}, h) : {N.St(cf, P.en1(P.pick(sf, Cd.Val.con{g, vs})), fs) == ST(Nv.Let.dead(_, sf, cf, sv, rv), vs, fs) : Cd.Step}
      Equal.cong(Cd.Val, Cd.Step, z => N.St(cf, P.en1(z), fs), P.pick(sf, Cd.Val.con{g, vs}), P.pick(Nv.Mask.tail(sf), vs), pick.tail(sf, g, vs, h))

def let0.t(ov: Nv.Out, of: Nv.Out, +g: Cd.Val, +vs: Cd.Val, +kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>, h: {Nv.Mask.head(N.ms(of)) == True{} : Bool}, +B: Nat, r: @+c: Cd.Code -> Pk.KB(kd, N.St(N.rw(ov), P.en1(P.pick(N.ms(ov), vs)), Con{Cd.Frame{c, P.en1(P.pick(Nv.Mask.tail(N.ms(of)), vs))}, fs}), Cd.Step.ret(g, Con{Cd.Frame{c, P.en1(P.pick(Nv.Mask.tail(N.ms(of)), vs))}, fs}), B)) ->
  Pk.KB(kd, ST(Nv.Let.out(Bk.Quan.Q0{}, ov, of), vs, fs), ST(of, Cd.Val.con{g, vs}, fs), B):
  match ov of:
    case Nv.Out{+sv, _, +rv, _, _} Nv.Out{+sf, +cf, _, _, _}:
      +c = Nv.Lam.bind(None{}, Bk.Quan.Q0{}, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf)
      +F = {Cd.Frame{c, P.en1(P.pick(Nv.Mask.tail(sf), vs))} : Cd.Frame}
      +X = {Cd.Val.con{P.pick(Nv.Mask.tail(sf), vs), Cd.Val.con{g, Cd.Val.nil{}}} : Cd.Val}
      +s1 = N.St(Nv.Code.wait(Nv.Mask.tail(sf), sv, c, rv), P.en1(P.pick(Nv.Mask.or(Nv.Mask.tail(sf), sv), vs)), fs)
      +s2 = N.St(rv, P.en1(P.pick(sv, vs)), Con{F, fs})
      +s3 = Cd.Step.ret(g, Con{F, fs})
      +s4 = N.St(cf, P.en1(P.pick(sf, Cd.Val.con{g, vs})), fs)
      %Equal.sym(Bool, Nv.Mask.head(sf), True{}, h) : Pk.KB(kd, ST(Nv.Let.dead(_, sf, cf, sv, rv), vs, fs), s4, B)
      Pk.kb.pre(kd, s1, s2, s4, B, K.kr.of1(kd, s1, s2, P.wait.run(Nv.Mask.tail(sf), sv, c, rv, kd, vs, fs)), Pk.kb.trans(kd, s2, s3, s4, B, r(c),
        (0n, Sr2.bind.run1(Bk.Quan.Q0{}, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf, kd, X, g, vs, Cd.Val.nil{}, fs, {==}, {==}, {==}, {==}, {==}), Pk.hw.zero(B))))

# the same, up to the raw code of the value
def let0.g(ov: Nv.Out, of: Nv.Out, +vs: Cd.Val, +kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>, h: {Nv.Mask.head(N.ms(of)) == True{} : Bool}) ->
  Ca.Stays(kd, ST(Nv.Let.out(Bk.Quan.Q0{}, ov, of), vs, fs), N.St(N.rw(ov), P.en1(P.pick(N.ms(ov), vs)), Con{Cd.Frame{Nv.Lam.bind(None{}, Bk.Quan.Q0{}, N.ms(of), Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), Nv.Out.code(of)), P.en1(P.pick(Nv.Mask.tail(N.ms(of)), vs))}, fs})):
  match ov of:
    case Nv.Out{+sv, _, +rv, _, _} Nv.Out{+sf, +cf, _, _, _}:
      +c = Nv.Lam.bind(None{}, Bk.Quan.Q0{}, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf)
      +s1 = N.St(Nv.Code.wait(Nv.Mask.tail(sf), sv, c, rv), P.en1(P.pick(Nv.Mask.or(Nv.Mask.tail(sf), sv), vs)), fs)
      +s2 = N.St(rv, P.en1(P.pick(sv, vs)), Con{Cd.Frame{c, P.en1(P.pick(Nv.Mask.tail(sf), vs))}, fs})
      %Equal.sym(Bool, Nv.Mask.head(sf), True{}, h) : Ca.Stays(kd, ST(Nv.Let.dead(_, sf, cf, sv, rv), vs, fs), s2)
      Ca.stays.kr(kd, s1, s2, K.kr.of1(kd, s1, s2, P.wait.run(Nv.Mask.tail(sf), sv, c, rv, kd, vs, fs)))

def let0.rv(+v: Bk.Term, +f: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds)) ->
  S.Rv(S.al(fs), S.al(fs), ds, S.tms(S.Cf.ev{Bk.Term.Let{Bk.Quan.Q0{}, v, f}, es, fs}), S.mw(S.Cf.ev{Bk.Term.Let{Bk.Quan.Q0{}, v, f}, es, fs}), S.tms(S.Cf.ev{f, Gh.G.con{True{}, Rw.RAW(ds, v, es), es}, fs}), S.mw(S.Cf.ev{f, Gh.G.con{True{}, Rw.RAW(ds, v, es), es}, fs})):
  +g = Rw.RAW(ds, v, es)
  +v0 = El.Term.subst(v, Gh.te(es), 0n)
  +t = {Bk.Term.Let{Bk.Quan.Q0{}, v0, El.Term.subst(f, Gh.te(es), 1n)} : Bk.Term}
  S3.rv.lift(ds, fs, hf, t, S.mw(S.Cf.ev{Bk.Term.Let{Bk.Quan.Q0{}, v, f}, es, fs}), El.Term.subst(f, Con{Gh.tm(g), Gh.te(es)}, 0n), S.mw(S.Cf.ev{f, Gh.G.con{True{}, g, es}, fs}),
    Cx.Pg.steps{0n, (%Equal.sym(Bk.Term, Gh.tm(g), v0, Rw.raw.tm(v, ds, es)) : {El.Eval.step(ds, t) == Some{El.Term.subst(f, Con{_, Gh.te(es)}, 0n)} : Maybe<Bk.Term>};
      (%Ssb.inst_subst(f, v0, Gh.te(es)) : {El.Eval.step(ds, t) == Some{_} : Maybe<Bk.Term>}; {==} : {El.Eval.step(ds, t) == Some{El.Term.subst(f, Con{v0, Gh.te(es)}, 0n)} : Maybe<Bk.Term>})
      : {El.Eval.step(ds, t) == Some{El.Term.subst(f, Con{Gh.tm(g), Gh.te(es)}, 0n)} : Maybe<Bk.Term>})})

def ev.let0(b: Bool, +v: Bk.Term, +f: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +h: {Nv.Mask.head(N.ms(S.xo(Nv.Sigs.of(ds), f, Gh.G.con{True{}, Rw.RAW(ds, v, es), es}))) == b : Bool}, r: S.Res<ds, kf, S.Cf.ev{f, Gh.G.con{True{}, Rw.RAW(ds, v, es), es}, fs}>) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Let{Bk.Quan.Q0{}, v, f}, es, fs}>:
  match b:
    case True{}:
      +g = Rw.RAW(ds, v, es)
      +e2 = {Gh.G.con{True{}, g, es} : Gh.G}
      +v0 = El.Term.subst(v, Gh.te(es), 0n)
      +f1 = El.Term.subst(f, Gh.te(es), 1n)
      +B = S.Bo(S.tms(S.Cf.ev{Bk.Term.Let{Bk.Quan.Q0{}, v, f}, es, fs}), kf)
      +EE = P.en1(P.pick(Nv.Mask.tail(N.ms(S.xo(Nv.Sigs.of(ds), f, e2))), Gh.val(Nv.Sigs.of(ds), es)))
      S3.go.x(ds, kf, S.Cf.ev{Bk.Term.Let{Bk.Quan.Q0{}, v, f}, es, fs}, S.Cf.ev{f, e2, fs}, {==}, (({==}, Rw.raw.wf(v, ds, es, hs), hs), hf),
        let0.t(S.xo(Nv.Sigs.of(ds), v, es), S.xo(Nv.Sigs.of(ds), f, e2), Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf), h, B,
          c => Pk.kb.mono(Nv.Book.code(ds), Rk.RS(ds, v, es, Con{Cd.Frame{c, EE}, S.kfs(Nv.Sigs.of(ds), fs, kf)}), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), Con{Cd.Frame{c, EE}, S.kfs(Nv.Sigs.of(ds), fs, kf)}), Rk.RB(v, es, Con{Cd.Frame{c, EE}, S.kfs(Nv.Sigs.of(ds), fs, kf)}), B,
            Bd.under(fs, ds, kf, Sz.sz(v0), Wd.ew(EE), Bk.Term.Let{Bk.Quan.Q0{}, v0, f1}, hf, Li.lin([Wd.ew(EE), Sz.sz(v0), Sz.sz(f1)], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, {==}, (Bd.let.b(True{}, f, es, Nv.Sigs.of(ds), Wd.env(es, ds, Nv.Sigs.of(ds), hs)), {==}))), Rk.raw.k(v, ds, es, Con{Cd.Frame{c, EE}, S.kfs(Nv.Sigs.of(ds), fs, kf)}, hs))), let0.rv(v, f, ds, kf, es, fs, hs, hf), {==}, S.Mid.raw{S.Raws.of{v, es, S.Fr.let{Bk.Quan.Q0{}, f, es}, fs, hs, hs, hf, let0.g(S.xo(Nv.Sigs.of(ds), v, es), S.xo(Nv.Sigs.of(ds), f, e2), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf), h)}})
    case False{}:
      +g = Rw.RAW(ds, v, es)
      +e2 = {Gh.G.con{True{}, g, es} : Gh.G}
      Se.res.pre(ds, kf, S.Cf.ev{Bk.Term.Let{Bk.Quan.Q0{}, v, f}, es, fs}, S.Cf.ev{f, e2, fs}, {==}, {==}, let0.f(S.xo(Nv.Sigs.of(ds), v, es), S.xo(Nv.Sigs.of(ds), f, e2), Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), es), S.kfs(Nv.Sigs.of(ds), fs, kf), h), {==}, let0.rv(v, f, ds, kf, es, fs, hs, hf), r)

def let.k1(q: Bk.Quan, ov: Nv.Out, of: Nv.Out, +vs: Cd.Val, +kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>, h: {Cd.Quan.is_dead(q) == False{} : Bool}) ->
  K.KR1(kd, ST(Nv.Let.out(q, ov, of), vs, fs), ST(ov, vs, Con{Cd.Frame{Nv.Lam.bind(None{}, q, N.ms(of), Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), Nv.Out.code(of)), P.en1(P.pick(Nv.Mask.tail(N.ms(of)), vs))}, fs})):
  match q ov of:
    case Bk.Quan.Q0{} Nv.Out{+sv, +cv, +rv, +av, +pv} Nv.Out{+sf, +cf, +rf, +af, +pf}:
      K.ft(K.KR1(kd, ST(Nv.Let.out(Bk.Quan.Q0{}, Nv.Out{sv, cv, rv, av, pv}, Nv.Out{sf, cf, rf, af, pf}), vs, fs), ST(Nv.Out{sv, cv, rv, av, pv}, vs, Con{Cd.Frame{Nv.Lam.bind(None{}, Bk.Quan.Q0{}, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), P.en1(P.pick(Nv.Mask.tail(sf), vs))}, fs})), h)
    case Bk.Quan.Q1{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      P.wait.run(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, Bk.Quan.Q1{}, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv, kd, vs, fs)
    case Bk.Quan.Q2{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      P.wait.run(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, Bk.Quan.Q2{}, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv, kd, vs, fs)

# the state s of the term t goes to the state s2 of the same term
def go.same(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +s2: S.Cf, +fs: List<&2, S.Fr>, hf: S.FsOk(fs, ds), +t: Bk.Term, nf: {S.isfin(s) == False{} : Bool}, ok: S.Ok(s2, ds), +k: K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf)),
  ea: {S.al(fs) == S.als(s) : Bool}, et: {Cx.plugs(S.cx(fs), t) == S.tms(s) : Bk.Term}, d: Nat, ew: {S.mw(s) == 1n+Nat.add(d, S.mw(s2)) : Nat}, eb: {S.al(fs) == S.als(s2) : Bool}, eT: {Cx.plugs(S.cx(fs), t) == S.tms(s2) : Bk.Term}, l: S.Lands(s2, ds, kf, S.kst(ds, s, kf))) -> S.Res<ds, kf, s>:
  S.Res.go{s2, nf, ok, 0n, Bd.bz(ds, s, s2, kf), k, Sa.rv.same(ds, s, fs, hf, t, ea, et, S.mw(s2), d, ew, S.als(s2), eb, S.tms(s2), eT), l, S.Mid.goes{Ca.goes.kr(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf), k)}}

def ev.let(+q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool}) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Let{q, v, f}, es, fs}>:
  +s = {S.Cf.ev{Bk.Term.Let{q, v, f}, es, fs} : S.Cf}
  +s2 = {S.Cf.ev{v, es, Con{S.Fr.let{q, f, es}, fs}} : S.Cf}
  go.same(ds, kf, s, s2, fs, hf, El.Term.subst(Bk.Term.Let{q, v, f}, Gh.te(es), 0n), {==}, (hs, ((hq, hs), hf)),
    let.k1(q, S.xo(Nv.Sigs.of(ds), v, es), Nv.Term.out(Nv.Sigs.of(ds), f, Con{Cd.Quan.is_dead(q), Gh.tns(es)}, None{}, None{}, Nil{}), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf), hq), {==}, {==}, 0n, {==}, {==}, {==}, {==})

# Min, Rwt
# --------

def min.k(oa: Nv.Out, ob: Nv.Out, +vs: Cd.Val, +kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>) -> K.KR1(kd, ST(Nv.Min.out(oa, ob), vs, fs), ST(oa, vs, Con{XF(Cd.Code.min{Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, False{}, ob, vs), fs})):
  match oa ob:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      P.wait.run2(sb, sa, Nv.Code.then(Cd.Code.min{Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, cb), ca, kd, vs, fs)

def ev.min(+a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds)) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Min{a, b}, es, fs}>:
  +s = {S.Cf.ev{Bk.Term.Min{a, b}, es, fs} : S.Cf}
  +s2 = {S.Cf.ev{a, es, Con{S.Fr.minb{b, es}, fs}} : S.Cf}
  go.same(ds, kf, s, s2, fs, hf, El.Term.subst(Bk.Term.Min{a, b}, Gh.te(es), 0n), {==}, (hs, (hs, hf)), min.k(S.xo(Nv.Sigs.of(ds), a, es), S.xo(Nv.Sigs.of(ds), b, es), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf)), {==}, {==}, 0n, {==}, {==}, {==}, {==})

def rwt.k(oa: Nv.Out, ob: Nv.Out, +vs: Cd.Val, +kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>) -> K.KR1(kd, ST(Nv.Rwt.out(oa, ob), vs, fs), ST(oa, vs, Con{Cd.Frame{Cd.Code.rfl{Cd.Atom.loc{1n}, Cd.Code.cut{[Nv.Atom.e()], Nv.Out.code(ob)}}, S.xe(ob, vs)}, fs})):
  match oa ob:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      P.wait.run2(sb, sa, Cd.Code.rfl{Cd.Atom.loc{1n}, Cd.Code.cut{[Nv.Atom.e()], cb}}, ca, kd, vs, fs)

def ev.rwt(+a: Bk.Term, +P0: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds)) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Rwt{a, P0, b}, es, fs}>:
  +s = {S.Cf.ev{Bk.Term.Rwt{a, P0, b}, es, fs} : S.Cf}
  +s2 = {S.Cf.ev{a, es, Con{S.Fr.rwt{P0, b, es}, fs}} : S.Cf}
  go.same(ds, kf, s, s2, fs, hf, El.Term.subst(Bk.Term.Rwt{a, P0, b}, Gh.te(es), 0n), {==}, (hs, (hs, hf)), rwt.k(S.xo(Nv.Sigs.of(ds), a, es), S.xo(Nv.Sigs.of(ds), b, es), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf)), {==}, {==}, 0n, {==}, {==}, {==}, {==})

# Tup
# ---

def tup.k0(c: Maybe<&2, Cd.Val>, +q: Bk.Quan, +sa: List<&2, Bool>, +ca: Cd.Code, +ra: Cd.Code, +sb: List<&2, Bool>, +cb: Cd.Code, -rb: Cd.Code, +vs: Cd.Val, +kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>, h: {c == None{} : Maybe<&2, Cd.Val>}) ->
  K.KR1(kd, ST(Nv.Tup.out.of(c, q, sa, ca, ra, sb, cb, rb), vs, fs), N.St(Nv.Code.pick(Cd.Quan.is_dead(q), ca, ra), P.en1(P.pick(sa, vs)), Con{Cd.Frame{Nv.Code.then(Cd.Code.pair_b(q), cb), P.en1(P.pick(sb, vs))}, fs})):
  match c:
    case Some{+x}:
      Co.so.no(K.KR1(kd, ST(Nv.Tup.out.of(Some{x}, q, sa, ca, ra, sb, cb, rb), vs, fs), N.St(Nv.Code.pick(Cd.Quan.is_dead(q), ca, ra), P.en1(P.pick(sa, vs)), Con{Cd.Frame{Nv.Code.then(Cd.Code.pair_b(q), cb), P.en1(P.pick(sb, vs))}, fs})), None{}, x, {==}, Equal.sym(Maybe<&2, Cd.Val>, Some{x}, None{}, h))
    case None{}:
      P.wait.run2(sb, sa, Nv.Code.then(Cd.Code.pair_b(q), cb), Nv.Code.pick(Cd.Quan.is_dead(q), ca, ra), kd, vs, fs)

# a pair that is no constant
def tup.k1(+q: Bk.Quan, oa: Nv.Out, ob: Nv.Out, +vs: Cd.Val, +kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>, h: {Nv.Tup.const(q, Nv.Code.const(N.rw(oa)), Nv.Code.const(N.rw(ob))) == None{} : Maybe<&2, Cd.Val>}) ->
  K.KR1(kd, ST(Nv.Tup.out(q, oa, ob), vs, fs), N.St(S.xc(Cd.Quan.is_dead(q), oa), P.en1(P.pick(N.ms(oa), vs)), Con{XF(Cd.Code.pair_b(q), False{}, ob, vs), fs})):
  match oa ob:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      tup.k0(Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), q, sa, ca, ra, sb, cb, rb, vs, kd, fs, h)

# a constant pair
def tup.lit(+q: Bk.Quan, oa: Nv.Out, ob: Nv.Out, +vs: Cd.Val, +kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>, +x: Cd.Val, -v: Cd.Val, +B: Nat, h: {Nv.Tup.const(q, Nv.Code.const(N.rw(oa)), Nv.Code.const(N.rw(ob))) == Some{x} : Maybe<&2, Cd.Val>},
  hc: K.P2({v == x : Cd.Val}, Li.Le(Nat.add(Nat.mul(5n, Co.dsz(x)), Nat.mul(2n, Bd.Fw(fs))), B))) -> Pk.KB(kd, ST(Nv.Tup.out(q, oa, ob), vs, fs), Cd.Step.ret(v, fs), B):
  match oa ob:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      %Equal.sym(Maybe<&2, Cd.Val>, Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), Some{x}, h) : Pk.KB(kd, ST(Nv.Tup.out.of(_, q, sa, ca, ra, sb, cb, rb), vs, fs), Cd.Step.ret(v, fs), B)
      Rk.lit.at(kd, fs, x, v, B, hc)

# the code of a pair that is a constant
def tup.lit.g(+q: Bk.Quan, oa: Nv.Out, ob: Nv.Out, +vs: Cd.Val, +kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>, +x: Cd.Val, +v: Cd.Val, h: {Nv.Tup.const(q, Nv.Code.const(N.rw(oa)), Nv.Code.const(N.rw(ob))) == Some{x} : Maybe<&2, Cd.Val>}, hc: {v == x : Cd.Val}) ->
  Ca.Stays(kd, ST(Nv.Tup.out(q, oa, ob), vs, fs), N.St(Cd.Code.lit{v}, P.en1(Cd.Val.nil{}), fs)):
  match oa ob:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      %Equal.sym(Maybe<&2, Cd.Val>, Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), Some{x}, h) : Ca.Stays(kd, ST(Nv.Tup.out.of(_, q, sa, ca, ra, sb, cb, rb), vs, fs), N.St(Cd.Code.lit{v}, P.en1(Cd.Val.nil{}), fs))
      %Equal.sym(Cd.Val, v, x, hc) : Ca.Stays(kd, N.St(Cd.Code.lit{x}, P.en1(Cd.Val.nil{}), fs), N.St(Cd.Code.lit{_}, P.en1(Cd.Val.nil{}), fs))
      (0n, ({==}, {==}))

def const.q0(a: Maybe<&2, Cd.Val>, b: Maybe<&2, Cd.Val>) -> {Nv.Tup.const(Bk.Quan.Q0{}, a, b) == None{} : Maybe<&2, Cd.Val>}:
  match a b:
    case Some{_} Some{_}:
      {==}
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

# x is F and some more
def Up(-x: Nat, -F: Nat) -> Data:
  Sigma<&2, &2, Nat, d => {x == Nat.add(d, F) : Nat}>

def up.uw(+u: Bk.Term, +ws: List<&2, Nat>, +a: Nat) -> Up(Wt.uw(u, ws, a), a):
  +d = Wt.uw(u, ws, 0n)
  (d, Equal.trans(Nat, Wt.uw(u, ws, a), Nat.add(a, d), Nat.add(d, a), (%K.add_zero(a) : {Wt.uw(u, ws, _) == Nat.add(a, d) : Nat}; Wt.uw.add(a, u, ws, 0n) : {Wt.uw(u, ws, a) == Nat.add(a, d) : Nat}), Ktp.add.comm(a, d)))

def up.trans(+x: Nat, +y: Nat, +z: Nat, p: Up(x, y), q: Up(y, z)) -> Up(x, z):
  (+d, e) = p
  (+c, g) = q
  (Nat.add(d, c), Equal.trans(Nat, x, Nat.add(d, y), Nat.add(Nat.add(d, c), z), e, Equal.trans(Nat, Nat.add(d, y), Nat.add(d, Nat.add(c, z)), Nat.add(Nat.add(d, c), z), Equal.cong(Nat, Nat, n => Nat.add(d, n), y, Nat.add(c, z), g),
    Equal.sym(Nat, Nat.add(Nat.add(d, c), z), Nat.add(d, Nat.add(c, z)), Cx.add_assoc(d, c, z)))))

def up.s(+x: Nat, +y: Nat, p: Up(x, y)) -> Up(1n+x, y):
  (+d, e) = p
  (1n+d, Equal.cong(Nat, Nat, n => 1n+n, x, Nat.add(d, y), e))

def tup.w(+a: Bk.Term, +b: Bk.Term, +ws: List<&2, Nat>, +F: Nat) -> Up(Wt.uw(a, ws, 1n+Wt.uw(b, ws, 1n+F)), F):
  +y = {1n+Wt.uw(b, ws, 1n+F) : Nat}
  up.trans(Wt.uw(a, ws, y), y, F, up.uw(a, ws, y), up.trans(y, 1n+F, F, up.s(Wt.uw(b, ws, 1n+F), 1n+F, up.uw(b, ws, 1n+F)), (1n, {==})))

def tup.go(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), nf: {S.isfin(s) == False{} : Bool}, +hg: {Gh.full(Gh.G.tup{q, Rw.RAW(ds, a, es), Rw.RAW(ds, b, es)}) == True{} : Bool},
  k: Pk.KB(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), Gh.G.tup{q, Rw.RAW(ds, a, es), Rw.RAW(ds, b, es)}), S.kfs(Nv.Sigs.of(ds), fs, kf)), S.Bo(S.tms(s), kf)),
  ea: {S.al(fs) == S.als(s) : Bool}, et: {Cx.plugs(S.cx(fs), Bk.Term.Tup{q, El.Term.subst(a, Gh.te(es), 0n), El.Term.subst(b, Gh.te(es), 0n)}) == S.tms(s) : Bk.Term}, +ew: {S.mw(s) == 1n+Wt.uw(a, Wt.gws(es), 1n+Wt.uw(b, Wt.gws(es), 1n+S.fw(fs))) : Nat}, w: Up(Wt.uw(a, Wt.gws(es), 1n+Wt.uw(b, Wt.gws(es), 1n+S.fw(fs))), S.fw(fs)), hc: {Ks.Val.is_const(Gh.val(Nv.Sigs.of(ds), Gh.G.tup{q, Rw.RAW(ds, a, es), Rw.RAW(ds, b, es)})) == True{} : Bool}, l: Ca.Stays(Nv.Book.code(ds), S.kst(ds, s, kf), N.St(Cd.Code.lit{Gh.val(Nv.Sigs.of(ds), Gh.G.tup{q, Rw.RAW(ds, a, es), Rw.RAW(ds, b, es)})}, P.en1(Cd.Val.nil{}), S.kfs(Nv.Sigs.of(ds), fs, kf)))) -> S.Res<ds, kf, s>:
  (+d, e) = w
  +ga = Rw.RAW(ds, a, es)
  +gb = Rw.RAW(ds, b, es)
  +a0 = El.Term.subst(a, Gh.te(es), 0n)
  +b0 = El.Term.subst(b, Gh.te(es), 0n)
  +g = {Gh.G.tup{q, ga, gb} : Gh.G}
  +t = {Bk.Term.Tup{q, a0, b0} : Bk.Term}
  +hw = {(Rw.raw.wf(a, ds, es, hs), Rw.raw.wf(b, ds, es, hs)) : Gh.wf(g, ds)}
  S3.go.x(ds, kf, s, S.Cf.ret{g, fs}, nf, (hg, hw, hf), k,
    Sk.rv.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), t), S.mw(s), Cx.plugs(S.cx(fs), Gh.tm(g)), S.fw(fs), S.al(fs), ea, et,
      S3.rv.lift(ds, fs, hf, t, S.mw(s), Gh.tm(g), S.fw(fs), Cx.Pg.same{
        Equal.trans(Bk.Term, t, Bk.Term.Tup{q, Gh.tm(ga), b0}, Gh.tm(g), Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Tup{q, z, b0}, a0, Gh.tm(ga), Equal.sym(Bk.Term, Gh.tm(ga), a0, Rw.raw.tm(a, ds, es))),
          Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Tup{q, Gh.tm(ga), z}, b0, Gh.tm(gb), Equal.sym(Bk.Term, Gh.tm(gb), b0, Rw.raw.tm(b, ds, es)))),
        d, Equal.trans(Nat, S.mw(s), 1n+Wt.uw(a, Wt.gws(es), 1n+Wt.uw(b, Wt.gws(es), 1n+S.fw(fs))), 1n+Nat.add(d, S.fw(fs)), ew, Equal.cong(Nat, Nat, n => 1n+n, Wt.uw(a, Wt.gws(es), 1n+Wt.uw(b, Wt.gws(es), 1n+S.fw(fs))), Nat.add(d, S.fw(fs)), e))})), {==}, S.Mid.lit{g, P.en1(Cd.Val.nil{}), fs, hg, hc, hw, hf, l})

def cn.full(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +x: Cd.Val, h: Co.CN(Gh.G.tup{q, Rw.RAW(ds, a, es), Rw.RAW(ds, b, es)}, Nv.Sigs.of(ds), x)) -> {Gh.full(Gh.G.tup{q, Rw.RAW(ds, a, es), Rw.RAW(ds, b, es)}) == True{} : Bool}:
  (_, f, _) = h
  f

def cn.eq(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +x: Cd.Val, h: Co.CN(Gh.G.tup{q, Rw.RAW(ds, a, es), Rw.RAW(ds, b, es)}, Nv.Sigs.of(ds), x)) -> {Gh.val(Nv.Sigs.of(ds), Gh.G.tup{q, Rw.RAW(ds, a, es), Rw.RAW(ds, b, es)}) == x : Cd.Val}:
  (f, _, _) = h
  f

# a pair whose first component runs
def tup.live(c: Maybe<&2, Cd.Val>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool},
  +e: {Nv.Tup.const(q, Nv.Code.const(N.rw(S.xo(Nv.Sigs.of(ds), a, es))), Nv.Code.const(N.rw(S.xo(Nv.Sigs.of(ds), b, es)))) == c : Maybe<&2, Cd.Val>},
  +ew: {S.mw(S.Cf.ev{Bk.Term.Tup{q, a, b}, es, fs}) == 1n+Wt.uw(a, Wt.gws(es), 1n+Wt.uw(b, Wt.gws(es), 1n+S.fw(fs))) : Nat}) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Tup{q, a, b}, es, fs}>:
  match c:
    case Some{+x}:
      +s = {S.Cf.ev{Bk.Term.Tup{q, a, b}, es, fs} : S.Cf}
      +oa = S.xo(Nv.Sigs.of(ds), a, es)
      +ob = S.xo(Nv.Sigs.of(ds), b, es)
      +g = {Gh.G.tup{q, Rw.RAW(ds, a, es), Rw.RAW(ds, b, es)} : Gh.G}
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      +cn = Co.tup.cn(q, a, b, ds, es, x, e)
      +tt = {Bk.Term.Tup{q, El.Term.subst(a, Gh.te(es), 0n), El.Term.subst(b, Gh.te(es), 0n)} : Bk.Term}
      tup.go(ds, kf, s, q, a, b, es, fs, hs, hf, {==}, cn.full(q, a, b, ds, es, x, cn),
        Pk.kb.mono(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), kf2), Rk.RB(Bk.Term.Tup{q, a, b}, es, kf2), S.Bo(S.tms(s), kf), Bd.rb(fs, ds, kf, tt, hf),
          tup.lit(q, oa, ob, Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), kf2, x, Gh.val(Nv.Sigs.of(ds), g), Rk.RB(Bk.Term.Tup{q, a, b}, es, kf2), e, Rk.tup.bc(q, a, b, ds, es, kf2, x, cn))),
        {==}, {==}, ew, tup.w(a, b, Wt.gws(es), S.fw(fs)), Kn.pair(q, a, b, ds, es, x, e, cn.eq(q, a, b, ds, es, x, cn)), tup.lit.g(q, oa, ob, Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), kf2, x, Gh.val(Nv.Sigs.of(ds), g), e, cn.eq(q, a, b, ds, es, x, cn)))
    case None{}:
      +s = {S.Cf.ev{Bk.Term.Tup{q, a, b}, es, fs} : S.Cf}
      +s2 = {S.Cf.ev{a, es, Con{S.Fr.tupb{q, b, es}, fs}} : S.Cf}
      +oa = S.xo(Nv.Sigs.of(ds), a, es)
      +ob = S.xo(Nv.Sigs.of(ds), b, es)
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      go.same(ds, kf, s, s2, fs, hf, El.Term.subst(Bk.Term.Tup{q, a, b}, Gh.te(es), 0n), {==}, (hs, ((hq, hs), hf)),
        (%hq : K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), N.St(Nv.Code.pick(_, Nv.Out.code(oa), N.rw(oa)), S.xe(oa, Gh.val(Nv.Sigs.of(ds), es)), Con{XF(Cd.Code.pair_b(q), False{}, ob, Gh.val(Nv.Sigs.of(ds), es)), kf2})); tup.k1(q, oa, ob, Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), kf2, e) : K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf))), {==}, {==}, 0n, ew, {==}, {==}, {==})

def ev.tup(q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds)) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Tup{q, a, b}, es, fs}>:
  match q:
    case Bk.Quan.Q0{}:
      +s = {S.Cf.ev{Bk.Term.Tup{Bk.Quan.Q0{}, a, b}, es, fs} : S.Cf}
      +g = Rw.RAW(ds, a, es)
      +s2 = {S.Cf.ev{b, es, Con{S.Fr.tupa{Bk.Quan.Q0{}, g}, fs}} : S.Cf}
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      +oa = S.xo(Nv.Sigs.of(ds), a, es)
      +ob = S.xo(Nv.Sigs.of(ds), b, es)
      +F1 = {Con{XF(Cd.Code.pair_b(Bk.Quan.Q0{}), False{}, ob, Gh.val(Nv.Sigs.of(ds), es)), kf2} : List<&2, Cd.Frame>}
      +a0 = El.Term.subst(a, Gh.te(es), 0n)
      +b0 = El.Term.subst(b, Gh.te(es), 0n)
      +B = S.Bo(S.tms(s), kf)
      S3.go.x(ds, kf, s, s2, {==}, (hs, (({==}, Rw.raw.wf(a, ds, es, hs)), hf)),
        Pk.kb.pre(Nv.Book.code(ds), S.kst(ds, s, kf), Rk.RS(ds, a, es, F1), S.kst(ds, s2, kf), B, K.kr.of1(Nv.Book.code(ds), S.kst(ds, s, kf), Rk.RS(ds, a, es, F1), tup.k1(Bk.Quan.Q0{}, oa, ob, Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), kf2, const.q0(Nv.Code.const(N.rw(oa)), Nv.Code.const(N.rw(ob))))),
          Pk.kb.trans(Nv.Book.code(ds), Rk.RS(ds, a, es, F1), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), F1), S.kst(ds, s2, kf), B,
            Pk.kb.mono(Nv.Book.code(ds), Rk.RS(ds, a, es, F1), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), F1), Rk.RB(a, es, F1), B, Sz.le.trans(Rk.RB(a, es, F1), Rk.RB(Bk.Term.Tup{Bk.Quan.Q0{}, a, b}, es, kf2), B, Rk.tup.ba(Bk.Quan.Q0{}, a, b, ds, es, kf2, hs), Bd.rb(fs, ds, kf, Bk.Term.Tup{Bk.Quan.Q0{}, a0, b0}, hf)), Rk.raw.k(a, ds, es, F1, hs)),
            (0n, (1n, {==}), Pk.hw.zero(B)))),
        S3.rv.lift(ds, fs, hf, Bk.Term.Tup{Bk.Quan.Q0{}, a0, b0}, S.mw(s), Bk.Term.Tup{Bk.Quan.Q0{}, Gh.tm(g), b0}, S.mw(s2),
          Cx.Pg.same{Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Tup{Bk.Quan.Q0{}, z, b0}, a0, Gh.tm(g), Equal.sym(Bk.Term, Gh.tm(g), a0, Rw.raw.tm(a, ds, es))), 0n, {==}}), {==}, S.Mid.raw{S.Raws.of{a, es, S.Fr.tupb{Bk.Quan.Q0{}, b, es}, fs, hs, hs, hf, Ca.stays.kr(Nv.Book.code(ds), S.kst(ds, s, kf), Rk.RS(ds, a, es, F1), K.kr.of1(Nv.Book.code(ds), S.kst(ds, s, kf), Rk.RS(ds, a, es, F1), tup.k1(Bk.Quan.Q0{}, oa, ob, Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), kf2, const.q0(Nv.Code.const(N.rw(oa)), Nv.Code.const(N.rw(ob))))))}})
    case Bk.Quan.Q1{}:
      tup.live(Nv.Tup.const(Bk.Quan.Q1{}, Nv.Code.const(N.rw(S.xo(Nv.Sigs.of(ds), a, es))), Nv.Code.const(N.rw(S.xo(Nv.Sigs.of(ds), b, es)))), Bk.Quan.Q1{}, a, b, ds, kf, es, fs, hs, hf, {==}, {==}, {==})
    case Bk.Quan.Q2{}:
      tup.live(Nv.Tup.const(Bk.Quan.Q2{}, Nv.Code.const(N.rw(S.xo(Nv.Sigs.of(ds), a, es))), Nv.Code.const(N.rw(S.xo(Nv.Sigs.of(ds), b, es)))), Bk.Quan.Q2{}, a, b, ds, kf, es, fs, hs, hf, {==}, {==}, {==})

# Values
# ------

def ev.val(+u: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +g: Gh.G, hgf: {Gh.full(g) == True{} : Bool}, +hgw: Gh.wf(g, ds), +et: {El.Term.subst(u, Gh.te(es), 0n) == Gh.tm(g) : Bk.Term}, ew: {Wt.uw(u, Wt.gws(es), S.fw(fs)) == 1n+S.fw(fs) : Nat},
  +k: Ca.Kv(Nv.Book.code(ds), Pd.stE(Nv.Sigs.of(ds), u, es, S.kfs(Nv.Sigs.of(ds), fs, kf)), Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf))) -> S.Res<ds, kf, S.Cf.ev{u, es, fs}>:
  S.Res.go{S.Cf.ret{g, fs}, {==}, (hgf, hgw, hf), K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), Bd.bl(K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), ds, S.Cf.ev{u, es, fs}, S.Cf.ret{g, fs}, kf, Bd.ret(fs, ds, kf, Gh.val(Nv.Sigs.of(ds), g), El.Term.subst(u, Gh.te(es), 0n), hf, (%Equal.sym(Bk.Term, El.Term.subst(u, Gh.te(es), 0n), Gh.tm(g), et) : Wd.Vb(Gh.val(Nv.Sigs.of(ds), g), _); Wd.val(g, ds, Nv.Sigs.of(ds), hgw) : Wd.Vb(Gh.val(Nv.Sigs.of(ds), g), El.Term.subst(u, Gh.te(es), 0n))))), Ca.kv.path(Nv.Book.code(ds), Pd.stE(Nv.Sigs.of(ds), u, es, S.kfs(Nv.Sigs.of(ds), fs, kf)), Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf), k), S3.rv.lift(ds, fs, hf, El.Term.subst(u, Gh.te(es), 0n), Wt.uw(u, Wt.gws(es), S.fw(fs)), Gh.tm(g), S.fw(fs), Cx.Pg.same{et, 0n, ew}), {==}, S.mid.fr(ds, kf, Pd.stE(Nv.Sigs.of(ds), u, es, S.kfs(Nv.Sigs.of(ds), fs, kf)), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), fs, hf, Ca.kv.last(Nv.Book.code(ds), Pd.stE(Nv.Sigs.of(ds), u, es, S.kfs(Nv.Sigs.of(ds), fs, kf)), Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf), k))}

def ev.node(+u: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +ht: {El.Term.takes(u) == True{} : Bool}) -> S.Res<ds, kf, S.Cf.ev{u, es, fs}>:
  ev.val(u, ds, kf, es, fs, hs, hf, Gh.G.fun{u, es}, {==}, (ht, hs), {==}, Kt.uw.nd(u, Wt.gws(es), S.fw(fs), ht), Rw.clo.run(u, Nv.Sigs.of(ds), es, Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf), ht))
