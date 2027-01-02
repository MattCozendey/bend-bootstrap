# Naive: a term runs its parts
# ============================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ../../../Shared/proofs/kit.bend as Ks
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
import ../../../Shared/proofs/lin.bend as L
import ./size.bend as Sz
import ./state3.bend as S3
import ./sima.bend as Sa
import ./simk.bend as Sk
import ./simr2.bend as Sr2
import ../../../Theory/proofs/subst.bend as Ssb
import ./sime.bend as Se
import ../../../Shared/proofs/split.bend as By
import ../../Flat/proofs/terms.bend as Te

def ST(+o: Nv.Out, +vs: Cd.Val, fs: List<&2, Cd.Frame>) -> Cd.Step:
  N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), fs)

# the frame of x, that goes to the code f
def XF(f: Cd.Code, dead: Bool, +o: Nv.Out, +vs: Cd.Val) -> Cd.Frame:
  Cd.Frame{Nv.Code.then(f, S.xc(dead, o)), S.xe(o, vs)}

def let0.f(ov: Nv.Out, of: Nv.Out, +g: Cd.Val, +vs: Cd.Val, -fs: List<&2, Cd.Frame>, +h: Ks.No(Nv.Mask.head(N.ms(of)))) -> {ST(of, Cd.Val.con{g, vs}, fs) == ST(Nv.Let.out(Bk.Quan.Q0{}, ov, of), vs, fs) : Cd.Step}:
  match ov of:
    case Nv.Out{+sv, _, +rv, _, _} Nv.Out{+sf, +cf, _, _, _}:
      %Equal.sym(Bool, Nv.Mask.head(sf), False{}, h) : {N.St(cf, P.en1(P.pick(sf, Cd.Val.con{g, vs})), fs) == ST(Nv.Let.dead(_, sf, cf, sv, rv), vs, fs) : Cd.Step}
      Equal.cong(Cd.Val, Cd.Step, z => N.St(cf, P.en1(z), fs), P.pick(sf, Cd.Val.con{g, vs}), P.pick(Nv.Mask.tail(sf), vs), {\{Nil: h2 => {==}; \{Con: \{False: _ => h2 => {==}; \{True: +r => h2 => Ks.ft({P.pick(Con{True{}, r}, Cd.Val.con{g, vs}) == P.pick(r, vs) : Cd.Val}, h2); \{}}}; \{}}} : @s2: List<&2, Bool> -> @h2: Ks.No(Nv.Mask.head(s2)) -> {P.pick(s2, Cd.Val.con{g, vs}) == P.pick(Nv.Mask.tail(s2), vs) : Cd.Val}}(sf, h))

def let0.t(ov: Nv.Out, of: Nv.Out, +g: Cd.Val, +vs: Cd.Val, +kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>, h: Ks.Yes(Nv.Mask.head(N.ms(of))), +B: Nat, r: @+c: Cd.Code -> Pk.KB(kd, N.St(N.rw(ov), P.en1(P.pick(N.ms(ov), vs)), Con{Cd.Frame{c, P.en1(P.pick(Nv.Mask.tail(N.ms(of)), vs))}, fs}), Cd.Step.ret(g, Con{Cd.Frame{c, P.en1(P.pick(Nv.Mask.tail(N.ms(of)), vs))}, fs}), B)) ->
  Pk.KB(kd, ST(Nv.Let.out(Bk.Quan.Q0{}, ov, of), vs, fs), ST(of, Cd.Val.con{g, vs}, fs), B):
  match ov of:
    case Nv.Out{+sv, _, +rv, _, _} Nv.Out{+sf, +cf, _, _, _}:
      +t1 = Nv.Mask.tail(sf)
      +c = Nv.Lam.bind(None{}, Bk.Quan.Q0{}, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf)
      +F = {Cd.Frame{c, P.en1(P.pick(t1, vs))} : Cd.Frame}
      +X = {Cd.Val.con{P.pick(t1, vs), Cd.Val.con{g, Cd.Val.nil{}}} : Cd.Val}
      +s1 = N.St(Nv.Code.wait(t1, sv, c, rv), P.en1(P.pick(Nv.Mask.or(t1, sv), vs)), fs)
      +s2 = N.St(rv, P.en1(P.pick(sv, vs)), Con{F, fs})
      +s3 = Cd.Step.ret(g, Con{F, fs})
      +s4 = N.St(cf, P.en1(P.pick(sf, Cd.Val.con{g, vs})), fs)
      %Equal.sym(Bool, Nv.Mask.head(sf), True{}, h) : Pk.KB(kd, ST(Nv.Let.dead(_, sf, cf, sv, rv), vs, fs), s4, B)
      Pk.kb.pre(kd, s1, s2, s4, B, K.kr.of1(kd, s1, s2, P.wait.run(t1, sv, c, rv, kd, vs, fs)), Pk.kb.trans(kd, s2, s3, s4, B, r(c),
        (0n, Sr2.bind.run1(Bk.Quan.Q0{}, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf, kd, X, g, vs, Cd.Val.nil{}, fs, {==}, {==}, {==}, {==}, {==}), Ks.le.of_zero(B))))

def let0.rv(+v: Bk.Term, +f: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds)) ->
  S.Rv(S.al(fs), S.al(fs), ds, S.tms(S.Cf.ev{Bk.Term.Let{Bk.Quan.Q0{}, v, f}, es, fs}), S.mw(S.Cf.ev{Bk.Term.Let{Bk.Quan.Q0{}, v, f}, es, fs}), S.tms(S.Cf.ev{f, Gh.G.con{True{}, Rw.RAW(ds, v, es), es}, fs}), S.mw(S.Cf.ev{f, Gh.G.con{True{}, Rw.RAW(ds, v, es), es}, fs})):
  +g = Rw.RAW(ds, v, es)
  -t2 = El.Term.subst(f, Con{Gh.tm(g), Gh.te(es)}, 0n)
  +v0 = Gh.subst.te(v, es)
  +t = {Bk.Term.Let{Bk.Quan.Q0{}, v0, El.Term.subst(f, Gh.te(es), 1n)} : Bk.Term}
  -t1 = El.Eval.step(ds, t)
  S3.rv.lift(ds, fs, hf, t, S.mw(S.Cf.ev{Bk.Term.Let{Bk.Quan.Q0{}, v, f}, es, fs}), t2, S.mw(S.Cf.ev{f, Gh.G.con{True{}, g, es}, fs}),
    Cx.Pg.steps{0n, (%Equal.sym(Bk.Term, Gh.tm(g), v0, Rw.raw.tm(v, ds, es)) : {t1 == Some{El.Term.subst(f, Con{_, Gh.te(es)}, 0n)} : Maybe<Bk.Term>};
      (%Ssb.subst_inst(f, Gh.te(es), v0) : {t1 == Some{_} : Maybe<Bk.Term>}; {==} : {t1 == Some{El.Term.subst(f, Con{v0, Gh.te(es)}, 0n)} : Maybe<Bk.Term>})
      : {t1 == Some{t2} : Maybe<Bk.Term>})})

def ev.let0(b: Bool, +v: Bk.Term, +f: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +h: {Nv.Mask.head(N.ms(S.xo(Nv.Sigs.of(ds), f, Gh.G.con{True{}, Rw.RAW(ds, v, es), es}))) == b : Bool}, r: S.Res<ds, kf, S.Cf.ev{f, Gh.G.con{True{}, Rw.RAW(ds, v, es), es}, fs}>) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Let{Bk.Quan.Q0{}, v, f}, es, fs}>:
  match b:
    case True{}:
      +t1 = Nv.Sigs.of(ds)
      +t2 = S.kfs(t1, fs, kf)
      +g = Rw.RAW(ds, v, es)
      +e2 = {Gh.G.con{b, g, es} : Gh.G}
      +v0 = Gh.subst.te(v, es)
      +f1 = El.Term.subst(f, Gh.te(es), 1n)
      +B = S.Bo(S.tms(S.Cf.ev{Bk.Term.Let{Bk.Quan.Q0{}, v, f}, es, fs}), kf)
      +EE = P.en1(P.pick(Nv.Mask.tail(N.ms(S.xo(t1, f, e2))), Gh.val(t1, es)))
      S3.go.x(ds, kf, S.Cf.ev{Bk.Term.Let{Bk.Quan.Q0{}, v, f}, es, fs}, S.Cf.ev{f, e2, fs}, {==}, (({==}, Rw.raw.wf(v, ds, es, hs), hs), hf),
        let0.t(S.xo(t1, v, es), S.xo(t1, f, e2), Gh.val(t1, g), Gh.val(t1, es), Nv.Book.code(ds), t2, h, B,
          c => Pk.kb.mono(Nv.Book.code(ds), Rk.RS(ds, v, es, Con{Cd.Frame{c, EE}, t2}), Cd.Step.ret(Gh.val(t1, g), Con{Cd.Frame{c, EE}, t2}), Rk.RB(v, es, Con{Cd.Frame{c, EE}, t2}), B,
            Bd.under(fs, ds, kf, Sz.sz(v0), Wd.ew(EE), Bk.Term.Let{Bk.Quan.Q0{}, v0, f1}, hf, L.le([Wd.ew(EE), Sz.sz(v0), Sz.sz(f1)], [L.F{L.M{2n, L.V{0n}}, L.M{5n, L.V{2n}}}], L.P{L.M{5n, L.V{1n}}, L.M{2n, L.P{L.C{2n}, L.V{0n}}}}, L.M{5n, L.p.C11()}, (Bd.let.b(b, f, es, t1, Wd.env(es, ds, t1, hs)), {==}))), Rk.raw.k(v, ds, es, Con{Cd.Frame{c, EE}, t2}, hs))), let0.rv(v, f, ds, kf, es, fs, hs, hf))
    case False{}:
      +t3 = Nv.Sigs.of(ds)
      +g = Rw.RAW(ds, v, es)
      +e2 = {Gh.G.con{True{}, g, es} : Gh.G}
      Se.res.pre(ds, kf, S.Cf.ev{Bk.Term.Let{Bk.Quan.Q0{}, v, f}, es, fs}, S.Cf.ev{f, e2, fs}, {==}, {==}, let0.f(S.xo(t3, v, es), S.xo(t3, f, e2), Gh.val(t3, g), Gh.val(t3, es), S.kfs(t3, fs, kf), h), {==}, let0.rv(v, f, ds, kf, es, fs, hs, hf), r)

def let.k1(q: Bk.Quan, ov: Nv.Out, of: Nv.Out, +vs: Cd.Val, +kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>, h: Ks.No(Cd.Quan.is_dead(q))) ->
  K.KR1(kd, ST(Nv.Let.out(q, ov, of), vs, fs), ST(ov, vs, Con{Cd.Frame{Nv.Lam.bind(None{}, q, N.ms(of), Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), Nv.Out.code(of)), P.en1(P.pick(Nv.Mask.tail(N.ms(of)), vs))}, fs})):
  match q ov of:
    case Bk.Quan.Q0{} Nv.Out{_, _, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      Ks.ft(K.KR1(kd, ST(Nv.Let.out(q, ov, of), vs, fs), ST(ov, vs, Con{Cd.Frame{Te.bind.loc(q, sf, cf), P.en1(P.pick(Nv.Mask.tail(sf), vs))}, fs})), h)
    case Bk.Quan.Q1{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      P.wait.run(Nv.Mask.tail(sf), sv, Te.bind.loc(q, sf, cf), cv, kd, vs, fs)
    case Bk.Quan.Q2{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      P.wait.run(Nv.Mask.tail(sf), sv, Te.bind.loc(q, sf, cf), cv, kd, vs, fs)

# the state s of the term t goes to the state s2 of the same term
def go.same(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +s2: S.Cf, +fs: List<&2, S.Fr>, hf: S.FsOk(fs, ds), +t: Bk.Term, nf: Ks.No(S.isfin(s)), ok: S.Ok(s2, ds), k: K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf)),
  ea: {S.al(fs) == S.als(s) : Bool}, et: {Cx.plugs(S.cx(fs), t) == S.tms(s) : Bk.Term}, d: Nat, ew: {S.mw(s) == 1n+Nat.add(d, S.mw(s2)) : Nat}, eb: {S.al(fs) == S.als(s2) : Bool}, eT: {Cx.plugs(S.cx(fs), t) == S.tms(s2) : Bk.Term}) -> S.Res<ds, kf, s>:
  S.Res.go{s2, nf, ok, 0n, Bd.bz(ds, s, s2, kf), k, Sa.rv.same(ds, s, fs, hf, t, ea, et, S.mw(s2), d, ew, S.als(s2), eb, S.tms(s2), eT)}

def ev.let(+q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +hq: Ks.No(Cd.Quan.is_dead(q))) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Let{q, v, f}, es, fs}>:
  +s = {S.Cf.ev{Bk.Term.Let{q, v, f}, es, fs} : S.Cf}
  +s2 = {S.Cf.ev{v, es, Con{S.Fr.let{q, f, es}, fs}} : S.Cf}
  go.same(ds, kf, s, s2, fs, hf, El.Term.subst(Bk.Term.Let{q, v, f}, Gh.te(es), 0n), {==}, (hs, ((hq, hs), hf)),
    let.k1(q, S.xo(Nv.Sigs.of(ds), v, es), Nv.Term.out(Nv.Sigs.of(ds), f, Con{Cd.Quan.is_dead(q), Gh.tns(es)}, None{}, None{}, Nil{}), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf), hq), {==}, {==}, 0n, {==}, {==}, {==})

# Min, Rwt
# --------

def min.k(oa: Nv.Out, ob: Nv.Out, +vs: Cd.Val, +kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>) -> K.KR1(kd, ST(Nv.Min.out(oa, ob), vs, fs), ST(oa, vs, Con{XF(Te.min.loc(), False{}, ob, vs), fs})):
  match oa ob:
    case Nv.Out{+sa, +ca, _, _, _} Nv.Out{+sb, +cb, _, _, _}:
      P.wait.run2(sb, sa, Nv.Code.then(Te.min.loc(), cb), ca, kd, vs, fs)

def rwt.k(oa: Nv.Out, ob: Nv.Out, +vs: Cd.Val, +kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>) -> K.KR1(kd, ST(Nv.Rwt.out(oa, ob), vs, fs), ST(oa, vs, Con{Cd.Frame{Cd.Code.rfl{Cd.Atom.loc{1n}, Cd.Code.cut{[Nv.Atom.e()], Nv.Out.code(ob)}}, S.xe(ob, vs)}, fs})):
  match oa ob:
    case Nv.Out{+sa, +ca, _, _, _} Nv.Out{+sb, +cb, _, _, _}:
      P.wait.run2(sb, sa, Te.rfl.loc(cb), ca, kd, vs, fs)

# a pair that is no constant
def tup.k1(+q: Bk.Quan, oa: Nv.Out, ob: Nv.Out, +vs: Cd.Val, +kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>, h: {Nv.Tup.const(q, Nv.Code.const(N.rw(oa)), Nv.Code.const(N.rw(ob))) == None{} : Maybe<&2, Cd.Val>}) ->
  K.KR1(kd, ST(Nv.Tup.out(q, oa, ob), vs, fs), N.St(S.xc(Cd.Quan.is_dead(q), oa), P.en1(P.pick(N.ms(oa), vs)), Con{XF(Cd.Code.pair_b(q), False{}, ob, vs), fs})):
  match oa ob:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      -t1 = N.St(Nv.Code.pick(Cd.Quan.is_dead(q), ca, ra), P.en1(P.pick(sa, vs)), Con{Cd.Frame{Nv.Code.then(Cd.Code.pair_b(q), cb), P.en1(P.pick(sb, vs))}, fs})
      By.maybe(Cd.Val, Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), c => @h2: {c == None{} : Maybe<&2, Cd.Val>} -> K.KR1(kd, ST(Nv.Tup.out.of(c, q, sa, ca, ra, sb, cb, rb), vs, fs), t1), h2 => P.wait.run2(sb, sa, Nv.Code.then(Cd.Code.pair_b(q), cb), Nv.Code.pick(Cd.Quan.is_dead(q), ca, ra), kd, vs, fs), +x => h2 => Co.so.no(K.KR1(kd, ST(Nv.Tup.out.of(Some{x}, q, sa, ca, ra, sb, cb, rb), vs, fs), t1), None{}, x, {==}, Equal.sym(Maybe<&2, Cd.Val>, Some{x}, None{}, h2)))(h)

# x is F and some more
def Up(-x: Nat, -F: Nat) -> Data:
  Sigma<&2, &2, Nat, d => {x == Nat.add(d, F) : Nat}>

def up.uw(+u: Bk.Term, +ws: List<&2, Nat>, +a: Nat) -> Up(Wt.uw(u, ws, a), a):
  +d = Wt.uw(u, ws, 0n)
  (d, (%Ks.add.comm(a, d) : {Wt.uw(u, ws, a) == _ : Nat}; (%Ks.add.zero(a) : {Wt.uw(u, ws, _) == Nat.add(a, d) : Nat}; Wt.uw.add(a, u, ws, 0n) : {Wt.uw(u, ws, a) == Nat.add(a, d) : Nat})))

def up.trans(+x: Nat, +y: Nat, +z: Nat, p: Up(x, y), q: Up(y, z)) -> Up(x, z):
  (+d, e) = p
  (+c, g) = q
  (Nat.add(d, c), (%Equal.sym(Nat, Nat.add(Nat.add(d, c), z), Nat.add(d, Nat.add(c, z)), Ks.add.assoc(d, c, z)) : {x == _ : Nat}; %g : {x == Nat.add(d, _) : Nat}; e))

def up.s(+x: Nat, +y: Nat, p: Up(x, y)) -> Up(1n+x, y):
  (+d, e) = p
  (1n+d, (%e : {1n+x == 1n+_ : Nat}; {==}))

# a pair whose first component runs
def tup.live(c: Maybe<&2, Cd.Val>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +hq: Ks.No(Cd.Quan.is_dead(q)),
  +e: {Nv.Tup.const(q, Nv.Code.const(N.rw(S.xo(Nv.Sigs.of(ds), a, es))), Nv.Code.const(N.rw(S.xo(Nv.Sigs.of(ds), b, es)))) == c : Maybe<&2, Cd.Val>},
  +ew: {S.mw(S.Cf.ev{Bk.Term.Tup{q, a, b}, es, fs}) == 1n+Wt.uw(a, Wt.gws(es), 1n+Wt.uw(b, Wt.gws(es), 1n+S.fw(fs))) : Nat}) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Tup{q, a, b}, es, fs}>:
  match c:
    case Some{+x}:
      +t5 = Nv.Book.code(ds)
      +t4: Bk.Term = Bk.Term.Tup{q, a, b}
      +t2: Gh.G = Gh.G.tup{q, Rw.RAW(ds, a, es), Rw.RAW(ds, b, es)}
      +t1 = Nv.Sigs.of(ds)
      +s = {S.Cf.ev{t4, es, fs} : S.Cf}
      +oa = S.xo(t1, a, es)
      +ob = S.xo(t1, b, es)
      +g = {t2 : Gh.G}
      +kf2 = S.kfs(t1, fs, kf)
      -t3 = Cd.Step.ret(Gh.val(t1, g), kf2)
      +cn = Co.tup.cn(q, a, b, ds, es, x, e)
      +tt = {Bk.Term.Tup{q, Gh.subst.te(a, es), Gh.subst.te(b, es)} : Bk.Term}
      {\{Tuple: d => e2 => (+ga = Rw.RAW(ds, a, es); +gb = Rw.RAW(ds, b, es); +a0 = Gh.subst.te(a, es); +b0 = Gh.subst.te(b, es); +g2 = {Gh.G.tup{q, ga, gb} : Gh.G}; +t = {Bk.Term.Tup{q, a0, b0} : Bk.Term}; S3.go.x(ds, kf, s, S.Cf.ret{g2, fs}, {==}, ({\{Tuple: _ => \{Tuple: f => _ => f; \{}}; \{}} : @h3: Co.CN(t2, t1, x) -> Ks.Yes(Gh.full(t2))}(cn), (Rw.raw.wf(a, ds, es, hs), Rw.raw.wf(b, ds, es, hs)), hf), Pk.kb.mono(t5, S.kst(ds, s, kf), t3, Rk.RB(t4, es, kf2), S.Bo(S.tms(s), kf), Bd.rb(fs, ds, kf, tt, hf), {\{Nv.Out: sa => ca => +ra => _ => _ => \{Nv.Out: sb => cb => +rb => _ => _ => h2 => (%Equal.sym(Maybe<&2, Cd.Val>, Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), Some{x}, h2) : Pk.KB(t5, ST(Nv.Tup.out.of(_, q, sa, ca, ra, sb, cb, rb), Gh.val(t1, es), kf2), t3, Rk.RB(t4, es, kf2)); Rk.lit.at(t5, kf2, x, Gh.val(t1, g), Rk.RB(t4, es, kf2), Rk.tup.bc(q, a, b, ds, es, kf2, x, cn))); \{}}; \{}} : @oa2: Nv.Out -> @ob2: Nv.Out -> @h2: {Nv.Tup.const(q, Nv.Code.const(N.rw(oa2)), Nv.Code.const(N.rw(ob2))) == Some{x} : Maybe<&2, Cd.Val>} -> Pk.KB(t5, ST(Nv.Tup.out(q, oa2, ob2), Gh.val(t1, es), kf2), t3, Rk.RB(t4, es, kf2))}(oa, ob, e)), Sk.rv.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), t), S.mw(s), Cx.plugs(S.cx(fs), Gh.tm(g2)), S.fw(fs), S.al(fs), {==}, {==}, S3.rv.lift(ds, fs, hf, t, S.mw(s), Gh.tm(g2), S.fw(fs), Cx.Pg.same{ Equal.trans(Bk.Term, t, Bk.Term.Tup{q, Gh.tm(ga), b0}, Gh.tm(g2), (%Equal.sym(Bk.Term, Gh.tm(ga), a0, Rw.raw.tm(a, ds, es)) : {Bk.Term.Tup{q, a0, b0} == Bk.Term.Tup{q, _, b0} : Bk.Term}; {==}), Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Tup{q, Gh.tm(ga), z}, b0, Gh.tm(gb), Equal.sym(Bk.Term, Gh.tm(gb), b0, Rw.raw.tm(b, ds, es)))), d, (%e2 : {S.mw(s) == 1n+_ : Nat}; ew)})))); \{}} : @w2: Up(Wt.uw(a, Wt.gws(es), 1n+Wt.uw(b, Wt.gws(es), 1n+S.fw(fs))), S.fw(fs)) -> S.Res<ds, kf, s>}((+y = {1n+Wt.uw(b, Wt.gws(es), 1n+S.fw(fs)) : Nat}; up.trans(Wt.uw(a, Wt.gws(es), y), y, S.fw(fs), up.uw(a, Wt.gws(es), y), up.trans(y, 1n+S.fw(fs), S.fw(fs), up.s(Wt.uw(b, Wt.gws(es), 1n+S.fw(fs)), 1n+S.fw(fs), up.uw(b, Wt.gws(es), 1n+S.fw(fs))), (1n, {==})))))
    case None{}:
      +t6 = Nv.Sigs.of(ds)
      +s = {S.Cf.ev{Bk.Term.Tup{q, a, b}, es, fs} : S.Cf}
      +s2 = {S.Cf.ev{a, es, Con{S.Fr.tupb{q, b, es}, fs}} : S.Cf}
      +oa = S.xo(t6, a, es)
      +ob = S.xo(t6, b, es)
      +kf2 = S.kfs(t6, fs, kf)
      go.same(ds, kf, s, s2, fs, hf, El.Term.subst(Bk.Term.Tup{q, a, b}, Gh.te(es), 0n), {==}, (hs, ((hq, hs), hf)),
        (%hq : K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), N.St(Nv.Code.pick(_, Nv.Out.code(oa), N.rw(oa)), S.xe(oa, Gh.val(t6, es)), Con{XF(Cd.Code.pair_b(q), False{}, ob, Gh.val(t6, es)), kf2})); tup.k1(q, oa, ob, Gh.val(t6, es), Nv.Book.code(ds), kf2, e) : K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf))), {==}, {==}, 0n, ew, {==}, {==})

def ev.tup(q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds)) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Tup{q, a, b}, es, fs}>:
  match q:
    case Bk.Quan.Q0{}:
      +t3 = Nv.Book.code(ds)
      +t1 = Nv.Sigs.of(ds)
      +s = {S.Cf.ev{Bk.Term.Tup{q, a, b}, es, fs} : S.Cf}
      +g = Rw.RAW(ds, a, es)
      +s2 = {S.Cf.ev{b, es, Con{S.Fr.tupa{q, g}, fs}} : S.Cf}
      +kf2 = S.kfs(t1, fs, kf)
      +oa = S.xo(t1, a, es)
      +ob = S.xo(t1, b, es)
      +F1 = {Con{XF(Cd.Code.pair_b(q), False{}, ob, Gh.val(t1, es)), kf2} : List<&2, Cd.Frame>}
      +t2 = Rk.RS(ds, a, es, F1)
      +a0 = Gh.subst.te(a, es)
      +b0 = Gh.subst.te(b, es)
      +B = S.Bo(S.tms(s), kf)
      S3.go.x(ds, kf, s, s2, {==}, (hs, (({==}, Rw.raw.wf(a, ds, es, hs)), hf)),
        Pk.kb.pre(t3, S.kst(ds, s, kf), t2, S.kst(ds, s2, kf), B, K.kr.of1(t3, S.kst(ds, s, kf), t2, tup.k1(q, oa, ob, Gh.val(t1, es), t3, kf2, {\{Some: _ => \{Some: _ => {==}; \{None: {==}; \{}}}; \{None: _ => {==}; \{}}} : @a2: Maybe<&2, Cd.Val> -> @b2: Maybe<&2, Cd.Val> -> {Nv.Tup.const(Bk.Quan.Q0{}, a2, b2) == None{} : Maybe<&2, Cd.Val>}}(Nv.Code.const(N.rw(oa)), Nv.Code.const(N.rw(ob))))),
          Pk.kb.trans(t3, t2, Cd.Step.ret(Gh.val(t1, g), F1), S.kst(ds, s2, kf), B,
            Pk.kb.mono(t3, t2, Cd.Step.ret(Gh.val(t1, g), F1), Rk.RB(a, es, F1), B, Sz.le.trans(Rk.RB(a, es, F1), Rk.RB(Bk.Term.Tup{q, a, b}, es, kf2), B, Rk.tup.ba(q, a, b, ds, es, kf2, hs), Bd.rb(fs, ds, kf, Bk.Term.Tup{q, a0, b0}, hf)), Rk.raw.k(a, ds, es, F1, hs)),
            (0n, (1n, {==}), Ks.le.of_zero(B)))),
        S3.rv.lift(ds, fs, hf, Bk.Term.Tup{q, a0, b0}, S.mw(s), Bk.Term.Tup{q, Gh.tm(g), b0}, S.mw(s2),
          Cx.Pg.same{Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Tup{q, z, b0}, a0, Gh.tm(g), Equal.sym(Bk.Term, Gh.tm(g), a0, Rw.raw.tm(a, ds, es))), 0n, {==}}))
    case Bk.Quan.Q1{}:
      tup.live(Nv.Tup.const(q, Nv.Code.const(N.rw(S.xo(Nv.Sigs.of(ds), a, es))), Nv.Code.const(N.rw(S.xo(Nv.Sigs.of(ds), b, es)))), q, a, b, ds, kf, es, fs, hs, hf, {==}, {==}, {==})
    case Bk.Quan.Q2{}:
      tup.live(Nv.Tup.const(q, Nv.Code.const(N.rw(S.xo(Nv.Sigs.of(ds), a, es))), Nv.Code.const(N.rw(S.xo(Nv.Sigs.of(ds), b, es)))), q, a, b, ds, kf, es, fs, hs, hf, {==}, {==}, {==})

# Values
# ------

def ev.val(+u: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +g: Gh.G, hgf: Ks.Yes(Gh.full(g)), +hgw: Gh.wf(g, ds), +et: {Gh.subst.te(u, es) == Gh.tm(g) : Bk.Term}, ew: {Wt.uw(u, Wt.gws(es), S.fw(fs)) == 1n+S.fw(fs) : Nat},
  k: K.KV(Nv.Book.code(ds), Pd.stE(Nv.Sigs.of(ds), u, es, S.kfs(Nv.Sigs.of(ds), fs, kf)), Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf))) -> S.Res<ds, kf, S.Cf.ev{u, es, fs}>:
  +t2 = Gh.val(Nv.Sigs.of(ds), g)
  +t1 = Gh.subst.te(u, es)
  S.Res.go{S.Cf.ret{g, fs}, {==}, (hgf, hgw, hf), S.rw.val(ds, g, fs, kf), Bd.bl(S.rw.val(ds, g, fs, kf), ds, S.Cf.ev{u, es, fs}, S.Cf.ret{g, fs}, kf, Bd.ret(fs, ds, kf, t2, t1, hf, (%Equal.sym(Bk.Term, t1, Gh.tm(g), et) : Wd.Vb(t2, _); Wd.val(g, ds, Nv.Sigs.of(ds), hgw) : Wd.Vb(t2, t1)))), k, S3.rv.lift(ds, fs, hf, t1, Wt.uw(u, Wt.gws(es), S.fw(fs)), Gh.tm(g), S.fw(fs), Cx.Pg.same{et, 0n, ew})}

def ev.node(+u: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +ht: Ks.Yes(El.Term.takes(u))) -> S.Res<ds, kf, S.Cf.ev{u, es, fs}>:
  ev.val(u, ds, kf, es, fs, hs, hf, Gh.G.fun{u, es}, {==}, (ht, hs), {==}, Kt.uw.nd(u, Wt.gws(es), S.fw(fs), ht), Rw.clo.run(u, Nv.Sigs.of(ds), es, Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf), ht))
