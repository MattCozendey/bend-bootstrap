# Naive: a term runs its parts
# ============================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./pick.bend as P
import ./nodes.bend as N
import ./ghost.bend as Gh
import ./weight.bend as Wt
import ./ctx.bend as Cx
import ./pend.bend as Pd
import ./kwt.bend as Kt
import ./raw.bend as Rw
import ./rawk.bend as Rk
import ./state.bend as S
import ./state3.bend as S3
import ./sima.bend as Sa
import ./simr2.bend as Sr2
import ../../Codegen/sem_subst.bend as Ssb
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

def ev.ann(+x: Bk.Term, +T: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.wf(es, ds), +hf: S.FsOk(fs, ds), r: S.Res<ds, kf, S.Cf.ev{x, es, fs}>) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Ann{x, T}, es, fs}>:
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

def let0.t(ov: Nv.Out, of: Nv.Out, +g: Cd.Val, +vs: Cd.Val, +kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>, h: {Nv.Mask.head(N.ms(of)) == True{} : Bool}, r: @+F: Cd.Frame -> K.KR1(kd, N.St(N.rw(ov), P.en1(P.pick(N.ms(ov), vs)), Con{F, fs}), Cd.Step.ret(g, Con{F, fs}))) ->
  K.KR1(kd, ST(Nv.Let.out(Bk.Quan.Q0{}, ov, of), vs, fs), ST(of, Cd.Val.con{g, vs}, fs)):
  match ov of:
    case Nv.Out{+sv, _, +rv, _, _} Nv.Out{+sf, +cf, _, _, _}:
      +B = Nv.Lam.bind(Bk.Quan.Q0{}, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf)
      +F = {Cd.Frame{B, P.en1(P.pick(Nv.Mask.tail(sf), vs))} : Cd.Frame}
      +X = {Cd.Val.con{P.pick(Nv.Mask.tail(sf), vs), Cd.Val.con{g, Cd.Val.nil{}}} : Cd.Val}
      +s1 = N.St(Nv.Code.wait(Nv.Mask.tail(sf), sv, B, rv), P.en1(P.pick(Nv.Mask.or(Nv.Mask.tail(sf), sv), vs)), fs)
      +s2 = N.St(rv, P.en1(P.pick(sv, vs)), Con{F, fs})
      +s3 = Cd.Step.ret(g, Con{F, fs})
      +s4 = N.St(cf, P.en1(P.pick(sf, Cd.Val.con{g, vs})), fs)
      %Equal.sym(Bool, Nv.Mask.head(sf), True{}, h) : K.KR1(kd, ST(Nv.Let.dead(_, sf, cf, sv, rv), vs, fs), s4)
      K.kr.trans1(kd, s1, s2, s4, P.wait.run(Nv.Mask.tail(sf), sv, B, rv, kd, vs, fs), K.kr.trans(kd, s2, s3, s4, K.kr.of1(kd, s2, s3, r(F)),
        K.kr.of1(kd, s3, s4, Sr2.bind.run1(Bk.Quan.Q0{}, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf, kd, X, g, vs, Cd.Val.nil{}, fs, {==}, {==}, {==}, {==}, {==}))))

def let0.rv(+v: Bk.Term, +f: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.wf(es, ds), +hf: S.FsOk(fs, ds)) ->
  S.Rv(S.al(fs), S.al(fs), ds, S.tms(S.Cf.ev{Bk.Term.Let{Bk.Quan.Q0{}, v, f}, es, fs}), S.mw(S.Cf.ev{Bk.Term.Let{Bk.Quan.Q0{}, v, f}, es, fs}), S.tms(S.Cf.ev{f, Gh.G.con{True{}, Rw.RAW(ds, v, es), es}, fs}), S.mw(S.Cf.ev{f, Gh.G.con{True{}, Rw.RAW(ds, v, es), es}, fs})):
  +g = Rw.RAW(ds, v, es)
  +v0 = El.Term.subst(v, Gh.te(es), 0n)
  +t = {Bk.Term.Let{Bk.Quan.Q0{}, v0, El.Term.subst(f, Gh.te(es), 1n)} : Bk.Term}
  S3.rv.lift(ds, fs, hf, t, S.mw(S.Cf.ev{Bk.Term.Let{Bk.Quan.Q0{}, v, f}, es, fs}), El.Term.subst(f, Con{Gh.tm(g), Gh.te(es)}, 0n), S.mw(S.Cf.ev{f, Gh.G.con{True{}, g, es}, fs}),
    Cx.Pg.steps{0n, (%Equal.sym(Bk.Term, Gh.tm(g), v0, Rw.raw.tm(v, ds, es)) : {El.Eval.step(ds, t) == Some{El.Term.subst(f, Con{_, Gh.te(es)}, 0n)} : Maybe<Bk.Term>};
      (%Ssb.ssb.inst_subst(f, v0, Gh.te(es)) : {El.Eval.step(ds, t) == Some{_} : Maybe<Bk.Term>}; {==} : {El.Eval.step(ds, t) == Some{El.Term.subst(f, Con{v0, Gh.te(es)}, 0n)} : Maybe<Bk.Term>})
      : {El.Eval.step(ds, t) == Some{El.Term.subst(f, Con{Gh.tm(g), Gh.te(es)}, 0n)} : Maybe<Bk.Term>})})

def ev.let0(b: Bool, +v: Bk.Term, +f: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.wf(es, ds), +hf: S.FsOk(fs, ds), +h: {Nv.Mask.head(N.ms(S.xo(Nv.Sigs.of(ds), f, Gh.G.con{True{}, Rw.RAW(ds, v, es), es}))) == b : Bool}, r: S.Res<ds, kf, S.Cf.ev{f, Gh.G.con{True{}, Rw.RAW(ds, v, es), es}, fs}>) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Let{Bk.Quan.Q0{}, v, f}, es, fs}>:
  match b:
    case True{}:
      +g = Rw.RAW(ds, v, es)
      +e2 = {Gh.G.con{True{}, g, es} : Gh.G}
      S.Res.go{S.Cf.ev{f, e2, fs}, {==}, (({==}, Rw.raw.wf(v, ds, es, hs), hs), hf),
        let0.t(S.xo(Nv.Sigs.of(ds), v, es), S.xo(Nv.Sigs.of(ds), f, e2), Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf), h, F => Rk.raw.k(v, ds, es, Con{F, S.kfs(Nv.Sigs.of(ds), fs, kf)})), let0.rv(v, f, ds, kf, es, fs, hs, hf)}
    case False{}:
      +g = Rw.RAW(ds, v, es)
      +e2 = {Gh.G.con{True{}, g, es} : Gh.G}
      Se.res.pre(ds, kf, S.Cf.ev{Bk.Term.Let{Bk.Quan.Q0{}, v, f}, es, fs}, S.Cf.ev{f, e2, fs}, {==}, {==}, let0.f(S.xo(Nv.Sigs.of(ds), v, es), S.xo(Nv.Sigs.of(ds), f, e2), Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), es), S.kfs(Nv.Sigs.of(ds), fs, kf), h), {==}, let0.rv(v, f, ds, kf, es, fs, hs, hf), r)

def let.k1(q: Bk.Quan, ov: Nv.Out, of: Nv.Out, +vs: Cd.Val, +kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>, h: {Cd.Quan.is_dead(q) == False{} : Bool}) ->
  K.KR1(kd, ST(Nv.Let.out(q, ov, of), vs, fs), ST(ov, vs, Con{Cd.Frame{Nv.Lam.bind(q, N.ms(of), Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), Nv.Out.code(of)), P.en1(P.pick(Nv.Mask.tail(N.ms(of)), vs))}, fs})):
  match q ov of:
    case Bk.Quan.Q0{} Nv.Out{+sv, +cv, +rv, +av, +pv} Nv.Out{+sf, +cf, +rf, +af, +pf}:
      K.ft(K.KR1(kd, ST(Nv.Let.out(Bk.Quan.Q0{}, Nv.Out{sv, cv, rv, av, pv}, Nv.Out{sf, cf, rf, af, pf}), vs, fs), ST(Nv.Out{sv, cv, rv, av, pv}, vs, Con{Cd.Frame{Nv.Lam.bind(Bk.Quan.Q0{}, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), P.en1(P.pick(Nv.Mask.tail(sf), vs))}, fs})), h)
    case Bk.Quan.Q1{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      P.wait.run(Nv.Mask.tail(sf), sv, Nv.Lam.bind(Bk.Quan.Q1{}, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv, kd, vs, fs)
    case Bk.Quan.Q2{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      P.wait.run(Nv.Mask.tail(sf), sv, Nv.Lam.bind(Bk.Quan.Q2{}, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv, kd, vs, fs)

# the state s of the term t goes to the state s2 of the same term
def go.same(+ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, +s: S.Cf, +s2: S.Cf, +fs: List<&2, S.Fr>, hf: S.FsOk(fs, ds), +t: Bk.Term, nf: {S.isfin(s) == False{} : Bool}, ok: S.Ok(s2, ds), k: K.KR1(Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), s, kf), S.kst(Nv.Sigs.of(ds), s2, kf)),
  ea: {S.al(fs) == S.als(s) : Bool}, et: {Cx.plugs(S.cx(fs), t) == S.tms(s) : Bk.Term}, d: Nat, ew: {S.mw(s) == 1n+Nat.add(d, S.mw(s2)) : Nat}, eb: {S.al(fs) == S.als(s2) : Bool}, eT: {Cx.plugs(S.cx(fs), t) == S.tms(s2) : Bk.Term}) -> S.Res<ds, kf, s>:
  S.Res.go{s2, nf, ok, k, Sa.rv.same(ds, s, fs, hf, t, ea, et, S.mw(s2), d, ew, S.als(s2), eb, S.tms(s2), eT)}

def ev.let(+q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.wf(es, ds), +hf: S.FsOk(fs, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool}) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Let{q, v, f}, es, fs}>:
  +s = {S.Cf.ev{Bk.Term.Let{q, v, f}, es, fs} : S.Cf}
  +s2 = {S.Cf.ev{v, es, Con{S.Fr.let{q, f, es}, fs}} : S.Cf}
  go.same(ds, kf, s, s2, fs, hf, El.Term.subst(Bk.Term.Let{q, v, f}, Gh.te(es), 0n), {==}, (hs, ((hq, hs), hf)),
    let.k1(q, S.xo(Nv.Sigs.of(ds), v, es), Nv.Term.out(Nv.Sigs.of(ds), f, Con{Cd.Quan.is_dead(q), Gh.tns(es)}, False{}, None{}, Nil{}), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf), hq), {==}, {==}, 0n, {==}, {==}, {==})

# Min, Rwt
# --------

def min.k(oa: Nv.Out, ob: Nv.Out, +vs: Cd.Val, +kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>) -> K.KR1(kd, ST(Nv.Min.out(oa, ob), vs, fs), ST(oa, vs, Con{XF(Cd.Code.min{Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, False{}, ob, vs), fs})):
  match oa ob:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      P.wait.run2(sb, sa, Nv.Code.then(Cd.Code.min{Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, cb), ca, kd, vs, fs)

def ev.min(+a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.wf(es, ds), +hf: S.FsOk(fs, ds)) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Min{a, b}, es, fs}>:
  +s = {S.Cf.ev{Bk.Term.Min{a, b}, es, fs} : S.Cf}
  +s2 = {S.Cf.ev{a, es, Con{S.Fr.minb{b, es}, fs}} : S.Cf}
  go.same(ds, kf, s, s2, fs, hf, El.Term.subst(Bk.Term.Min{a, b}, Gh.te(es), 0n), {==}, (hs, (hs, hf)), min.k(S.xo(Nv.Sigs.of(ds), a, es), S.xo(Nv.Sigs.of(ds), b, es), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf)), {==}, {==}, 0n, {==}, {==}, {==})

def rwt.k(oa: Nv.Out, ob: Nv.Out, +vs: Cd.Val, +kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>) -> K.KR1(kd, ST(Nv.Rwt.out(oa, ob), vs, fs), ST(oa, vs, Con{Cd.Frame{Cd.Code.rfl{Cd.Atom.loc{1n}, Cd.Code.cut{[Nv.Atom.e()], Nv.Out.code(ob)}}, S.xe(ob, vs)}, fs})):
  match oa ob:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      P.wait.run2(sb, sa, Cd.Code.rfl{Cd.Atom.loc{1n}, Cd.Code.cut{[Nv.Atom.e()], cb}}, ca, kd, vs, fs)

def ev.rwt(+a: Bk.Term, +P0: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.wf(es, ds), +hf: S.FsOk(fs, ds)) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Rwt{a, P0, b}, es, fs}>:
  +s = {S.Cf.ev{Bk.Term.Rwt{a, P0, b}, es, fs} : S.Cf}
  +s2 = {S.Cf.ev{a, es, Con{S.Fr.rwt{P0, b, es}, fs}} : S.Cf}
  go.same(ds, kf, s, s2, fs, hf, El.Term.subst(Bk.Term.Rwt{a, P0, b}, Gh.te(es), 0n), {==}, (hs, (hs, hf)), rwt.k(S.xo(Nv.Sigs.of(ds), a, es), S.xo(Nv.Sigs.of(ds), b, es), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf)), {==}, {==}, 0n, {==}, {==}, {==})

# Tup
# ---

def tup.k1(+q: Bk.Quan, oa: Nv.Out, ob: Nv.Out, +vs: Cd.Val, +kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>) ->
  K.KR1(kd, ST(Nv.Tup.out(q, oa, ob), vs, fs), N.St(S.xc(Cd.Quan.is_dead(q), oa), P.en1(P.pick(N.ms(oa), vs)), Con{XF(Cd.Code.pair_b(q), False{}, ob, vs), fs})):
  match oa ob:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      P.wait.run2(sb, sa, Nv.Code.then(Cd.Code.pair_b(q), cb), Nv.Code.pick(Cd.Quan.is_dead(q), ca, ra), kd, vs, fs)

def ev.tup(q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.wf(es, ds), +hf: S.FsOk(fs, ds)) -> S.Res<ds, kf, S.Cf.ev{Bk.Term.Tup{q, a, b}, es, fs}>:
  match q:
    case Bk.Quan.Q0{}:
      +s = {S.Cf.ev{Bk.Term.Tup{Bk.Quan.Q0{}, a, b}, es, fs} : S.Cf}
      +g = Rw.RAW(ds, a, es)
      +s2 = {S.Cf.ev{b, es, Con{S.Fr.tupa{Bk.Quan.Q0{}, g}, fs}} : S.Cf}
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      +F1 = {Con{XF(Cd.Code.pair_b(Bk.Quan.Q0{}), False{}, S.xo(Nv.Sigs.of(ds), b, es), Gh.val(Nv.Sigs.of(ds), es)), kf2} : List<&2, Cd.Frame>}
      +a0 = El.Term.subst(a, Gh.te(es), 0n)
      +b0 = El.Term.subst(b, Gh.te(es), 0n)
      S.Res.go{s2, {==}, (hs, (({==}, Rw.raw.wf(a, ds, es, hs)), hf)),
        K.kr.trans1(Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), s, kf), Rk.RS(ds, a, es, F1), S.kst(Nv.Sigs.of(ds), s2, kf), tup.k1(Bk.Quan.Q0{}, S.xo(Nv.Sigs.of(ds), a, es), S.xo(Nv.Sigs.of(ds), b, es), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), kf2),
          K.kr.of1(Nv.Book.code(ds), Rk.RS(ds, a, es, F1), S.kst(Nv.Sigs.of(ds), s2, kf), K.kr.trans1(Nv.Book.code(ds), Rk.RS(ds, a, es, F1), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), F1), S.kst(Nv.Sigs.of(ds), s2, kf), Rk.raw.k(a, ds, es, F1), (2n, {==})))),
        S3.rv.lift(ds, fs, hf, Bk.Term.Tup{Bk.Quan.Q0{}, a0, b0}, S.mw(s), Bk.Term.Tup{Bk.Quan.Q0{}, Gh.tm(g), b0}, S.mw(s2),
          Cx.Pg.same{Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Tup{Bk.Quan.Q0{}, z, b0}, a0, Gh.tm(g), Equal.sym(Bk.Term, Gh.tm(g), a0, Rw.raw.tm(a, ds, es))), 0n, {==}})}
    case Bk.Quan.Q1{}:
      +s = {S.Cf.ev{Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, es, fs} : S.Cf}
      +s2 = {S.Cf.ev{a, es, Con{S.Fr.tupb{Bk.Quan.Q1{}, b, es}, fs}} : S.Cf}
      go.same(ds, kf, s, s2, fs, hf, El.Term.subst(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Gh.te(es), 0n), {==}, (hs, (({==}, hs), hf)), tup.k1(Bk.Quan.Q1{}, S.xo(Nv.Sigs.of(ds), a, es), S.xo(Nv.Sigs.of(ds), b, es), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf)), {==}, {==}, 0n, {==}, {==}, {==})
    case Bk.Quan.Q2{}:
      +s = {S.Cf.ev{Bk.Term.Tup{Bk.Quan.Q2{}, a, b}, es, fs} : S.Cf}
      +s2 = {S.Cf.ev{a, es, Con{S.Fr.tupb{Bk.Quan.Q2{}, b, es}, fs}} : S.Cf}
      go.same(ds, kf, s, s2, fs, hf, El.Term.subst(Bk.Term.Tup{Bk.Quan.Q2{}, a, b}, Gh.te(es), 0n), {==}, (hs, (({==}, hs), hf)), tup.k1(Bk.Quan.Q2{}, S.xo(Nv.Sigs.of(ds), a, es), S.xo(Nv.Sigs.of(ds), b, es), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf)), {==}, {==}, 0n, {==}, {==}, {==})

# Values
# ------

def ev.val(+u: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.wf(es, ds), +hf: S.FsOk(fs, ds), +g: Gh.G, hgf: {Gh.full(g) == True{} : Bool}, hgw: Gh.wf(g, ds), et: {El.Term.subst(u, Gh.te(es), 0n) == Gh.tm(g) : Bk.Term}, ew: {Wt.uw(u, Wt.gws(es), S.fw(fs)) == 1n+S.fw(fs) : Nat},
  k: K.KR1(Nv.Book.code(ds), Pd.stE(Nv.Sigs.of(ds), u, es, False{}, S.kfs(Nv.Sigs.of(ds), fs, kf)), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)))) -> S.Res<ds, kf, S.Cf.ev{u, es, fs}>:
  S.Res.go{S.Cf.ret{g, fs}, {==}, (hgf, hgw, hf), k, S3.rv.lift(ds, fs, hf, El.Term.subst(u, Gh.te(es), 0n), Wt.uw(u, Wt.gws(es), S.fw(fs)), Gh.tm(g), S.fw(fs), Cx.Pg.same{et, 0n, ew})}

def ev.node(+u: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.wf(es, ds), +hf: S.FsOk(fs, ds), +ht: {El.Term.takes(u) == True{} : Bool}) -> S.Res<ds, kf, S.Cf.ev{u, es, fs}>:
  ev.val(u, ds, kf, es, fs, hs, hf, Gh.G.fun{u, es}, {==}, (ht, hs), {==}, Kt.uw.nd(u, Wt.gws(es), S.fw(fs), ht), Rw.clo.run(u, Nv.Sigs.of(ds), es, False{}, Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf), ht))
