# Naive: Eval's value is the machine's
# ====================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./ghost.bend as Gh
import ./ghost2.bend as G2
import ./eval.bend as E
import ./ctx.bend as Cx
import ./evn.bend as Ev
import ../../../Program/impl.bend as Pg
import ../spec.bend as Sp
import ../../../Shared/proofs/lin.bend as L
import ./size.bend as Sz
import ./peak.bend as Pk
import ./state.bend as S
import ./step.bend as St
import ./fwd.bend as Fw
import ../../../Shared/proofs/split.bend as By

# Runs of Eval
# ------------

def SP(-j: Nat, -m: Nat, -ds: List<&2, Bk.Def>, -t2: Bk.Term, -u: Bk.Term) -> Data:
  Sigma<&2, &2, Nat, n => K.P2({m == Nat.add(j, n) : Nat}, {El.Eval.run(n, ds, Some{t2}) == Some{u} : Maybe<Bk.Term>})>

# a run to u goes through each term before
def split(j: Nat, m: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>, +t2: Bk.Term, +u: Bk.Term, +hu: {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}, e2: {El.Eval.run(j, ds, r) == Some{t2} : Maybe<Bk.Term>}, e: {El.Eval.run(m, ds, r) == Some{u} : Maybe<Bk.Term>}) -> SP(j, m, ds, t2, u):
  match j m r:
    case 0n +m1 r1:
      (m1, {==}, (%e2 : {El.Eval.run(m1, ds, _) == Some{u} : Maybe<Bk.Term>}; e : {El.Eval.run(m1, ds, Some{t2}) == Some{u} : Maybe<Bk.Term>}))
    case 1n+j1 0n None{}:
      Cx.tm.no(SP(1n+j1, 0n, ds, t2, u), u, e)
    case 1n++j1 0n Some{+t}:
      Cx.tm.no(SP(1n+j1, 0n, ds, t2, u), t2, Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.run(j1, ds, None{}), Some{t2}, Equal.sym(Maybe<Bk.Term>, El.Eval.run(j1, ds, None{}), None{}, Cx.run.none(j1, ds)), (%hu : {El.Eval.run(j1, ds, _) == Some{t2} : Maybe<Bk.Term>}; (%Fw.some.inj(t, u, e) : {El.Eval.run(j1, ds, El.Eval.step(ds, _)) == Some{t2} : Maybe<Bk.Term>}; e2 : {El.Eval.run(j1, ds, El.Eval.step(ds, u)) == Some{t2} : Maybe<Bk.Term>}) : {El.Eval.run(j1, ds, None{}) == Some{t2} : Maybe<Bk.Term>})))
    case 1n+j1 1n+m1 None{}:
      Cx.tm.no(SP(1n+j1, 1n+m1, ds, t2, u), u, e)
    case 1n++j1 1n++m1 Some{+t}:
      {\{Tuple: +n => \{Tuple: e3 => r2 => (n, Equal.cong(Nat, Nat, z => 1n+z, m1, Nat.add(j1, n), e3), r2); \{}}; \{}} : @p2: SP(j1, m1, ds, t2, u) -> SP(1n+j1, 1n+m1, ds, t2, u)}(split(j1, m1, ds, El.Eval.step(ds, t), t2, u, hu, e2, e))

# The largest term
# ----------------

def Lg(n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term) -> Nat:
  Pg.Program.largest.go(n, ds, t)

# a term that the run gets to within j steps, with n steps left
def lg.at(j: Nat, +n: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>, +t2: Bk.Term, +e: {El.Eval.run(j, ds, r) == Some{t2} : Maybe<Bk.Term>}) -> L.Le(Lg(n, ds, t2), Pg.Program.largest.next(r, u => Pg.Program.largest.go(Nat.add(j, n), ds, u))):
  match j r:
    case 0n None{}:
      Cx.tm.no(L.Le(Lg(n, ds, t2), 0n), t2, e)
    case 0n Some{+t}:
      %Equal.sym(Bk.Term, t, t2, Fw.some.inj(t, t2, e)) : L.Le(Lg(n, ds, t2), Lg(n, ds, _))
      Sz.le.refl(Lg(n, ds, t2))
    case 1n+_ None{}:
      Cx.tm.no(L.Le(Lg(n, ds, t2), 0n), t2, e)
    case 1n++i Some{+t}:
      +x = Pg.Program.largest.next(El.Eval.step(ds, t), u => Pg.Program.largest.go(Nat.add(i, n), ds, u))
      Sz.le.trans(Lg(n, ds, t2), x, Nat.max(Sz.sz(t), x), lg.at(i, n, ds, El.Eval.step(ds, t), t2, e), Pk.mx.r(Sz.sz(t), x))

# the run from t has a term of G nodes at most, within its m steps; so has the rest of it, after j
def lg.rest(+j: Nat, +n: Nat, +m: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term, +G: Nat, e: {El.Eval.run(j, ds, Some{t}) == Some{t2} : Maybe<Bk.Term>}, g: {m == Nat.add(j, n) : Nat}, h: L.Le(Lg(m, ds, t), G)) -> L.Le(Lg(n, ds, t2), G):
  Sz.le.trans(Lg(n, ds, t2), Lg(Nat.add(j, n), ds, t), G, lg.at(j, n, ds, Some{t}, t2, e), (%g : L.Le(Lg(_, ds, t), G); h : L.Le(Lg(Nat.add(j, n), ds, t), G)))

# the words, twice, for terms of G nodes, on the frames kf
def BG(G: Nat, +kf: List<&2, Cd.Frame>) -> Nat:
  Nat.add(Nat.mul(5n, G), Nat.mul(2n, Sp.Frames.words(kf)))

# The value u of Eval is the value of the machine, which holds no more words than
# terms of G nodes have room for
# -----------------------------------------------

def Co(-ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, -s: Cd.Step, -u: Bk.Term, +G: Nat) -> Data:
  Sigma<&2, &2, Gh.G, g => K.P2({Gh.full(g) == True{} : Bool}, K.P2(Gh.wf(g, ds), K.P2({Gh.tm(g) == u : Bk.Term}, Pk.KZ(Nv.Book.code(ds), s, Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), kf), BG(G, kf)))))>

# t gets to u in F steps or fewer, by terms of G nodes at most
def MB(-F: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, -u: Bk.Term, -G: Nat) -> Data:
  Sigma<&2, &2, Nat, m => Sigma<&2, &2, Nat, e => K.P2({F == Nat.add(e, m) : Nat}, K.P2({El.Eval.run(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>}, L.Le(Lg(m, ds, t), G)))>>

# w is D or less
def DB1(-D: Nat, -w: Nat) -> Data:
  Sigma<&2, &2, Nat, c => {D == Nat.add(c, w) : Nat}>

def le.go(-F: Nat, +e: Nat, +j: Nat, +n: Nat, -m: Nat, h: {F == Nat.add(e, m) : Nat}, g: {m == 1n+Nat.add(j, n) : Nat}) -> {F == 1n+Nat.add(Nat.add(e, j), n) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(e, j), n), Nat.add(e, Nat.add(j, n)), Cx.add_assoc(e, j, n)) : {F == 1n+_ : Nat}
  %K.add_succ(e, Nat.add(j, n)) : {F == _ : Nat}
  %g : {F == Nat.add(e, _) : Nat}
  h

def IH1(-F: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, -u: Bk.Term, +G: Nat) -> Type:
  @+s2: S.Cf -> @ok: S.Ok(s2, ds) -> @a: {S.als(s2) == True{} : Bool} -> @+F2: Nat -> @eF: {F == 1n+F2 : Nat} -> @mb: MB(F2, ds, S.tms(s2), u, G) -> Co(ds, kf, S.kst(ds, s2, kf), u, G)

def IH2(-F: Nat, -D: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, -u: Bk.Term, +G: Nat) -> Type:
  @+s2: S.Cf -> @ok: S.Ok(s2, ds) -> @a: {S.als(s2) == True{} : Bool} -> @+D2: Nat -> @eD: {D == 1n+D2 : Nat} -> @mb: MB(F, ds, S.tms(s2), u, G) -> @db: DB1(D2, S.mw(s2)) -> Co(ds, kf, S.kst(ds, s2, kf), u, G)

def co.stk(-X: Type, -F: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, -G: Nat, +hv: E.Vl(ds, u), h: Ev.Stk(ds, t), mb: MB(F, ds, t, u, G)) -> X:
  (+m, _, _, r, _) = mb
  Fw.stk.no(X, ds, t, u, m, h, r, hv)

def co.res(-F: Nat, -D: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +u: Bk.Term, +G: Nat, +hv: E.Vl(ds, u), +a: {S.als(s) == True{} : Bool}, r: S.Res<ds, kf, s>, +mb: MB(F, ds, S.tms(s), u, G), db: DB1(D, S.mw(s)), ih1: IH1(F, ds, kf, u, G), ih2: IH2(F, D, ds, kf, u, G)) ->
  Co(ds, kf, S.kst(ds, s, kf), u, G):
  match r:
    case S.Res.go{+s2, _, ok, +w, b, k, r1}:
      By.bool.of(S.als(s2), b2 => @hb: Gh.Imp(True{} && b2, S.Rm(w, ds, S.tms(s), kf)) -> @r2: S.Rv(True{}, b2, ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2)) -> Co(ds, kf, S.kst(ds, s, kf), u, G), a2 => hb => r2 => {\{Tuple: +g2 => \{Tuple: h0 => \{Tuple: h1 => \{Tuple: h2 => k2 => (g2, h0, h1, h2, Pk.kz.pre(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, s2, kf), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g2), kf), BG(G, kf), w, k, {\{Tuple: +i => \{Tuple: +x => \{Tuple: +e2 => +hw2 => \{Tuple: +m3 => \{Tuple: _ => \{Tuple: _ => \{Tuple: +r4 => +hg3 => {\{Tuple: +n3 => \{Tuple: g4 => _ => L.le([w, Sz.sz(x), Lg(n3, ds, x), G, Sp.Frames.words(kf)], [L.F{L.M{2n, L.V{0n}}, L.P{L.M{5n, L.V{1n}}, L.M{2n, L.V{4n}}}}, L.W{5n, L.V{1n}, L.V{2n}}, L.W{5n, L.V{2n}, L.V{3n}}], L.M{2n, L.V{0n}}, L.P{L.M{5n, L.V{3n}}, L.M{2n, L.V{4n}}}, (hw2, By.nat(n3, n2 => L.Le(Sz.sz(x), Lg(n2, ds, x)), Sz.le.refl(Sz.sz(x)), m2 => Pk.mx.l(Sz.sz(x), Pg.Program.largest.next(El.Eval.step(ds, x), u2 => Pg.Program.largest.go(m2, ds, u2)))), lg.rest(i, n3, m3, ds, S.tms(s), x, G, e2, g4, hg3), {==})); \{}}; \{}} : @p22: SP(i, m3, ds, x, u) -> Pk.Hw(w, BG(G, kf))}(split(i, m3, ds, Some{S.tms(s)}, x, u, E.vl.none(ds, u, hv), e2, r4)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+b3: S.Rm(w, ds, S.tms(s), kf) -> @+mb3: MB(F, ds, S.tms(s), u, G) -> Pk.Hw(w, BG(G, kf))}(hb, mb), k2)); \{}}; \{}}; \{}}; \{}} : @h3: Co(ds, kf, S.kst(ds, s2, kf), u, G) -> Co(ds, kf, S.kst(ds, s, kf), u, G)}({\{Cx.Pg.steps: +j => +e => \{Tuple: +m => \{Tuple: +e0 => \{Tuple: h => \{Tuple: r3 => hg2 => db2 => {\{Tuple: +n => \{Tuple: +g22 => r22 => ih1(s2, ok, a2, Nat.add(Nat.add(e0, j), n), le.go(F, e0, j, n, m, h, g22), (n, Nat.add(e0, j), {==}, r22, lg.rest(1n+j, n, m, ds, S.tms(s), S.tms(s2), G, e, g22, hg2))); \{}}; \{}} : @p2: SP(1n+j, m, ds, S.tms(s2), u) -> Co(ds, kf, S.kst(ds, s2, kf), u, G)}(split(1n+j, m, ds, Some{S.tms(s)}, S.tms(s2), u, E.vl.none(ds, u, hv), e, r3)); \{}}; \{}}; \{}}; \{}}; \{Cx.Pg.same: e => +d => g3 => mb2 => \{Tuple: +c => h => ih2(s2, ok, a2, Nat.add(Nat.add(c, d), S.mw(s2)), le.go(D, c, d, S.mw(s2), S.mw(s), h, g3), (%e : MB(F, ds, _, u, G); mb2 : MB(F, ds, S.tms(s2), u, G)), (Nat.add(c, d), {==})); \{}}; \{}}} : @p3: Cx.Pg<ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2)> -> @mb2: MB(F, ds, S.tms(s), u, G) -> @db2: DB1(D, S.mw(s)) -> Co(ds, kf, S.kst(ds, s2, kf), u, G)}(r2, mb, db)), a2 => hb => r2 => co.stk(Co(ds, kf, S.kst(ds, s, kf), u, G), F, ds, S.tms(s), u, G, hv, r2, mb))((%a : Gh.Imp(_ && S.als(s2), S.Rm(w, ds, S.tms(s), kf)); b : Gh.Imp(True{} && S.als(s2), S.Rm(w, ds, S.tms(s), kf))))((%a : S.Rv(_, S.als(s2), ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2)); r1 : S.Rv(True{}, S.als(s2), ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2))))
    case S.Res.stuck{_, _, r1}:
      co.stk(Co(ds, kf, S.kst(ds, s, kf), u, G), F, ds, S.tms(s), u, G, hv, (%a : Gh.Imp(_, Ev.Stk(ds, S.tms(s))); r1 : Gh.Imp(True{}, Ev.Stk(ds, S.tms(s)))), mb)
    case S.Res.fin{+g, +hg, +hw, +es}:
      %Equal.sym(S.Cf, s, S.Cf.ret{g, Nil{}}, es) : Co(ds, kf, S.kst(ds, _, kf), u, G)
      {\{Tuple: +m4 => \{Tuple: _ => \{Tuple: _ => \{Tuple: r5 => _ => (g, hg, hw, Fw.run.det(0n, m4, ds, Some{Gh.tm(g)}, Gh.tm(g), u, E.vl.none(ds, Gh.tm(g), G2.vl.full(g, ds, hw, hg)), E.vl.none(ds, u, hv), {==}, r5), (0n, K.kr.refl(Nv.Book.code(ds), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), kf)), Pk.hw.zero(BG(G, kf)))); \{}}; \{}}; \{}}; \{}} : @mb4: MB(F, ds, Gh.tm(g), u, G) -> Co(ds, kf, Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), kf), u, G)}((%es : MB(F, ds, S.tms(_), u, G); mb : MB(F, ds, S.tms(S.Cf.ret{g, Nil{}}), u, G)))

def zero.no(-X: Type, -n: Nat, e: {0n == 1n+n : Nat}) -> X:
  K.ff(X, Equal.cong(Nat, Bool, m => Nat.is_lt(0n, m), 0n, 1n+n, e))

def succ.inj(-m: Nat, -n: Nat, e: {1n+m == 1n+n : Nat}) -> {m == n : Nat}:
  Equal.cong(Nat, Nat, z => Fw.prd(z), 1n+m, 1n+n, e)

# Eval gets from the state s to the value u: so does the machine
def complete(F: Nat, D: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +ok: S.Ok(s, ds), +a: {S.als(s) == True{} : Bool}, +u: Bk.Term, +G: Nat, +hv: E.Vl(ds, u), mb: MB(F, ds, S.tms(s), u, G), db: DB1(D, S.mw(s))) -> Co(ds, kf, S.kst(ds, s, kf), u, G):
  match F D:
    case 0n 0n:
      co.res(0n, 0n, ds, kf, s, u, G, hv, a, St.step(s, ds, kf, ok), mb, db,
        s2 => ok2 => a2 => F2 => eF => mb2 => zero.no(Co(ds, kf, S.kst(ds, s2, kf), u, G), F2, eF),
        s2 => ok2 => a2 => D2 => eD => mb2 => db2 => zero.no(Co(ds, kf, S.kst(ds, s2, kf), u, G), D2, eD))
    case 0n 1n++D1:
      co.res(0n, 1n+D1, ds, kf, s, u, G, hv, a, St.step(s, ds, kf, ok), mb, db,
        s2 => ok2 => a2 => F2 => eF => mb2 => zero.no(Co(ds, kf, S.kst(ds, s2, kf), u, G), F2, eF),
        s2 => ok2 => a2 => D2 => eD => mb2 => db2 => complete(0n, D1, ds, kf, s2, ok2, a2, u, G, hv, mb2, (%Equal.sym(Nat, D1, D2, succ.inj(D1, D2, eD)) : DB1(_, S.mw(s2)); db2 : DB1(D1, S.mw(s2)))))
    case 1n++F1 0n:
      co.res(1n+F1, 0n, ds, kf, s, u, G, hv, a, St.step(s, ds, kf, ok), mb, db,
        s2 => ok2 => a2 => F2 => eF => mb2 => complete(F1, S.mw(s2), ds, kf, s2, ok2, a2, u, G, hv, (%Equal.sym(Nat, F1, F2, succ.inj(F1, F2, eF)) : MB(_, ds, S.tms(s2), u, G); mb2 : MB(F1, ds, S.tms(s2), u, G)), (0n, {==})),
        s2 => ok2 => a2 => D2 => eD => mb2 => db2 => zero.no(Co(ds, kf, S.kst(ds, s2, kf), u, G), D2, eD))
    case 1n++F1 1n++D1:
      co.res(1n+F1, 1n+D1, ds, kf, s, u, G, hv, a, St.step(s, ds, kf, ok), mb, db,
        s2 => ok2 => a2 => F2 => eF => mb2 => complete(F1, S.mw(s2), ds, kf, s2, ok2, a2, u, G, hv, (%Equal.sym(Nat, F1, F2, succ.inj(F1, F2, eF)) : MB(_, ds, S.tms(s2), u, G); mb2 : MB(F1, ds, S.tms(s2), u, G)), (0n, {==})),
        s2 => ok2 => a2 => D2 => eD => mb2 => db2 => complete(1n+F1, D1, ds, kf, s2, ok2, a2, u, G, hv, mb2, (%Equal.sym(Nat, D1, D2, succ.inj(D1, D2, eD)) : DB1(_, S.mw(s2)); db2 : DB1(D1, S.mw(s2)))))

