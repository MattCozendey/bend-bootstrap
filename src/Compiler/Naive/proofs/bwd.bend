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
import ../../../Shared/proofs/lin.bend as Li
import ./size.bend as Sz
import ./peak.bend as Pk
import ./state.bend as S
import ./step.bend as St
import ./fwd.bend as Fw

# Runs of Eval
# ------------

def SP(-j: Nat, -m: Nat, -ds: List<&2, Bk.Def>, -t2: Bk.Term, -u: Bk.Term) -> Data:
  Sigma<&2, &2, Nat, n => K.P2({m == Nat.add(j, n) : Nat}, {El.Eval.run(n, ds, Some{t2}) == Some{u} : Maybe<Bk.Term>})>

# no step after the term u, that has none
def end.no(-X: Type, +ds: List<&2, Bk.Def>, +u: Bk.Term, +t: Bk.Term, +j: Nat, -t2: Bk.Term, +hu: {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}, e: {Some{t} == Some{u} : Maybe<Bk.Term>}, e2: {El.Eval.run(j, ds, El.Eval.step(ds, t)) == Some{t2} : Maybe<Bk.Term>}) -> X:
  Cx.tm.no(X, t2, Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.run(j, ds, None{}), Some{t2}, Equal.sym(Maybe<Bk.Term>, El.Eval.run(j, ds, None{}), None{}, Cx.run.none(j, ds)),
    (%hu : {El.Eval.run(j, ds, _) == Some{t2} : Maybe<Bk.Term>}; (%Fw.some.inj(t, u, e) : {El.Eval.run(j, ds, El.Eval.step(ds, _)) == Some{t2} : Maybe<Bk.Term>}; e2 : {El.Eval.run(j, ds, El.Eval.step(ds, u)) == Some{t2} : Maybe<Bk.Term>}) : {El.Eval.run(j, ds, None{}) == Some{t2} : Maybe<Bk.Term>})))

def sp.s(-j: Nat, -m: Nat, -ds: List<&2, Bk.Def>, -t2: Bk.Term, -u: Bk.Term, p: SP(j, m, ds, t2, u)) -> SP(1n+j, 1n+m, ds, t2, u):
  (+n, e, r) = p
  (n, Equal.cong(Nat, Nat, z => 1n+z, m, Nat.add(j, n), e), r)

# a run to u goes through each term before
def split(j: Nat, m: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>, +t2: Bk.Term, +u: Bk.Term, +hu: {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}, e2: {El.Eval.run(j, ds, r) == Some{t2} : Maybe<Bk.Term>}, e: {El.Eval.run(m, ds, r) == Some{u} : Maybe<Bk.Term>}) -> SP(j, m, ds, t2, u):
  match j m r:
    case 0n +m1 r1:
      (m1, {==}, (%e2 : {El.Eval.run(m1, ds, _) == Some{u} : Maybe<Bk.Term>}; e : {El.Eval.run(m1, ds, Some{t2}) == Some{u} : Maybe<Bk.Term>}))
    case 1n+j1 0n None{}:
      Cx.tm.no(SP(1n+j1, 0n, ds, t2, u), u, e)
    case 1n++j1 0n Some{+t}:
      end.no(SP(1n+j1, 0n, ds, t2, u), ds, u, t, j1, t2, hu, e, e2)
    case 1n+j1 1n+m1 None{}:
      Cx.tm.no(SP(1n+j1, 1n+m1, ds, t2, u), u, e)
    case 1n++j1 1n++m1 Some{+t}:
      sp.s(j1, m1, ds, t2, u, split(j1, m1, ds, El.Eval.step(ds, t), t2, u, hu, e2, e))

# The largest term
# ----------------

def Lg(n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term) -> Nat:
  Pg.Program.largest.go(n, ds, t)

def lg.sz(n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term) -> Li.Le(Sz.sz(t), Lg(n, ds, t)):
  match n:
    case 0n:
      Sz.le.refl(Sz.sz(t))
    case 1n+m:
      Pk.mx.l(Sz.sz(t), Pg.Program.largest.next(El.Eval.step(ds, t), u => Pg.Program.largest.go(m, ds, u)))

# a term that the run gets to within j steps, with n steps left
def lg.at(j: Nat, +n: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>, +t2: Bk.Term, +e: {El.Eval.run(j, ds, r) == Some{t2} : Maybe<Bk.Term>}) -> Li.Le(Lg(n, ds, t2), Pg.Program.largest.next(r, u => Pg.Program.largest.go(Nat.add(j, n), ds, u))):
  match j r:
    case 0n None{}:
      Cx.tm.no(Li.Le(Lg(n, ds, t2), 0n), t2, e)
    case 0n Some{+t}:
      %Equal.sym(Bk.Term, t, t2, Fw.some.inj(t, t2, e)) : Li.Le(Lg(n, ds, t2), Lg(n, ds, _))
      Sz.le.refl(Lg(n, ds, t2))
    case 1n+_ None{}:
      Cx.tm.no(Li.Le(Lg(n, ds, t2), 0n), t2, e)
    case 1n++i Some{+t}:
      +x = Pg.Program.largest.next(El.Eval.step(ds, t), u => Pg.Program.largest.go(Nat.add(i, n), ds, u))
      Sz.le.trans(Lg(n, ds, t2), x, Nat.max(Sz.sz(t), x), lg.at(i, n, ds, El.Eval.step(ds, t), t2, e), Pk.mx.r(Sz.sz(t), x))

# the run from t has a term of G nodes at most, within its m steps; so has the rest of it, after j
def lg.rest(+j: Nat, +n: Nat, +m: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term, +G: Nat, e: {El.Eval.run(j, ds, Some{t}) == Some{t2} : Maybe<Bk.Term>}, g: {m == Nat.add(j, n) : Nat}, h: Li.Le(Lg(m, ds, t), G)) -> Li.Le(Lg(n, ds, t2), G):
  Sz.le.trans(Lg(n, ds, t2), Lg(Nat.add(j, n), ds, t), G, lg.at(j, n, ds, Some{t}, t2, e), (%g : Li.Le(Lg(_, ds, t), G); h : Li.Le(Lg(Nat.add(j, n), ds, t), G)))

# the words, twice, for terms of G nodes, on the frames kf
def BG(G: Nat, +kf: List<&2, Cd.Frame>) -> Nat:
  Nat.add(Nat.mul(5n, G), Nat.mul(2n, Sp.Frames.words(kf)))

# The value u of Eval is the value of the machine, which holds no more words than
# terms of G nodes have room for
# -----------------------------------------------

def Co(-ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, -s: Cd.Step, -u: Bk.Term, +G: Nat) -> Data:
  Sigma<&2, &2, Gh.G, g => K.P2({Gh.full(g) == True{} : Bool}, K.P2(Gh.wf(g, ds), K.P2({Gh.tm(g) == u : Bk.Term}, Pk.KZ(Nv.Book.code(ds), s, Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), kf), BG(G, kf)))))>

def co.back(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: Cd.Step, -s2: Cd.Step, -u: Bk.Term, +G: Nat, +w: Nat, k: K.KE(Nv.Book.code(ds), s, s2, w), hw: Pk.Hw(w, BG(G, kf)), h: Co(ds, kf, s2, u, G)) -> Co(ds, kf, s, u, G):
  (+g, h0, h1, h2, k2) = h
  (g, h0, h1, h2, Pk.kz.pre(Nv.Book.code(ds), s, s2, Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), kf), BG(G, kf), w, k, hw, k2))

# t gets to u in F steps or fewer, by terms of G nodes at most
def MB(-F: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, -u: Bk.Term, -G: Nat) -> Data:
  Sigma<&2, &2, Nat, m => Sigma<&2, &2, Nat, e => K.P2({F == Nat.add(e, m) : Nat}, K.P2({El.Eval.run(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>}, Li.Le(Lg(m, ds, t), G)))>>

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

def co.steps(-F: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +t: Bk.Term, -u: Bk.Term, +G: Nat, +s2: S.Cf, ok: S.Ok(s2, ds), a: {S.als(s2) == True{} : Bool}, +e: Nat, +m: Nat, h: {F == Nat.add(e, m) : Nat}, +j: Nat, ej: {El.Eval.run(1n+j, ds, Some{t}) == Some{S.tms(s2)} : Maybe<Bk.Term>}, hg: Li.Le(Lg(m, ds, t), G), p: SP(1n+j, m, ds, S.tms(s2), u), ih1: IH1(F, ds, kf, u, G)) -> Co(ds, kf, S.kst(ds, s2, kf), u, G):
  (+n, +g, r) = p
  ih1(s2, ok, a, Nat.add(Nat.add(e, j), n), le.go(F, e, j, n, m, h, g), (n, Nat.add(e, j), {==}, r, lg.rest(1n+j, n, m, ds, t, S.tms(s2), G, ej, g, hg)))

def co.pg(-F: Nat, -D: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +t: Bk.Term, -w: Nat, +u: Bk.Term, +G: Nat, +hv: E.Vl(ds, u), +s2: S.Cf, p: Cx.Pg<ds, t, w, S.tms(s2), S.mw(s2)>, ok: S.Ok(s2, ds), a: {S.als(s2) == True{} : Bool},
  mb: MB(F, ds, t, u, G), db: DB1(D, w), ih1: IH1(F, ds, kf, u, G), ih2: IH2(F, D, ds, kf, u, G)) -> Co(ds, kf, S.kst(ds, s2, kf), u, G):
  match p:
    case Cx.Pg.steps{+j, +e}:
      (+m, +e0, h, r, hg) = mb
      co.steps(F, ds, kf, t, u, G, s2, ok, a, e0, m, h, j, e, hg, split(1n+j, m, ds, Some{t}, S.tms(s2), u, E.vl.none(ds, u, hv), e, r), ih1)
    case Cx.Pg.same{e, +d, g}:
      (+c, h) = db
      ih2(s2, ok, a, Nat.add(Nat.add(c, d), S.mw(s2)), le.go(D, c, d, S.mw(s2), w, h, g), (%e : MB(F, ds, _, u, G); mb : MB(F, ds, S.tms(s2), u, G)), (Nat.add(c, d), {==}))

def co.stk(-X: Type, -F: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, -G: Nat, +hv: E.Vl(ds, u), h: Ev.Stk(ds, t), mb: MB(F, ds, t, u, G)) -> X:
  (+m, _, _, r, _) = mb
  Fw.stk.no(X, ds, t, u, m, h, r, hv)

# w words that have room in a term that Eval gets to
def room.sp(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +G: Nat, +w: Nat, +t: Bk.Term, -u: Bk.Term, +i: Nat, +x: Bk.Term, +m: Nat, e: {El.Eval.run(i, ds, Some{t}) == Some{x} : Maybe<Bk.Term>}, hw: Pk.Hw(w, S.Bo(x, kf)), hg: Li.Le(Lg(m, ds, t), G), p: SP(i, m, ds, x, u)) -> Pk.Hw(w, BG(G, kf)):
  (+n, g, _) = p
  Li.lin([w, Sz.sz(x), Lg(n, ds, x), G, Sp.Frames.words(kf)], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.v{4n}}}}, Li.Hy{5n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{5n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{3n}}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, {==}, (hw, lg.sz(n, ds, x), lg.rest(i, n, m, ds, t, x, G, e, g, hg), {==}))

def room.rm(-F: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +G: Nat, +w: Nat, +t: Bk.Term, +u: Bk.Term, +hv: E.Vl(ds, u), +b: S.Rm(w, ds, t, kf), +mb: MB(F, ds, t, u, G)) -> Pk.Hw(w, BG(G, kf)):
  (+i, +x, +e, +hw) = b
  (+m, _, _, +r, +hg) = mb
  room.sp(ds, kf, G, w, t, u, i, x, m, e, hw, hg, split(i, m, ds, Some{t}, x, u, E.vl.none(ds, u, hv), e, r))

def co.go(b: Bool, -F: Nat, -D: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: Cd.Step, +t: Bk.Term, -w: Nat, +u: Bk.Term, +G: Nat, +hv: E.Vl(ds, u), +s2: S.Cf, +v: Nat, k: K.KE(Nv.Book.code(ds), s, S.kst(ds, s2, kf), v), hb: Gh.Imp(True{} && b, S.Rm(v, ds, t, kf)),
  r: S.Rv(True{}, b, ds, t, w, S.tms(s2), S.mw(s2)), ok: S.Ok(s2, ds), a: {S.als(s2) == b : Bool}, +mb: MB(F, ds, t, u, G), db: DB1(D, w), ih1: IH1(F, ds, kf, u, G), ih2: IH2(F, D, ds, kf, u, G)) -> Co(ds, kf, s, u, G):
  match b:
    case True{}:
      co.back(ds, kf, s, S.kst(ds, s2, kf), u, G, v, k, room.rm(F, ds, kf, G, v, t, u, hv, hb, mb), co.pg(F, D, ds, kf, t, w, u, G, hv, s2, r, ok, a, mb, db, ih1, ih2))
    case False{}:
      co.stk(Co(ds, kf, s, u, G), F, ds, t, u, G, hv, r, mb)

def co.fin(-F: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +u: Bk.Term, +G: Nat, +hv: E.Vl(ds, u), mb: MB(F, ds, Gh.tm(g), u, G)) -> Co(ds, kf, Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), kf), u, G):
  (+m, _, _, r, _) = mb
  (g, hg, hw, Fw.run.det(0n, m, ds, Some{Gh.tm(g)}, Gh.tm(g), u, E.vl.none(ds, Gh.tm(g), G2.vl.full(g, ds, hw, hg)), E.vl.none(ds, u, hv), {==}, r), (0n, K.kr.refl(Nv.Book.code(ds), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), kf)), Pk.hw.zero(BG(G, kf))))

def co.res(-F: Nat, -D: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +u: Bk.Term, +G: Nat, +hv: E.Vl(ds, u), +a: {S.als(s) == True{} : Bool}, r: S.Res<ds, kf, s>, mb: MB(F, ds, S.tms(s), u, G), db: DB1(D, S.mw(s)), ih1: IH1(F, ds, kf, u, G), ih2: IH2(F, D, ds, kf, u, G)) ->
  Co(ds, kf, S.kst(ds, s, kf), u, G):
  match r:
    case S.Res.go{+s2, _, ok, +w, b, k, r1, _, _}:
      co.go(S.als(s2), F, D, ds, kf, S.kst(ds, s, kf), S.tms(s), S.mw(s), u, G, hv, s2, w, k, (%a : Gh.Imp(_ && S.als(s2), S.Rm(w, ds, S.tms(s), kf)); b : Gh.Imp(True{} && S.als(s2), S.Rm(w, ds, S.tms(s), kf))),
        (%a : S.Rv(_, S.als(s2), ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2)); r1 : S.Rv(True{}, S.als(s2), ds, S.tms(s), S.mw(s), S.tms(s2), S.mw(s2))), ok, {==}, mb, db, ih1, ih2)
    case S.Res.stuck{_, _, r1, _, _}:
      co.stk(Co(ds, kf, S.kst(ds, s, kf), u, G), F, ds, S.tms(s), u, G, hv, (%a : Gh.Imp(_, Ev.Stk(ds, S.tms(s))); r1 : Gh.Imp(True{}, Ev.Stk(ds, S.tms(s)))), mb)
    case S.Res.fin{+g, hg, hw, +es}:
      %Equal.sym(S.Cf, s, S.Cf.ret{g, Nil{}}, es) : Co(ds, kf, S.kst(ds, _, kf), u, G)
      co.fin(F, ds, kf, g, hg, hw, u, G, hv, (%es : MB(F, ds, S.tms(_), u, G); mb : MB(F, ds, S.tms(S.Cf.ret{g, Nil{}}), u, G)))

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

