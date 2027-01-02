# Naive: from the end of a walk to the next state
# ================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./ghost.bend as Gh
import ./ghost2.bend as G2
import ./weight.bend as Wt
import ./walk.bend as W
import ./eval.bend as E
import ./ctx.bend as Cx
import ./evn.bend as Ev
import ./pend.bend as Pd
import ./kwt.bend as Kt
import ./state.bend as S
import ./state2.bend as S2
import ./peak.bend as Pk
import ./bound.bend as Bd
import ./words.bend as Wd
import ./state3.bend as S3
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as Ki
import ../../../Shared/shared.bend as Sd
import ../../../Theory/proofs/terms.bend as Te
import ./terms.bend as Te2

# The measure
# -----------

def Ge(-a: Nat, -b: Nat) -> Data:
  Sigma<&2, &2, Nat, e => {a == Nat.add(e, b) : Nat}>

def wx.one(d: Bool, +g: Nat, -b: Nat, +c: Nat, h: Ge(b, c)) -> Ge(3n+Sd.Nat.if(d, b, Nat.add(g, b)), 3n+c):
  match d:
    case True{}:
      (+e, he) = h
      (e, (%Equal.sym(Nat, Nat.add(e, 3n+c), 3n+Nat.add(e, c), Ki.add.swap(3n, e, c)) : {3n+b == _ : Nat}; %he : {3n+b == 3n+_ : Nat}; {==}))
    case False{}:
      (+e, he) = h
      (Nat.add(g, e), (%Equal.sym(Nat, Nat.add(Nat.add(g, e), 3n+c), 3n+Nat.add(Nat.add(g, e), c), Ki.add.swap(3n, Nat.add(g, e), c)) : {3n+Nat.add(g, b) == _ : Nat}; %Equal.sym(Nat, Nat.add(Nat.add(g, e), c), Nat.add(g, Nat.add(e, c)), Ki.add.assoc(g, e, c)) : {3n+Nat.add(g, b) == 3n+_ : Nat}; %he : {3n+Nat.add(g, b) == 3n+Nat.add(g, _) : Nat}; {==}))

def wx.wn(xs: List<&2, Pd.AI>, +a: Nat) -> Ge(Pd.wX(xs, a), S.wN(xs, a)):
  match xs:
    case Nil{}:
      (0n, {==})
    case Con{Pd.AI{_, +q, +x}, +rest}:
      wx.one(Cd.Quan.is_dead(q), Wt.gw(x), Pd.wX(rest, a), S.wN(rest, a), wx.wn(rest, a))

# a smaller measure at the end
def rv.low(a: Bool, b: Bool, -ds: List<&2, Bk.Def>, -t: Bk.Term, -w: Nat, -u: Bk.Term, -x: Nat, +y: Nat, +e: Nat, hx: {x == Nat.add(e, y) : Nat}, r: S.Rv(a, b, ds, t, w, u, x)) -> S.Rv(a, b, ds, t, w, u, y):
  match a b:
    case True{} True{}:
      match r:
        case Cx.Pg.steps{_, _}:
          r
        case Cx.Pg.same{e1, +d, g}:
          Cx.Pg.same{e1, Nat.add(d, e), (%Equal.sym(Nat, Nat.add(Nat.add(d, e), y), Nat.add(d, Nat.add(e, y)), Ki.add.assoc(d, e, y)) : {w == 1n+_ : Nat}; %hx : {w == 1n+Nat.add(d, _) : Nat}; g)}
    case _ False{}:
      r
    case False{} True{}:
      r
def raw.one(tree: Bool, t: Bool, T: Bool, -c: Bool, h: Ki.Yes(Bool.or(tree && t, c)), i: Ki.Yes.of2(t, T)) -> Ki.Yes(Bool.or(T, c)):
  match tree t T:
    case _ _ True{}:
      {==}
    case True{} True{} False{}:
      Ki.ff({c == tree : Bool}, i)
    case True{} False{} False{}:
      h
    case False{} _ False{}:
      h

def aok.of(xs: List<&2, Pd.AI>, +tree: Bool, +T: Bool, -ds: List<&2, Bk.Def>, h: Pd.XOk(xs, tree, ds), i: Ki.Yes(Bool.or(Bool.not(Nv.Pend.is_raw(Pd.sdx(xs))), T))) -> S.AOk(xs, T, ds):
  match xs:
    case Nil{}:
      {==}
    case Con{Pd.AI{+t, +q, +x}, +rest}:
      ((h1, hw), hr) = h
      -t1 = Ki.Yes(Bool.or(Bool.not(Nv.Pend.is_raw(Pd.sdx(rest))), T))
      +w = {{\{True: \{True: \{True: h2 => ({==}, {==}); \{False: h2 => Ki.ff(Ki.P2(Ki.Yes(False{}), Ki.Yes(False{})), h2); \{}}}; \{False: \{True: h2 => ({==}, {==}); \{False: h2 => Ki.ff(Ki.P2(Ki.Yes(False{}), Ki.Yes(True{})), h2); \{}}}; \{}}}; \{False: \{True: \{True: h2 => ({==}, {==}); \{False: h2 => Ki.ff(Ki.P2(Ki.Yes(True{}), Ki.Yes(False{})), h2); \{}}}; \{False: \{True: h2 => ({==}, {==}); \{False: h2 => ({==}, {==}); \{}}}; \{}}}; \{}}} : @t2: Bool -> @r2: Bool -> @T2: Bool -> @h2: Ki.Yes(Bool.or(Bool.not(Bool.or(t2, r2)), T2)) -> Ki.P2(Ki.Yes(Bool.or(Bool.not(t2), T2)), Ki.Yes(Bool.or(Bool.not(r2), T2)))}(t, Nv.Pend.is_raw(Pd.sdx(rest)), T, i) : Ki.P2(Ki.Yes.of2(t, T), t1)}
      ((raw.one(tree, t, T, Gh.or.full(q, x), h1, Ki.p2.fst(Ki.Yes.of2(t, T), t1, w)), hw),
        aok.of(rest, tree, T, ds, hr, Ki.p2.snd(Ki.Yes.of2(t, T), t1, w)))

# A walk that ends
# ----------------

def rv.from(-a: Bool, -b: Bool, -ds: List<&2, Bk.Def>, -t: Bk.Term, -t0: Bk.Term, -w: Nat, -u: Bk.Term, -x: Nat, -c: Bool, ea: {b == a : Bool}, et: {t0 == t : Bk.Term}, r: S.Rv(b, c, ds, t0, w, u, x)) -> S.Rv(a, c, ds, t, w, u, x):
  %ea : S.Rv(_, c, ds, t, w, u, x)
  %et : S.Rv(b, c, ds, _, w, u, x)
  r

def st.from(-a: Bool, -b: Bool, -ds: List<&2, Bk.Def>, -t: Bk.Term, -t0: Bk.Term, ea: {b == a : Bool}, et: {t0 == t : Bk.Term}, r: Gh.Imp(b, Ev.Stk(ds, t0))) -> Gh.Imp(a, Ev.Stk(ds, t)):
  %ea : Gh.Imp(_, Ev.Stk(ds, t))
  %et : Gh.Imp(b, Ev.Stk(ds, _))
  r

# the state s goes to the term u with the arguments xs
def to.leaf(xs: List<&2, Pd.AI>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +fs: List<&2, S.Fr>, nf: Ki.No(S.isfin(s)), +hf: S.FsOk(fs, ds), +u: Bk.Term, +es: Gh.G, +tree: Bool, hs: Gh.we(es, ds), hx: Pd.XOk(xs, tree, ds),
  +w: Nat, b: Pk.Hw(w, S.Bo(S.tms(s), kf)), k: K.KE(Nv.Book.code(ds), S.kst(ds, s, kf), Pd.stE(Nv.Sigs.of(ds), u, es, Pd.apf(Nv.Sigs.of(ds), xs, S.kfs(Nv.Sigs.of(ds), fs, kf))), w),
  r: S.Rv(S.als(s), S.al(fs), ds, S.tms(s), S.mw(s), Cx.plugs(S.cx(fs), El.Term.spine(Pd.agx(xs), Gh.subst.te(u, es))), Wt.uw(u, Wt.gws(es), Pd.wX(xs, S.fw(fs))))) -> S.Res<ds, kf, s>:
  match xs:
    case Nil{}:
      S.Res.go{S.Cf.ev{u, es, fs}, nf, (hs, hf), w, Bd.bl(w, ds, s, S.Cf.ev{u, es, fs}, kf, b), k, r}
    case Con{Pd.AI{+t, +q, +x}, +rest}:
      -t1: Pd.AI = Pd.AI{t, q, x}
      +ys = {xs : List<&2, Pd.AI>}
      +T = {Nv.Pend.is_raw(Pd.sdx(ys)) : Bool}
      {\{Tuple: +e => he => (+A = {S.aw(T, Con{Pd.AI{T, q, x}, rest}, S.fw(fs)) : Nat}; S.Res.go{S.Cf.ev{u, es, Con{S.Fr.app{T, q, x, rest}, fs}}, nf, (hs, (aok.of(ys, tree, T, ds, hx, By.bool(T, b2 => Ki.Yes(Bool.or(Bool.not(b2), b2)), {==}, {==})), hf)), w, Bd.bl(w, ds, s, S.Cf.ev{u, es, Con{S.Fr.app{T, q, x, rest}, fs}}, kf, b), k, rv.low(S.als(s), S.al(fs), ds, S.tms(s), S.mw(s), Cx.plugs(S.cx(fs), El.Term.spine(Pd.agx(Con{t1, rest}), Gh.subst.te(u, es))), Wt.uw(u, Wt.gws(es), Pd.wX(Con{t1, rest}, S.fw(fs))), Wt.uw(u, Wt.gws(es), A), e, (%Wt.uw.add(e, u, Wt.gws(es), A) : {Wt.uw(u, Wt.gws(es), Pd.wX(Con{t1, rest}, S.fw(fs))) == _ : Nat}; Equal.cong(Nat, Nat, n => Wt.uw(u, Wt.gws(es), n), Pd.wX(Con{t1, rest}, S.fw(fs)), Nat.add(e, A), he)), r)}); \{}} : @g2: Ge(Pd.wX(Con{t1, rest}, S.fw(fs)), S.aw(T, Con{Pd.AI{T, q, x}, rest}, S.fw(fs))) -> S.Res<ds, kf, s>}(By.bool(T, T2 => Ge(Pd.wX(Con{t1, rest}, S.fw(fs)), S.aw(T2, Con{Pd.AI{T2, q, x}, rest}, S.fw(fs))), (0n, {==}), wx.wn(Con{Pd.AI{False{}, q, x}, rest}, S.fw(fs))))

# a walk of Eval's steps
def kw.f(-s0: Cd.Step, -R: W.WR, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +t: Bk.Term, +fs: List<&2, S.Fr>, +nf: Ki.No(S.isfin(s)), +hf: S.FsOk(fs, ds), k0: K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), s0),
  +ea: {S.al(fs) == S.als(s) : Bool}, +et: {Cx.plugs(S.cx(fs), t) == S.tms(s) : Bk.Term}, r: Kt.KW<ds, Nv.Sigs.of(ds), Nv.Book.code(ds), None{}, Cd.Val.nil{}, s0, t, S.mw(s), R, S.kfs(Nv.Sigs.of(ds), fs, kf), S.fw(fs)>) -> S.Res<ds, kf, s>:
  match r:
    case Kt.KW.leaf{+u, +es, +xs, hs, hx, k, e}:
      -t1 = El.Term.spine(Pd.agx(xs), Gh.subst.te(u, es))
      to.leaf(xs, ds, kf, s, fs, nf, hf, u, es, False{}, hs, hx, 0n, Ki.le.of_zero(S.Bo(S.tms(s), kf)), K.kr.trans1(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Pd.stE(Nv.Sigs.of(ds), u, es, Pd.apf(Nv.Sigs.of(ds), xs, S.kfs(Nv.Sigs.of(ds), fs, kf))), k0, k),
        rv.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), t), S.mw(s), Cx.plugs(S.cx(fs), t1), Wt.uw(u, Wt.gws(es), Pd.wX(xs, S.fw(fs))), S.al(fs), ea, et,
          S3.rv.lift(ds, fs, hf, t, S.mw(s), t1, Wt.uw(u, Wt.gws(es), Pd.wX(xs, S.fw(fs))), e)))
    case Kt.KW.wait{+u, +es, +ht, +hs, k, +e}:
      +t4 = Nv.Sigs.of(ds)
      +t5 = Pd.clo(t4, u, es)
      +t3: S.Cf = S.Cf.ret{Gh.G.fun{u, es}, fs}
      +t2 = Bd.ret(fs, ds, kf, t5, Gh.tm(Gh.G.fun{u, es}), hf, Wd.val(Gh.G.fun{u, es}, ds, t4, (ht, hs)))
      +W = K.rw(t5, S.kfs(t4, fs, kf))
      +r1 = {rv.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), t), S.mw(s), Cx.plugs(S.cx(fs), Gh.subst.te(u, es)), S.fw(fs), S.al(fs), ea, et, S3.rv.lift(ds, fs, hf, t, S.mw(s), Gh.subst.te(u, es), S.fw(fs), e)) : S.Rv(S.als(s), S.al(fs), ds, S.tms(s), S.mw(s), Cx.plugs(S.cx(fs), Gh.subst.te(u, es)), S.fw(fs))}
      S.Res.go{t3, nf, ({==}, (ht, hs), hf), W, {\{True: \{True: \{Cx.Pg.steps: j => e => (1n+j, S.tms(t3), e, t2); \{Cx.Pg.same: e => _ => _ => (0n, S.tms(s), {==}, (%Equal.sym(Bk.Term, S.tms(s), S.tms(t3), e) : Pk.Hw(W, S.Bo(_, kf)); t2 : Pk.Hw(W, S.Bo(S.tms(s), kf)))); \{}}}; \{False: r2 => {==}; \{}}}; \{False: _ => r2 => {==}; \{}}} : @a2: Bool -> @b2: Bool -> @r2: S.Rv(a2, b2, ds, S.tms(s), S.mw(s), S.tms(t3), S.mw(t3)) -> Gh.Imp(a2 && b2, S.Rm(W, ds, S.tms(s), kf))}(S.als(s), S.als(t3), r1),
        K.ke.pre(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Cd.Step.ret(t5, S.kfs(t4, fs, kf)), K.rw(t5, S.kfs(t4, fs, kf)), K.kr.of1(Nv.Book.code(ds), S.kst(ds, s, kf), s0, k0), k),
        r1}
    case Kt.KW.none{k, e}:
      S.Res.stuck{0n, K.kr.trans(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Cd.Step.stuck{}, K.kr.of1(Nv.Book.code(ds), S.kst(ds, s, kf), s0, k0), k),
        st.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), t), ea, et, S3.st.lift(ds, fs, hf, t, e))}

# Calls of a def
# --------------

# the function of a call of k is a value
def PreV(A: Gh.G, -ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>) -> Data:
  match A:
    case Gh.G.arg{_, _, b}:
      E.Vl(ds, Gh.rt(Gh.xa(b), k))
    case _:
      Gh.Tt()

def call.if(b: Bool, -u: Bk.Term, e: Ki.Yes(b)) -> {El.Eval.call.if(b, Some{Some{u}}) == Some{u} : Maybe<Bk.Term>}:
  match b:
    case True{}:
      {==}
    case False{}:
      Ki.ff({El.Eval.call.if(b, Some{Some{u}}) == Some{u} : Maybe<Bk.Term>}, e)

def call.walk(+A: Gh.G, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, -w: W.WR, hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, hn: {S2.rwp(v, A) == w : W.WR}) -> {El.Eval.callWalk(ds, Gh.rt(Gh.xa(A), k)) == W.ev(w) : Maybe<Maybe<Bk.Term>>}:
  %hn : {El.Eval.callWalk(ds, Gh.rt(Gh.xa(A), k)) == W.ev(_) : Maybe<Maybe<Bk.Term>>}
  G2.rt.walk(Gh.xa(A), k, v, ds, hb)

def leaf.ref(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, -u: Bk.Term, -e: List<&2, Bk.Term>, -ys: List<&2, El.Arg>, hn: {W.WP(v, Nil{}, Nil{}) == W.WR.leaf{u, e, ys} : W.WR}) ->
  {El.Eval.step(ds, Bk.Term.Ref{k}) == Some{Te.spine.subst(ys, u, e)} : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.Ref{k}), W.ev(W.WR.leaf{u, e, ys}), call.walk(Gh.G.nil{}, ds, k, v, W.WR.leaf{u, e, ys}, hb, hn)) :
    {El.Eval.call.if(El.Eval.vals.ref(True{}, _), _) == Some{Te.spine.subst(ys, u, e)} : Maybe<Bk.Term>}
  {==}

def none.ref(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, hn: {W.WP(v, Nil{}, Nil{}) == W.WR.none{} : W.WR}) -> E.No(ds, Bk.Term.Ref{k}):
  -t1 = El.Eval.callWalk(ds, Bk.Term.Ref{k})
  +e = {call.walk(Gh.G.nil{}, ds, k, v, W.WR.none{}, hb, hn) : {t1 == None{} : Maybe<Maybe<Bk.Term>>}}
  ((%Equal.sym(Maybe<Maybe<Bk.Term>>, t1, None{}, e) : {El.Eval.call.if(El.Eval.vals.ref(True{}, _), _) == None{} : Maybe<Bk.Term>}; {==} : {El.Eval.step(ds, Bk.Term.Ref{k}) == None{} : Maybe<Bk.Term>}),
   (%Equal.sym(Maybe<Maybe<Bk.Term>>, t1, None{}, e) : Ki.No(El.Eval.vals.ref(False{}, _)); {==} : Ki.No(El.Eval.vals(ds, Bk.Term.Ref{k}, False{}))))

# the call of k with the arguments A steps to the end of its walk
def call.leaf(A: Gh.G, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +hr: Gh.wa(A, ds), +hv: PreV(A, ds, k), +u: Bk.Term, +e: List<&2, Bk.Term>, +ys: List<&2, El.Arg>,
  hn: {S2.rwp(v, A) == W.WR.leaf{u, e, ys} : W.WR}) -> {El.Eval.step(ds, Gh.rt(Gh.xa(A), k)) == Some{Te.spine.subst(ys, u, e)} : Maybe<Bk.Term>}:
  match A:
    case Gh.G.arg{+q, +a, +R}:
      (+hq, +ha, hR) = hr
      -t1 = Te.spine.subst(ys, u, e)
      +f = Gh.rt(Gh.xa(R), k)
      +x = Gh.tm(a)
      +t2 = El.Eval.vals(ds, Bk.Term.App{q, f, x}, True{})
      %Equal.trans(Maybe<Bk.Term>, El.Eval.redex(ds, q, f, x), Te2.call.App(ds, q, f, x), Some{t1}, E.redex.call(ds, q, f, x, S2.vargs.of(ds, R, k, hR)), (%Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.App{q, f, x}), W.ev(W.WR.leaf{u, e, ys}), call.walk(Gh.G.arg{q, a, R}, ds, k, v, W.WR.leaf{u, e, ys}, hb, hn)) : {El.Eval.call.if(t2, _) == Some{t1} : Maybe<Bk.Term>}; call.if(t2, t1, S2.vargs.of(ds, Gh.G.arg{q, a, R}, k, hr)) : {Te2.call.App(ds, q, f, x) == Some{t1} : Maybe<Bk.Term>})) : {El.Eval.step(ds, Bk.Term.App{q, f, x}) == _ : Maybe<Bk.Term>}
      Ev.ap.step(q, ds, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Eval.redex(ds, q, f, x), E.vl.none(ds, f, hv), hv, G2.lv.or(q, Gh.full(a), ds, x, hq, Kt.vl.imp(a, ds, ha)))
    case Gh.G.lab{_}:
      leaf.ref(ds, k, v, hb, u, e, ys, hn)
    case Gh.G.rfl{}:
      leaf.ref(ds, k, v, hb, u, e, ys, hn)
    case Gh.G.opq{_}:
      leaf.ref(ds, k, v, hb, u, e, ys, hn)
    case Gh.G.tup{_, _, _}:
      leaf.ref(ds, k, v, hb, u, e, ys, hn)
    case Gh.G.bad{_}:
      leaf.ref(ds, k, v, hb, u, e, ys, hn)
    case Gh.G.ref{_, _}:
      leaf.ref(ds, k, v, hb, u, e, ys, hn)
    case Gh.G.fun{_, _}:
      leaf.ref(ds, k, v, hb, u, e, ys, hn)
    case Gh.G.par{_, _, _, _, _}:
      leaf.ref(ds, k, v, hb, u, e, ys, hn)
    case Gh.G.thk{_, _}:
      leaf.ref(ds, k, v, hb, u, e, ys, hn)
    case Gh.G.nil{}:
      leaf.ref(ds, k, v, hb, u, e, ys, hn)
    case Gh.G.con{_, _, _}:
      leaf.ref(ds, k, v, hb, u, e, ys, hn)

def call.none(A: Gh.G, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, hr: Gh.wa(A, ds), hv: PreV(A, ds, k), hn: {S2.rwp(v, A) == W.WR.none{} : W.WR}) -> E.No(ds, Gh.rt(Gh.xa(A), k)):
  match A:
    case Gh.G.arg{+q, +a, +R}:
      S2.rt.no.last(ds, k, v, q, a, R, hb, hr, hv, hn)
    case Gh.G.lab{_}:
      none.ref(ds, k, v, hb, hn)
    case Gh.G.rfl{}:
      none.ref(ds, k, v, hb, hn)
    case Gh.G.opq{_}:
      none.ref(ds, k, v, hb, hn)
    case Gh.G.tup{_, _, _}:
      none.ref(ds, k, v, hb, hn)
    case Gh.G.bad{_}:
      none.ref(ds, k, v, hb, hn)
    case Gh.G.ref{_, _}:
      none.ref(ds, k, v, hb, hn)
    case Gh.G.fun{_, _}:
      none.ref(ds, k, v, hb, hn)
    case Gh.G.par{_, _, _, _, _}:
      none.ref(ds, k, v, hb, hn)
    case Gh.G.thk{_, _}:
      none.ref(ds, k, v, hb, hn)
    case Gh.G.nil{}:
      none.ref(ds, k, v, hb, hn)
    case Gh.G.con{_, _, _}:
      none.ref(ds, k, v, hb, hn)
# the walk of a def, which is one step of Eval
def kw.t(-s0: Cd.Step, -t0: Bk.Term, -w0: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +k: List<&2, Word(8n)>, +v: Bk.Term, +A: Gh.G, +fs: List<&2, S.Fr>, +nf: Ki.No(S.isfin(s)), +hf: S.FsOk(fs, ds),
  +hd: S.DefOk(ds, k, v), +hr: Gh.wa(A, ds), hv: PreV(A, ds, k), +w: Nat, +b0: Pk.Hw(w, S.Bo(S.tms(s), kf)), k0: K.KE(Nv.Book.code(ds), S.kst(ds, s, kf), s0, w),
  +ea: {S.al(fs) == S.als(s) : Bool}, +et: {Cx.plugs(S.cx(fs), Gh.rt(Gh.xa(A), k)) == S.tms(s) : Bk.Term}, +dw: Nat, ew: {S.mw(s) == 1n+Nat.add(dw, S.fw(fs)) : Nat},
  r: Kt.KW<ds, Nv.Sigs.of(ds), Nv.Book.code(ds), Some{k}, Gh.vl(Nv.Sigs.of(ds), A), s0, t0, w0, S2.rwp(v, A), S.kfs(Nv.Sigs.of(ds), fs, kf), S.fw(fs)>) -> S.Res<ds, kf, s>:
  match r:
    case Kt.KW.leaf{+u, +es, +xs, hs, hx, k1, e}:
      -t1 = El.Term.spine(Pd.agx(xs), Gh.subst.te(u, es))
      to.leaf(xs, ds, kf, s, fs, nf, hf, u, es, True{}, hs, hx, w, b0, K.ke.trans(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Pd.stE(Nv.Sigs.of(ds), u, es, Pd.apf(Nv.Sigs.of(ds), xs, S.kfs(Nv.Sigs.of(ds), fs, kf))), w, 0n, k0, k1),
        rv.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), Gh.rt(Gh.xa(A), k)), S.mw(s), Cx.plugs(S.cx(fs), t1), Wt.uw(u, Wt.gws(es), Pd.wX(xs, S.fw(fs))), S.al(fs), ea, et,
          S3.rv.lift(ds, fs, hf, Gh.rt(Gh.xa(A), k), S.mw(s), t1, Wt.uw(u, Wt.gws(es), Pd.wX(xs, S.fw(fs))),
            Cx.Pg.steps{0n, call.leaf(A, ds, k, v, S2.df.b(ds, k, v, hd), hr, hv, u, Gh.te(es), Pd.agx(xs), e)})))
    case Kt.KW.wait{+u, +es, +ht, _, k1, +e}:
      +t4 = Gh.rt(Gh.xa(A), k)
      +t3 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      +t2: Cd.Val = Cd.Val.pap{k, Nv.Term.is_dead_fun(u), Gh.vl(Nv.Sigs.of(ds), A)}
      +g = {Gh.G.par{k, v, A, u, Gh.te(es)} : Gh.G}
      +W = S.rw.val(ds, g, fs, kf)
      S.Res.go{S.Cf.ret{Gh.G.par{k, v, A, u, Gh.te(es)}, fs}, nf, ({==}, (hd, ht, e, hr), hf), Nat.max(W, w), Bd.bl(Nat.max(W, w), ds, s, S.Cf.ret{g, fs}, kf, Pk.hw.max(W, w, S.Bo(S.tms(s), kf), (%et : Pk.Hw(W, S.Bo(_, kf)); Bd.ret(fs, ds, kf, Gh.val(Nv.Sigs.of(ds), g), Gh.tm(g), hf, Wd.val(g, ds, Nv.Sigs.of(ds), (hd, ht, e, hr))) : Pk.Hw(W, S.Bo(S.tms(s), kf))), b0)),
        K.ke.trans(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Cd.Step.ret(t2, t3), w, K.rw(t2, t3), k0,
          K.ke.kp(Nv.Book.code(ds), s0, Cd.Step.ret(t2, t3), K.rw(t2, t3), k1)),
        rv.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), t4), S.mw(s), Cx.plugs(S.cx(fs), t4), S.fw(fs), S.al(fs), ea, et,
          S3.rv.lift(ds, fs, hf, t4, S.mw(s), t4, S.fw(fs), Cx.Pg.same{{==}, dw, ew}))}
    case Kt.KW.none{k1, e}:
      S.Res.stuck{w, K.kp.trans(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Cd.Step.stuck{}, w, 0n, K.ke.kp(Nv.Book.code(ds), S.kst(ds, s, kf), s0, w, k0), k1),
        st.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), Gh.rt(Gh.xa(A), k)), ea, et, S3.st.lift(ds, fs, hf, Gh.rt(Gh.xa(A), k), S3.no.stk(ds, Gh.rt(Gh.xa(A), k), call.none(A, ds, k, v, S2.df.b(ds, k, v, hd), hr, hv, e))))}

