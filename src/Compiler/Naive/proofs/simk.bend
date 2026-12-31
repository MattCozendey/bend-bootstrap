# Naive: from the end of a walk to the next state
# ================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./calm.bend as Ca
import ./pick.bend as P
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

# The measure
# -----------

def add3(+e: Nat, +c: Nat) -> {Nat.add(e, 3n+c) == 3n+Nat.add(e, c) : Nat}:
  Equal.trans(Nat, Nat.add(e, 3n+c), 1n+Nat.add(e, 2n+c), 3n+Nat.add(e, c), K.add_succ(e, 2n+c),
    Equal.cong(Nat, Nat, n => 1n+n, Nat.add(e, 2n+c), 2n+Nat.add(e, c), Equal.trans(Nat, Nat.add(e, 2n+c), 1n+Nat.add(e, 1n+c), 2n+Nat.add(e, c), K.add_succ(e, 1n+c),
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(e, 1n+c), 1n+Nat.add(e, c), K.add_succ(e, c)))))

def Ge(-a: Nat, -b: Nat) -> Data:
  Sigma<&2, &2, Nat, e => {a == Nat.add(e, b) : Nat}>

def wx.one(d: Bool, +g: Nat, -b: Nat, +c: Nat, h: Ge(b, c)) -> Ge(3n+Wt.ifw(d, b, Nat.add(g, b)), 3n+c):
  match d:
    case True{}:
      (+e, he) = h
      (e, Equal.trans(Nat, 3n+b, 3n+Nat.add(e, c), Nat.add(e, 3n+c), Equal.cong(Nat, Nat, n => 3n+n, b, Nat.add(e, c), he), Equal.sym(Nat, Nat.add(e, 3n+c), 3n+Nat.add(e, c), add3(e, c))))
    case False{}:
      (+e, he) = h
      (Nat.add(g, e), Equal.trans(Nat, 3n+Nat.add(g, b), 3n+Nat.add(Nat.add(g, e), c), Nat.add(Nat.add(g, e), 3n+c),
        Equal.cong(Nat, Nat, n => 3n+n, Nat.add(g, b), Nat.add(Nat.add(g, e), c), Equal.trans(Nat, Nat.add(g, b), Nat.add(g, Nat.add(e, c)), Nat.add(Nat.add(g, e), c), Equal.cong(Nat, Nat, n => Nat.add(g, n), b, Nat.add(e, c), he),
          Equal.sym(Nat, Nat.add(Nat.add(g, e), c), Nat.add(g, Nat.add(e, c)), Cx.add_assoc(g, e, c)))),
        Equal.sym(Nat, Nat.add(Nat.add(g, e), 3n+c), 3n+Nat.add(Nat.add(g, e), c), add3(Nat.add(g, e), c))))

def wx.wn(xs: List<&2, Pd.AI>, +a: Nat) -> Ge(Pd.wX(xs, a), S.wN(xs, a)):
  match xs:
    case Nil{}:
      (0n, {==})
    case Con{Pd.AI{_, +q, +x}, +rest}:
      wx.one(Cd.Quan.is_dead(q), Wt.gw(x), Pd.wX(rest, a), S.wN(rest, a), wx.wn(rest, a))

def aw.le(T: Bool, +t: Bool, +q: Bk.Quan, +x: Gh.G, +rest: List<&2, Pd.AI>, +F: Nat) -> Ge(Pd.wX(Con{Pd.AI{t, q, x}, rest}, F), S.aw(T, Con{Pd.AI{T, q, x}, rest}, F)):
  match T:
    case True{}:
      (0n, {==})
    case False{}:
      wx.wn(Con{Pd.AI{False{}, q, x}, rest}, F)

def pg.low(-ds: List<&2, Bk.Def>, -t: Bk.Term, -w: Nat, -u: Bk.Term, -x: Nat, +e: Nat, +y: Nat, hx: {x == Nat.add(e, y) : Nat}, p: Cx.Pg<ds, t, w, u, x>) -> Cx.Pg<ds, t, w, u, y>:
  match p:
    case Cx.Pg.steps{j, e1}:
      Cx.Pg.steps{j, e1}
    case Cx.Pg.same{e1, +d, g}:
      Cx.Pg.same{e1, Nat.add(d, e), Equal.trans(Nat, w, 1n+Nat.add(d, x), 1n+Nat.add(Nat.add(d, e), y), g,
        Equal.cong(Nat, Nat, n => 1n+n, Nat.add(d, x), Nat.add(Nat.add(d, e), y), Equal.trans(Nat, Nat.add(d, x), Nat.add(d, Nat.add(e, y)), Nat.add(Nat.add(d, e), y), Equal.cong(Nat, Nat, n => Nat.add(d, n), x, Nat.add(e, y), hx),
          Equal.sym(Nat, Nat.add(Nat.add(d, e), y), Nat.add(d, Nat.add(e, y)), Cx.add_assoc(d, e, y)))))}

# a smaller measure at the end
def rv.low(a: Bool, b: Bool, -ds: List<&2, Bk.Def>, -t: Bk.Term, -w: Nat, -u: Bk.Term, -x: Nat, +y: Nat, +e: Nat, hx: {x == Nat.add(e, y) : Nat}, r: S.Rv(a, b, ds, t, w, u, x)) -> S.Rv(a, b, ds, t, w, u, y):
  match a b:
    case True{} True{}:
      pg.low(ds, t, w, u, x, e, y, hx, r)
    case True{} False{}:
      r
    case False{} True{}:
      r
    case False{} False{}:
      r

# Arguments
# ---------

def raw.or(t: Bool, r: Bool, T: Bool, h: {Bool.or(Bool.not(Bool.or(t, r)), T) == True{} : Bool}) -> K.P2({Bool.or(Bool.not(t), T) == True{} : Bool}, {Bool.or(Bool.not(r), T) == True{} : Bool}):
  match t r T:
    case True{} True{} True{}:
      ({==}, {==})
    case True{} False{} True{}:
      ({==}, {==})
    case False{} True{} True{}:
      ({==}, {==})
    case False{} False{} True{}:
      ({==}, {==})
    case False{} False{} False{}:
      ({==}, {==})
    case True{} True{} False{}:
      K.ff(K.P2({False{} == True{} : Bool}, {False{} == True{} : Bool}), h)
    case True{} False{} False{}:
      K.ff(K.P2({False{} == True{} : Bool}, {True{} == True{} : Bool}), h)
    case False{} True{} False{}:
      K.ff(K.P2({True{} == True{} : Bool}, {False{} == True{} : Bool}), h)

def raw.one(tree: Bool, t: Bool, T: Bool, -c: Bool, h: {Bool.or(tree && t, c) == True{} : Bool}, i: {Bool.or(Bool.not(t), T) == True{} : Bool}) -> {Bool.or(T, c) == True{} : Bool}:
  match tree t T:
    case _ _ True{}:
      {==}
    case True{} True{} False{}:
      K.ff({c == True{} : Bool}, i)
    case True{} False{} False{}:
      h
    case False{} _ False{}:
      h

def aok.of(xs: List<&2, Pd.AI>, +tree: Bool, +T: Bool, -ds: List<&2, Bk.Def>, h: Pd.XOk(xs, tree, ds), i: {Bool.or(Bool.not(Nv.Pend.is_raw(Pd.sdx(xs))), T) == True{} : Bool}) -> S.AOk(xs, T, ds):
  match xs:
    case Nil{}:
      {==}
    case Con{Pd.AI{+t, +q, +x}, +rest}:
      ((h1, hw), hr) = h
      +w = {raw.or(t, Nv.Pend.is_raw(Pd.sdx(rest)), T, i) : K.P2({Bool.or(Bool.not(t), T) == True{} : Bool}, {Bool.or(Bool.not(Nv.Pend.is_raw(Pd.sdx(rest))), T) == True{} : Bool})}
      ((raw.one(tree, t, T, Bool.or(Cd.Quan.is_dead(q), Gh.full(x)), h1, K.p2.fst({Bool.or(Bool.not(t), T) == True{} : Bool}, {Bool.or(Bool.not(Nv.Pend.is_raw(Pd.sdx(rest))), T) == True{} : Bool}, w)), hw),
        aok.of(rest, tree, T, ds, hr, K.p2.snd({Bool.or(Bool.not(t), T) == True{} : Bool}, {Bool.or(Bool.not(Nv.Pend.is_raw(Pd.sdx(rest))), T) == True{} : Bool}, w)))

def not.or(b: Bool) -> {Bool.or(Bool.not(b), b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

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

def to.app(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +fs: List<&2, S.Fr>, nf: {S.isfin(s) == False{} : Bool}, +hf: S.FsOk(fs, ds), +u: Bk.Term, +es: Gh.G, hs: Gh.we(es, ds), -t: Bool, +q: Bk.Quan, +x: Gh.G, +rest: List<&2, Pd.AI>, +T: Bool,
  hx: S.AOk(Con{Pd.AI{t, q, x}, rest}, T, ds), +w: Nat, b: Pk.Hw(w, S.Bo(S.tms(s), kf)), k: K.KE(Nv.Book.code(ds), S.kst(ds, s, kf), Pd.stE(Nv.Sigs.of(ds), u, es, Con{Cd.Frame{Cd.Code.apply{T, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, P.en1(Pd.plx(Nv.Sigs.of(ds), Con{Pd.AI{t, q, x}, rest}))}, S.kfs(Nv.Sigs.of(ds), fs, kf)}), w),
  g: Ge(Pd.wX(Con{Pd.AI{t, q, x}, rest}, S.fw(fs)), S.aw(T, Con{Pd.AI{T, q, x}, rest}, S.fw(fs))),
  r: S.Rv(S.als(s), S.al(fs), ds, S.tms(s), S.mw(s), Cx.plugs(S.cx(fs), El.Term.spine(Pd.agx(Con{Pd.AI{t, q, x}, rest}), El.Term.subst(u, Gh.te(es), 0n))), Wt.uw(u, Wt.gws(es), Pd.wX(Con{Pd.AI{t, q, x}, rest}, S.fw(fs)))), m: S.Mid<ds, kf, S.kst(ds, s, kf), Pd.stE(Nv.Sigs.of(ds), u, es, Con{Cd.Frame{Cd.Code.apply{T, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, P.en1(Pd.plx(Nv.Sigs.of(ds), Con{Pd.AI{t, q, x}, rest}))}, S.kfs(Nv.Sigs.of(ds), fs, kf)})>) -> S.Res<ds, kf, s>:
  (+e, he) = g
  +A = {S.aw(T, Con{Pd.AI{T, q, x}, rest}, S.fw(fs)) : Nat}
  S.Res.go{S.Cf.ev{u, es, Con{S.Fr.app{T, q, x, rest}, fs}}, nf, (hs, (hx, hf)), w, Bd.bl(w, ds, s, S.Cf.ev{u, es, Con{S.Fr.app{T, q, x, rest}, fs}}, kf, b), k,
    rv.low(S.als(s), S.al(fs), ds, S.tms(s), S.mw(s), Cx.plugs(S.cx(fs), El.Term.spine(Pd.agx(Con{Pd.AI{t, q, x}, rest}), El.Term.subst(u, Gh.te(es), 0n))), Wt.uw(u, Wt.gws(es), Pd.wX(Con{Pd.AI{t, q, x}, rest}, S.fw(fs))),
      Wt.uw(u, Wt.gws(es), A), e, Equal.trans(Nat, Wt.uw(u, Wt.gws(es), Pd.wX(Con{Pd.AI{t, q, x}, rest}, S.fw(fs))), Wt.uw(u, Wt.gws(es), Nat.add(e, A)), Nat.add(e, Wt.uw(u, Wt.gws(es), A)),
        Equal.cong(Nat, Nat, n => Wt.uw(u, Wt.gws(es), n), Pd.wX(Con{Pd.AI{t, q, x}, rest}, S.fw(fs)), Nat.add(e, A), he), Wt.uw.add(e, u, Wt.gws(es), A)), r), {==}, m}

# the state s goes to the term u with the arguments xs
def to.leaf(xs: List<&2, Pd.AI>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +fs: List<&2, S.Fr>, nf: {S.isfin(s) == False{} : Bool}, +hf: S.FsOk(fs, ds), +u: Bk.Term, +es: Gh.G, +tree: Bool, hs: Gh.we(es, ds), hx: Pd.XOk(xs, tree, ds),
  +w: Nat, b: Pk.Hw(w, S.Bo(S.tms(s), kf)), k: K.KE(Nv.Book.code(ds), S.kst(ds, s, kf), Pd.stE(Nv.Sigs.of(ds), u, es, Pd.apf(Nv.Sigs.of(ds), xs, S.kfs(Nv.Sigs.of(ds), fs, kf))), w),
  r: S.Rv(S.als(s), S.al(fs), ds, S.tms(s), S.mw(s), Cx.plugs(S.cx(fs), El.Term.spine(Pd.agx(xs), El.Term.subst(u, Gh.te(es), 0n))), Wt.uw(u, Wt.gws(es), Pd.wX(xs, S.fw(fs)))), m: S.Mid<ds, kf, S.kst(ds, s, kf), Pd.stE(Nv.Sigs.of(ds), u, es, Pd.apf(Nv.Sigs.of(ds), xs, S.kfs(Nv.Sigs.of(ds), fs, kf)))>) -> S.Res<ds, kf, s>:
  match xs:
    case Nil{}:
      S.Res.go{S.Cf.ev{u, es, fs}, nf, (hs, hf), w, Bd.bl(w, ds, s, S.Cf.ev{u, es, fs}, kf, b), k, r, {==}, m}
    case Con{Pd.AI{+t, +q, +x}, +rest}:
      +ys = {Con{Pd.AI{t, q, x}, rest} : List<&2, Pd.AI>}
      +T = {Nv.Pend.is_raw(Pd.sdx(ys)) : Bool}
      to.app(ds, kf, s, fs, nf, hf, u, es, hs, t, q, x, rest, T, aok.of(ys, tree, T, ds, hx, not.or(T)), w, b, k, aw.le(T, t, q, x, rest, S.fw(fs)), r, m)

# a walk of Eval's steps
def kw.f(+s0: Cd.Step, -R: W.WR, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +t: Bk.Term, +fs: List<&2, S.Fr>, +nf: {S.isfin(s) == False{} : Bool}, +hf: S.FsOk(fs, ds), +k0: K.KR1(Nv.Book.code(ds), S.kst(ds, s, kf), s0),
  +ea: {S.al(fs) == S.als(s) : Bool}, +et: {Cx.plugs(S.cx(fs), t) == S.tms(s) : Bk.Term}, r: Kt.KW<ds, Nv.Sigs.of(ds), Nv.Book.code(ds), None{}, Cd.Val.nil{}, s0, t, S.mw(s), R, S.kfs(Nv.Sigs.of(ds), fs, kf), S.fw(fs)>) -> S.Res<ds, kf, s>:
  match r:
    case Kt.KW.leaf{+u, +es, +xs, hs, hx, +k, e}:
      to.leaf(xs, ds, kf, s, fs, nf, hf, u, es, False{}, hs, hx, 0n, Pk.hw.zero(S.Bo(S.tms(s), kf)), K.kr.trans1(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Pd.stE(Nv.Sigs.of(ds), u, es, Pd.apf(Nv.Sigs.of(ds), xs, S.kfs(Nv.Sigs.of(ds), fs, kf))), k0, k),
        rv.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), t), S.mw(s), Cx.plugs(S.cx(fs), El.Term.spine(Pd.agx(xs), El.Term.subst(u, Gh.te(es), 0n))), Wt.uw(u, Wt.gws(es), Pd.wX(xs, S.fw(fs))), S.al(fs), ea, et,
          S3.rv.lift(ds, fs, hf, t, S.mw(s), El.Term.spine(Pd.agx(xs), El.Term.subst(u, Gh.te(es), 0n)), Wt.uw(u, Wt.gws(es), Pd.wX(xs, S.fw(fs))), e)), S.Mid.goes{Ca.goes.trans(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Pd.stE(Nv.Sigs.of(ds), u, es, Pd.apf(Nv.Sigs.of(ds), xs, S.kfs(Nv.Sigs.of(ds), fs, kf))), Ca.goes.kr(Nv.Book.code(ds), S.kst(ds, s, kf), s0, k0), Ca.stays.kr(Nv.Book.code(ds), s0, Pd.stE(Nv.Sigs.of(ds), u, es, Pd.apf(Nv.Sigs.of(ds), xs, S.kfs(Nv.Sigs.of(ds), fs, kf))), k))})
    case Kt.KW.wait{+u, +es, +ht, +hs, +k, +e}:
      +W = K.rw(Pd.clo(Nv.Sigs.of(ds), u, es), S.kfs(Nv.Sigs.of(ds), fs, kf))
      +r1 = {rv.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), t), S.mw(s), Cx.plugs(S.cx(fs), El.Term.subst(u, Gh.te(es), 0n)), S.fw(fs), S.al(fs), ea, et, S3.rv.lift(ds, fs, hf, t, S.mw(s), El.Term.subst(u, Gh.te(es), 0n), S.fw(fs), e)) : S.Rv(S.als(s), S.al(fs), ds, S.tms(s), S.mw(s), Cx.plugs(S.cx(fs), El.Term.subst(u, Gh.te(es), 0n)), S.fw(fs))}
      S.Res.go{S.Cf.ret{Gh.G.fun{u, es}, fs}, nf, ({==}, (ht, hs), hf), W, Bd.br(W, ds, s, S.Cf.ret{Gh.G.fun{u, es}, fs}, kf, r1, Bd.ret(fs, ds, kf, Pd.clo(Nv.Sigs.of(ds), u, es), Gh.tm(Gh.G.fun{u, es}), hf, Wd.val(Gh.G.fun{u, es}, ds, Nv.Sigs.of(ds), (ht, hs)))),
        K.ke.pre(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Cd.Step.ret(Pd.clo(Nv.Sigs.of(ds), u, es), S.kfs(Nv.Sigs.of(ds), fs, kf)), K.rw(Pd.clo(Nv.Sigs.of(ds), u, es), S.kfs(Nv.Sigs.of(ds), fs, kf)), K.kr.of1(Nv.Book.code(ds), S.kst(ds, s, kf), s0, k0), Ca.kv.path(Nv.Book.code(ds), s0, Pd.clo(Nv.Sigs.of(ds), u, es), S.kfs(Nv.Sigs.of(ds), fs, kf), k)),
        r1, {==}, S.mid.fr(ds, kf, S.kst(ds, s, kf), Cd.Step.ret(Pd.clo(Nv.Sigs.of(ds), u, es), S.kfs(Nv.Sigs.of(ds), fs, kf)), fs, hf, Ca.last.trans(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Cd.Step.ret(Pd.clo(Nv.Sigs.of(ds), u, es), S.kfs(Nv.Sigs.of(ds), fs, kf)), S.kfs(Nv.Sigs.of(ds), fs, kf), Ca.stays.kr(Nv.Book.code(ds), S.kst(ds, s, kf), s0, K.kr.of1(Nv.Book.code(ds), S.kst(ds, s, kf), s0, k0)), Ca.kv.last(Nv.Book.code(ds), s0, Pd.clo(Nv.Sigs.of(ds), u, es), S.kfs(Nv.Sigs.of(ds), fs, kf), k)))}
    case Kt.KW.none{k, e}:
      S.res.stuck(ds, kf, s, fs, hf, K.kh.trans1(Nv.Book.code(ds), S.kst(ds, s, kf), s0, S.kfs(Nv.Sigs.of(ds), fs, kf), k0, k),
        st.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), t), ea, et, S3.st.lift(ds, fs, hf, t, e)))

# Calls of a def
# --------------

# the function of a call of k is a value
def PreV(A: Gh.G, -ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>) -> Data:
  match A:
    case Gh.G.arg{_, _, b}:
      E.Vl(ds, Gh.rt(Gh.xa(b), k))
    case _:
      Gh.Tt()

def call.if(b: Bool, -u: Bk.Term, e: {b == True{} : Bool}) -> {El.Eval.call.if(b, Some{Some{u}}) == Some{u} : Maybe<Bk.Term>}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({El.Eval.call.if(False{}, Some{Some{u}}) == Some{u} : Maybe<Bk.Term>}, e)

def call.walk(+A: Gh.G, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, -w: W.WR, hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, hn: {S2.rwp(v, A) == w : W.WR}) -> {El.Eval.callWalk(ds, Gh.rt(Gh.xa(A), k)) == W.ev(w) : Maybe<Maybe<Bk.Term>>}:
  Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Gh.rt(Gh.xa(A), k)), W.ev(S2.rwp(v, A)), W.ev(w), G2.rt.walk(Gh.xa(A), k, v, ds, hb), Equal.cong(W.WR, Maybe<Maybe<Bk.Term>>, z => W.ev(z), S2.rwp(v, A), w, hn))

def leaf.ref(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, -u: Bk.Term, -e: List<&2, Bk.Term>, -ys: List<&2, El.Arg>, hn: {W.WP(v, Nil{}, Nil{}) == W.WR.leaf{u, e, ys} : W.WR}) ->
  {El.Eval.step(ds, Bk.Term.Ref{k}) == Some{El.Term.spine(ys, El.Term.subst(u, e, 0n))} : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.Ref{k}), W.ev(W.WR.leaf{u, e, ys}), call.walk(Gh.G.nil{}, ds, k, v, W.WR.leaf{u, e, ys}, hb, hn)) :
    {El.Eval.call.if(El.Eval.vals.ref(True{}, _), _) == Some{El.Term.spine(ys, El.Term.subst(u, e, 0n))} : Maybe<Bk.Term>}
  {==}

def none.ref(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, hn: {W.WP(v, Nil{}, Nil{}) == W.WR.none{} : W.WR}) -> E.No(ds, Bk.Term.Ref{k}):
  +e = {call.walk(Gh.G.nil{}, ds, k, v, W.WR.none{}, hb, hn) : {El.Eval.callWalk(ds, Bk.Term.Ref{k}) == None{} : Maybe<Maybe<Bk.Term>>}}
  ((%Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.Ref{k}), None{}, e) : {El.Eval.call.if(El.Eval.vals.ref(True{}, _), _) == None{} : Maybe<Bk.Term>}; {==} : {El.Eval.step(ds, Bk.Term.Ref{k}) == None{} : Maybe<Bk.Term>}),
   (%Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.Ref{k}), None{}, e) : {El.Eval.vals.ref(False{}, _) == False{} : Bool}; {==} : {El.Eval.vals(ds, Bk.Term.Ref{k}, False{}) == False{} : Bool}))

def leaf.app(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +q: Bk.Quan, +a: Gh.G, +R: Gh.G, +hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +hr: Gh.wa(Gh.G.arg{q, a, R}, ds),
  +hv: E.Vl(ds, Gh.rt(Gh.xa(R), k)), +u: Bk.Term, +e: List<&2, Bk.Term>, +ys: List<&2, El.Arg>, hn: {S2.rwp(v, Gh.G.arg{q, a, R}) == W.WR.leaf{u, e, ys} : W.WR}) ->
  {El.Eval.step(ds, Gh.rt(Gh.xa(Gh.G.arg{q, a, R}), k)) == Some{El.Term.spine(ys, El.Term.subst(u, e, 0n))} : Maybe<Bk.Term>}:
  (+hq, +ha, +hR) = hr
  +f = Gh.rt(Gh.xa(R), k)
  +x = Gh.tm(a)
  Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{q, f, x}), El.Eval.redex(ds, q, f, x), Some{El.Term.spine(ys, El.Term.subst(u, e, 0n))},
    Ev.ap.step(q, ds, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Eval.redex(ds, q, f, x), E.vl.none(ds, f, hv), hv, G2.lv.or(q, Gh.full(a), ds, x, hq, Kt.vl.imp(a, ds, ha))),
    Equal.trans(Maybe<Bk.Term>, El.Eval.redex(ds, q, f, x), El.Eval.call(ds, Bk.Term.App{q, f, x}), Some{El.Term.spine(ys, El.Term.subst(u, e, 0n))}, E.redex.call(ds, q, f, x, S2.vargs.of(ds, R, k, hR)),
      (%Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.App{q, f, x}), W.ev(W.WR.leaf{u, e, ys}), call.walk(Gh.G.arg{q, a, R}, ds, k, v, W.WR.leaf{u, e, ys}, hb, hn)) :
          {El.Eval.call.if(El.Eval.vals(ds, Bk.Term.App{q, f, x}, True{}), _) == Some{El.Term.spine(ys, El.Term.subst(u, e, 0n))} : Maybe<Bk.Term>};
        call.if(El.Eval.vals(ds, Bk.Term.App{q, f, x}, True{}), El.Term.spine(ys, El.Term.subst(u, e, 0n)), S2.vargs.of(ds, Gh.G.arg{q, a, R}, k, hr))
        : {El.Eval.call(ds, Bk.Term.App{q, f, x}) == Some{El.Term.spine(ys, El.Term.subst(u, e, 0n))} : Maybe<Bk.Term>})))

# the call of k with the arguments A steps to the end of its walk
def call.leaf(A: Gh.G, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, hr: Gh.wa(A, ds), hv: PreV(A, ds, k), +u: Bk.Term, +e: List<&2, Bk.Term>, +ys: List<&2, El.Arg>,
  hn: {S2.rwp(v, A) == W.WR.leaf{u, e, ys} : W.WR}) -> {El.Eval.step(ds, Gh.rt(Gh.xa(A), k)) == Some{El.Term.spine(ys, El.Term.subst(u, e, 0n))} : Maybe<Bk.Term>}:
  match A:
    case Gh.G.arg{+q, +a, +R}:
      leaf.app(ds, k, v, q, a, R, hb, hr, hv, u, e, ys, hn)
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

def hd1(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -v: Bk.Term, h: S.DefOk(ds, k, v)) -> {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}:
  (hb, _) = h
  hb

# the walk of a def, which is one step of Eval
def kw.t(+s0: Cd.Step, -t0: Bk.Term, -w0: Nat, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +k: List<&2, Word(8n)>, +v: Bk.Term, +A: Gh.G, +fs: List<&2, S.Fr>, +nf: {S.isfin(s) == False{} : Bool}, +hf: S.FsOk(fs, ds),
  +hd: S.DefOk(ds, k, v), +hr: Gh.wa(A, ds), hv: PreV(A, ds, k), +w: Nat, +b0: Pk.Hw(w, S.Bo(S.tms(s), kf)), +k0: K.KE(Nv.Book.code(ds), S.kst(ds, s, kf), s0, w),
  +ea: {S.al(fs) == S.als(s) : Bool}, +et: {Cx.plugs(S.cx(fs), Gh.rt(Gh.xa(A), k)) == S.tms(s) : Bk.Term}, +dw: Nat, ew: {S.mw(s) == 1n+Nat.add(dw, S.fw(fs)) : Nat},
  r: Kt.KW<ds, Nv.Sigs.of(ds), Nv.Book.code(ds), Some{k}, Gh.vl(Nv.Sigs.of(ds), A), s0, t0, w0, S2.rwp(v, A), S.kfs(Nv.Sigs.of(ds), fs, kf), S.fw(fs)>, +c: Cd.Step, p: S.Pre<ds, kf, S.kst(ds, s, kf), c>, +g1: Ca.Goes(Nv.Book.code(ds), c, s0)) -> S.Res<ds, kf, s>:
  match r:
    case Kt.KW.leaf{+u, +es, +xs, hs, hx, +k1, e}:
      to.leaf(xs, ds, kf, s, fs, nf, hf, u, es, True{}, hs, hx, w, b0, K.ke.trans(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Pd.stE(Nv.Sigs.of(ds), u, es, Pd.apf(Nv.Sigs.of(ds), xs, S.kfs(Nv.Sigs.of(ds), fs, kf))), w, 0n, k0, k1),
        rv.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), Gh.rt(Gh.xa(A), k)), S.mw(s), Cx.plugs(S.cx(fs), El.Term.spine(Pd.agx(xs), El.Term.subst(u, Gh.te(es), 0n))), Wt.uw(u, Wt.gws(es), Pd.wX(xs, S.fw(fs))), S.al(fs), ea, et,
          S3.rv.lift(ds, fs, hf, Gh.rt(Gh.xa(A), k), S.mw(s), El.Term.spine(Pd.agx(xs), El.Term.subst(u, Gh.te(es), 0n)), Wt.uw(u, Wt.gws(es), Pd.wX(xs, S.fw(fs))),
            Cx.Pg.steps{0n, call.leaf(A, ds, k, v, hd1(ds, k, v, hd), hr, hv, u, Gh.te(es), Pd.agx(xs), e)})), S.mid.pre(ds, kf, S.kst(ds, s, kf), c, Pd.stE(Nv.Sigs.of(ds), u, es, Pd.apf(Nv.Sigs.of(ds), xs, S.kfs(Nv.Sigs.of(ds), fs, kf))), p, Ca.goes.trans(Nv.Book.code(ds), c, s0, Pd.stE(Nv.Sigs.of(ds), u, es, Pd.apf(Nv.Sigs.of(ds), xs, S.kfs(Nv.Sigs.of(ds), fs, kf))), g1, Ca.stays.kr(Nv.Book.code(ds), s0, Pd.stE(Nv.Sigs.of(ds), u, es, Pd.apf(Nv.Sigs.of(ds), xs, S.kfs(Nv.Sigs.of(ds), fs, kf))), k1))))
    case Kt.KW.wait{+u, +es, +ht, hs, +k1, +e}:
      +g = {Gh.G.par{k, v, A, u, Gh.te(es)} : Gh.G}
      +W = K.rw(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf))
      S.Res.go{S.Cf.ret{Gh.G.par{k, v, A, u, Gh.te(es)}, fs}, nf, ({==}, (hd, ht, e, hr), hf), Nat.max(W, w), Bd.bl(Nat.max(W, w), ds, s, S.Cf.ret{g, fs}, kf, Pk.hw.max(W, w, S.Bo(S.tms(s), kf), (%et : Pk.Hw(W, S.Bo(_, kf)); Bd.ret(fs, ds, kf, Gh.val(Nv.Sigs.of(ds), g), Gh.tm(g), hf, Wd.val(g, ds, Nv.Sigs.of(ds), (hd, ht, e, hr))) : Pk.Hw(W, S.Bo(S.tms(s), kf))), b0)),
        K.ke.trans(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Cd.Step.ret(Cd.Val.pap{k, Nv.Term.is_dead_fun(u), Gh.vl(Nv.Sigs.of(ds), A)}, S.kfs(Nv.Sigs.of(ds), fs, kf)), w, K.rw(Cd.Val.pap{k, Nv.Term.is_dead_fun(u), Gh.vl(Nv.Sigs.of(ds), A)}, S.kfs(Nv.Sigs.of(ds), fs, kf)), k0,
          K.ke.kp(Nv.Book.code(ds), s0, Cd.Step.ret(Cd.Val.pap{k, Nv.Term.is_dead_fun(u), Gh.vl(Nv.Sigs.of(ds), A)}, S.kfs(Nv.Sigs.of(ds), fs, kf)), K.rw(Cd.Val.pap{k, Nv.Term.is_dead_fun(u), Gh.vl(Nv.Sigs.of(ds), A)}, S.kfs(Nv.Sigs.of(ds), fs, kf)), Ca.kv.path(Nv.Book.code(ds), s0, Cd.Val.pap{k, Nv.Term.is_dead_fun(u), Gh.vl(Nv.Sigs.of(ds), A)}, S.kfs(Nv.Sigs.of(ds), fs, kf), k1))),
        rv.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), Gh.rt(Gh.xa(A), k)), S.mw(s), Cx.plugs(S.cx(fs), Gh.rt(Gh.xa(A), k)), S.fw(fs), S.al(fs), ea, et,
          S3.rv.lift(ds, fs, hf, Gh.rt(Gh.xa(A), k), S.mw(s), Gh.rt(Gh.xa(A), k), S.fw(fs), Cx.Pg.same{{==}, dw, ew})), {==}, S.mid.pre.last(ds, kf, S.kst(ds, s, kf), c, Cd.Step.ret(Cd.Val.pap{k, Nv.Term.is_dead_fun(u), Gh.vl(Nv.Sigs.of(ds), A)}, S.kfs(Nv.Sigs.of(ds), fs, kf)), S.kfs(Nv.Sigs.of(ds), fs, kf), S.Lf.fr{fs, hf, {==}}, p, Ca.last.trans(Nv.Book.code(ds), c, s0, Cd.Step.ret(Cd.Val.pap{k, Nv.Term.is_dead_fun(u), Gh.vl(Nv.Sigs.of(ds), A)}, S.kfs(Nv.Sigs.of(ds), fs, kf)), S.kfs(Nv.Sigs.of(ds), fs, kf), Ca.goes.stays(Nv.Book.code(ds), c, s0, g1), Ca.kv.last(Nv.Book.code(ds), s0, Cd.Val.pap{k, Nv.Term.is_dead_fun(u), Gh.vl(Nv.Sigs.of(ds), A)}, S.kfs(Nv.Sigs.of(ds), fs, kf), k1)))}
    case Kt.KW.none{+k1, e}:
      S.Res.stuck{w, K.kp.trans(Nv.Book.code(ds), S.kst(ds, s, kf), s0, Cd.Step.stuck{}, w, 0n, K.ke.kp(Nv.Book.code(ds), S.kst(ds, s, kf), s0, w, k0), K.kh.kr(Nv.Book.code(ds), s0, S.kfs(Nv.Sigs.of(ds), fs, kf), k1)),
        st.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), Gh.rt(Gh.xa(A), k)), ea, et, S3.st.lift(ds, fs, hf, Gh.rt(Gh.xa(A), k), S3.no.stk(ds, Gh.rt(Gh.xa(A), k), call.none(A, ds, k, v, hd1(ds, k, v, hd), hr, hv, e)))), S.Halts.on{fs, hf, K.kg.trans(Nv.Book.code(ds), S.kst(ds, s, kf), s0, S.kfs(Nv.Sigs.of(ds), fs, kf), w, K.ke.kp(Nv.Book.code(ds), S.kst(ds, s, kf), s0, w, k0), K.kh.kg(Nv.Book.code(ds), s0, S.kfs(Nv.Sigs.of(ds), fs, kf), k1))}, S.mid.pre.last(ds, kf, S.kst(ds, s, kf), c, Cd.Step.stuck{}, S.kfs(Nv.Sigs.of(ds), fs, kf), S.Lf.fr{fs, hf, {==}}, p, Ca.last.trans(Nv.Book.code(ds), c, s0, Cd.Step.stuck{}, S.kfs(Nv.Sigs.of(ds), fs, kf), Ca.goes.stays(Nv.Book.code(ds), c, s0, g1), Ca.last.kh(Nv.Book.code(ds), s0, S.kfs(Nv.Sigs.of(ds), fs, kf), k1)))}

