# Naive: calls of values
# ======================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./calm.bend as Ca
import ./pick.bend as P
import ./nodes.bend as N
import ./nodes4.bend as L
import ./ghost.bend as Gh
import ./ghost2.bend as G2
import ./walk.bend as W
import ./ctx.bend as Cx
import ./evn.bend as Ev
import ./pend.bend as Pd
import ./kwt.bend as Kt
import ./kwb.bend as Kb
import ./state.bend as S
import ./state2.bend as S2
import ./peak.bend as Pk
import ./state3.bend as S3
import ./simk.bend as Sk
import ./enter.bend as En
import ./arity.bend as Ar
import ./kind.bend as Kd
import ./dead.bend as Dd

# Calls that are stuck
# --------------------

def live.f(q: Bk.Quan, -b: Bool, h: {Cd.Bool.is_eq(Cd.Quan.is_dead(q), False{}) == False{} : Bool}) -> {Bool.and(El.Quan.live(q), b) == False{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      K.ft({Bool.and(True{}, b) == False{} : Bool}, h)
    case Bk.Quan.Q2{}:
      K.ft({Bool.and(True{}, b) == False{} : Bool}, h)

# the node takes no argument of the quantity q
def dead.no(u: Bk.Term, +tree: Bool, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +q: Bk.Quan, +x: Bk.Term, ht: {El.Term.takes(u) == True{} : Bool}, hd: {Cd.Bool.is_eq(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(u)) == False{} : Bool}, hv: Ev.Vx(tree, ds, q, x)) ->
  Ev.EN(tree, ds, El.Term.spine([El.Arg{q, x}], El.Term.subst(u, e, 0n)), W.WP(u, e, [El.Arg{q, x}])):
  match u:
    case Bk.Term.Lam{+p, +b}:
      Ev.lam.no(tree, ds, p, b, e, q, x, Nil{}, Kt.binds.d(p, q, x, Equal.trans(Bool, Cd.Bool.is_eq(Cd.Quan.is_dead(p), Cd.Quan.is_dead(q)), Cd.Bool.is_eq(Cd.Quan.is_dead(q), Cd.Quan.is_dead(p)), False{}, Kt.eq.sym(Cd.Quan.is_dead(p), Cd.Quan.is_dead(q)), hd)), hv)
    case Bk.Term.Prj{+h}:
      Ev.prj.no(tree, ds, h, e, q, x, Nil{}, live.f(q, G2.isT(x), hd), hv)
    case Bk.Term.Mat{+k, +h, +m}:
      Ev.mat.no(tree, ds, k, h, m, e, q, x, Nil{}, live.f(q, G2.isL(x), hd), hv)
    case Bk.Term.Efq{}:
      Ev.efq.no(tree, ds, e, q, x, Nil{}, hv)
    case Bk.Term.Var{+z0}:
      K.ff(Ev.EN(tree, ds, El.Term.spine([El.Arg{q, x}], El.Term.subst(Bk.Term.Var{z0}, e, 0n)), W.WP(Bk.Term.Var{z0}, e, [El.Arg{q, x}])), ht)
    case Bk.Term.Ref{+z0}:
      K.ff(Ev.EN(tree, ds, El.Term.spine([El.Arg{q, x}], El.Term.subst(Bk.Term.Ref{z0}, e, 0n)), W.WP(Bk.Term.Ref{z0}, e, [El.Arg{q, x}])), ht)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(Ev.EN(tree, ds, El.Term.spine([El.Arg{q, x}], El.Term.subst(Bk.Term.Ann{z0, z1}, e, 0n)), W.WP(Bk.Term.Ann{z0, z1}, e, [El.Arg{q, x}])), ht)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(Ev.EN(tree, ds, El.Term.spine([El.Arg{q, x}], El.Term.subst(Bk.Term.Let{z0, z1, z2}, e, 0n)), W.WP(Bk.Term.Let{z0, z1, z2}, e, [El.Arg{q, x}])), ht)
    case Bk.Term.Typ{+z0}:
      K.ff(Ev.EN(tree, ds, El.Term.spine([El.Arg{q, x}], El.Term.subst(Bk.Term.Typ{z0}, e, 0n)), W.WP(Bk.Term.Typ{z0}, e, [El.Arg{q, x}])), ht)
    case Bk.Term.Min{+z0, +z1}:
      K.ff(Ev.EN(tree, ds, El.Term.spine([El.Arg{q, x}], El.Term.subst(Bk.Term.Min{z0, z1}, e, 0n)), W.WP(Bk.Term.Min{z0, z1}, e, [El.Arg{q, x}])), ht)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff(Ev.EN(tree, ds, El.Term.spine([El.Arg{q, x}], El.Term.subst(Bk.Term.All{z0, z1, z2}, e, 0n)), W.WP(Bk.Term.All{z0, z1, z2}, e, [El.Arg{q, x}])), ht)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(Ev.EN(tree, ds, El.Term.spine([El.Arg{q, x}], El.Term.subst(Bk.Term.App{z0, z1, z2}, e, 0n)), W.WP(Bk.Term.App{z0, z1, z2}, e, [El.Arg{q, x}])), ht)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff(Ev.EN(tree, ds, El.Term.spine([El.Arg{q, x}], El.Term.subst(Bk.Term.Sig{z0, z1, z2}, e, 0n)), W.WP(Bk.Term.Sig{z0, z1, z2}, e, [El.Arg{q, x}])), ht)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff(Ev.EN(tree, ds, El.Term.spine([El.Arg{q, x}], El.Term.subst(Bk.Term.Tup{z0, z1, z2}, e, 0n)), W.WP(Bk.Term.Tup{z0, z1, z2}, e, [El.Arg{q, x}])), ht)
    case Bk.Term.Enu{+z0}:
      K.ff(Ev.EN(tree, ds, El.Term.spine([El.Arg{q, x}], El.Term.subst(Bk.Term.Enu{z0}, e, 0n)), W.WP(Bk.Term.Enu{z0}, e, [El.Arg{q, x}])), ht)
    case Bk.Term.Lab{+z0}:
      K.ff(Ev.EN(tree, ds, El.Term.spine([El.Arg{q, x}], El.Term.subst(Bk.Term.Lab{z0}, e, 0n)), W.WP(Bk.Term.Lab{z0}, e, [El.Arg{q, x}])), ht)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff(Ev.EN(tree, ds, El.Term.spine([El.Arg{q, x}], El.Term.subst(Bk.Term.Eql{z0, z1, z2}, e, 0n)), W.WP(Bk.Term.Eql{z0, z1, z2}, e, [El.Arg{q, x}])), ht)
    case Bk.Term.Rfl{}:
      K.ff(Ev.EN(tree, ds, El.Term.spine([El.Arg{q, x}], El.Term.subst(Bk.Term.Rfl{}, e, 0n)), W.WP(Bk.Term.Rfl{}, e, [El.Arg{q, x}])), ht)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(Ev.EN(tree, ds, El.Term.spine([El.Arg{q, x}], El.Term.subst(Bk.Term.Rwt{z0, z1, z2}, e, 0n)), W.WP(Bk.Term.Rwt{z0, z1, z2}, e, [El.Arg{q, x}])), ht)

# Closures
# --------

def cal.fun(b: Bool, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +q: Bk.Quan, +x: Gh.G, +fs: List<&2, S.Fr>, +hx: {Bool.or(Cd.Quan.is_dead(q), Gh.full(x)) == True{} : Bool}, +hxw: Gh.wf(x, ds), +hf: S.FsOk(fs, ds), +u: Bk.Term, +es: Gh.G, +ht: {El.Term.takes(u) == True{} : Bool}, +hs: Gh.we(es, ds), +eb: {Cd.Bool.is_eq(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(u)) == b : Bool}) -> S.Res<ds, kf, S.Cf.cal{Gh.G.fun{u, es}, q, x, fs}>:
  match b:
    case True{}:
      +p = {Pd.Pn.args{[Pd.AI{False{}, q, x}]} : Pd.Pn}
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      Sk.kw.f(Pd.stP(Nv.Sigs.of(ds), u, es, None{}, Cd.Val.nil{}, Nil{}, p, kf2), W.WP(u, Gh.te(es), Pd.ag(p, Nil{})), ds, kf, S.Cf.cal{Gh.G.fun{u, es}, q, x, fs}, Bk.Term.App{q, El.Term.subst(u, Gh.te(es), 0n), Gh.tm(x)}, fs, {==}, hf,
        L.call.run(Nv.Book.code(ds), Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(u), Pd.OU(Nv.Sigs.of(ds), u, es, None{}, L.arg0()), Gh.val(Nv.Sigs.of(ds), es), Gh.val(Nv.Sigs.of(ds), x), kf2, eb), {==}, {==},
        Kb.kw(u, ds, Nv.Sigs.of(ds), Nv.Book.code(ds), None{}, Cd.Val.nil{}, Nil{}, kf2, S.fw(fs), 1n+S.fw(fs), es, p, hs, ((hx, hxw), {==}), {==}, En.mw.free(u, es, Pd.AI{False{}, q, x}, Nil{}, Nil{}, S.fw(fs), 1n+S.fw(fs), ht), {==}, {==}))
    case False{}:
      +t = {Bk.Term.App{q, El.Term.subst(u, Gh.te(es), 0n), Gh.tm(x)} : Bk.Term}
      S.res.now(ds, kf, S.Cf.cal{Gh.G.fun{u, es}, q, x, fs},
          L.call.bad(Nv.Book.code(ds), Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(u), Nv.Fun.code(Nv.Term.is_dead_fun(u), Nv.Out.code(Pd.OU(Nv.Sigs.of(ds), u, es, None{}, L.arg0()))), P.en1(P.pick(N.ms(Pd.OU(Nv.Sigs.of(ds), u, es, None{}, L.arg0())), Gh.val(Nv.Sigs.of(ds), es))), Gh.val(Nv.Sigs.of(ds), x), S.kfs(Nv.Sigs.of(ds), fs, kf), eb),
        S3.st.lift(ds, fs, hf, t, dead.no(u, False{}, ds, Gh.te(es), q, Gh.tm(x), ht, eb, Kt.vx.of(False{}, False{}, q, x, ds, (hx, hxw)))))

# a call that is stuck in its def's walk
def t.stuck(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +k: List<&2, Word(8n)>, +v: Bk.Term, +A: Gh.G, +fs: List<&2, S.Fr>, +hf: S.FsOk(fs, ds), hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, hr: Gh.wa(A, ds), hv: Sk.PreV(A, ds, k),
  k0: {S.kst(ds, s, kf) == Cd.Step.stuck{} : Cd.Step}, ea: {S.al(fs) == S.als(s) : Bool}, et: {Cx.plugs(S.cx(fs), Gh.rt(Gh.xa(A), k)) == S.tms(s) : Bk.Term}, e: {S2.rwp(v, A) == W.WR.none{} : W.WR}) -> S.Res<ds, kf, s>:
  S.res.now(ds, kf, s, k0, Sk.st.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), Gh.rt(Gh.xa(A), k)), ea, et, S3.st.lift(ds, fs, hf, Gh.rt(Gh.xa(A), k), S3.no.stk(ds, Gh.rt(Gh.xa(A), k), Sk.call.none(A, ds, k, v, hb, hr, hv, e)))))

def rapp.app(xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>, +zs: List<&2, El.Arg>) -> {Gh.rapp(xs, W.app(ys, zs)) == W.app(Gh.rapp(xs, ys), zs) : List<&2, El.Arg>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      rapp.app(rest, Con{x, ys}, zs)

def par.wp(+v: Bk.Term, +xs: Gh.G, +u: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +x: Gh.G, h: {W.WP(v, Nil{}, Gh.rapp(Gh.xa(xs), Nil{})) == W.WR.waits{u, e} : W.WR}) -> {W.WP(u, e, [El.Arg{q, Gh.tm(x)}]) == S2.rwp(v, Gh.G.arg{q, x, xs}) : W.WR}:
  +A = {[El.Arg{q, Gh.tm(x)}] : List<&2, El.Arg>}
  Equal.sym(W.WR, S2.rwp(v, Gh.G.arg{q, x, xs}), W.WP(u, e, A),
    Equal.trans(W.WR, W.WP(v, Nil{}, Gh.rapp(Gh.xa(xs), A)), W.WP(v, Nil{}, W.app(Gh.rapp(Gh.xa(xs), Nil{}), A)), W.WP(u, e, A),
      Equal.cong(List<&2, El.Arg>, W.WR, z => W.WP(v, Nil{}, z), Gh.rapp(Gh.xa(xs), A), W.app(Gh.rapp(Gh.xa(xs), Nil{}), A), rapp.app(Gh.xa(xs), Nil{}, A)),
      Equal.trans(W.WR, W.WP(v, Nil{}, W.app(Gh.rapp(Gh.xa(xs), Nil{}), A)), W.cont(W.WP(v, Nil{}, Gh.rapp(Gh.xa(xs), Nil{})), A), W.WP(u, e, A), W.wp.app(v, Nil{}, Gh.rapp(Gh.xa(xs), Nil{}), A),
        Equal.cong(W.WR, W.WR, z => W.cont(z, A), W.WP(v, Nil{}, Gh.rapp(Gh.xa(xs), Nil{})), W.WR.waits{u, e}, h))))

# a def on all its arguments: the walk ends as Eval's step says
def cal.k(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +k: List<&2, Word(8n)>, +v: Bk.Term, +A: Gh.G, +fs: List<&2, S.Fr>, c: En.CK<ds, k, v, A, S.kfs(Nv.Sigs.of(ds), fs, kf), S.fw(fs)>, +nf: {S.isfin(s) == False{} : Bool}, +hf: S.FsOk(fs, ds), +hd: S.DefOk(ds, k, v), +hr: Gh.wa(A, ds), hv: Sk.PreV(A, ds, k),
  +w: Nat, +b0: Pk.Hw(w, S.Bo(S.tms(s), kf)), k0: K.KP(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), S.kfs(Nv.Sigs.of(ds), fs, kf)), w),
  +ea: {S.al(fs) == S.als(s) : Bool}, +et: {Cx.plugs(S.cx(fs), Gh.rt(Gh.xa(A), k)) == S.tms(s) : Bk.Term}, +dw: Nat, ew: {S.mw(s) == 1n+Nat.add(dw, S.fw(fs)) : Nat}, p: S.Pre<ds, kf, S.kst(ds, s, kf), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), S.kfs(Nv.Sigs.of(ds), fs, kf))>) -> S.Res<ds, kf, s>:
  match c:
    case En.CK{+s0, t0, w0, +k1, r}:
      Sk.kw.t(s0, t0, w0, ds, kf, s, k, v, A, fs, nf, hf, hd, hr, hv, w, b0,
        K.kp.ke(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), S.kfs(Nv.Sigs.of(ds), fs, kf)), s0, w, 0n, k0, k1), ea, et, dw, ew, r, Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), S.kfs(Nv.Sigs.of(ds), fs, kf)), p, Ca.goes.kr(Nv.Book.code(ds), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), S.kfs(Nv.Sigs.of(ds), fs, kf)), s0, k1))

# the machine puts the argument after the others
def pap.ok(b: Bool, -kd: List<&2, Cd.Def>, -k: List<&2, Word(8n)>, -vs: Cd.Val, -d: Bool, -x: Cd.Val, -fs: List<&2, Cd.Frame>, h: {b == True{} : Bool}) ->
  {Cd.Step.app.pap(b, kd, k, vs, d, x, fs) == Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(vs, N.ar(d, x, Cd.Val.nil{})), fs) : Cd.Step}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({Cd.Step.stuck{} == Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(vs, N.ar(d, x, Cd.Val.nil{})), fs) : Cd.Step}, h)

def pap.no(b: Bool, -kd: List<&2, Cd.Def>, -k: List<&2, Word(8n)>, -vs: Cd.Val, -d: Bool, -x: Cd.Val, -fs: List<&2, Cd.Frame>, h: {b == False{} : Bool}) -> {Cd.Step.app.pap(b, kd, k, vs, d, x, fs) == Cd.Step.stuck{} : Cd.Step}:
  match b:
    case True{}:
      K.ft({Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(vs, N.ar(d, x, Cd.Val.nil{})), fs) == Cd.Step.stuck{} : Cd.Step}, h)
    case False{}:
      {==}

# a walk that waits is at no leaf
def wt.nl(-w: W.WR, -u: Bk.Term, -e: List<&2, Bk.Term>, h: {w == W.WR.waits{u, e} : W.WR}) -> {Ar.is_leaf(w) == False{} : Bool}:
  %Equal.sym(W.WR, w, W.WR.waits{u, e}, h) : {Ar.is_leaf(_) == False{} : Bool}
  {==}

def cal.par(b: Bool, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +q: Bk.Quan, +x: Gh.G, +fs: List<&2, S.Fr>, +hx: {Bool.or(Cd.Quan.is_dead(q), Gh.full(x)) == True{} : Bool}, +hxw: Gh.wf(x, ds), +hf: S.FsOk(fs, ds), +k: List<&2, Word(8n)>, +v: Bk.Term, +xs: Gh.G, +u: Bk.Term, +e: List<&2, Bk.Term>, +hw: Gh.wf(Gh.G.par{k, v, xs, u, e}, ds), +eb: {Cd.Bool.is_eq(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(u)) == b : Bool}) -> S.Res<ds, kf, S.Cf.cal{Gh.G.par{k, v, xs, u, e}, q, x, fs}>:
  match b:
    case True{}:
      (+hd, +ht, +hn, +hr) = hw
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      +A = {Gh.G.arg{q, x, xs} : Gh.G}
      +s = {S.Cf.cal{Gh.G.par{k, v, xs, u, e}, q, x, fs} : S.Cf}
      cal.k(ds, kf, s, k, v, A, fs, En.call(ds, k, v, q, x, xs, kf2, S.fw(fs), hd, (hx, hxw, hr), wt.nl(S2.rwp(v, xs), u, e, hn)), {==}, hf, hd, (hx, hxw, hr), G2.vl.full(Gh.G.par{k, v, xs, u, e}, ds, hw, {==}),
        0n, Pk.hw.zero(S.Bo(S.tms(s), kf)), K.kr.at(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), kf2),
          pap.ok(Cd.Bool.is_eq(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(u)), Nv.Book.code(ds), k, Gh.vl(Nv.Sigs.of(ds), xs), Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), x), kf2, eb)), {==}, {==}, 0n, {==}, S.Pre.stays{Ca.stays.kr(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), kf2), K.kr.at(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), kf2),
          pap.ok(Cd.Bool.is_eq(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(u)), Nv.Book.code(ds), k, Gh.vl(Nv.Sigs.of(ds), xs), Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), x), kf2, eb)))})
    case False{}:
      (+hd, +ht, +hn, +hr) = hw
      +s = {S.Cf.cal{Gh.G.par{k, v, xs, u, e}, q, x, fs} : S.Cf}
      t.stuck(ds, kf, s, k, v, Gh.G.arg{q, x, xs}, fs, hf, Sk.hd1(ds, k, v, hd), (hx, hxw, hr), G2.vl.full(Gh.G.par{k, v, xs, u, e}, ds, hw, {==}),
        pap.no(Cd.Bool.is_eq(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(u)), Nv.Book.code(ds), k, Gh.vl(Nv.Sigs.of(ds), xs), Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), x), S.kfs(Nv.Sigs.of(ds), fs, kf), eb), {==}, {==},
        Equal.trans(W.WR, S2.rwp(v, Gh.G.arg{q, x, xs}), W.WP(u, e, [El.Arg{q, Gh.tm(x)}]), W.WR.none{}, Equal.sym(W.WR, W.WP(u, e, [El.Arg{q, Gh.tm(x)}]), S2.rwp(v, Gh.G.arg{q, x, xs}), par.wp(v, xs, u, e, q, x, hn)),
          dead.no(u, True{}, ds, e, q, Gh.tm(x), ht, eb, Kt.vx.of(True{}, False{}, q, x, ds, (hx, hxw)))))

# Defs
# ----

def cal.ref.of(b: Bool, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +q: Bk.Quan, +x: Gh.G, +fs: List<&2, S.Fr>, +hx: {Bool.or(Cd.Quan.is_dead(q), Gh.full(x)) == True{} : Bool}, +hxw: Gh.wf(x, ds), +hf: S.FsOk(fs, ds), +k: List<&2, Word(8n)>, +v: Bk.Term, +hd: S.DefOk(ds, k, v), +u: Bk.Term, +e: List<&2, Bk.Term>, +hw: {W.WP(v, Nil{}, Nil{}) == W.WR.waits{u, e} : W.WR}, +ht: {El.Term.takes(u) == True{} : Bool}, +hu: {Nv.Term.is_dead_fun(v) == Nv.Term.is_dead_fun(u) : Bool},
  +eb: {Cd.Bool.is_eq(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(v)) == b : Bool}) -> S.Res<ds, kf, S.Cf.cal{Gh.G.ref{k, v}, q, x, fs}>:
  match b:
    case True{}:
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      +A = {Gh.G.arg{q, x, Gh.G.nil{}} : Gh.G}
      +s = {S.Cf.cal{Gh.G.ref{k, v}, q, x, fs} : S.Cf}
      cal.k(ds, kf, s, k, v, A, fs, En.call(ds, k, v, q, x, Gh.G.nil{}, kf2, S.fw(fs), hd, (hx, hxw, {==}), wt.nl(S2.rwp(v, Gh.G.nil{}), u, e, hw)), {==}, hf, hd, (hx, hxw, {==}), S3.ref.vl(k, v, ds, hd),
        0n, Pk.hw.zero(S.Bo(S.tms(s), kf)), K.kr.at(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), kf2),
          pap.ok(Cd.Bool.is_eq(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(v)), Nv.Book.code(ds), k, Cd.Val.nil{}, Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), x), kf2, eb)), {==}, {==}, 0n, {==}, S.Pre.stays{Ca.stays.kr(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), kf2), K.kr.at(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), kf2),
          pap.ok(Cd.Bool.is_eq(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(v)), Nv.Book.code(ds), k, Cd.Val.nil{}, Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), x), kf2, eb)))})
    case False{}:
      +s = {S.Cf.cal{Gh.G.ref{k, v}, q, x, fs} : S.Cf}
      t.stuck(ds, kf, s, k, v, Gh.G.arg{q, x, Gh.G.nil{}}, fs, hf, S2.df.b(ds, k, v, hd), (hx, hxw, {==}), S3.ref.vl(k, v, ds, hd),
        pap.no(Cd.Bool.is_eq(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(v)), Nv.Book.code(ds), k, Cd.Val.nil{}, Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), x), S.kfs(Nv.Sigs.of(ds), fs, kf), eb), {==}, {==},
        Equal.trans(W.WR, S2.rwp(v, Gh.G.arg{q, x, Gh.G.nil{}}), W.WP(u, e, [El.Arg{q, Gh.tm(x)}]), W.WR.none{}, Equal.sym(W.WR, W.WP(u, e, [El.Arg{q, Gh.tm(x)}]), S2.rwp(v, Gh.G.arg{q, x, Gh.G.nil{}}), par.wp(v, Gh.G.nil{}, u, e, q, x, hw)),
          dead.no(u, True{}, ds, e, q, Gh.tm(x), ht, (%hu : {Cd.Bool.is_eq(Cd.Quan.is_dead(q), _) == False{} : Bool}; eb), Kt.vx.of(True{}, False{}, q, x, ds, (hx, hxw)))))

def cal.ref.at(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +q: Bk.Quan, +x: Gh.G, +fs: List<&2, S.Fr>, +hx: {Bool.or(Cd.Quan.is_dead(q), Gh.full(x)) == True{} : Bool}, +hxw: Gh.wf(x, ds), +hf: S.FsOk(fs, ds), +k: List<&2, Word(8n)>, +v: Bk.Term, +hd: S.DefOk(ds, k, v), +u: Bk.Term, +e: List<&2, Bk.Term>, +hw: {W.WP(v, Nil{}, Nil{}) == W.WR.waits{u, e} : W.WR}, h: K.P2({El.Term.takes(u) == True{} : Bool}, {Nv.Term.is_dead_fun(v) == Nv.Term.is_dead_fun(u) : Bool})) -> S.Res<ds, kf, S.Cf.cal{Gh.G.ref{k, v}, q, x, fs}>:
  (ht, hu) = h
  cal.ref.of(Cd.Bool.is_eq(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(v)), ds, kf, q, x, fs, hx, hxw, hf, k, v, hd, u, e, hw, ht, hu, {==})

def cal.ref(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +q: Bk.Quan, +x: Gh.G, +fs: List<&2, S.Fr>, +hx: {Bool.or(Cd.Quan.is_dead(q), Gh.full(x)) == True{} : Bool}, +hxw: Gh.wf(x, ds), +hf: S.FsOk(fs, ds), +k: List<&2, Word(8n)>, +v: Bk.Term, +hd: S.DefOk(ds, k, v), w: Sigma<&2, &2, Bk.Term, u => Sigma<&2, &2, List<&2, Bk.Term>, e => {W.WP(v, Nil{}, Nil{}) == W.WR.waits{u, e} : W.WR}>>) -> S.Res<ds, kf, S.Cf.cal{Gh.G.ref{k, v}, q, x, fs}>:
  (+u, +e, +hw) = w
  cal.ref.at(ds, kf, q, x, fs, hx, hxw, hf, k, v, hd, u, e, hw, Dd.at(v, u, e, hw))

# Values that are no function
# ---------------------------

def ty.redex(t: Bk.Term, -ds: List<&2, Bk.Def>, -q: Bk.Quan, -x: Bk.Term, h: {Gh.is_ty(t) == True{} : Bool}) -> K.P2({El.Eval.redex(ds, q, t, x) == None{} : Maybe<Bk.Term>}, {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, t, x})) == False{} : Bool}):
  match t:
    case Bk.Term.Typ{_}:
      ({==}, {==})
    case Bk.Term.All{_, _, _}:
      ({==}, {==})
    case Bk.Term.Sig{_, _, _}:
      ({==}, {==})
    case Bk.Term.Enu{_}:
      ({==}, {==})
    case Bk.Term.Eql{_, _, _}:
      ({==}, {==})
    case Bk.Term.Var{z0}:
      K.ff(K.P2({El.Eval.redex(ds, q, Bk.Term.Var{z0}, x) == None{} : Maybe<Bk.Term>}, {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Var{z0}, x})) == False{} : Bool}), h)
    case Bk.Term.Ref{z0}:
      K.ff(K.P2({El.Eval.redex(ds, q, Bk.Term.Ref{z0}, x) == None{} : Maybe<Bk.Term>}, {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{z0}, x})) == False{} : Bool}), h)
    case Bk.Term.Ann{z0, z1}:
      K.ff(K.P2({El.Eval.redex(ds, q, Bk.Term.Ann{z0, z1}, x) == None{} : Maybe<Bk.Term>}, {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ann{z0, z1}, x})) == False{} : Bool}), h)
    case Bk.Term.Let{z0, z1, z2}:
      K.ff(K.P2({El.Eval.redex(ds, q, Bk.Term.Let{z0, z1, z2}, x) == None{} : Maybe<Bk.Term>}, {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Let{z0, z1, z2}, x})) == False{} : Bool}), h)
    case Bk.Term.Min{z0, z1}:
      K.ff(K.P2({El.Eval.redex(ds, q, Bk.Term.Min{z0, z1}, x) == None{} : Maybe<Bk.Term>}, {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Min{z0, z1}, x})) == False{} : Bool}), h)
    case Bk.Term.Lam{z0, z1}:
      K.ff(K.P2({El.Eval.redex(ds, q, Bk.Term.Lam{z0, z1}, x) == None{} : Maybe<Bk.Term>}, {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Lam{z0, z1}, x})) == False{} : Bool}), h)
    case Bk.Term.App{z0, z1, z2}:
      K.ff(K.P2({El.Eval.redex(ds, q, Bk.Term.App{z0, z1, z2}, x) == None{} : Maybe<Bk.Term>}, {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.App{z0, z1, z2}, x})) == False{} : Bool}), h)
    case Bk.Term.Tup{z0, z1, z2}:
      K.ff(K.P2({El.Eval.redex(ds, q, Bk.Term.Tup{z0, z1, z2}, x) == None{} : Maybe<Bk.Term>}, {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Tup{z0, z1, z2}, x})) == False{} : Bool}), h)
    case Bk.Term.Prj{z0}:
      K.ff(K.P2({El.Eval.redex(ds, q, Bk.Term.Prj{z0}, x) == None{} : Maybe<Bk.Term>}, {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, x})) == False{} : Bool}), h)
    case Bk.Term.Lab{z0}:
      K.ff(K.P2({El.Eval.redex(ds, q, Bk.Term.Lab{z0}, x) == None{} : Maybe<Bk.Term>}, {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Lab{z0}, x})) == False{} : Bool}), h)
    case Bk.Term.Mat{z0, z1, z2}:
      K.ff(K.P2({El.Eval.redex(ds, q, Bk.Term.Mat{z0, z1, z2}, x) == None{} : Maybe<Bk.Term>}, {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, x})) == False{} : Bool}), h)
    case Bk.Term.Efq{}:
      K.ff(K.P2({El.Eval.redex(ds, q, Bk.Term.Efq{}, x) == None{} : Maybe<Bk.Term>}, {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Efq{}, x})) == False{} : Bool}), h)
    case Bk.Term.Rfl{}:
      K.ff(K.P2({El.Eval.redex(ds, q, Bk.Term.Rfl{}, x) == None{} : Maybe<Bk.Term>}, {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Rfl{}, x})) == False{} : Bool}), h)
    case Bk.Term.Rwt{z0, z1, z2}:
      K.ff(K.P2({El.Eval.redex(ds, q, Bk.Term.Rwt{z0, z1, z2}, x) == None{} : Maybe<Bk.Term>}, {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Rwt{z0, z1, z2}, x})) == False{} : Bool}), h)

def cal.no(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +q: Bk.Quan, +x: Gh.G, +fs: List<&2, S.Fr>, +hx: {Bool.or(Cd.Quan.is_dead(q), Gh.full(x)) == True{} : Bool}, +hxw: Gh.wf(x, ds), +hf: S.FsOk(fs, ds), +g: Gh.G, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), er: {El.Eval.redex(ds, q, Gh.tm(g), Gh.tm(x)) == None{} : Maybe<Bk.Term>}, hn: {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, Gh.tm(g), Gh.tm(x)})) == False{} : Bool},
  k0: K.KR(Nv.Book.code(ds), Cd.Step.app(Nv.Book.code(ds), Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), x), S.kfs(Nv.Sigs.of(ds), fs, kf)), Cd.Step.stuck{}), h: S.Halts<ds, kf, Cd.Step.app(Nv.Book.code(ds), Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), x), S.kfs(Nv.Sigs.of(ds), fs, kf))>, m: S.Mid<ds, kf, Cd.Step.app(Nv.Book.code(ds), Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), x), S.kfs(Nv.Sigs.of(ds), fs, kf)), Cd.Step.stuck{}>) -> S.Res<ds, kf, S.Cf.cal{g, q, x, fs}>:
  +t = {Bk.Term.App{q, Gh.tm(g), Gh.tm(x)} : Bk.Term}
  S.Res.stuck{0n, k0, S3.st.lift(ds, fs, hf, t, S3.no.stk(ds, t, S2.app.no(ds, q, Gh.tm(g), Gh.tm(x), G2.vl.full(g, ds, hw, hg), G2.lv.or(q, Gh.full(x), ds, Gh.tm(x), hx, Kt.vl.imp(x, ds, hxw)), er, hn))), h, m}

def arg.no(d: Bool, -kd: List<&2, Cd.Def>, -l: Cd.Val, -x: Cd.Val, -fs: List<&2, Cd.Frame>) -> K.KR(kd, Cd.Step.app(kd, d, Cd.Val.fun{False{}, Cd.Code.stuck{}, l}, x, fs), Cd.Step.stuck{}):
  match d:
    case True{}:
      (0n, {==})
    case False{}:
      (1n, {==})

def arg.h(d: Bool, -ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, -l: Cd.Val, -x: Cd.Val, +fs: List<&2, S.Fr>, hf: S.FsOk(fs, ds)) -> S.Halts<ds, kf, Cd.Step.app(Nv.Book.code(ds), d, Cd.Val.fun{False{}, Cd.Code.stuck{}, l}, x, S.kfs(Nv.Sigs.of(ds), fs, kf))>:
  match d:
    case True{}:
      S.Halts.now{{==}}
    case False{}:
      S.Halts.on{fs, hf, (1n, {==})}

def arg.m(d: Bool, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +l: Cd.Val, +x: Cd.Val, +fs: List<&2, S.Fr>, hf: S.FsOk(fs, ds)) -> S.Mid<ds, kf, Cd.Step.app(Nv.Book.code(ds), d, Cd.Val.fun{False{}, Cd.Code.stuck{}, l}, x, S.kfs(Nv.Sigs.of(ds), fs, kf)), Cd.Step.stuck{}>:
  match d:
    case True{}:
      S.Mid.now{{==}}
    case False{}:
      S.mid.fr(ds, kf, Cd.Step.app(Nv.Book.code(ds), False{}, Cd.Val.fun{False{}, Cd.Code.stuck{}, l}, x, S.kfs(Nv.Sigs.of(ds), fs, kf)), Cd.Step.stuck{}, fs, hf, (0n, ({==}, ({==}, {==}))))

def cal.opq(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +q: Bk.Quan, +x: Gh.G, +fs: List<&2, S.Fr>, +hx: {Bool.or(Cd.Quan.is_dead(q), Gh.full(x)) == True{} : Bool}, +hxw: Gh.wf(x, ds), +hf: S.FsOk(fs, ds), +t: Bk.Term, +hw: {Gh.is_ty(t) == True{} : Bool}, w: K.P2({El.Eval.redex(ds, q, t, Gh.tm(x)) == None{} : Maybe<Bk.Term>}, {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, t, Gh.tm(x)})) == False{} : Bool})) -> S.Res<ds, kf, S.Cf.cal{Gh.G.opq{t}, q, x, fs}>:
  (er, hn) = w
  cal.no(ds, kf, q, x, fs, hx, hxw, hf, Gh.G.opq{t}, {==}, hw, er, hn, (0n, {==}), S.Halts.now{{==}}, S.Mid.now{{==}})

# a call of a value
def cal(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +q: Bk.Quan, +x: Gh.G, +fs: List<&2, S.Fr>, +hx: {Bool.or(Cd.Quan.is_dead(q), Gh.full(x)) == True{} : Bool}, +hxw: Gh.wf(x, ds), +hf: S.FsOk(fs, ds), f: Gh.G, +hg: {Gh.full(f) == True{} : Bool}, +hw: Gh.wf(f, ds)) -> S.Res<ds, kf, S.Cf.cal{f, q, x, fs}>:
  match f:
    case Gh.G.fun{+u, +es}:
      (+ht, +hs) = hw
      cal.fun(Cd.Bool.is_eq(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(u)), ds, kf, q, x, fs, hx, hxw, hf, u, es, ht, hs, {==})
    case Gh.G.par{+k, +v, +xs, +u, +es}:
      cal.par(Cd.Bool.is_eq(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(u)), ds, kf, q, x, fs, hx, hxw, hf, k, v, xs, u, es, hw, {==})
    case Gh.G.ref{+k, +v}:
      cal.ref(ds, kf, q, x, fs, hx, hxw, hf, k, v, hw, Kd.wr.wait(W.WP(v, Nil{}, Nil{}), Kd.fun.waits(v, S2.df.f(ds, k, v, hw))))
    case Gh.G.opq{+t}:
      cal.opq(ds, kf, q, x, fs, hx, hxw, hf, t, hw, ty.redex(t, ds, q, Gh.tm(x), hw))
    case Gh.G.bad{+i}:
      K.ff(S.Res<ds, kf, S.Cf.cal{Gh.G.bad{i}, q, x, fs}>, hg)
    case Gh.G.thk{+u, +es}:
      K.ff(S.Res<ds, kf, S.Cf.cal{Gh.G.thk{u, es}, q, x, fs}>, hg)
    case Gh.G.lab{+k}:
      cal.no(ds, kf, q, x, fs, hx, hxw, hf, Gh.G.lab{k}, hg, hw, {==}, {==}, (0n, {==}), S.Halts.now{{==}}, S.Mid.now{{==}})
    case Gh.G.rfl{}:
      cal.no(ds, kf, q, x, fs, hx, hxw, hf, Gh.G.rfl{}, hg, hw, {==}, {==}, (0n, {==}), S.Halts.now{{==}}, S.Mid.now{{==}})
    case Gh.G.tup{+r, +a, +b}:
      cal.no(ds, kf, q, x, fs, hx, hxw, hf, Gh.G.tup{r, a, b}, hg, hw, {==}, {==}, (0n, {==}), S.Halts.now{{==}}, S.Mid.now{{==}})
    case Gh.G.nil{}:
      cal.no(ds, kf, q, x, fs, hx, hxw, hf, Gh.G.nil{}, hg, hw, Ev.efq.rn(Gh.tm(x), ds, q), {==}, (0n, {==}), S.Halts.now{{==}}, S.Mid.now{{==}})
    case Gh.G.con{+t, +a, +b}:
      cal.no(ds, kf, q, x, fs, hx, hxw, hf, Gh.G.con{t, a, b}, hg, hw, Ev.efq.rn(Gh.tm(x), ds, q), {==}, (0n, {==}), S.Halts.now{{==}}, S.Mid.now{{==}})
    case Gh.G.arg{+r, +a, +b}:
      cal.no(ds, kf, q, x, fs, hx, hxw, hf, Gh.G.arg{r, a, b}, hg, hw, Ev.efq.rn(Gh.tm(x), ds, q), {==}, arg.no(Cd.Quan.is_dead(q), Nv.Book.code(ds), Gh.vl(Nv.Sigs.of(ds), Gh.G.arg{r, a, b}), Gh.val(Nv.Sigs.of(ds), x), S.kfs(Nv.Sigs.of(ds), fs, kf)), arg.h(Cd.Quan.is_dead(q), ds, kf, Gh.vl(Nv.Sigs.of(ds), Gh.G.arg{r, a, b}), Gh.val(Nv.Sigs.of(ds), x), fs, hf), arg.m(Cd.Quan.is_dead(q), ds, kf, Gh.vl(Nv.Sigs.of(ds), Gh.G.arg{r, a, b}), Gh.val(Nv.Sigs.of(ds), x), fs, hf))
