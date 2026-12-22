# Naive: calls of values
# ======================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./pick.bend as P
import ./nodes.bend as N
import ./nodes4.bend as L
import ./ghost.bend as Gh
import ./ghost2.bend as G2
import ./walk.bend as W
import ./ctx.bend as Cx
import ./evn.bend as Ev
import ./pend.bend as Pd
import ./mask.bend as Mk
import ./kwt.bend as Kt
import ./kwb.bend as Kb
import ./state.bend as S
import ./state2.bend as S2
import ./state3.bend as S3
import ./simk.bend as Sk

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

def mw.free(+u: Bk.Term, -es: Gh.G, +a: Pd.AI, +xs: List<&2, Pd.AI>, -F: Nat, -w: Nat, ht: {El.Term.takes(u) == True{} : Bool}) -> Kb.Mw(u, es, Pd.Pn.args{Con{a, xs}}, F, w):
  %Equal.sym(Bool, El.Term.takes(u), True{}, ht) : Gh.Imp(Bool.or(Bool.not(_), False{}), {w == Kt.uwP(u, es, Pd.Pn.args{Con{a, xs}}, F) : Nat})
  {==}

# Closures
# --------

def cal.fun(b: Bool, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +q: Bk.Quan, +x: Gh.G, +fs: List<&2, S.Fr>, +hx: {Bool.or(Cd.Quan.is_dead(q), Gh.full(x)) == True{} : Bool}, +hxw: Gh.wf(x, ds), +hf: S.FsOk(fs, ds), +u: Bk.Term, +es: Gh.G, +ht: {El.Term.takes(u) == True{} : Bool}, +hs: Gh.wf(es, ds), +eb: {Cd.Bool.is_eq(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(u)) == b : Bool}) -> S.Res<ds, kf, S.Cf.cal{Gh.G.fun{u, es}, q, x, fs}>:
  match b:
    case True{}:
      +p = {Pd.Pn.args{[Pd.AI{False{}, q, x}]} : Pd.Pn}
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      Sk.kw.f(Pd.stP(Nv.Sigs.of(ds), u, es, False{}, p, kf2), W.WP(u, Gh.te(es), Pd.ag(p)), ds, kf, S.Cf.cal{Gh.G.fun{u, es}, q, x, fs}, Bk.Term.App{q, El.Term.subst(u, Gh.te(es), 0n), Gh.tm(x)}, fs, {==}, hf,
        L.call.run(Nv.Book.code(ds), Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(u), Pd.OU(Nv.Sigs.of(ds), u, es, False{}, L.arg0()), Gh.val(Nv.Sigs.of(ds), es), Gh.val(Nv.Sigs.of(ds), x), kf2, eb), {==}, {==},
        Kb.kw(u, ds, Nv.Sigs.of(ds), Nv.Book.code(ds), False{}, kf2, S.fw(fs), 1n+S.fw(fs), es, p, hs, ((hx, hxw), {==}), {==}, mw.free(u, es, Pd.AI{False{}, q, x}, Nil{}, S.fw(fs), 1n+S.fw(fs), ht)))
    case False{}:
      +t = {Bk.Term.App{q, El.Term.subst(u, Gh.te(es), 0n), Gh.tm(x)} : Bk.Term}
      S.Res.stuck{(0n, L.call.bad(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(u), Nv.Fun.code(Nv.Term.is_dead_fun(u), Nv.Out.code(Pd.OU(Nv.Sigs.of(ds), u, es, False{}, L.arg0()))), P.en1(P.pick(N.ms(Pd.OU(Nv.Sigs.of(ds), u, es, False{}, L.arg0())), Gh.val(Nv.Sigs.of(ds), es))), Gh.val(Nv.Sigs.of(ds), x), S.kfs(Nv.Sigs.of(ds), fs, kf), eb)),
        S3.st.lift(ds, fs, hf, t, dead.no(u, False{}, ds, Gh.te(es), q, Gh.tm(x), ht, eb, Kt.vx.of(False{}, False{}, q, x, ds, (hx, hxw))))}

# a call that is stuck in its def's walk
def t.stuck(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +k: List<&2, Word(8n)>, +v: Bk.Term, +A: Gh.G, +fs: List<&2, S.Fr>, +hf: S.FsOk(fs, ds), hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, hr: Gh.wf(A, ds), hv: Sk.PreV(A, ds, k),
  k0: K.KR(Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), s, kf), Cd.Step.stuck{}), ea: {S.al(fs) == S.als(s) : Bool}, et: {Cx.plugs(S.cx(fs), Gh.rt(Gh.xa(A), k)) == S.tms(s) : Bk.Term}, e: {S2.rwp(v, A) == W.WR.none{} : W.WR}) -> S.Res<ds, kf, s>:
  S.Res.stuck{k0, Sk.st.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), Gh.rt(Gh.xa(A), k)), ea, et, S3.st.lift(ds, fs, hf, Gh.rt(Gh.xa(A), k), S3.no.stk(ds, Gh.rt(Gh.xa(A), k), Sk.call.none(A, ds, k, v, hb, hr, hv, e))))}

def rapp.app(xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>, +zs: List<&2, El.Arg>) -> {Gh.rapp(xs, W.app(ys, zs)) == W.app(Gh.rapp(xs, ys), zs) : List<&2, El.Arg>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      rapp.app(rest, Con{x, ys}, zs)

def par.wp(+v: Bk.Term, +xs: Gh.G, +u: Bk.Term, +es: Gh.G, +q: Bk.Quan, +x: Gh.G, h: {W.WP(v, Nil{}, Gh.rapp(Gh.xa(xs), Nil{})) == W.WR.waits{u, Gh.te(es)} : W.WR}) -> {W.WP(u, Gh.te(es), [El.Arg{q, Gh.tm(x)}]) == S2.rwp(v, Gh.G.arg{q, x, xs}) : W.WR}:
  +A = {[El.Arg{q, Gh.tm(x)}] : List<&2, El.Arg>}
  Equal.sym(W.WR, S2.rwp(v, Gh.G.arg{q, x, xs}), W.WP(u, Gh.te(es), A),
    Equal.trans(W.WR, W.WP(v, Nil{}, Gh.rapp(Gh.xa(xs), A)), W.WP(v, Nil{}, W.app(Gh.rapp(Gh.xa(xs), Nil{}), A)), W.WP(u, Gh.te(es), A),
      Equal.cong(List<&2, El.Arg>, W.WR, z => W.WP(v, Nil{}, z), Gh.rapp(Gh.xa(xs), A), W.app(Gh.rapp(Gh.xa(xs), Nil{}), A), rapp.app(Gh.xa(xs), Nil{}, A)),
      Equal.trans(W.WR, W.WP(v, Nil{}, W.app(Gh.rapp(Gh.xa(xs), Nil{}), A)), W.cont(W.WP(v, Nil{}, Gh.rapp(Gh.xa(xs), Nil{})), A), W.WP(u, Gh.te(es), A), W.wp.app(v, Nil{}, Gh.rapp(Gh.xa(xs), Nil{}), A),
        Equal.cong(W.WR, W.WR, z => W.cont(z, A), W.WP(v, Nil{}, Gh.rapp(Gh.xa(xs), Nil{})), W.WR.waits{u, Gh.te(es)}, h))))

def cal.par(b: Bool, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +q: Bk.Quan, +x: Gh.G, +fs: List<&2, S.Fr>, +hx: {Bool.or(Cd.Quan.is_dead(q), Gh.full(x)) == True{} : Bool}, +hxw: Gh.wf(x, ds), +hf: S.FsOk(fs, ds), +k: List<&2, Word(8n)>, +v: Bk.Term, +xs: Gh.G, +u: Bk.Term, +es: Gh.G, +hw: Gh.wf(Gh.G.par{k, v, xs, u, es}, ds), +eb: {Cd.Bool.is_eq(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(u)) == b : Bool}) -> S.Res<ds, kf, S.Cf.cal{Gh.G.par{k, v, xs, u, es}, q, x, fs}>:
  match b:
    case True{}:
      (+hb, +ht, +hn, +hr, +hs) = hw
      +p = {Pd.Pn.args{[Pd.AI{False{}, q, x}]} : Pd.Pn}
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      Sk.kw.t(Pd.stP(Nv.Sigs.of(ds), u, es, True{}, p, kf2), El.Term.spine(Pd.ag(p), El.Term.subst(u, Gh.te(es), 0n)), 0n, ds, kf, S.Cf.cal{Gh.G.par{k, v, xs, u, es}, q, x, fs}, k, v, Gh.G.arg{q, x, xs}, fs, {==}, hf, hb, (hx, hxw, hr),
        G2.vl.full(Gh.G.par{k, v, xs, u, es}, ds, hw, {==}),
        L.call.run(Nv.Book.code(ds), Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(u), Pd.OU(Nv.Sigs.of(ds), u, es, True{}, L.arg0()), Gh.val(Nv.Sigs.of(ds), es), Gh.val(Nv.Sigs.of(ds), x), kf2, eb), {==}, {==}, {==},
        (%par.wp(v, xs, u, es, q, x, hn) : Kt.KW<ds, Nv.Sigs.of(ds), Nv.Book.code(ds), True{}, Pd.stP(Nv.Sigs.of(ds), u, es, True{}, p, kf2), El.Term.spine(Pd.ag(p), El.Term.subst(u, Gh.te(es), 0n)), 0n, _, kf2, S.fw(fs)>;
          Kb.kw(u, ds, Nv.Sigs.of(ds), Nv.Book.code(ds), True{}, kf2, S.fw(fs), 0n, es, p, hs, ((hx, hxw), {==}), {==}, mw.free(u, es, Pd.AI{False{}, q, x}, Nil{}, S.fw(fs), 0n, ht))
          : Kt.KW<ds, Nv.Sigs.of(ds), Nv.Book.code(ds), True{}, Pd.stP(Nv.Sigs.of(ds), u, es, True{}, p, kf2), El.Term.spine(Pd.ag(p), El.Term.subst(u, Gh.te(es), 0n)), 0n, S2.rwp(v, Gh.G.arg{q, x, xs}), kf2, S.fw(fs)>))
    case False{}:
      (+hb, +ht, +hn, +hr, +hs) = hw
      t.stuck(ds, kf, S.Cf.cal{Gh.G.par{k, v, xs, u, es}, q, x, fs}, k, v, Gh.G.arg{q, x, xs}, fs, hf, hb, (hx, hxw, hr), G2.vl.full(Gh.G.par{k, v, xs, u, es}, ds, hw, {==}),
        (0n, L.call.bad(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(u), Nv.Fun.code(Nv.Term.is_dead_fun(u), Nv.Out.code(Pd.OU(Nv.Sigs.of(ds), u, es, True{}, L.arg0()))), P.en1(P.pick(N.ms(Pd.OU(Nv.Sigs.of(ds), u, es, True{}, L.arg0())), Gh.val(Nv.Sigs.of(ds), es))), Gh.val(Nv.Sigs.of(ds), x), S.kfs(Nv.Sigs.of(ds), fs, kf), eb)), {==}, {==},
        Equal.trans(W.WR, S2.rwp(v, Gh.G.arg{q, x, xs}), W.WP(u, Gh.te(es), [El.Arg{q, Gh.tm(x)}]), W.WR.none{}, Equal.sym(W.WR, W.WP(u, Gh.te(es), [El.Arg{q, Gh.tm(x)}]), S2.rwp(v, Gh.G.arg{q, x, xs}), par.wp(v, xs, u, es, q, x, hn)),
          dead.no(u, True{}, ds, Gh.te(es), q, Gh.tm(x), ht, eb, Kt.vx.of(True{}, False{}, q, x, ds, (hx, hxw)))))

# Defs
# ----

def mark.go(b: Bool, -kd: List<&2, Cd.Def>, -k: List<&2, Word(8n)>, -r: Nat, -c: Cd.Code, -E: Cd.Val, -fs: List<&2, Cd.Frame>, h: {b == True{} : Bool}) -> K.KR(kd, Cd.Step.if(b, Cd.State{Cd.Code.mark{k, r, c}, E, fs}), Cd.Step.if(b, Cd.State{c, E, fs})):
  match b:
    case True{}:
      (1n, {==})
    case False{}:
      (0n, {==})

# the machine enters a def's function
def ref.go(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +q: Bk.Quan, +x: Gh.G, +fs: List<&2, Cd.Frame>, +h: {Cd.Bool.is_eq(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(v)) == True{} : Bool}) ->
  K.KR1(Nv.Book.code(ds), Cd.Step.app(Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), Gh.val(Nv.Sigs.of(ds), x), fs), Pd.stP(Nv.Sigs.of(ds), v, Gh.G.nil{}, True{}, Pd.Pn.args{[Pd.AI{False{}, q, x}]}, fs)):
  +o = Pd.OU(Nv.Sigs.of(ds), v, Gh.G.nil{}, True{}, L.arg0())
  +d = Nv.Term.is_dead_fun(v)
  +c = Nv.Fun.code(d, Nv.Out.code(o))
  K.kr.trans2(Nv.Book.code(ds), Cd.Step.app(Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), Gh.val(Nv.Sigs.of(ds), x), fs), Cd.Step.app(Cd.Quan.is_dead(q), L.clov(d, o, Cd.Val.nil{}), Gh.val(Nv.Sigs.of(ds), x), fs), Pd.stP(Nv.Sigs.of(ds), v, Gh.G.nil{}, True{}, Pd.Pn.args{[Pd.AI{False{}, q, x}]}, fs),
    (%Equal.sym(Cd.Val, P.pick(N.ms(o), Cd.Val.nil{}), Cd.Val.nil{}, Mk.le.pick(N.ms(o), Mk.ms.le(v, Nv.Sigs.of(ds), Nil{}, True{}, None{}, L.arg0()))) :
        K.KR(Nv.Book.code(ds), Cd.Step.app(Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), Gh.val(Nv.Sigs.of(ds), x), fs), Cd.Step.app(Cd.Quan.is_dead(q), Cd.Val.fun{d, c, P.en1(_)}, Gh.val(Nv.Sigs.of(ds), x), fs));
      mark.go(Cd.Bool.is_eq(Cd.Quan.is_dead(q), d), Nv.Book.code(ds), k, Gh.rest.of(Nv.Sig.of(True{}, Nv.Term.arity(v))), c, Cd.Val.snoc(P.en1(Cd.Val.nil{}), Gh.val(Nv.Sigs.of(ds), x)), fs, h)
      : K.KR(Nv.Book.code(ds), Cd.Step.app(Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), Gh.val(Nv.Sigs.of(ds), x), fs), Cd.Step.app(Cd.Quan.is_dead(q), L.clov(d, o, Cd.Val.nil{}), Gh.val(Nv.Sigs.of(ds), x), fs))),
    L.call.run(Nv.Book.code(ds), Cd.Quan.is_dead(q), d, o, Cd.Val.nil{}, Gh.val(Nv.Sigs.of(ds), x), fs, h))

def cal.ref(b: Bool, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +q: Bk.Quan, +x: Gh.G, +fs: List<&2, S.Fr>, +hx: {Bool.or(Cd.Quan.is_dead(q), Gh.full(x)) == True{} : Bool}, +hxw: Gh.wf(x, ds), +hf: S.FsOk(fs, ds), +k: List<&2, Word(8n)>, +v: Bk.Term, +hd: S.DefOk(ds, k, v), +eb: {Cd.Bool.is_eq(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(v)) == b : Bool}) -> S.Res<ds, kf, S.Cf.cal{Gh.G.ref{k, v}, q, x, fs}>:
  match b:
    case True{}:
      (+hb, +ht) = hd
      +p = {Pd.Pn.args{[Pd.AI{False{}, q, x}]} : Pd.Pn}
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      Sk.kw.t(Pd.stP(Nv.Sigs.of(ds), v, Gh.G.nil{}, True{}, p, kf2), El.Term.spine(Pd.ag(p), El.Term.subst(v, Nil{}, 0n)), 0n, ds, kf, S.Cf.cal{Gh.G.ref{k, v}, q, x, fs}, k, v, Gh.G.arg{q, x, Gh.G.nil{}}, fs, {==}, hf, hb, (hx, hxw, {==}),
        S3.ref.vl(k, v, ds, hd), ref.go(ds, k, v, q, x, kf2, eb), {==}, {==}, {==},
        Kb.kw(v, ds, Nv.Sigs.of(ds), Nv.Book.code(ds), True{}, kf2, S.fw(fs), 0n, Gh.G.nil{}, p, {==}, ((hx, hxw), {==}), {==}, mw.free(v, Gh.G.nil{}, Pd.AI{False{}, q, x}, Nil{}, S.fw(fs), 0n, ht)))
    case False{}:
      (+hb, +ht) = hd
      t.stuck(ds, kf, S.Cf.cal{Gh.G.ref{k, v}, q, x, fs}, k, v, Gh.G.arg{q, x, Gh.G.nil{}}, fs, hf, hb, (hx, hxw, {==}), S3.ref.vl(k, v, ds, hd),
        (0n, L.call.bad(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(v), Gh.dcode(Nv.Sigs.of(ds), k, v), P.en1(Cd.Val.nil{}), Gh.val(Nv.Sigs.of(ds), x), S.kfs(Nv.Sigs.of(ds), fs, kf), eb)), {==}, {==},
        dead.no(v, True{}, ds, Nil{}, q, Gh.tm(x), ht, eb, Kt.vx.of(True{}, False{}, q, x, ds, (hx, hxw))))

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
  k0: {Cd.Step.app(Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), x), S.kfs(Nv.Sigs.of(ds), fs, kf)) == Cd.Step.stuck{} : Cd.Step}) -> S.Res<ds, kf, S.Cf.cal{g, q, x, fs}>:
  +t = {Bk.Term.App{q, Gh.tm(g), Gh.tm(x)} : Bk.Term}
  S.Res.stuck{(0n, k0), S3.st.lift(ds, fs, hf, t, S3.no.stk(ds, t, S2.app.no(ds, q, Gh.tm(g), Gh.tm(x), G2.vl.full(g, ds, hw, hg), G2.lv.or(q, Gh.full(x), ds, Gh.tm(x), hx, Kt.vl.imp(x, ds, hxw)), er, hn)))}

def cal.opq(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +q: Bk.Quan, +x: Gh.G, +fs: List<&2, S.Fr>, +hx: {Bool.or(Cd.Quan.is_dead(q), Gh.full(x)) == True{} : Bool}, +hxw: Gh.wf(x, ds), +hf: S.FsOk(fs, ds), +t: Bk.Term, +hw: {Gh.is_ty(t) == True{} : Bool}, w: K.P2({El.Eval.redex(ds, q, t, Gh.tm(x)) == None{} : Maybe<Bk.Term>}, {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, t, Gh.tm(x)})) == False{} : Bool})) -> S.Res<ds, kf, S.Cf.cal{Gh.G.opq{t}, q, x, fs}>:
  (er, hn) = w
  cal.no(ds, kf, q, x, fs, hx, hxw, hf, Gh.G.opq{t}, {==}, hw, er, hn, {==})

# a call of a value
def cal(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +q: Bk.Quan, +x: Gh.G, +fs: List<&2, S.Fr>, +hx: {Bool.or(Cd.Quan.is_dead(q), Gh.full(x)) == True{} : Bool}, +hxw: Gh.wf(x, ds), +hf: S.FsOk(fs, ds), f: Gh.G, +hg: {Gh.full(f) == True{} : Bool}, +hw: Gh.wf(f, ds)) -> S.Res<ds, kf, S.Cf.cal{f, q, x, fs}>:
  match f:
    case Gh.G.fun{+u, +es}:
      (+ht, +hs) = hw
      cal.fun(Cd.Bool.is_eq(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(u)), ds, kf, q, x, fs, hx, hxw, hf, u, es, ht, hs, {==})
    case Gh.G.par{+k, +v, +xs, +u, +es}:
      cal.par(Cd.Bool.is_eq(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(u)), ds, kf, q, x, fs, hx, hxw, hf, k, v, xs, u, es, hw, {==})
    case Gh.G.ref{+k, +v}:
      cal.ref(Cd.Bool.is_eq(Cd.Quan.is_dead(q), Nv.Term.is_dead_fun(v)), ds, kf, q, x, fs, hx, hxw, hf, k, v, hw, {==})
    case Gh.G.opq{+t}:
      cal.opq(ds, kf, q, x, fs, hx, hxw, hf, t, hw, ty.redex(t, ds, q, Gh.tm(x), hw))
    case Gh.G.bad{+i}:
      K.ff(S.Res<ds, kf, S.Cf.cal{Gh.G.bad{i}, q, x, fs}>, hg)
    case Gh.G.thk{+u, +es}:
      K.ff(S.Res<ds, kf, S.Cf.cal{Gh.G.thk{u, es}, q, x, fs}>, hg)
    case Gh.G.lab{+k}:
      cal.no(ds, kf, q, x, fs, hx, hxw, hf, Gh.G.lab{k}, hg, hw, {==}, {==}, {==})
    case Gh.G.rfl{}:
      cal.no(ds, kf, q, x, fs, hx, hxw, hf, Gh.G.rfl{}, hg, hw, {==}, {==}, {==})
    case Gh.G.tup{+r, +a, +b}:
      cal.no(ds, kf, q, x, fs, hx, hxw, hf, Gh.G.tup{r, a, b}, hg, hw, {==}, {==}, {==})
    case Gh.G.nil{}:
      cal.no(ds, kf, q, x, fs, hx, hxw, hf, Gh.G.nil{}, hg, hw, Ev.efq.rn(Gh.tm(x), ds, q), {==}, {==})
    case Gh.G.con{+t, +a, +b}:
      cal.no(ds, kf, q, x, fs, hx, hxw, hf, Gh.G.con{t, a, b}, hg, hw, Ev.efq.rn(Gh.tm(x), ds, q), {==}, {==})
    case Gh.G.arg{+r, +a, +b}:
      cal.no(ds, kf, q, x, fs, hx, hxw, hf, Gh.G.arg{r, a, b}, hg, hw, Ev.efq.rn(Gh.tm(x), ds, q), {==}, {==})
