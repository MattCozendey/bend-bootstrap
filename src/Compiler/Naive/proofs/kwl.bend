# Naive: the walk of a case tree by the machine: Lam and Prj
# ==========================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./pick.bend as P
import ./nodes.bend as N
import ./nodes4.bend as L
import ./ghost.bend as Gh
import ./walk.bend as W
import ./evn.bend as Ev
import ./pend.bend as Pd
import ./kwt.bend as Kt

# Lam: the machine
# ----------------

def mv.lam(+sg: Nm.Trie<Nv.Sig>, +q0: Bk.Quan, +b: Bk.Term, +es: Gh.G, +tree: Bool, +t: Bool, +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>, +kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>,
  hd: {Cd.Quan.is_dead(q0) == Cd.Quan.is_dead(q) : Bool}, hq: {N.fits(q0, Gh.val(sg, x)) == True{} : Bool}) ->
  K.KR(kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, tree, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, kf),
    Pd.stP(sg, b, Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.arg{t}, Pd.sdx(xs)}), x, es}, tree, Pd.Pn.args{xs}, kf)):
  +rest = Pd.sdx(xs)
  +o = Pd.OU(sg, b, Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.arg{t}, rest}), x, es}, tree, rest)
  +vs = Gh.val(sg, es)
  +v = Gh.val(sg, x)
  +r = Pd.plx(sg, xs)
  +o1 = Nv.Lam.out(Con{Nv.Pend.arg{t}, rest}, q0, o)
  +t2 = N.St(Nv.Out.code(o), P.env2(rest, P.pick(N.ms(o), Cd.Val.con{v, vs}), r), kf)
  %hd : K.KR(kd, N.St(Nv.Out.code(o1), N.en2(P.pick(N.ms(o1), vs), N.ar(_, v, r)), kf), t2)
  K.kr.of1(kd, N.St(Nv.Out.code(o1), N.en2(P.pick(N.ms(o1), vs), N.ar(Cd.Quan.is_dead(q0), v, r)), kf), t2, N.lam.arg(q0, t, rest, o, kd, v, r, vs, kf, hq))

def mv.lam.data(+sg: Nm.Trie<Nv.Sig>, +q0: Bk.Quan, +b: Bk.Term, +es: Gh.G, +tree: Bool, +t: Bool, +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>, +kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>,
  hd: {Cd.Quan.is_dead(q0) == Cd.Quan.is_dead(q) : Bool}, hq: {N.fits(q0, Gh.val(sg, x)) == False{} : Bool}) ->
  K.KR(kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, tree, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, kf), Cd.Step.stuck{}):
  +rest = Pd.sdx(xs)
  +o = Pd.OU(sg, b, Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.arg{t}, rest}), x, es}, tree, rest)
  +vs = Gh.val(sg, es)
  +v = Gh.val(sg, x)
  +r = Pd.plx(sg, xs)
  +o1 = Nv.Lam.out(Con{Nv.Pend.arg{t}, rest}, q0, o)
  %hd : K.KR(kd, N.St(Nv.Out.code(o1), N.en2(P.pick(N.ms(o1), vs), N.ar(_, v, r)), kf), Cd.Step.stuck{})
  K.kr.of1(kd, N.St(Nv.Out.code(o1), N.en2(P.pick(N.ms(o1), vs), N.ar(Cd.Quan.is_dead(q0), v, r)), kf), Cd.Step.stuck{}, N.lam.arg.data(q0, t, rest, o, kd, v, r, vs, kf, hq))

# Lam: one argument
# -----------------

def k.lam.arg(bl: Bool, bf: Bool, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +q0: Bk.Quan, +b: Bk.Term, +t: Bool, +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>,
  +hs: Gh.wf(es, ds), +hx: Pd.IOk(tree, t, q, x, ds), hr: Pd.XOk(xs, tree, ds),
  +el: {Cd.Bool.is_eq(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(q)) == bl : Bool}, +ef: {N.fits(q0, Gh.val(sg, x)) == bf : Bool}, eg: {N.fits(q0, Gh.val(sg, x)) == El.Quan.fits(q0, Gh.tm(x)) : Bool}, f: Kt.IH(b, ds, sg, kd, tree, kf, F)) ->
  Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Lam{q0, b}, es, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, w):
  match bl bf:
    case False{} _:
      +rest = Pd.sdx(xs)
      +o = Pd.OU(sg, b, Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.arg{t}, rest}), x, es}, tree, rest)
      Kt.KW.none{K.kr.of1(kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, tree, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, kf), Cd.Step.stuck{}, N.lam.arg.stuck(q0, Cd.Quan.is_dead(q), t, rest, o, kd, Gh.val(sg, x), Pd.plx(sg, xs), Gh.val(sg, es), kf,
          Equal.trans(Bool, Cd.Bool.is_eq(Cd.Quan.is_dead(q), Cd.Quan.is_dead(q0)), Cd.Bool.is_eq(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(q)), False{}, Kt.eq.sym(Cd.Quan.is_dead(q), Cd.Quan.is_dead(q0)), el))),
        Ev.lam.no(tree, ds, q0, b, Gh.te(es), q, Gh.tm(x), Pd.agx(xs), Kt.binds.d(q0, q, Gh.tm(x), el), Kt.vx.of(tree, t, q, x, ds, hx))}
    case True{} False{}:
      Kt.KW.none{mv.lam.data(sg, q0, b, es, tree, t, q, x, xs, kd, kf, L.bool.eq.t(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(q), el), ef),
        Ev.lam.no(tree, ds, q0, b, Gh.te(es), q, Gh.tm(x), Pd.agx(xs),
          Kt.binds.f(q0, q, Gh.tm(x), Equal.trans(Bool, El.Quan.fits(q0, Gh.tm(x)), N.fits(q0, Gh.val(sg, x)), False{}, Equal.sym(Bool, N.fits(q0, Gh.val(sg, x)), El.Quan.fits(q0, Gh.tm(x)), eg), ef)),
          Kt.vx.of(tree, t, q, x, ds, hx))}
    case True{} True{}:
      (+hv, +hw) = hx
      +es2 = {Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.arg{t}, Pd.sdx(xs)}), x, es} : Gh.G}
      +hd = L.bool.eq.t(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(q), el)
      Kt.kw.map(sg, kf, tree, ds, kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, tree, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, kf), El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}), El.Term.subst(Bk.Term.Lam{q0, b}, Gh.te(es), 0n)), w, W.WP(Bk.Term.Lam{q0, b}, Gh.te(es), Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}})), Pd.stP(sg, b, es2, tree, Pd.Pn.args{xs}, kf), El.Term.spine(Pd.ag(Pd.Pn.args{xs}), El.Term.subst(b, Gh.te(es2), 0n)), Kt.uwP(b, es2, Pd.Pn.args{xs}, F), W.WP(b, Gh.te(es2), Pd.ag(Pd.Pn.args{xs})), F,
        mv.lam(sg, q0, b, es, tree, t, q, x, xs, kd, kf, hd, ef),
        Kt.lk.es(tree, ds, El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}), El.Term.subst(Bk.Term.Lam{q0, b}, Gh.te(es), 0n)), w, W.WP(Bk.Term.Lam{q0, b}, Gh.te(es), Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}})), El.Term.spine(Pd.ag(Pd.Pn.args{xs}), El.Term.subst(b, Gh.te(es2), 0n)), Kt.uwP(b, es2, Pd.Pn.args{xs}, F), W.WP(b, Gh.te(es2), Pd.ag(Pd.Pn.args{xs})), Ev.lam.ok(tree, ds, q0, b, Gh.te(es), q, Gh.tm(x), Pd.agx(xs), Kt.binds.t(q0, q, Gh.tm(x), el, Equal.trans(Bool, El.Quan.fits(q0, Gh.tm(x)), N.fits(q0, Gh.val(sg, x)), True{}, Equal.sym(Bool, N.fits(q0, Gh.val(sg, x)), El.Quan.fits(q0, Gh.tm(x)), eg), ef)), Kt.vx.of(tree, t, q, x, ds, (hv, hw)))),
        f(es2, Pd.Pn.args{xs}, (Kt.con.ok(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(q), t, tree, Gh.full(x), hd, hv, Pd.sdx(xs)), hw, hs), hr, {==}))

# Lam: a pair
# -----------

def mv.lam2(+sg: Nm.Trie<Nv.Sig>, +q0: Bk.Quan, +b: Bk.Term, +es: Gh.G, +tree: Bool, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +c: Gh.G, +xs: List<&2, Pd.AI>, +kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>,
  hq: {Cd.Quan.is_dead(q) == False{} : Bool}, hd: {Cd.Bool.is_eq(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(r)) == True{} : Bool}, hf: {N.fits(q0, Gh.val(sg, a)) == True{} : Bool}) ->
  K.KR(kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, tree, Pd.Pn.two{t, q, r, a, c, xs}, kf), Pd.stP(sg, b, Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.two{t}, Pd.sdx(xs)}), a, es}, tree, Pd.Pn.args{Con{Pd.AI{t, q, c}, xs}}, kf)):
  +rest = Pd.sdx(xs)
  +o = Pd.OU(sg, b, Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.two{t}, rest}), a, es}, tree, Con{Nv.Pend.arg{t}, rest})
  +vs = Gh.val(sg, es)
  +e2 = P.pick(N.ms(o), Cd.Val.con{Gh.val(sg, a), vs})
  %Equal.sym(Bool, Cd.Quan.is_dead(q), False{}, hq) : K.KR(kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, tree, Pd.Pn.two{t, q, r, a, c, xs}, kf), N.St(Nv.Out.code(o), N.en2(e2, N.ar(_, Gh.val(sg, c), Pd.plx(sg, xs))), kf))
  K.kr.of1(kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, tree, Pd.Pn.two{t, q, r, a, c, xs}, kf), N.St(Nv.Out.code(o), N.en2(e2, N.ar(False{}, Gh.val(sg, c), Pd.plx(sg, xs))), kf),
    N.lam.two(q0, r, t, rest, o, kd, Gh.val(sg, a), Gh.val(sg, c), Pd.plx(sg, xs), vs, kf, hd, hf))

def k.lam.two(bl: Bool, bf: Bool, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +q0: Bk.Quan, +b: Bk.Term, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +c: Gh.G, +xs: List<&2, Pd.AI>,
  +hs: Gh.wf(es, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hx: Pd.IOk(tree, t, El.Quan.fld(r, q), a, ds), hr: Pd.XOk(Con{Pd.AI{t, q, c}, xs}, tree, ds),
  +el: {Cd.Bool.is_eq(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(r)) == bl : Bool}, +ef: {N.fits(q0, Gh.val(sg, a)) == bf : Bool}, eg: {N.fits(q0, Gh.val(sg, a)) == El.Quan.fits(q0, Gh.tm(a)) : Bool}, f: Kt.IH(b, ds, sg, kd, tree, kf, F)) ->
  Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Lam{q0, b}, es, Pd.Pn.two{t, q, r, a, c, xs}, w):
  match bl bf:
    case False{} _:
      +rest = Pd.sdx(xs)
      +o = Pd.OU(sg, b, Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.two{t}, rest}), a, es}, tree, Con{Nv.Pend.arg{t}, rest})
      Kt.KW.none{K.kr.of1(kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, tree, Pd.Pn.two{t, q, r, a, c, xs}, kf), Cd.Step.stuck{}, N.lam.two.stuck(q0, r, t, rest, o, kd, Gh.val(sg, a), Gh.val(sg, c), Pd.plx(sg, xs), Gh.val(sg, es), kf, el)),
        Ev.lam.no(tree, ds, q0, b, Gh.te(es), El.Quan.fld(r, q), Gh.tm(a), Pd.agx(Con{Pd.AI{t, q, c}, xs}),
          Kt.binds.d(q0, El.Quan.fld(r, q), Gh.tm(a), (%Pd.dead.fld(r, q, hq) : {Cd.Bool.is_eq(Cd.Quan.is_dead(q0), _) == False{} : Bool}; el : {Cd.Bool.is_eq(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(El.Quan.fld(r, q))) == False{} : Bool})),
          Kt.vx.of(tree, t, El.Quan.fld(r, q), a, ds, hx))}
    case True{} False{}:
      +rest = Pd.sdx(xs)
      +o = Pd.OU(sg, b, Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.two{t}, rest}), a, es}, tree, Con{Nv.Pend.arg{t}, rest})
      Kt.KW.none{K.kr.of1(kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, tree, Pd.Pn.two{t, q, r, a, c, xs}, kf), Cd.Step.stuck{}, N.lam.two.data(q0, r, t, rest, o, kd, Gh.val(sg, a), Gh.val(sg, c), Pd.plx(sg, xs), Gh.val(sg, es), kf, el, ef)),
        Ev.lam.no(tree, ds, q0, b, Gh.te(es), El.Quan.fld(r, q), Gh.tm(a), Pd.agx(Con{Pd.AI{t, q, c}, xs}),
          Kt.binds.f(q0, El.Quan.fld(r, q), Gh.tm(a), Equal.trans(Bool, El.Quan.fits(q0, Gh.tm(a)), N.fits(q0, Gh.val(sg, a)), False{}, Equal.sym(Bool, N.fits(q0, Gh.val(sg, a)), El.Quan.fits(q0, Gh.tm(a)), eg), ef)),
          Kt.vx.of(tree, t, El.Quan.fld(r, q), a, ds, hx))}
    case True{} True{}:
      (+hv, +hw) = hx
      +es2 = {Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.two{t}, Pd.sdx(xs)}), a, es} : Gh.G}
      Kt.kw.map(sg, kf, tree, ds, kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, tree, Pd.Pn.two{t, q, r, a, c, xs}, kf), El.Term.spine(Pd.ag(Pd.Pn.two{t, q, r, a, c, xs}), El.Term.subst(Bk.Term.Lam{q0, b}, Gh.te(es), 0n)), w, W.WP(Bk.Term.Lam{q0, b}, Gh.te(es), Pd.ag(Pd.Pn.two{t, q, r, a, c, xs})), Pd.stP(sg, b, es2, tree, Pd.Pn.args{Con{Pd.AI{t, q, c}, xs}}, kf), El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, c}, xs}}), El.Term.subst(b, Gh.te(es2), 0n)), Kt.uwP(b, es2, Pd.Pn.args{Con{Pd.AI{t, q, c}, xs}}, F), W.WP(b, Gh.te(es2), Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, c}, xs}})), F,
        mv.lam2(sg, q0, b, es, tree, t, q, r, a, c, xs, kd, kf, hq, el, ef),
        Kt.lk.es(tree, ds, El.Term.spine(Pd.ag(Pd.Pn.two{t, q, r, a, c, xs}), El.Term.subst(Bk.Term.Lam{q0, b}, Gh.te(es), 0n)), w, W.WP(Bk.Term.Lam{q0, b}, Gh.te(es), Pd.ag(Pd.Pn.two{t, q, r, a, c, xs})), El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, c}, xs}}), El.Term.subst(b, Gh.te(es2), 0n)), Kt.uwP(b, es2, Pd.Pn.args{Con{Pd.AI{t, q, c}, xs}}, F), W.WP(b, Gh.te(es2), Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, c}, xs}})), Ev.lam.ok(tree, ds, q0, b, Gh.te(es), El.Quan.fld(r, q), Gh.tm(a), Pd.agx(Con{Pd.AI{t, q, c}, xs}), Kt.binds.t(q0, El.Quan.fld(r, q), Gh.tm(a), (%Pd.dead.fld(r, q, hq) : {Cd.Bool.is_eq(Cd.Quan.is_dead(q0), _) == True{} : Bool}; el : {Cd.Bool.is_eq(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(El.Quan.fld(r, q))) == True{} : Bool}), Equal.trans(Bool, El.Quan.fits(q0, Gh.tm(a)), N.fits(q0, Gh.val(sg, a)), True{}, Equal.sym(Bool, N.fits(q0, Gh.val(sg, a)), El.Quan.fits(q0, Gh.tm(a)), eg), ef)), Kt.vx.of(tree, t, El.Quan.fld(r, q), a, ds, (hv, hw)))),
        f(es2, Pd.Pn.args{Con{Pd.AI{t, q, c}, xs}}, (Kt.con.ok2(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(El.Quan.fld(r, q)), t, tree, Gh.full(a), Equal.trans(Bool, Cd.Quan.is_dead(q0), Cd.Quan.is_dead(r), Cd.Quan.is_dead(El.Quan.fld(r, q)), L.bool.eq.t(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(r), el), Pd.dead.fld(r, q, hq)), hv, Pd.sdx(xs)), hw, hs), hr, {==}))

