# Naive: the walk of a case Nv.Me.tree(me) by the machine: Lam and Prj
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

def mv.lam(+sg: Nm.Trie<Nv.Sig>, +q0: Bk.Quan, +b: Bk.Term, +es: Gh.G, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +t: Bool, +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>, +kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>,
  hd: {Cd.Quan.is_dead(q0) == Cd.Quan.is_dead(q) : Bool}, hq: {N.fits(q0, Gh.val(sg, x)) == True{} : Bool}) ->
  K.KR(kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, me, Z, Y, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, kf),
    Pd.stP(sg, b, Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.arg{t}, Pd.sdx(xs)}), x, es}, me, Z, Y, Pd.Pn.args{xs}, kf)):
  +rest = Pd.sdx(xs)
  +o = Pd.OU(sg, b, Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.arg{t}, rest}), x, es}, me, rest)
  +vs = Gh.val(sg, es)
  +v = Gh.val(sg, x)
  +r = Pd.plx(sg, Pd.cat(xs, Y))
  +o1 = Nv.Lam.out(me, Con{Nv.Pend.arg{t}, rest}, q0, o)
  +t2 = N.St(Nv.Out.code(o), P.env2(rest, me, Z, P.pick(N.ms(o), Cd.Val.con{v, vs}), r), kf)
  %hd : K.KR(kd, N.St(Nv.Out.code(o1), N.en2(Z, P.pick(N.ms(o1), vs), N.ar(_, v, r)), kf), t2)
  K.kr.of1(kd, N.St(Nv.Out.code(o1), N.en2(Z, P.pick(N.ms(o1), vs), N.ar(Cd.Quan.is_dead(q0), v, r)), kf), t2, N.lam.arg(me, Z, q0, t, rest, o, kd, v, r, vs, kf, hq))

def mv.lam.data(+sg: Nm.Trie<Nv.Sig>, +q0: Bk.Quan, +b: Bk.Term, +es: Gh.G, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +t: Bool, +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>, +kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>,
  hd: {Cd.Quan.is_dead(q0) == Cd.Quan.is_dead(q) : Bool}, hq: {N.fits(q0, Gh.val(sg, x)) == False{} : Bool}) ->
  K.KR(kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, me, Z, Y, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, kf), Cd.Step.stuck{}):
  +rest = Pd.sdx(xs)
  +o = Pd.OU(sg, b, Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.arg{t}, rest}), x, es}, me, rest)
  +vs = Gh.val(sg, es)
  +v = Gh.val(sg, x)
  +r = Pd.plx(sg, Pd.cat(xs, Y))
  +o1 = Nv.Lam.out(me, Con{Nv.Pend.arg{t}, rest}, q0, o)
  %hd : K.KR(kd, N.St(Nv.Out.code(o1), N.en2(Z, P.pick(N.ms(o1), vs), N.ar(_, v, r)), kf), Cd.Step.stuck{})
  K.kr.of1(kd, N.St(Nv.Out.code(o1), N.en2(Z, P.pick(N.ms(o1), vs), N.ar(Cd.Quan.is_dead(q0), v, r)), kf), Cd.Step.stuck{}, N.lam.arg.data(me, Z, q0, t, rest, o, kd, v, r, vs, kf, hq))

# Lam: one argument
# -----------------

def k.lam.arg(bl: Bool, bf: Bool, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +q0: Bk.Quan, +b: Bk.Term, +t: Bool, +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>,
  +hs: Gh.wf(es, ds), +hx: Pd.IOk(Nv.Me.tree(me), t, q, x, ds), hr: Pd.XOk(Pd.cat(xs, Y), Nv.Me.tree(me), ds),
  +el: {Cd.Bool.is_eq(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(q)) == bl : Bool}, +ef: {N.fits(q0, Gh.val(sg, x)) == bf : Bool}, +eg: {N.fits(q0, Gh.val(sg, x)) == El.Quan.fits(q0, Gh.tm(x)) : Bool}, +hl: Kt.HL(Y, me, Bk.Term.Lam{q0, b}, es, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}), f: Kt.IH(b, ds, sg, kd, me, Z, kf, F)) ->
  Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Lam{q0, b}, es, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, w):
  match bl bf:
    case False{} _:
      +rest = Pd.sdx(xs)
      +o = Pd.OU(sg, b, Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.arg{t}, rest}), x, es}, me, rest)
      Kt.KW.none{K.kr.of1(kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, me, Z, Y, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, kf), Cd.Step.stuck{}, N.lam.arg.stuck(me, Z, q0, Cd.Quan.is_dead(q), t, rest, o, kd, Gh.val(sg, x), Pd.plx(sg, Pd.cat(xs, Y)), Gh.val(sg, es), kf, Equal.trans(Bool, Cd.Bool.is_eq(Cd.Quan.is_dead(q), Cd.Quan.is_dead(q0)), Cd.Bool.is_eq(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(q)), False{}, Kt.eq.sym(Cd.Quan.is_dead(q), Cd.Quan.is_dead(q0)), el))),
        Ev.lam.no(Nv.Me.tree(me), ds, q0, b, Gh.te(es), q, Gh.tm(x), Pd.agx(Pd.cat(xs, Y)), Kt.binds.d(q0, q, Gh.tm(x), el), Kt.vx.of(Nv.Me.tree(me), t, q, x, ds, hx))}
    case True{} False{}:
      Kt.KW.none{mv.lam.data(sg, q0, b, es, me, Z, Y, t, q, x, xs, kd, kf, L.bool.eq.t(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(q), el), ef),
        Ev.lam.no(Nv.Me.tree(me), ds, q0, b, Gh.te(es), q, Gh.tm(x), Pd.agx(Pd.cat(xs, Y)),
          Kt.binds.f(q0, q, Gh.tm(x), Equal.trans(Bool, El.Quan.fits(q0, Gh.tm(x)), N.fits(q0, Gh.val(sg, x)), False{}, Equal.sym(Bool, N.fits(q0, Gh.val(sg, x)), El.Quan.fits(q0, Gh.tm(x)), eg), ef)),
          Kt.vx.of(Nv.Me.tree(me), t, q, x, ds, hx))}
    case True{} True{}:
      (+hv, +hw) = hx
      +es2 = {Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.arg{t}, Pd.sdx(xs)}), x, es} : Gh.G}
      +hd = L.bool.eq.t(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(q), el)
      Kt.kw.go(me, Z, Y, sg, kf, ds, kd, F, w, Bk.Term.Lam{q0, b}, es, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, b, es2, Pd.Pn.args{xs},
        mv.lam(sg, q0, b, es, me, Z, Y, t, q, x, xs, kd, kf, hd, ef),
        Ev.lam.ok(Nv.Me.tree(me), ds, q0, b, Gh.te(es), q, Gh.tm(x), Pd.agx(Pd.cat(xs, Y)), Kt.binds.t(q0, q, Gh.tm(x), el, Equal.trans(Bool, El.Quan.fits(q0, Gh.tm(x)), N.fits(q0, Gh.val(sg, x)), True{}, Equal.sym(Bool, N.fits(q0, Gh.val(sg, x)), El.Quan.fits(q0, Gh.tm(x)), eg), ef)), Kt.vx.of(Nv.Me.tree(me), t, q, x, ds, (hv, hw))),
        f(Y, es2, Pd.Pn.args{xs}, (Kt.con.ok(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(q), t, Nv.Me.tree(me), Gh.full(x), hd, hv, Pd.sdx(xs)), hw, hs), hr, {==}, Kt.hl.map(Y, me, Bk.Term.Lam{q0, b}, es, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, b, es2, Pd.Pn.args{xs}, Y2 => Ev.lam.ok(True{}, ds, q0, b, Gh.te(es), q, Gh.tm(x), Pd.agx(Pd.cat(xs, Y2)), Kt.binds.t(q0, q, Gh.tm(x), el, Equal.trans(Bool, El.Quan.fits(q0, Gh.tm(x)), N.fits(q0, Gh.val(sg, x)), True{}, Equal.sym(Bool, N.fits(q0, Gh.val(sg, x)), El.Quan.fits(q0, Gh.tm(x)), eg), ef)), {==}), hl)))

# Lam: a pair
# -----------

def mv.lam2(+sg: Nm.Trie<Nv.Sig>, +q0: Bk.Quan, +b: Bk.Term, +es: Gh.G, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +c: Gh.G, +xs: List<&2, Pd.AI>, +kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>,
  hq: {Cd.Quan.is_dead(q) == False{} : Bool}, hd: {Cd.Bool.is_eq(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(r)) == True{} : Bool}, hf: {N.fits(q0, Gh.val(sg, a)) == True{} : Bool}) ->
  K.KR(kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, me, Z, Y, Pd.Pn.two{t, q, r, a, c, xs}, kf), Pd.stP(sg, b, Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.two{t}, Pd.sdx(xs)}), a, es}, me, Z, Y, Pd.Pn.args{Con{Pd.AI{t, q, c}, xs}}, kf)):
  +rest = Pd.sdx(xs)
  +o = Pd.OU(sg, b, Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.two{t}, rest}), a, es}, me, Con{Nv.Pend.arg{t}, rest})
  +vs = Gh.val(sg, es)
  +e2 = P.pick(N.ms(o), Cd.Val.con{Gh.val(sg, a), vs})
  %Equal.sym(Bool, Cd.Quan.is_dead(q), False{}, hq) : K.KR(kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, me, Z, Y, Pd.Pn.two{t, q, r, a, c, xs}, kf), N.St(Nv.Out.code(o), N.en2(Z, e2, N.ar(_, Gh.val(sg, c), Pd.plx(sg, Pd.cat(xs, Y)))), kf))
  K.kr.of1(kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, me, Z, Y, Pd.Pn.two{t, q, r, a, c, xs}, kf), N.St(Nv.Out.code(o), N.en2(Z, e2, N.ar(False{}, Gh.val(sg, c), Pd.plx(sg, Pd.cat(xs, Y)))), kf),
    N.lam.two(me, Z, q0, r, t, rest, o, kd, Gh.val(sg, a), Gh.val(sg, c), Pd.plx(sg, Pd.cat(xs, Y)), vs, kf, hd, hf))

def k.lam.two(bl: Bool, bf: Bool, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +q0: Bk.Quan, +b: Bk.Term, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +c: Gh.G, +xs: List<&2, Pd.AI>,
  +hs: Gh.wf(es, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hx: Pd.IOk(Nv.Me.tree(me), t, El.Quan.fld(r, q), a, ds), hr: Pd.XOk(Pd.cat(Con{Pd.AI{t, q, c}, xs}, Y), Nv.Me.tree(me), ds),
  +el: {Cd.Bool.is_eq(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(r)) == bl : Bool}, +ef: {N.fits(q0, Gh.val(sg, a)) == bf : Bool}, +eg: {N.fits(q0, Gh.val(sg, a)) == El.Quan.fits(q0, Gh.tm(a)) : Bool}, +hl: Kt.HL(Y, me, Bk.Term.Lam{q0, b}, es, Pd.Pn.two{t, q, r, a, c, xs}), f: Kt.IH(b, ds, sg, kd, me, Z, kf, F)) ->
  Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Lam{q0, b}, es, Pd.Pn.two{t, q, r, a, c, xs}, w):
  match bl bf:
    case False{} _:
      +rest = Pd.sdx(xs)
      +o = Pd.OU(sg, b, Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.two{t}, rest}), a, es}, me, Con{Nv.Pend.arg{t}, rest})
      Kt.KW.none{K.kr.of1(kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, me, Z, Y, Pd.Pn.two{t, q, r, a, c, xs}, kf), Cd.Step.stuck{}, N.lam.two.stuck(me, Z, q0, r, t, rest, o, kd, Gh.val(sg, a), Gh.val(sg, c), Pd.plx(sg, Pd.cat(xs, Y)), Gh.val(sg, es), kf, el)),
        Ev.lam.no(Nv.Me.tree(me), ds, q0, b, Gh.te(es), El.Quan.fld(r, q), Gh.tm(a), Pd.agx(Pd.cat(Con{Pd.AI{t, q, c}, xs}, Y)),
          Kt.binds.d(q0, El.Quan.fld(r, q), Gh.tm(a), (%Pd.dead.fld(r, q, hq) : {Cd.Bool.is_eq(Cd.Quan.is_dead(q0), _) == False{} : Bool}; el : {Cd.Bool.is_eq(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(El.Quan.fld(r, q))) == False{} : Bool})),
          Kt.vx.of(Nv.Me.tree(me), t, El.Quan.fld(r, q), a, ds, hx))}
    case True{} False{}:
      +rest = Pd.sdx(xs)
      +o = Pd.OU(sg, b, Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.two{t}, rest}), a, es}, me, Con{Nv.Pend.arg{t}, rest})
      Kt.KW.none{K.kr.of1(kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, me, Z, Y, Pd.Pn.two{t, q, r, a, c, xs}, kf), Cd.Step.stuck{}, N.lam.two.data(me, Z, q0, r, t, rest, o, kd, Gh.val(sg, a), Gh.val(sg, c), Pd.plx(sg, Pd.cat(xs, Y)), Gh.val(sg, es), kf, el, ef)),
        Ev.lam.no(Nv.Me.tree(me), ds, q0, b, Gh.te(es), El.Quan.fld(r, q), Gh.tm(a), Pd.agx(Pd.cat(Con{Pd.AI{t, q, c}, xs}, Y)),
          Kt.binds.f(q0, El.Quan.fld(r, q), Gh.tm(a), Equal.trans(Bool, El.Quan.fits(q0, Gh.tm(a)), N.fits(q0, Gh.val(sg, a)), False{}, Equal.sym(Bool, N.fits(q0, Gh.val(sg, a)), El.Quan.fits(q0, Gh.tm(a)), eg), ef)),
          Kt.vx.of(Nv.Me.tree(me), t, El.Quan.fld(r, q), a, ds, hx))}
    case True{} True{}:
      (+hv, +hw) = hx
      +es2 = {Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.two{t}, Pd.sdx(xs)}), a, es} : Gh.G}
      Kt.kw.go(me, Z, Y, sg, kf, ds, kd, F, w, Bk.Term.Lam{q0, b}, es, Pd.Pn.two{t, q, r, a, c, xs}, b, es2, Pd.Pn.args{Con{Pd.AI{t, q, c}, xs}},
        mv.lam2(sg, q0, b, es, me, Z, Y, t, q, r, a, c, xs, kd, kf, hq, el, ef),
        Ev.lam.ok(Nv.Me.tree(me), ds, q0, b, Gh.te(es), El.Quan.fld(r, q), Gh.tm(a), Pd.agx(Pd.cat(Con{Pd.AI{t, q, c}, xs}, Y)), Kt.binds.t(q0, El.Quan.fld(r, q), Gh.tm(a), (%Pd.dead.fld(r, q, hq) : {Cd.Bool.is_eq(Cd.Quan.is_dead(q0), _) == True{} : Bool}; el : {Cd.Bool.is_eq(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(El.Quan.fld(r, q))) == True{} : Bool}), Equal.trans(Bool, El.Quan.fits(q0, Gh.tm(a)), N.fits(q0, Gh.val(sg, a)), True{}, Equal.sym(Bool, N.fits(q0, Gh.val(sg, a)), El.Quan.fits(q0, Gh.tm(a)), eg), ef)), Kt.vx.of(Nv.Me.tree(me), t, El.Quan.fld(r, q), a, ds, (hv, hw))),
        f(Y, es2, Pd.Pn.args{Con{Pd.AI{t, q, c}, xs}}, (Kt.con.ok2(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(El.Quan.fld(r, q)), t, Nv.Me.tree(me), Gh.full(a), Equal.trans(Bool, Cd.Quan.is_dead(q0), Cd.Quan.is_dead(r), Cd.Quan.is_dead(El.Quan.fld(r, q)), L.bool.eq.t(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(r), el), Pd.dead.fld(r, q, hq)), hv, Pd.sdx(xs)), hw, hs), hr, {==}, Kt.hl.map(Y, me, Bk.Term.Lam{q0, b}, es, Pd.Pn.two{t, q, r, a, c, xs}, b, es2, Pd.Pn.args{Con{Pd.AI{t, q, c}, xs}}, Y2 => Ev.lam.ok(True{}, ds, q0, b, Gh.te(es), El.Quan.fld(r, q), Gh.tm(a), Pd.agx(Pd.cat(Con{Pd.AI{t, q, c}, xs}, Y2)), Kt.binds.t(q0, El.Quan.fld(r, q), Gh.tm(a), (%Pd.dead.fld(r, q, hq) : {Cd.Bool.is_eq(Cd.Quan.is_dead(q0), _) == True{} : Bool}; el : {Cd.Bool.is_eq(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(El.Quan.fld(r, q))) == True{} : Bool}), Equal.trans(Bool, El.Quan.fits(q0, Gh.tm(a)), N.fits(q0, Gh.val(sg, a)), True{}, Equal.sym(Bool, N.fits(q0, Gh.val(sg, a)), El.Quan.fits(q0, Gh.tm(a)), eg), ef)), {==}), hl)))

