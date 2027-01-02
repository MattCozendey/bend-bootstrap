# Naive: the walk of a case tree by the machine: Prj
# ===================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./pick.bend as P
import ./nodes.bend as N
import ./nodes2.bend as M
import ./ghost.bend as Gh
import ./ghost2.bend as G2
import ./eval.bend as E
import ./evn.bend as Ev
import ./pend.bend as Pd
import ./kwt.bend as Kt
import ./bogus.bend as Bo
import ../../../Shared/proofs/split.bend as By

def and.dead(q: Bk.Quan, -c: Bool, h: {Cd.Quan.is_dead(q) == True{} : Bool}) -> {Bool.and(El.Quan.live(q), c) == False{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      K.ff({Bool.and(El.Quan.live(q), c) == False{} : Bool}, h)
    case Bk.Quan.Q2{}:
      K.ff({Bool.and(El.Quan.live(q), c) == False{} : Bool}, h)

def and.no(-l: Bool, c: Bool, +b: Bool, h: {c == False{} : Bool}, e: {l == b : Bool}) -> {Bool.and(l, c) == False{} : Bool}:
  %Equal.sym(Bool, l, b, e) : {Bool.and(_, c) == False{} : Bool}
  %Equal.sym(Bool, c, False{}, h) : {Bool.and(b, _) == False{} : Bool}
  E.and.f(b)

# One argument
# ------------

# the machine takes the argument out
def mv.prj(+sg: Nm.Trie<Nv.Sig>, +h: Bk.Term, +es: Gh.G, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +t: Bool, +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>, -kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>, +o: Nv.Out,
  eo: {Pd.OU(sg, h, es, me, Con{Nv.Pend.two{t}, Pd.sdx(xs)}) == o : Nv.Out}, hq: {Cd.Quan.is_dead(q) == False{} : Bool}) ->
  K.KR(kd, Pd.stP(sg, Bk.Term.Prj{h}, es, me, Z, Y, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, kf), N.St(Nv.Out.code(o), N.en2(Z, P.pick(N.ms(o), Gh.val(sg, es)), Cd.Val.con{Gh.val(sg, x), Pd.plx(sg, Pd.cat(xs, Y))}), kf)):
  +rest = Pd.sdx(xs)
  +vs = Gh.val(sg, es)
  +v = Gh.val(sg, x)
  +r = Pd.plx(sg, Pd.cat(xs, Y))
  +o0 = Pd.OU(sg, h, es, me, Con{Nv.Pend.two{t}, rest})
  +o1 = Nv.Prj.out(me, Con{Nv.Pend.arg{t}, rest}, o0)
  %eo : K.KR(kd, N.St(Nv.Out.code(o1), N.en2(Z, P.pick(N.ms(o1), vs), N.ar(Cd.Quan.is_dead(q), v, r)), kf), N.St(Nv.Out.code(_), N.en2(Z, P.pick(N.ms(_), vs), Cd.Val.con{v, r}), kf))
  %Equal.sym(Bool, Cd.Quan.is_dead(q), False{}, hq) : K.KR(kd, N.St(Nv.Out.code(o1), N.en2(Z, P.pick(N.ms(o1), vs), N.ar(_, v, r)), kf), N.St(Nv.Out.code(o0), N.en2(Z, P.pick(N.ms(o0), vs), Cd.Val.con{v, r}), kf))
  K.kr.of1(kd, N.St(Nv.Out.code(o1), N.en2(Z, P.pick(N.ms(o1), vs), N.ar(False{}, v, r)), kf), N.St(Nv.Out.code(o0), N.en2(Z, P.pick(N.ms(o0), vs), Cd.Val.con{v, r}), kf), M.prj.arg(me, Z, t, rest, o0, kd, v, r, vs, kf))

# A pair, apart
# -------------

def mv.prj2(+sg: Nm.Trie<Nv.Sig>, +h: Bk.Term, +es: Gh.G, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +b: Gh.G, +xs: List<&2, Pd.AI>, -kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>, +o: Nv.Out,
  eo: {Pd.OU(sg, h, es, me, Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, Pd.sdx(xs)}}) == o : Nv.Out}, hq: {Cd.Quan.is_dead(q) == False{} : Bool}, hr: {Cd.Quan.is_dead(r) == False{} : Bool}) ->
  K.KR(kd, Pd.stP(sg, Bk.Term.Prj{h}, es, me, Z, Y, Pd.Pn.two{t, q, r, a, b, xs}, kf), N.St(Nv.Out.code(o), N.en2(Z, P.pick(N.ms(o), Gh.val(sg, es)), Cd.Val.con{Gh.val(sg, a), Pd.plx(sg, Pd.cat(Con{Pd.AI{t, q, b}, xs}, Y))}), kf)):
  +rest = Pd.sdx(xs)
  +vs = Gh.val(sg, es)
  +v = Gh.val(sg, a)
  +w = Gh.val(sg, b)
  +l = Pd.plx(sg, Pd.cat(xs, Y))
  +o0 = Pd.OU(sg, h, es, me, Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}})
  +o1 = Nv.Prj.out(me, Con{Nv.Pend.two{t}, rest}, o0)
  +s1 = N.St(Nv.Out.code(o1), N.en2(Z, P.pick(N.ms(o1), vs), Cd.Val.con{Cd.Val.tup{r, v, w}, l}), kf)
  %eo : K.KR(kd, s1, N.St(Nv.Out.code(_), N.en2(Z, P.pick(N.ms(_), vs), Cd.Val.con{v, N.ar(Cd.Quan.is_dead(q), w, l)}), kf))
  %Equal.sym(Bool, Cd.Quan.is_dead(q), False{}, hq) : K.KR(kd, s1, N.St(Nv.Out.code(o0), N.en2(Z, P.pick(N.ms(o0), vs), Cd.Val.con{v, N.ar(_, w, l)}), kf))
  K.kr.of1(kd, s1, N.St(Nv.Out.code(o0), N.en2(Z, P.pick(N.ms(o0), vs), Cd.Val.con{v, N.ar(False{}, w, l)}), kf), M.prj.two(me, Z, r, t, rest, o0, kd, v, w, l, vs, kf, hr))

def fld.live(+r: Bk.Quan, +q: Bk.Quan, +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, hr: {Cd.Quan.is_dead(r) == False{} : Bool}) -> {Cd.Quan.is_dead(El.Quan.fld(r, q)) == False{} : Bool}:
  Equal.trans(Bool, Cd.Quan.is_dead(El.Quan.fld(r, q)), Cd.Quan.is_dead(r), False{}, Equal.sym(Bool, Cd.Quan.is_dead(r), Cd.Quan.is_dead(El.Quan.fld(r, q)), Pd.dead.fld(r, q, hq)), hr)

def k.prj.live(+ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +h: Bk.Term, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +b: Gh.G, +xs: List<&2, Pd.AI>, v: G2.TV<sg, a>,
  +hs: Gh.we(es, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hd: {Cd.Quan.is_dead(r) == False{} : Bool}, +hx: Pd.IOk(Nv.Me.tree(me), t, El.Quan.fld(r, q), a, ds), hr: Pd.XOk(Pd.cat(Con{Pd.AI{t, q, b}, xs}, Y), Nv.Me.tree(me), ds), +hl: Kt.HL(Y, me, Bk.Term.Prj{h}, es, Pd.Pn.two{t, q, r, a, b, xs}), f: Kt.IH(h, ds, sg, kd, me, Z, kf, F)) -> Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Prj{h}, es, Pd.Pn.two{t, q, r, a, b, xs}, w):
  match v:
    case G2.TV.no{+ht, hv}:
      +rest = {Con{Nv.Pend.arg{t}, Pd.sdx(xs)} : List<&2, Nv.Pend>}
      +o = Pd.OU(sg, h, es, me, Con{Nv.Pend.two{t}, rest})
      +l = Pd.plx(sg, Pd.cat(Con{Pd.AI{t, q, b}, xs}, Y))
      +s2 = N.St(Nv.Out.code(o), N.en2(Z, P.pick(N.ms(o), Gh.val(sg, es)), Cd.Val.con{Gh.val(sg, a), l}), kf)
      Kt.KW.none{K.kr.trans(kd, Pd.stP(sg, Bk.Term.Prj{h}, es, me, Z, Y, Pd.Pn.two{t, q, r, a, b, xs}, kf), s2, Cd.Step.stuck{}, mv.prj2(sg, h, es, me, Z, Y, t, q, r, a, b, xs, kd, kf, o, {==}, hq, hd),
          K.kr.of1(kd, s2, Cd.Step.stuck{}, Bo.bogus(h, sg, Gh.tns(es), me, Z, t, rest, kd, Gh.val(sg, es), Gh.val(sg, a), l, kf, hv))),
        Ev.prj.no(Nv.Me.tree(me), ds, h, Gh.te(es), El.Quan.fld(r, q), Gh.tm(a), Pd.agx(Pd.cat(Con{Pd.AI{t, q, b}, xs}, Y)), and.no(El.Quan.live(El.Quan.fld(r, q)), G2.isT(Gh.tm(a)), El.Quan.live(El.Quan.fld(r, q)), ht, {==}),
          Kt.vx.of(Nv.Me.tree(me), t, El.Quan.fld(r, q), a, ds, hx))}
    case G2.TV.tup{+r2, +a2, +b2, +e}:
      %e : Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Prj{h}, es, Pd.Pn.two{t, q, r, _, b, xs}, w)
      +o2 = Pd.OU(sg, h, es, me, Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, Pd.sdx(xs)}})
      +hf = fld.live(r, q, hq, hd)
      Kt.kw.go(me, Z, Y, sg, kf, ds, kd, F, w, Bk.Term.Prj{h}, es, Pd.Pn.two{t, q, r, Gh.G.tup{r2, a2, b2}, b, xs}, h, es, Pd.Pn.two{t, El.Quan.fld(r, q), r2, a2, b2, Con{Pd.AI{t, q, b}, xs}}, mv.prj2(sg, h, es, me, Z, Y, t, q, r, Gh.G.tup{r2, a2, b2}, b, xs, kd, kf, o2, {==}, hq, hd), Ev.prj.ok(Nv.Me.tree(me), ds, h, Gh.te(es), El.Quan.fld(r, q), r2, Gh.tm(a2), Gh.tm(b2), Pd.agx(Pd.cat(Con{Pd.AI{t, q, b}, xs}, Y)), Pd.live.of(El.Quan.fld(r, q), hf), Kt.vx.of(Nv.Me.tree(me), t, El.Quan.fld(r, q), Gh.G.tup{r2, a2, b2}, ds, (%Equal.sym(Gh.G, Gh.G.tup{r2, a2, b2}, a, e) : Pd.IOk(Nv.Me.tree(me), t, El.Quan.fld(r, q), _, ds); hx : Pd.IOk(Nv.Me.tree(me), t, El.Quan.fld(r, q), a, ds)))), f(Y, es, Pd.Pn.two{t, El.Quan.fld(r, q), r2, a2, b2, Con{Pd.AI{t, q, b}, xs}}, hs, (hf, Kt.iok.q1(Nv.Me.tree(me), t, El.Quan.fld(r, q), Gh.G.tup{r2, a2, b2}, ds, hf, (%Equal.sym(Gh.G, Gh.G.tup{r2, a2, b2}, a, e) : Pd.IOk(Nv.Me.tree(me), t, El.Quan.fld(r, q), _, ds); hx : Pd.IOk(Nv.Me.tree(me), t, El.Quan.fld(r, q), a, ds))), hr), {==}, Kt.hl.map(Y, me, Bk.Term.Prj{h}, es, Pd.Pn.two{t, q, r, Gh.G.tup{r2, a2, b2}, b, xs}, h, es, Pd.Pn.two{t, El.Quan.fld(r, q), r2, a2, b2, Con{Pd.AI{t, q, b}, xs}}, Y2 => Ev.prj.ok(True{}, ds, h, Gh.te(es), El.Quan.fld(r, q), r2, Gh.tm(a2), Gh.tm(b2), Pd.agx(Pd.cat(Con{Pd.AI{t, q, b}, xs}, Y2)), Pd.live.of(El.Quan.fld(r, q), hf), {==}), (%Equal.sym(Gh.G, Gh.G.tup{r2, a2, b2}, a, e) : Kt.HL(Y, me, Bk.Term.Prj{h}, es, Pd.Pn.two{t, q, r, _, b, xs}); hl : Kt.HL(Y, me, Bk.Term.Prj{h}, es, Pd.Pn.two{t, q, r, a, b, xs})))))

# a Prj takes one field at least
def mget(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case Some{n}:
      n
    case None{}:
      0n

def fit.p0(h: Bk.Term, -G: Type, e: {Nv.Mat.fields(Bk.Term.Prj{h}) == Some{0n} : Maybe<&2, Nat>}) -> G:
  match h:
    case Bk.Term.Lam{+q, +b}:
      {\{False: \{Some: +k => e2 => P.nat.sz(G, k, Equal.cong(Maybe<&2, Nat>, Nat, mget, Some{1n+k}, Some{0n}, e2)); \{None: e2 => Pd.mn.no(G, 0n, e2); \{}}}; \{True: \{Some: _ => e2 => Pd.mn.no(G, 0n, e2); \{None: e2 => Pd.mn.no(G, 0n, e2); \{}}}; \{}}} : @d2: Bool -> @m2: Maybe<&2, Nat> -> @e2: {Nv.Mat.fields.lam(d2, m2) == Some{0n} : Maybe<&2, Nat>} -> G}(Cd.Quan.is_dead(q), Nv.Mat.fields(b), e)
    case Bk.Term.Var{_}:
      Pd.mn.no(G, 0n, e)
    case Bk.Term.Ref{_}:
      Pd.mn.no(G, 0n, e)
    case Bk.Term.Ann{_, _}:
      Pd.mn.no(G, 0n, e)
    case Bk.Term.Let{_, _, _}:
      Pd.mn.no(G, 0n, e)
    case Bk.Term.Typ{_}:
      Pd.mn.no(G, 0n, e)
    case Bk.Term.Min{_, _}:
      Pd.mn.no(G, 0n, e)
    case Bk.Term.All{_, _, _}:
      Pd.mn.no(G, 0n, e)
    case Bk.Term.App{_, _, _}:
      Pd.mn.no(G, 0n, e)
    case Bk.Term.Sig{_, _, _}:
      Pd.mn.no(G, 0n, e)
    case Bk.Term.Tup{_, _, _}:
      Pd.mn.no(G, 0n, e)
    case Bk.Term.Prj{_}:
      Pd.mn.no(G, 0n, e)
    case Bk.Term.Enu{_}:
      Pd.mn.no(G, 0n, e)
    case Bk.Term.Lab{_}:
      Pd.mn.no(G, 0n, e)
    case Bk.Term.Mat{_, _, _}:
      Pd.mn.no(G, 0n, e)
    case Bk.Term.Efq{}:
      Pd.mn.no(G, 0n, e)
    case Bk.Term.Eql{_, _, _}:
      Pd.mn.no(G, 0n, e)
    case Bk.Term.Rfl{}:
      Pd.mn.no(G, 0n, e)
    case Bk.Term.Rwt{_, _, _}:
      Pd.mn.no(G, 0n, e)

# Prj
# ---

def k.prj.a1(+ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +h: Bk.Term, +t: Bool, +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>,
  +hs: Gh.we(es, ds), +hp: Pd.POk(Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, Y, Nv.Me.tree(me), ds), +hl: Kt.HL(Y, me, Bk.Term.Prj{h}, es, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}), f: Kt.IH(h, ds, sg, kd, me, Z, kf, F)) ->
  Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Prj{h}, es, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, w):
  ((+hv, +hg), hr) = hp
  {\{True: _ => +eq2 => Kt.KW.none{(+rest2 = Pd.sdx(xs); +vs = Gh.val(sg, es); +v2 = Gh.val(sg, x); +r2 = Pd.plx(sg, Pd.cat(xs, Y)); +o0 = Pd.OU(sg, h, es, me, Con{Nv.Pend.two{t}, rest2}); +o1 = Nv.Prj.out(me, Con{Nv.Pend.arg{t}, rest2}, o0); %Equal.sym(Bool, Cd.Quan.is_dead(q), True{}, eq2) : K.KR(kd, N.St(Nv.Out.code(o1), N.en2(Z, P.pick(N.ms(o1), vs), N.ar(_, v2, r2)), kf), Cd.Step.stuck{}); K.kr.of1(kd, N.St(Nv.Out.code(o1), N.en2(Z, P.pick(N.ms(o1), vs), N.ar(True{}, v2, r2)), kf), Cd.Step.stuck{}, M.prj.arg.stuck(me, Z, t, rest2, o0, kd, v2, r2, vs, kf))), Ev.prj.no(Nv.Me.tree(me), ds, h, Gh.te(es), q, Gh.tm(x), Pd.agx(Pd.cat(xs, Y)), and.dead(q, G2.isT(Gh.tm(x)), eq2), Kt.vx.of(Nv.Me.tree(me), t, q, x, ds, (hv, hg)))}; \{False: \{G2.TV.no: +ht => hv2 => +eq2 => (+rest = Pd.sdx(xs); +o = Pd.OU(sg, h, es, me, Con{Nv.Pend.two{t}, rest}); +s2 = N.St(Nv.Out.code(o), N.en2(Z, P.pick(N.ms(o), Gh.val(sg, es)), Cd.Val.con{Gh.val(sg, x), Pd.plx(sg, Pd.cat(xs, Y))}), kf); Kt.KW.none{K.kr.trans(kd, Pd.stP(sg, Bk.Term.Prj{h}, es, me, Z, Y, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, kf), s2, Cd.Step.stuck{}, mv.prj(sg, h, es, me, Z, Y, t, q, x, xs, kd, kf, o, {==}, eq2), K.kr.of1(kd, s2, Cd.Step.stuck{}, Bo.bogus(h, sg, Gh.tns(es), me, Z, t, rest, kd, Gh.val(sg, es), Gh.val(sg, x), Pd.plx(sg, Pd.cat(xs, Y)), kf, hv2))), Ev.prj.no(Nv.Me.tree(me), ds, h, Gh.te(es), q, Gh.tm(x), Pd.agx(Pd.cat(xs, Y)), and.no(El.Quan.live(q), G2.isT(Gh.tm(x)), El.Quan.live(q), ht, {==}), Kt.vx.of(Nv.Me.tree(me), t, q, x, ds, (hv, hg)))}); \{G2.TV.tup: +r => +a => +b => +e => +eq2 => (%e : Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Prj{h}, es, Pd.Pn.args{Con{Pd.AI{t, q, _}, xs}}, w); Kt.kw.go(me, Z, Y, sg, kf, ds, kd, F, w, Bk.Term.Prj{h}, es, Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.tup{r, a, b}}, xs}}, h, es, Pd.Pn.two{t, q, r, a, b, xs}, mv.prj(sg, h, es, me, Z, Y, t, q, Gh.G.tup{r, a, b}, xs, kd, kf, Pd.OU(sg, h, es, me, Con{Nv.Pend.two{t}, Pd.sdx(xs)}), {==}, eq2), Ev.prj.ok(Nv.Me.tree(me), ds, h, Gh.te(es), q, r, Gh.tm(a), Gh.tm(b), Pd.agx(Pd.cat(xs, Y)), Pd.live.of(q, eq2), Kt.vx.of(Nv.Me.tree(me), t, q, Gh.G.tup{r, a, b}, ds, (%Equal.sym(Gh.G, Gh.G.tup{r, a, b}, x, e) : Pd.IOk(Nv.Me.tree(me), t, q, _, ds); (hv, hg) : Pd.IOk(Nv.Me.tree(me), t, q, x, ds)))), f(Y, es, Pd.Pn.two{t, q, r, a, b, xs}, hs, (eq2, Kt.iok.q1(Nv.Me.tree(me), t, q, Gh.G.tup{r, a, b}, ds, eq2, (%Equal.sym(Gh.G, Gh.G.tup{r, a, b}, x, e) : Pd.IOk(Nv.Me.tree(me), t, q, _, ds); (hv, hg) : Pd.IOk(Nv.Me.tree(me), t, q, x, ds))), hr), {==}, Kt.hl.map(Y, me, Bk.Term.Prj{h}, es, Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.tup{r, a, b}}, xs}}, h, es, Pd.Pn.two{t, q, r, a, b, xs}, Y2 => Ev.prj.ok(True{}, ds, h, Gh.te(es), q, r, Gh.tm(a), Gh.tm(b), Pd.agx(Pd.cat(xs, Y2)), Pd.live.of(q, eq2), {==}), (%Equal.sym(Gh.G, Gh.G.tup{r, a, b}, x, e) : Kt.HL(Y, me, Bk.Term.Prj{h}, es, Pd.Pn.args{Con{Pd.AI{t, q, _}, xs}}); hl : Kt.HL(Y, me, Bk.Term.Prj{h}, es, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}})))))); \{}}}; \{}}} : @dq2: Bool -> @v3: G2.TV<sg, x> -> @+eq2: {Cd.Quan.is_dead(q) == dq2 : Bool} -> Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Prj{h}, es, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, w)}(Cd.Quan.is_dead(q), G2.tv(x, sg, ds, hg), {==})

def k.prj(p: Pd.Pn, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +h: Bk.Term, +hs: Gh.we(es, ds), +hp: Pd.POk(p, Y, Nv.Me.tree(me), ds), hf: Pd.Fit(p, Bk.Term.Prj{h}), hw: Gh.Imp(Kt.nil(p), {w == Kt.uwP(Bk.Term.Prj{h}, es, p, Y, F) : Nat}), +hl: Kt.HL(Y, me, Bk.Term.Prj{h}, es, p), f: Kt.IH(h, ds, sg, kd, me, Z, kf, F)) -> Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Prj{h}, es, p, w):
  match p:
    case Pd.Pn.args{Nil{}}:
      Kt.k.nil(Y, me, Z, Bk.Term.Prj{h}, ds, sg, kd, kf, F, es, w, hs, hp, {==}, hl, hw, q => x => Y2 => hp2 => hl2 => k.prj.a1(ds, sg, kd, me, Z, Y2, kf, F, w, es, h, False{}, q, x, Nil{}, hs, hp2, hl2, f))
    case Pd.Pn.args{Con{Pd.AI{+t, +q, +x}, +xs}}:
      k.prj.a1(ds, sg, kd, me, Z, Y, kf, F, w, es, h, t, q, x, xs, hs, hp, hl, f)
    case Pd.Pn.two{+t, +q, +r, +a, +b, +xs}:
      (+hq, _, _) = hp
      {\{Bk.Quan.Q0: +hx2 => +hl3 => (+rest = Pd.sdx(xs); +o = Pd.OU(sg, h, es, me, Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}); Kt.KW.none{K.kr.of1(kd, Pd.stP(sg, Bk.Term.Prj{h}, es, me, Z, Y, Pd.Pn.two{t, q, Bk.Quan.Q0{}, a, b, xs}, kf), Cd.Step.stuck{}, M.prj.two.stuck(me, Z, t, rest, o, kd, Gh.val(sg, a), Gh.val(sg, b), Pd.plx(sg, Pd.cat(xs, Y)), Gh.val(sg, es), kf)), Ev.prj.no(Nv.Me.tree(me), ds, h, Gh.te(es), Bk.Quan.Q0{}, Gh.tm(a), Pd.agx(Pd.cat(Con{Pd.AI{t, q, b}, xs}, Y)), {==}, By.bool(Nv.Me.tree(me), tree => Ev.Vx(tree, ds, Bk.Quan.Q0{}, Gh.tm(a)), {==}, {==}))}); \{Bk.Quan.Q1: \{Tuple: \{Tuple: +hv => +hw2 => hr => +hl3 => k.prj.live(ds, sg, kd, me, Z, Y, kf, F, w, es, h, t, q, Bk.Quan.Q1{}, a, b, xs, G2.tv(a, sg, ds, hw2), hs, hq, {==}, (hv, hw2), hr, hl3, f); \{}}; \{}}; \{Bk.Quan.Q2: \{Tuple: \{Tuple: +hv => +hw2 => hr => +hl3 => k.prj.live(ds, sg, kd, me, Z, Y, kf, F, w, es, h, t, q, Bk.Quan.Q2{}, a, b, xs, G2.tv(a, sg, ds, hw2), hs, hq, {==}, (hv, hw2), hr, hl3, f); \{}}; \{}}; \{}}}} : @r2: Bk.Quan -> @+hx2: Pd.XOk(Pd.cat(Pd.flat(Pd.Pn.two{t, q, r2, a, b, xs}), Y), Nv.Me.tree(me), ds) -> @+hl3: Kt.HL(Y, me, Bk.Term.Prj{h}, es, Pd.Pn.two{t, q, r2, a, b, xs}) -> Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Prj{h}, es, Pd.Pn.two{t, q, r2, a, b, xs}, w)}(r, Pd.flat.ok(Pd.Pn.two{t, q, r, a, b, xs}, Y, Nv.Me.tree(me), ds, hp, {==}), hl)
    case Pd.Pn.fds{+t, +q, Nil{}, +xs}:
      fit.p0(h, Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Prj{h}, es, Pd.Pn.fds{t, q, Nil{}, xs}, w), hf)
    case Pd.Pn.fds{+t, +q, Con{Pd.FI{+r, +a}, +fs}, +xs}:
      (+hq2, +hg, hr2) = hp
      +o2 = Pd.OU(sg, h, es, me, Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{Pd.flen(fs), t}, Pd.sdx(xs)}})
      Kt.kw.go(me, Z, Y, sg, kf, ds, kd, F, w, Bk.Term.Prj{h}, es, Pd.Pn.fds{t, q, Con{Pd.FI{r, a}, fs}, xs}, h, es, Pd.Pn.fld{t, q, r, a, fs, xs}, {\{Tuple: g1 => g2 => (+o1 = Nv.Prj.out(me, Con{Nv.Pend.fields{1n+Pd.flen(fs), t}, Pd.sdx(xs)}, o2); +vs = Gh.val(sg, es); +l = Pd.pl(sg, Pd.Pn.fld{t, q, r, a, fs, xs}, Y); %Equal.sym(Cd.Code, Nv.Out.code(o1), Nv.Out.code(o2), g1) : K.KR(kd, N.St(_, N.en2(Z, P.pick(N.ms(o1), vs), l), kf), N.St(Nv.Out.code(o2), N.en2(Z, P.pick(N.ms(o2), vs), l), kf)); %Equal.sym(List<&2, Bool>, N.ms(o1), N.ms(o2), g2) : K.KR(kd, N.St(Nv.Out.code(o2), N.en2(Z, P.pick(_, vs), l), kf), N.St(Nv.Out.code(o2), N.en2(Z, P.pick(N.ms(o2), vs), l), kf)); K.kr.refl(kd, N.St(Nv.Out.code(o2), N.en2(Z, P.pick(N.ms(o2), vs), l), kf))); \{}} : @g3: K.P2({Nv.Out.code(Nv.Prj.out(me, Con{Nv.Pend.fields{1n+Pd.flen(fs), t}, Pd.sdx(xs)}, o2)) == Nv.Out.code(o2) : Cd.Code}, {N.ms(Nv.Prj.out(me, Con{Nv.Pend.fields{1n+Pd.flen(fs), t}, Pd.sdx(xs)}, o2)) == N.ms(o2) : List<&2, Bool>}) -> K.KR(kd, N.St(Nv.Out.code(Nv.Prj.out(me, Con{Nv.Pend.fields{1n+Pd.flen(fs), t}, Pd.sdx(xs)}, o2)), N.en2(Z, P.pick(N.ms(Nv.Prj.out(me, Con{Nv.Pend.fields{1n+Pd.flen(fs), t}, Pd.sdx(xs)}, o2)), Gh.val(sg, es)), Pd.pl(sg, Pd.Pn.fds{t, q, Con{Pd.FI{r, a}, fs}, xs}, Y)), kf), N.St(Nv.Out.code(o2), N.en2(Z, P.pick(N.ms(o2), Gh.val(sg, es)), Pd.pl(sg, Pd.Pn.fld{t, q, r, a, fs, xs}, Y)), kf))}(M.prj.fields(me, Pd.flen(fs), t, Pd.sdx(xs), o2)), Ev.prj.ok(Nv.Me.tree(me), ds, h, Gh.te(es), q, r, Gh.tm(a), Pd.bt(fs), Pd.agx(Pd.cat(xs, Y)), Pd.live.of(q, hq2), Kt.vx.fds(Nv.Me.tree(me), Con{Pd.FI{r, a}, fs}, t, q, ds, hg)), f(Y, es, Pd.Pn.fld{t, q, r, a, fs, xs}, hs, (hq2, hg, hr2), hf, Kt.hl.map(Y, me, Bk.Term.Prj{h}, es, Pd.Pn.fds{t, q, Con{Pd.FI{r, a}, fs}, xs}, h, es, Pd.Pn.fld{t, q, r, a, fs, xs}, Y22 => Ev.prj.ok(True{}, ds, h, Gh.te(es), q, r, Gh.tm(a), Pd.bt(fs), Pd.agx(Pd.cat(xs, Y22)), Pd.live.of(q, hq2), {==}), hl)))
    case Pd.Pn.fld{+t, +q, +r, +a, +fs, +xs}:
      Pd.mn.no(Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Prj{h}, es, Pd.Pn.fld{t, q, r, a, fs, xs}, w), 1n+Pd.flen(fs), hf)
