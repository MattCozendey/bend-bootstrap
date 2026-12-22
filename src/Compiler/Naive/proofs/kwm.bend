# Naive: the walk of a case tree by the machine: Mat
# ===================================================

import Base
import ../../../Shared/shared.bend as Sd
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
import ./walk.bend as W
import ./evn.bend as Ev
import ./pend.bend as Pd
import ./kwt.bend as Kt
import ./kwj.bend as Kj

# the code of a Mat that takes its argument in the mode o
def MO(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +es: Gh.G, +tree: Bool, +ds: List<&2, Nv.Pend>, +o: Nv.Mode) -> Nv.Out:
  Nv.Mat.out(ds, o, k, Pd.OU(sg, h, es, tree, Nv.Mat.hit(o, ds)), Pd.OU(sg, m, es, tree, Nv.Mat.miss(o, ds)))

# the state of the code o with the environment vs and the pending list p
def So(+o: Nv.Out, vs: Cd.Val, p: Cd.Val, kf: List<&2, Cd.Frame>) -> Cd.Step:
  N.St(Nv.Out.code(o), N.en2(P.pick(N.ms(o), vs), p), kf)

# One argument
# ------------

def mv.one(-kd: List<&2, Cd.Def>, -t2: Cd.Step, -o: Nv.Out, -vs: Cd.Val, -x: Cd.Val, -r: Cd.Val, -kf: List<&2, Cd.Frame>, -d: Bool, -b: Bool, hd: {d == b : Bool}, g: K.KR1(kd, So(o, vs, N.ar(b, x, r), kf), t2)) ->
  K.KR(kd, So(o, vs, N.ar(d, x, r), kf), t2):
  %Equal.sym(Bool, d, b, hd) : K.KR(kd, So(o, vs, N.ar(_, x, r), kf), t2)
  K.kr.of1(kd, So(o, vs, N.ar(b, x, r), kf), t2, g)

# its second component is the next argument
def st.b(-kd: List<&2, Cd.Def>, -s: Cd.Step, -c: Cd.Code, -E: Cd.Val, -kf: List<&2, Cd.Frame>, -b: Cd.Val, -l: Cd.Val, -d: Bool, hq: {d == False{} : Bool}, g: K.KR(kd, s, N.St(c, N.en2(E, N.ar(False{}, b, l)), kf))) ->
  K.KR(kd, s, N.St(c, N.en2(E, N.ar(d, b, l)), kf)):
  %Equal.sym(Bool, d, False{}, hq) : K.KR(kd, s, N.St(c, N.en2(E, N.ar(_, b, l)), kf))
  g

def st.ab(-kd: List<&2, Cd.Def>, -s: Cd.Step, -c: Cd.Code, -E: Cd.Val, -kf: List<&2, Cd.Frame>, -a: Cd.Val, -b: Cd.Val, -l: Cd.Val, -d: Bool, -d2: Bool, hq: {d == False{} : Bool}, h2: {d2 == False{} : Bool},
  g: K.KR(kd, s, N.St(c, N.en2(E, N.ar(False{}, a, N.ar(False{}, b, l))), kf))) ->
  K.KR(kd, s, N.St(c, N.en2(E, N.ar(d2, a, N.ar(d, b, l))), kf)):
  %Equal.sym(Bool, d, False{}, hq) : K.KR(kd, s, N.St(c, N.en2(E, N.ar(d2, a, N.ar(_, b, l))), kf))
  %Equal.sym(Bool, d2, False{}, h2) : K.KR(kd, s, N.St(c, N.en2(E, N.ar(_, a, N.ar(False{}, b, l))), kf))
  g

def k.mat.lab(hit: Bool, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +t: Bool, +q: Bk.Quan, +j: List<&2, Word(8n)>, +xs: List<&2, Pd.AI>,
  +hs: Gh.wf(es, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hr: Pd.XOk(xs, tree, ds), +hx: Pd.IOk(tree, t, q, Gh.G.lab{j}, ds), +ej: {Sd.Name.is_eq(j, k) == hit : Bool}, fh: Kt.IH(h, ds, sg, kd, tree, kf, F), fm: Kt.IH(m, ds, sg, kd, tree, kf, F)) -> Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Mat{k, h, m}, es, Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.lab{j}}, xs}}, w):
  match hit:
    case True{}:
      +rest = Pd.sdx(xs)
      +oh = Pd.OU(sg, h, es, tree, rest)
      +om = Pd.OU(sg, m, es, tree, Con{Nv.Pend.arg{t}, rest})
      +o = MO(sg, k, h, m, es, tree, Con{Nv.Pend.arg{t}, rest}, Nv.Mode.one{})
      Kt.kw.map(sg, kf, tree, ds, kd, Pd.stP(sg, Bk.Term.Mat{k, h, m}, es, tree, Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.lab{j}}, xs}}, kf), El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.lab{j}}, xs}}), El.Term.subst(Bk.Term.Mat{k, h, m}, Gh.te(es), 0n)), w, W.WP(Bk.Term.Mat{k, h, m}, Gh.te(es), Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.lab{j}}, xs}})), Pd.stP(sg, h, es, tree, Pd.Pn.args{xs}, kf), El.Term.spine(Pd.ag(Pd.Pn.args{xs}), El.Term.subst(h, Gh.te(es), 0n)), Kt.uwP(h, es, Pd.Pn.args{xs}, F), W.WP(h, Gh.te(es), Pd.ag(Pd.Pn.args{xs})), F,
        mv.one(kd, Pd.stP(sg, h, es, tree, Pd.Pn.args{xs}, kf), o, Gh.val(sg, es), Cd.Val.lab{j}, Pd.plx(sg, xs), kf, Cd.Quan.is_dead(q), False{}, hq, M.mat.one.hit(t, rest, k, oh, om, kd, j, Pd.plx(sg, xs), Gh.val(sg, es), kf, ej)),
        Kt.lk.es(tree, ds, El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.lab{j}}, xs}}), El.Term.subst(Bk.Term.Mat{k, h, m}, Gh.te(es), 0n)), w, W.WP(Bk.Term.Mat{k, h, m}, Gh.te(es), Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.lab{j}}, xs}})), El.Term.spine(Pd.ag(Pd.Pn.args{xs}), El.Term.subst(h, Gh.te(es), 0n)), Kt.uwP(h, es, Pd.Pn.args{xs}, F), W.WP(h, Gh.te(es), Pd.ag(Pd.Pn.args{xs})), Ev.mat.hit(tree, ds, k, h, m, Gh.te(es), q, j, Pd.agx(xs), Pd.live.of(q, hq), ej, Kt.vx.of(tree, t, q, Gh.G.lab{j}, ds, hx))),
        fh(es, Pd.Pn.args{xs}, hs, hr, {==}))
    case False{}:
      +rest = Pd.sdx(xs)
      +oh = Pd.OU(sg, h, es, tree, rest)
      +om = Pd.OU(sg, m, es, tree, Con{Nv.Pend.arg{t}, rest})
      +o = MO(sg, k, h, m, es, tree, Con{Nv.Pend.arg{t}, rest}, Nv.Mode.one{})
      +t2 = So(om, Gh.val(sg, es), N.ar(False{}, Cd.Val.lab{j}, Pd.plx(sg, xs)), kf)
      Kt.kw.map(sg, kf, tree, ds, kd, Pd.stP(sg, Bk.Term.Mat{k, h, m}, es, tree, Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.lab{j}}, xs}}, kf), El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.lab{j}}, xs}}), El.Term.subst(Bk.Term.Mat{k, h, m}, Gh.te(es), 0n)), w, W.WP(Bk.Term.Mat{k, h, m}, Gh.te(es), Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.lab{j}}, xs}})), Pd.stP(sg, m, es, tree, Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.lab{j}}, xs}}, kf), El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.lab{j}}, xs}}), El.Term.subst(m, Gh.te(es), 0n)), Kt.uwP(m, es, Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.lab{j}}, xs}}, F), W.WP(m, Gh.te(es), Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.lab{j}}, xs}})), F,
        st.b(kd, Pd.stP(sg, Bk.Term.Mat{k, h, m}, es, tree, Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.lab{j}}, xs}}, kf), Nv.Out.code(om), P.pick(N.ms(om), Gh.val(sg, es)), kf, Cd.Val.lab{j}, Pd.plx(sg, xs), Cd.Quan.is_dead(q), hq, mv.one(kd, t2, o, Gh.val(sg, es), Cd.Val.lab{j}, Pd.plx(sg, xs), kf, Cd.Quan.is_dead(q), False{}, hq, M.mat.one.miss(t, rest, k, oh, om, kd, j, Pd.plx(sg, xs), Gh.val(sg, es), kf, ej))),
        Kt.lk.es(tree, ds, El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.lab{j}}, xs}}), El.Term.subst(Bk.Term.Mat{k, h, m}, Gh.te(es), 0n)), w, W.WP(Bk.Term.Mat{k, h, m}, Gh.te(es), Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.lab{j}}, xs}})), El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.lab{j}}, xs}}), El.Term.subst(m, Gh.te(es), 0n)), Kt.uwP(m, es, Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.lab{j}}, xs}}, F), W.WP(m, Gh.te(es), Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.lab{j}}, xs}})), Ev.mat.miss(tree, ds, k, h, m, Gh.te(es), q, j, Pd.agx(xs), Pd.live.of(q, hq), ej, Kt.vx.of(tree, t, q, Gh.G.lab{j}, ds, hx))),
        fm(es, Pd.Pn.args{Con{Pd.AI{t, q, Gh.G.lab{j}}, xs}}, hs, (hx, hr), {==}))

def k.mat.arg(dq: Bool, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +t: Bool, +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>, v: G2.LV<sg, x>,
  +hs: Gh.wf(es, ds), +hq: {Cd.Quan.is_dead(q) == dq : Bool}, +hr: Pd.XOk(xs, tree, ds), +hx: Pd.IOk(tree, t, q, x, ds), fh: Kt.IH(h, ds, sg, kd, tree, kf, F), fm: Kt.IH(m, ds, sg, kd, tree, kf, F)) -> Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Mat{k, h, m}, es, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, w):
  match dq v:
    case True{} _:
      +rest = Pd.sdx(xs)
      +oh = Pd.OU(sg, h, es, tree, rest)
      +om = Pd.OU(sg, m, es, tree, Con{Nv.Pend.arg{t}, rest})
      +o = MO(sg, k, h, m, es, tree, Con{Nv.Pend.arg{t}, rest}, Nv.Mode.one{})
      Kt.KW.none{mv.one(kd, Cd.Step.stuck{}, o, Gh.val(sg, es), Gh.val(sg, x), Pd.plx(sg, xs), kf, Cd.Quan.is_dead(q), True{}, hq, M.mat.one.stuck(t, rest, k, oh, om, kd, Gh.val(sg, x), Pd.plx(sg, xs), Gh.val(sg, es), kf)),
        Ev.mat.no(tree, ds, k, h, m, Gh.te(es), q, Gh.tm(x), Pd.agx(xs), Kj.and.dead(q, G2.isL(Gh.tm(x)), hq), Kt.vx.of(tree, t, q, x, ds, hx))}
    case False{} G2.LV.no{+ht, hv}:
      +rest = Pd.sdx(xs)
      +oh = Pd.OU(sg, h, es, tree, rest)
      +om = Pd.OU(sg, m, es, tree, Con{Nv.Pend.arg{t}, rest})
      +o = MO(sg, k, h, m, es, tree, Con{Nv.Pend.arg{t}, rest}, Nv.Mode.one{})
      Kt.KW.none{mv.one(kd, Cd.Step.stuck{}, o, Gh.val(sg, es), Gh.val(sg, x), Pd.plx(sg, xs), kf, Cd.Quan.is_dead(q), False{}, hq, M.mat.one.nl(t, rest, k, oh, om, kd, Gh.val(sg, x), Pd.plx(sg, xs), Gh.val(sg, es), kf, hv)),
        Ev.mat.no(tree, ds, k, h, m, Gh.te(es), q, Gh.tm(x), Pd.agx(xs), Kj.and.no(El.Quan.live(q), G2.isL(Gh.tm(x)), El.Quan.live(q), ht, {==}), Kt.vx.of(tree, t, q, x, ds, hx))}
    case False{} G2.LV.lab{+j, +e}:
      %e : Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Mat{k, h, m}, es, Pd.Pn.args{Con{Pd.AI{t, q, _}, xs}}, w)
      k.mat.lab(Sd.Name.is_eq(j, k), ds, sg, kd, tree, kf, F, w, es, k, h, m, t, q, j, xs, hs, hq, hr, (%Equal.sym(Gh.G, Gh.G.lab{j}, x, e) : Pd.IOk(tree, t, q, _, ds); hx : Pd.IOk(tree, t, q, x, ds)), {==}, fh, fm)

# A pair, apart
# -------------

def mv.o(-kd: List<&2, Cd.Def>, -t2: Cd.Step, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +es: Gh.G, +tree: Bool, +ds: List<&2, Nv.Pend>, -o: Nv.Mode, -o2: Nv.Mode, -vs: Cd.Val, -p: Cd.Val, -kf: List<&2, Cd.Frame>, e: {o == o2 : Nv.Mode},
  g: K.KR1(kd, So(MO(sg, k, h, m, es, tree, ds, o2), vs, p, kf), t2)) -> K.KR(kd, So(MO(sg, k, h, m, es, tree, ds, o), vs, p, kf), t2):
  %Equal.sym(Nv.Mode, o, o2, e) : K.KR(kd, So(MO(sg, k, h, m, es, tree, ds, _), vs, p, kf), t2)
  K.kr.of1(kd, So(MO(sg, k, h, m, es, tree, ds, o2), vs, p, kf), t2, g)

def tw.dead(r: Bk.Quan, +sg: Nm.Trie<Nv.Sig>, -kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +es: Gh.G, +tree: Bool, +t: Bool, +a: Gh.G, +b: Gh.G, +xs: List<&2, Pd.AI>, +kf: List<&2, Cd.Frame>, -q: Bk.Quan,
  eo: {Nv.Mat.mode(Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.fields(h)) == Nv.Mode.two{} : Nv.Mode}, hd: {Cd.Quan.is_dead(r) == True{} : Bool}) -> K.KR(kd, Pd.stP(sg, Bk.Term.Mat{k, h, m}, es, tree, Pd.Pn.two{t, q, r, a, b, xs}, kf), Cd.Step.stuck{}):
  match r:
    case Bk.Quan.Q0{}:
      +rest = Pd.sdx(xs)
      +oh = Pd.OU(sg, h, es, tree, Con{Nv.Pend.arg{t}, rest})
      +om = Pd.OU(sg, m, es, tree, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}})
      mv.o(kd, Cd.Step.stuck{}, sg, k, h, m, es, tree, Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.mode(Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.fields(h)), Nv.Mode.two{}, Gh.val(sg, es), Pd.pl(sg, Pd.Pn.two{t, q, Bk.Quan.Q0{}, a, b, xs}), kf, eo,
        M.mat.two.stuck(t, rest, k, oh, om, kd, Gh.val(sg, a), Gh.val(sg, b), Pd.plx(sg, xs), Gh.val(sg, es), kf))
    case Bk.Quan.Q1{}:
      K.ff(K.KR(kd, Pd.stP(sg, Bk.Term.Mat{k, h, m}, es, tree, Pd.Pn.two{t, q, Bk.Quan.Q1{}, a, b, xs}, kf), Cd.Step.stuck{}), hd)
    case Bk.Quan.Q2{}:
      K.ff(K.KR(kd, Pd.stP(sg, Bk.Term.Mat{k, h, m}, es, tree, Pd.Pn.two{t, q, Bk.Quan.Q2{}, a, b, xs}, kf), Cd.Step.stuck{}), hd)

# the first component is a label
def k.mat.tw.lab(hit: Bool, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +j: List<&2, Word(8n)>, +b: Gh.G, +xs: List<&2, Pd.AI>,
  +eo: {Nv.Mat.mode(Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.fields(h)) == Nv.Mode.two{} : Nv.Mode}, +hs: Gh.wf(es, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hd: {Cd.Quan.is_dead(r) == False{} : Bool}, +hx: Pd.IOk(tree, t, El.Quan.fld(r, q), Gh.G.lab{j}, ds),
  +hr: Pd.XOk(Con{Pd.AI{t, q, b}, xs}, tree, ds), +ej: {Sd.Name.is_eq(j, k) == hit : Bool}, fh: Kt.IH(h, ds, sg, kd, tree, kf, F), fm: Kt.IH(m, ds, sg, kd, tree, kf, F)) -> Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Mat{k, h, m}, es, Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}, w):
  match hit:
    case True{}:
      +rest = Pd.sdx(xs)
      +oh = Pd.OU(sg, h, es, tree, Con{Nv.Pend.arg{t}, rest})
      +om = Pd.OU(sg, m, es, tree, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}})
      +t2 = So(oh, Gh.val(sg, es), N.ar(False{}, Gh.val(sg, b), Pd.plx(sg, xs)), kf)
      Kt.kw.map(sg, kf, tree, ds, kd, Pd.stP(sg, Bk.Term.Mat{k, h, m}, es, tree, Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}, kf), El.Term.spine(Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}), El.Term.subst(Bk.Term.Mat{k, h, m}, Gh.te(es), 0n)), w, W.WP(Bk.Term.Mat{k, h, m}, Gh.te(es), Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs})), Pd.stP(sg, h, es, tree, Pd.Pn.args{Con{Pd.AI{t, q, b}, xs}}, kf), El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, b}, xs}}), El.Term.subst(h, Gh.te(es), 0n)), Kt.uwP(h, es, Pd.Pn.args{Con{Pd.AI{t, q, b}, xs}}, F), W.WP(h, Gh.te(es), Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, b}, xs}})), F,
        st.b(kd, Pd.stP(sg, Bk.Term.Mat{k, h, m}, es, tree, Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}, kf), Nv.Out.code(oh), P.pick(N.ms(oh), Gh.val(sg, es)), kf, Gh.val(sg, b), Pd.plx(sg, xs), Cd.Quan.is_dead(q), hq, mv.o(kd, t2, sg, k, h, m, es, tree, Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.mode(Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.fields(h)), Nv.Mode.two{}, Gh.val(sg, es), Pd.pl(sg, Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}), kf, eo, M.mat.two.hit(r, t, rest, k, oh, om, kd, j, Gh.val(sg, b), Pd.plx(sg, xs), Gh.val(sg, es), kf, hd, ej))),
        Kt.lk.es(tree, ds, El.Term.spine(Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}), El.Term.subst(Bk.Term.Mat{k, h, m}, Gh.te(es), 0n)), w, W.WP(Bk.Term.Mat{k, h, m}, Gh.te(es), Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs})), El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, b}, xs}}), El.Term.subst(h, Gh.te(es), 0n)), Kt.uwP(h, es, Pd.Pn.args{Con{Pd.AI{t, q, b}, xs}}, F), W.WP(h, Gh.te(es), Pd.ag(Pd.Pn.args{Con{Pd.AI{t, q, b}, xs}})), Ev.mat.hit(tree, ds, k, h, m, Gh.te(es), El.Quan.fld(r, q), j, Pd.agx(Con{Pd.AI{t, q, b}, xs}), Pd.live.of(El.Quan.fld(r, q), Kj.fld.live(r, q, hq, hd)), ej, Kt.vx.of(tree, t, El.Quan.fld(r, q), Gh.G.lab{j}, ds, hx))),
        fh(es, Pd.Pn.args{Con{Pd.AI{t, q, b}, xs}}, hs, hr, {==}))
    case False{}:
      +rest = Pd.sdx(xs)
      +oh = Pd.OU(sg, h, es, tree, Con{Nv.Pend.arg{t}, rest})
      +om = Pd.OU(sg, m, es, tree, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}})
      +t2 = So(om, Gh.val(sg, es), N.ar(False{}, Cd.Val.lab{j}, N.ar(False{}, Gh.val(sg, b), Pd.plx(sg, xs))), kf)
      Kt.kw.map(sg, kf, tree, ds, kd, Pd.stP(sg, Bk.Term.Mat{k, h, m}, es, tree, Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}, kf), El.Term.spine(Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}), El.Term.subst(Bk.Term.Mat{k, h, m}, Gh.te(es), 0n)), w, W.WP(Bk.Term.Mat{k, h, m}, Gh.te(es), Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs})), Pd.stP(sg, m, es, tree, Pd.Pn.args{Con{Pd.AI{t, El.Quan.fld(r, q), Gh.G.lab{j}}, Con{Pd.AI{t, q, b}, xs}}}, kf), El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{t, El.Quan.fld(r, q), Gh.G.lab{j}}, Con{Pd.AI{t, q, b}, xs}}}), El.Term.subst(m, Gh.te(es), 0n)), Kt.uwP(m, es, Pd.Pn.args{Con{Pd.AI{t, El.Quan.fld(r, q), Gh.G.lab{j}}, Con{Pd.AI{t, q, b}, xs}}}, F), W.WP(m, Gh.te(es), Pd.ag(Pd.Pn.args{Con{Pd.AI{t, El.Quan.fld(r, q), Gh.G.lab{j}}, Con{Pd.AI{t, q, b}, xs}}})), F,
        st.ab(kd, Pd.stP(sg, Bk.Term.Mat{k, h, m}, es, tree, Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}, kf), Nv.Out.code(om), P.pick(N.ms(om), Gh.val(sg, es)), kf, Cd.Val.lab{j}, Gh.val(sg, b), Pd.plx(sg, xs), Cd.Quan.is_dead(q), Cd.Quan.is_dead(El.Quan.fld(r, q)), hq, Kj.fld.live(r, q, hq, hd), mv.o(kd, t2, sg, k, h, m, es, tree, Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.mode(Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.fields(h)), Nv.Mode.two{}, Gh.val(sg, es), Pd.pl(sg, Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}), kf, eo, M.mat.two.miss(r, t, rest, k, oh, om, kd, j, Gh.val(sg, b), Pd.plx(sg, xs), Gh.val(sg, es), kf, hd, ej))),
        Kt.lk.es(tree, ds, El.Term.spine(Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}), El.Term.subst(Bk.Term.Mat{k, h, m}, Gh.te(es), 0n)), w, W.WP(Bk.Term.Mat{k, h, m}, Gh.te(es), Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs})), El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{t, El.Quan.fld(r, q), Gh.G.lab{j}}, Con{Pd.AI{t, q, b}, xs}}}), El.Term.subst(m, Gh.te(es), 0n)), Kt.uwP(m, es, Pd.Pn.args{Con{Pd.AI{t, El.Quan.fld(r, q), Gh.G.lab{j}}, Con{Pd.AI{t, q, b}, xs}}}, F), W.WP(m, Gh.te(es), Pd.ag(Pd.Pn.args{Con{Pd.AI{t, El.Quan.fld(r, q), Gh.G.lab{j}}, Con{Pd.AI{t, q, b}, xs}}})), Ev.mat.miss(tree, ds, k, h, m, Gh.te(es), El.Quan.fld(r, q), j, Pd.agx(Con{Pd.AI{t, q, b}, xs}), Pd.live.of(El.Quan.fld(r, q), Kj.fld.live(r, q, hq, hd)), ej, Kt.vx.of(tree, t, El.Quan.fld(r, q), Gh.G.lab{j}, ds, hx))),
        fm(es, Pd.Pn.args{Con{Pd.AI{t, El.Quan.fld(r, q), Gh.G.lab{j}}, Con{Pd.AI{t, q, b}, xs}}}, hs, (hx, hr), {==}))

def k.mat.tw(dr: Bool, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +b: Gh.G, +xs: List<&2, Pd.AI>, v: G2.LV<sg, a>,
  +eo: {Nv.Mat.mode(Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.fields(h)) == Nv.Mode.two{} : Nv.Mode}, +hs: Gh.wf(es, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hd: {Cd.Quan.is_dead(r) == dr : Bool}, +hx: Pd.IOk(tree, t, El.Quan.fld(r, q), a, ds),
  +hr: Pd.XOk(Con{Pd.AI{t, q, b}, xs}, tree, ds), fh: Kt.IH(h, ds, sg, kd, tree, kf, F), fm: Kt.IH(m, ds, sg, kd, tree, kf, F)) -> Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Mat{k, h, m}, es, Pd.Pn.two{t, q, r, a, b, xs}, w):
  match dr v:
    case True{} _:
      Kt.KW.none{tw.dead(r, sg, kd, k, h, m, es, tree, t, a, b, xs, kf, q, eo, hd),
        Ev.mat.no(tree, ds, k, h, m, Gh.te(es), El.Quan.fld(r, q), Gh.tm(a), Pd.agx(Con{Pd.AI{t, q, b}, xs}),
          Kj.and.dead(El.Quan.fld(r, q), G2.isL(Gh.tm(a)), Equal.trans(Bool, Cd.Quan.is_dead(El.Quan.fld(r, q)), Cd.Quan.is_dead(r), True{}, Equal.sym(Bool, Cd.Quan.is_dead(r), Cd.Quan.is_dead(El.Quan.fld(r, q)), Pd.dead.fld(r, q, hq)), hd)), Kt.vx.of(tree, t, El.Quan.fld(r, q), a, ds, hx))}
    case False{} G2.LV.no{+ht, hv}:
      +rest = Pd.sdx(xs)
      +oh = Pd.OU(sg, h, es, tree, Con{Nv.Pend.arg{t}, rest})
      +om = Pd.OU(sg, m, es, tree, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}})
      Kt.KW.none{mv.o(kd, Cd.Step.stuck{}, sg, k, h, m, es, tree, Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.mode(Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.fields(h)), Nv.Mode.two{}, Gh.val(sg, es), Pd.pl(sg, Pd.Pn.two{t, q, r, a, b, xs}), kf, eo,
          M.mat.two.nl(r, t, rest, k, oh, om, kd, Gh.val(sg, a), Gh.val(sg, b), Pd.plx(sg, xs), Gh.val(sg, es), kf, hd, hv)),
        Ev.mat.no(tree, ds, k, h, m, Gh.te(es), El.Quan.fld(r, q), Gh.tm(a), Pd.agx(Con{Pd.AI{t, q, b}, xs}),
          Kj.and.no(El.Quan.live(El.Quan.fld(r, q)), G2.isL(Gh.tm(a)), El.Quan.live(El.Quan.fld(r, q)), ht, {==}), Kt.vx.of(tree, t, El.Quan.fld(r, q), a, ds, hx))}
    case False{} G2.LV.lab{+j, +e}:
      %e : Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Mat{k, h, m}, es, Pd.Pn.two{t, q, r, _, b, xs}, w)
      k.mat.tw.lab(Sd.Name.is_eq(j, k), ds, sg, kd, tree, kf, F, w, es, k, h, m, t, q, r, j, b, xs, eo, hs, hq, hd, (%Equal.sym(Gh.G, Gh.G.lab{j}, a, e) : Pd.IOk(tree, t, El.Quan.fld(r, q), _, ds); hx : Pd.IOk(tree, t, El.Quan.fld(r, q), a, ds)), hr, {==}, fh, fm)
