# Naive: the walk of a case tree by the machine: Mat, on a constructor
# =====================================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./pick.bend as P
import ./nodes2.bend as M
import ./nodes3.bend as N3
import ./ghost.bend as Gh
import ./ghost2.bend as G2
import ./walk.bend as W
import ./evn.bend as Ev
import ./pend.bend as Pd
import ./kwt.bend as Kt
import ../../../Wasm/proofs/run_names.bend as Rn
import ./kwj.bend as Kj
import ./flds.bend as Fl
import ./flds2.bend as F2
import ./kwm.bend as Km

def flen.llen(fs: List<&2, Pd.FI>, -sg: Nm.Trie<Nv.Sig>) -> {N3.llen(Pd.fvs(sg, fs)) == Pd.flen(fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{Pd.FI{_, +a}, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, N3.llen(Pd.fvs(sg, rest)), Pd.flen(rest), flen.llen(rest, sg))

# the machine finds the n fields
def mv.case.go(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +es: Gh.G, +tree: Bool, +t: Bool, +r: Bk.Quan, +j: List<&2, Word(8n)>, +b: Gh.G, +fs: List<&2, Pd.FI>, +xs: List<&2, Pd.AI>, +kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>, +n: Nat,
  +en: {N3.llen(Pd.fvs(sg, fs)) == n : Nat}, hd: {Cd.Quan.is_dead(r) == False{} : Bool}, ej: {Sd.Name.is_eq(j, k) == True{} : Bool},
  ev: {Cd.Val.fields(n, Gh.val(sg, b)) == Some{N3.fds(Pd.fvs(sg, fs), Cd.Val.nil{})} : Maybe<&2, Cd.Val>}) ->
  K.KR1(kd, Km.So(Km.MO(sg, k, h, m, es, tree, Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mode.case{n}), Gh.val(sg, es), Cd.Val.con{Cd.Val.tup{r, Cd.Val.lab{j}, Gh.val(sg, b)}, Pd.plx(sg, xs)}, kf),
    Km.So(Pd.OU(sg, h, es, tree, Con{Nv.Pend.fields{n, t}, Pd.sdx(xs)}), Gh.val(sg, es), N3.fds(Pd.fvs(sg, fs), Pd.plx(sg, xs)), kf)):
  +W = Pd.fvs(sg, fs)
  +rest = Pd.sdx(xs)
  +oh = Pd.OU(sg, h, es, tree, Con{Nv.Pend.fields{N3.llen(W), t}, rest})
  +om = Pd.OU(sg, m, es, tree, Con{Nv.Pend.two{t}, Pd.sdx(xs)})
  %en : K.KR1(kd, Km.So(Km.MO(sg, k, h, m, es, tree, Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mode.case{_}), Gh.val(sg, es), Cd.Val.con{Cd.Val.tup{r, Cd.Val.lab{j}, Gh.val(sg, b)}, Pd.plx(sg, xs)}, kf),
    Km.So(Pd.OU(sg, h, es, tree, Con{Nv.Pend.fields{_, t}, Pd.sdx(xs)}), Gh.val(sg, es), N3.fds(W, Pd.plx(sg, xs)), kf))
  N3.mat.case.hit(r, t, rest, k, W, oh, om, kd, j, Gh.val(sg, b), Pd.plx(sg, xs), Gh.val(sg, es), kf, hd, ej,
    (%Equal.sym(Nat, N3.llen(W), n, en) : {Cd.Val.fields(_, Gh.val(sg, b)) == Some{N3.fds(W, Cd.Val.nil{})} : Maybe<&2, Cd.Val>}; ev : {Cd.Val.fields(n, Gh.val(sg, b)) == Some{N3.fds(W, Cd.Val.nil{})} : Maybe<&2, Cd.Val>}))

# the case, on its fields
def k.mat.flds(+ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +j: List<&2, Word(8n)>, +b: Gh.G, +xs: List<&2, Pd.AI>, +fs: List<&2, Pd.FI>,
  +eo: {Nv.Mat.mode(Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.fields(h)) == Nv.Mode.case{Pd.flen(fs)} : Nv.Mode}, +em: {Nv.Mat.fields(h) == Some{Pd.flen(fs)} : Maybe<&2, Nat>},
  +hs: Gh.wf(es, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hd: {Cd.Quan.is_dead(r) == False{} : Bool}, +hx: Pd.IOk(tree, t, El.Quan.fld(r, q), Gh.G.lab{j}, ds), +hr: Pd.XOk(xs, tree, ds),
  +ej: {Sd.Name.is_eq(j, k) == True{} : Bool}, +ev: {Cd.Val.fields(Pd.flen(fs), Gh.val(sg, b)) == Some{N3.fds(Pd.fvs(sg, fs), Cd.Val.nil{})} : Maybe<&2, Cd.Val>}, +et: {Pd.bt(fs) == Gh.tm(b) : Bk.Term}, +hf: Pd.FOk(fs, tree, t, ds),
  fh: Kt.IH(h, ds, sg, kd, tree, kf, F)) -> Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Mat{k, h, m}, es, Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}, w):
  +t2 = Km.So(Pd.OU(sg, h, es, tree, Con{Nv.Pend.fields{Pd.flen(fs), t}, Pd.sdx(xs)}), Gh.val(sg, es), N3.fds(Pd.fvs(sg, fs), Pd.plx(sg, xs)), kf)
  Kt.kw.map(sg, kf, tree, ds, kd, Pd.stP(sg, Bk.Term.Mat{k, h, m}, es, tree, Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}, kf), El.Term.spine(Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}), El.Term.subst(Bk.Term.Mat{k, h, m}, Gh.te(es), 0n)), w, W.WP(Bk.Term.Mat{k, h, m}, Gh.te(es), Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs})), Pd.stP(sg, h, es, tree, Pd.Pn.fds{t, q, fs, xs}, kf), El.Term.spine(Pd.ag(Pd.Pn.fds{t, q, fs, xs}), El.Term.subst(h, Gh.te(es), 0n)), Kt.uwP(h, es, Pd.Pn.fds{t, q, fs, xs}, F), W.WP(h, Gh.te(es), Pd.ag(Pd.Pn.fds{t, q, fs, xs})), F,
        Km.mv.o(kd, t2, sg, k, h, m, es, tree, Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.mode(Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.fields(h)), Nv.Mode.case{Pd.flen(fs)}, Gh.val(sg, es), Pd.pl(sg, Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}), kf, eo, mv.case.go(sg, k, h, m, es, tree, t, r, j, b, fs, xs, kd, kf, Pd.flen(fs), flen.llen(fs, sg), hd, ej, ev)),
        Kt.lk.es(tree, ds, El.Term.spine(Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}), El.Term.subst(Bk.Term.Mat{k, h, m}, Gh.te(es), 0n)), w, W.WP(Bk.Term.Mat{k, h, m}, Gh.te(es), Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs})), El.Term.spine(Pd.ag(Pd.Pn.fds{t, q, fs, xs}), El.Term.subst(h, Gh.te(es), 0n)), Kt.uwP(h, es, Pd.Pn.fds{t, q, fs, xs}, F), W.WP(h, Gh.te(es), Pd.ag(Pd.Pn.fds{t, q, fs, xs})), (%Equal.sym(Bk.Term, Pd.bt(fs), Gh.tm(b), et) : Ev.ES(tree, ds, El.Term.spine(Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}), El.Term.subst(Bk.Term.Mat{k, h, m}, Gh.te(es), 0n)), W.WP(Bk.Term.Mat{k, h, m}, Gh.te(es), Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs})), El.Term.spine(Con{El.Arg{q, _}, Pd.agx(xs)}, El.Term.subst(h, Gh.te(es), 0n)), W.WP(h, Gh.te(es), Con{El.Arg{q, _}, Pd.agx(xs)})); Ev.mat.hit(tree, ds, k, h, m, Gh.te(es), El.Quan.fld(r, q), j, Pd.agx(Con{Pd.AI{t, q, b}, xs}), Pd.live.of(El.Quan.fld(r, q), Kj.fld.live(r, q, hq, hd)), ej, Kt.vx.of(tree, t, El.Quan.fld(r, q), Gh.G.lab{j}, ds, hx)) : Ev.ES(tree, ds, El.Term.spine(Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}), El.Term.subst(Bk.Term.Mat{k, h, m}, Gh.te(es), 0n)), W.WP(Bk.Term.Mat{k, h, m}, Gh.te(es), Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs})), El.Term.spine(Con{El.Arg{q, Gh.tm(b)}, Pd.agx(xs)}, El.Term.subst(h, Gh.te(es), 0n)), W.WP(h, Gh.te(es), Con{El.Arg{q, Gh.tm(b)}, Pd.agx(xs)})))),
        fh(es, Pd.Pn.fds{t, q, fs, xs}, hs, (hq, hf, hr), em))

# the first component is a label
def k.mat.cs.lab(hit: Bool, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +j: List<&2, Word(8n)>, +b: Gh.G, +xs: List<&2, Pd.AI>, +n: Nat, v: F2.FV<sg, ds, tree, t, n, b>,
  +eo: {Nv.Mat.mode(Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.fields(h)) == Nv.Mode.case{n} : Nv.Mode}, +em: {Nv.Mat.fields(h) == Some{n} : Maybe<&2, Nat>},
  +hs: Gh.wf(es, ds), +hp: Pd.POk(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}, tree, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hd: {Cd.Quan.is_dead(r) == False{} : Bool}, +hx: Pd.IOk(tree, t, El.Quan.fld(r, q), Gh.G.lab{j}, ds),
  +hb: Pd.IOk(tree, t, q, b, ds), +hr: Pd.XOk(xs, tree, ds),
  +ej: {Sd.Name.is_eq(j, k) == hit : Bool}, fh: Kt.IH(h, ds, sg, kd, tree, kf, F), fm: Kt.IH(m, ds, sg, kd, tree, kf, F)) -> Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Mat{k, h, m}, es, Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}, w):
  match hit v:
    case False{} _:
      +rest = Pd.sdx(xs)
      +oh = Pd.OU(sg, h, es, tree, Con{Nv.Pend.fields{n, t}, rest})
      +om = Pd.OU(sg, m, es, tree, Con{Nv.Pend.two{t}, Pd.sdx(xs)})
      Kt.kw.map(sg, kf, tree, ds, kd, Pd.stP(sg, Bk.Term.Mat{k, h, m}, es, tree, Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}, kf), El.Term.spine(Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}), El.Term.subst(Bk.Term.Mat{k, h, m}, Gh.te(es), 0n)), w, W.WP(Bk.Term.Mat{k, h, m}, Gh.te(es), Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs})), Pd.stP(sg, m, es, tree, Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}, kf), El.Term.spine(Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}), El.Term.subst(m, Gh.te(es), 0n)), Kt.uwP(m, es, Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}, F), W.WP(m, Gh.te(es), Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs})), F,
        Km.mv.o(kd, Pd.stP(sg, m, es, tree, Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}, kf), sg, k, h, m, es, tree, Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.mode(Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.fields(h)), Nv.Mode.case{n}, Gh.val(sg, es), Pd.pl(sg, Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}), kf, eo, N3.mat.case.miss(r, t, rest, k, n, oh, om, kd, j, Gh.val(sg, b), Pd.plx(sg, xs), Gh.val(sg, es), kf, hd, ej)),
        Kt.lk.es(tree, ds, El.Term.spine(Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}), El.Term.subst(Bk.Term.Mat{k, h, m}, Gh.te(es), 0n)), w, W.WP(Bk.Term.Mat{k, h, m}, Gh.te(es), Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs})), El.Term.spine(Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}), El.Term.subst(m, Gh.te(es), 0n)), Kt.uwP(m, es, Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}, F), W.WP(m, Gh.te(es), Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs})), Ev.mat.miss(tree, ds, k, h, m, Gh.te(es), El.Quan.fld(r, q), j, Pd.agx(Con{Pd.AI{t, q, b}, xs}), Pd.live.of(El.Quan.fld(r, q), Kj.fld.live(r, q, hq, hd)), ej, Kt.vx.of(tree, t, El.Quan.fld(r, q), Gh.G.lab{j}, ds, hx))),
        fm(es, Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}, hs, hp, {==}))
    case True{} F2.FV.no{+ef}:
      +rest = Pd.sdx(xs)
      +oh = Pd.OU(sg, h, es, tree, Con{Nv.Pend.fields{n, t}, rest})
      +om = Pd.OU(sg, m, es, tree, Con{Nv.Pend.two{t}, Pd.sdx(xs)})
      Kt.KW.none{Km.mv.o(kd, Cd.Step.stuck{}, sg, k, h, m, es, tree, Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.mode(Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.fields(h)), Nv.Mode.case{n}, Gh.val(sg, es), Pd.pl(sg, Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}), kf, eo,
          N3.mat.case.none(r, t, rest, k, n, oh, om, kd, j, Gh.val(sg, b), Pd.plx(sg, xs), Gh.val(sg, es), kf, hd, ej, ef)),
        Fl.en.es(tree, ds, El.Term.spine(Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs}), El.Term.subst(Bk.Term.Mat{k, h, m}, Gh.te(es), 0n)), W.WP(Bk.Term.Mat{k, h, m}, Gh.te(es), Pd.ag(Pd.Pn.two{t, q, r, Gh.G.lab{j}, b, xs})), El.Term.spine(Con{El.Arg{q, Gh.tm(b)}, Pd.agx(xs)}, El.Term.subst(h, Gh.te(es), 0n)), W.WP(h, Gh.te(es), Con{El.Arg{q, Gh.tm(b)}, Pd.agx(xs)}),
          Ev.mat.hit(tree, ds, k, h, m, Gh.te(es), El.Quan.fld(r, q), j, Pd.agx(Con{Pd.AI{t, q, b}, xs}), Pd.live.of(El.Quan.fld(r, q), Kj.fld.live(r, q, hq, hd)), ej, Kt.vx.of(tree, t, El.Quan.fld(r, q), Gh.G.lab{j}, ds, hx)),
          F2.nofld(h, sg, tree, ds, Gh.te(es), t, q, b, Pd.agx(xs), n, hq, hb, em, ef))}
    case True{} F2.FV.ok{+fs, +el, +ev, +et, +hf}:
      k.mat.flds(ds, sg, kd, tree, kf, F, w, es, k, h, m, t, q, r, j, b, xs, fs,
        (%Equal.sym(Nat, Pd.flen(fs), n, el) : {Nv.Mat.mode(Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.fields(h)) == Nv.Mode.case{_} : Nv.Mode}; eo : {Nv.Mat.mode(Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.fields(h)) == Nv.Mode.case{n} : Nv.Mode}),
        (%Equal.sym(Nat, Pd.flen(fs), n, el) : {Nv.Mat.fields(h) == Some{_} : Maybe<&2, Nat>}; em : {Nv.Mat.fields(h) == Some{n} : Maybe<&2, Nat>}),
        hs, hq, hd, hx, hr, ej, ev, et, hf, fh)

def bad.dead(d: Bool, -l: Bool, h: {d == True{} : Bool}) -> {Bool.or(d, Bool.not(l)) == True{} : Bool}:
  match d:
    case True{}:
      {==}
    case False{}:
      K.ff({Bool.or(False{}, Bool.not(l)) == True{} : Bool}, h)

def bad.nl(d: Bool, l: Bool, h: {l == False{} : Bool}) -> {Bool.or(d, Bool.not(l)) == True{} : Bool}:
  match d l:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      K.ft({False{} == True{} : Bool}, h)

def k.mat.cs(dr: Bool, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +b: Gh.G, +xs: List<&2, Pd.AI>, +n: Nat, v: G2.LV<sg, a>,
  +eo: {Nv.Mat.mode(Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.fields(h)) == Nv.Mode.case{n} : Nv.Mode}, +em: {Nv.Mat.fields(h) == Some{n} : Maybe<&2, Nat>},
  +hs: Gh.wf(es, ds), +hp: Pd.POk(Pd.Pn.two{t, q, r, a, b, xs}, tree, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hd: {Cd.Quan.is_dead(r) == dr : Bool}, +hx: Pd.IOk(tree, t, El.Quan.fld(r, q), a, ds),
  +hb: Pd.IOk(tree, t, q, b, ds), +hr: Pd.XOk(xs, tree, ds), fh: Kt.IH(h, ds, sg, kd, tree, kf, F), fm: Kt.IH(m, ds, sg, kd, tree, kf, F)) -> Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Mat{k, h, m}, es, Pd.Pn.two{t, q, r, a, b, xs}, w):
  match dr v:
    case True{} _:
      +rest = Pd.sdx(xs)
      +oh = Pd.OU(sg, h, es, tree, Con{Nv.Pend.fields{n, t}, rest})
      +om = Pd.OU(sg, m, es, tree, Con{Nv.Pend.two{t}, Pd.sdx(xs)})
      Kt.KW.none{Km.mv.o(kd, Cd.Step.stuck{}, sg, k, h, m, es, tree, Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.mode(Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.fields(h)), Nv.Mode.case{n}, Gh.val(sg, es), Pd.pl(sg, Pd.Pn.two{t, q, r, a, b, xs}), kf, eo,
          N3.mat.case.stuck(r, t, rest, k, n, oh, om, kd, Gh.val(sg, a), Gh.val(sg, b), Pd.plx(sg, xs), Gh.val(sg, es), kf, bad.dead(Cd.Quan.is_dead(r), M.is_lab(Gh.val(sg, a)), hd))),
        Ev.mat.no(tree, ds, k, h, m, Gh.te(es), El.Quan.fld(r, q), Gh.tm(a), Pd.agx(Con{Pd.AI{t, q, b}, xs}),
          Kj.and.dead(El.Quan.fld(r, q), G2.isL(Gh.tm(a)), Equal.trans(Bool, Cd.Quan.is_dead(El.Quan.fld(r, q)), Cd.Quan.is_dead(r), True{}, Equal.sym(Bool, Cd.Quan.is_dead(r), Cd.Quan.is_dead(El.Quan.fld(r, q)), Pd.dead.fld(r, q, hq)), hd)), Kt.vx.of(tree, t, El.Quan.fld(r, q), a, ds, hx))}
    case False{} G2.LV.no{+ht, hv}:
      +rest = Pd.sdx(xs)
      +oh = Pd.OU(sg, h, es, tree, Con{Nv.Pend.fields{n, t}, rest})
      +om = Pd.OU(sg, m, es, tree, Con{Nv.Pend.two{t}, Pd.sdx(xs)})
      Kt.KW.none{Km.mv.o(kd, Cd.Step.stuck{}, sg, k, h, m, es, tree, Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.mode(Con{Nv.Pend.two{t}, Pd.sdx(xs)}, Nv.Mat.fields(h)), Nv.Mode.case{n}, Gh.val(sg, es), Pd.pl(sg, Pd.Pn.two{t, q, r, a, b, xs}), kf, eo,
          N3.mat.case.stuck(r, t, rest, k, n, oh, om, kd, Gh.val(sg, a), Gh.val(sg, b), Pd.plx(sg, xs), Gh.val(sg, es), kf, bad.nl(Cd.Quan.is_dead(r), M.is_lab(Gh.val(sg, a)), hv))),
        Ev.mat.no(tree, ds, k, h, m, Gh.te(es), El.Quan.fld(r, q), Gh.tm(a), Pd.agx(Con{Pd.AI{t, q, b}, xs}),
          Kj.and.no(El.Quan.live(El.Quan.fld(r, q)), G2.isL(Gh.tm(a)), El.Quan.live(El.Quan.fld(r, q)), ht, {==}), Kt.vx.of(tree, t, El.Quan.fld(r, q), a, ds, hx))}
    case False{} G2.LV.lab{+j, +e}:
      %e : Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Mat{k, h, m}, es, Pd.Pn.two{t, q, r, _, b, xs}, w)
      k.mat.cs.lab(Sd.Name.is_eq(j, k), ds, sg, kd, tree, kf, F, w, es, k, h, m, t, q, r, j, b, xs, n, F2.fv(n, b, sg, ds, tree, t, Kt.iok.q1(tree, t, q, b, ds, hq, hb)), eo, em, hs,
        (%Equal.sym(Gh.G, Gh.G.lab{j}, a, e) : Pd.POk(Pd.Pn.two{t, q, r, _, b, xs}, tree, ds); hp : Pd.POk(Pd.Pn.two{t, q, r, a, b, xs}, tree, ds)), hq, hd,
        (%Equal.sym(Gh.G, Gh.G.lab{j}, a, e) : Pd.IOk(tree, t, El.Quan.fld(r, q), _, ds); hx : Pd.IOk(tree, t, El.Quan.fld(r, q), a, ds)), hb, hr, {==}, fh, fm)

# All arguments
# -------------

def mode.eq(-few: Bool, +n: Nat, -t: Bool, -rest: List<&2, Nv.Pend>, -mf: Maybe<&2, Nat>, em: {mf == Some{n} : Maybe<&2, Nat>}, ew: {Nat.is_lt(n, 16n) == few : Bool}) ->
  {Nv.Mat.mode(Con{Nv.Pend.two{t}, rest}, mf) == Nv.Mat.mode.case(few, n) : Nv.Mode}:
  %Equal.sym(Maybe<&2, Nat>, mf, Some{n}, em) : {Nv.Mat.mode(Con{Nv.Pend.two{t}, rest}, _) == Nv.Mat.mode.case(few, n) : Nv.Mode}
  %ew : {Nv.Mat.mode.case(Nat.is_lt(n, 16n), n) == Nv.Mat.mode.case(_, n) : Nv.Mode}
  {==}

def k.mat.some(few: Bool, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +b: Gh.G, +xs: List<&2, Pd.AI>, +n: Nat, +ew: {Nat.is_lt(n, 16n) == few : Bool},
  +em: {Nv.Mat.fields(h) == Some{n} : Maybe<&2, Nat>}, +hs: Gh.wf(es, ds), +hp: Pd.POk(Pd.Pn.two{t, q, r, a, b, xs}, tree, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hx: Pd.IOk(tree, t, El.Quan.fld(r, q), a, ds), +hb: Pd.IOk(tree, t, q, b, ds), +hr: Pd.XOk(xs, tree, ds),
  fh: Kt.IH(h, ds, sg, kd, tree, kf, F), fm: Kt.IH(m, ds, sg, kd, tree, kf, F)) -> Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Mat{k, h, m}, es, Pd.Pn.two{t, q, r, a, b, xs}, w):
  match few:
    case True{}:
      (+hv, +hw) = hx
      k.mat.cs(Cd.Quan.is_dead(r), ds, sg, kd, tree, kf, F, w, es, k, h, m, t, q, r, a, b, xs, n, G2.lv(a, sg, ds, hw), mode.eq(True{}, n, t, Pd.sdx(xs), Nv.Mat.fields(h), em, ew), em, hs, hp, hq, {==}, (hv, hw), hb, hr, fh, fm)
    case False{}:
      (+hv, +hw) = hx
      Km.k.mat.tw(Cd.Quan.is_dead(r), ds, sg, kd, tree, kf, F, w, es, k, h, m, t, q, r, a, b, xs, G2.lv(a, sg, ds, hw), mode.eq(False{}, n, t, Pd.sdx(xs), Nv.Mat.fields(h), em, ew), hs, hq, {==}, (hv, hw), (hb, hr), fh, fm)

def k.mat.two(mf: Maybe<&2, Nat>, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +b: Gh.G, +xs: List<&2, Pd.AI>,
  +em: {Nv.Mat.fields(h) == mf : Maybe<&2, Nat>}, +hs: Gh.wf(es, ds), +hp: Pd.POk(Pd.Pn.two{t, q, r, a, b, xs}, tree, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +h3: Pd.XOk(Pd.flat(Pd.Pn.two{t, q, r, a, b, xs}), tree, ds), fh: Kt.IH(h, ds, sg, kd, tree, kf, F), fm: Kt.IH(m, ds, sg, kd, tree, kf, F)) -> Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Mat{k, h, m}, es, Pd.Pn.two{t, q, r, a, b, xs}, w):
  match mf:
    case None{}:
      ((+hv, +hw), hr) = h3
      Km.k.mat.tw(Cd.Quan.is_dead(r), ds, sg, kd, tree, kf, F, w, es, k, h, m, t, q, r, a, b, xs, G2.lv(a, sg, ds, hw), (%Equal.sym(Maybe<&2, Nat>, Nv.Mat.fields(h), None{}, em) : {Nv.Mat.mode(Con{Nv.Pend.two{t}, Pd.sdx(xs)}, _) == Nv.Mode.two{} : Nv.Mode}; {==}), hs, hq, {==}, (hv, hw), hr, fh, fm)
    case Some{+n}:
      ((+hv, +hw), +hb, +hr) = h3
      k.mat.some(Nat.is_lt(n, 16n), ds, sg, kd, tree, kf, F, w, es, k, h, m, t, q, r, a, b, xs, n, {==}, em, hs, hp, hq, (hv, hw), hb, hr, fh, fm)

def fit.zero.go(n: Nat, -m: Bk.Term, -k: List<&2, Word(8n)>, -G: Type, h: K.P2({Bk.Term.Efq{} == m : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == 1n+n : Nat}))) -> G:
  (_, _, e) = h
  P.nat.zs(G, n, e)

def fit.unit(m: Bk.Term, +k: List<&2, Word(8n)>, +h: Bk.Term, e: {Nv.Mat.fields(Bk.Term.Mat{k, h, m}) == Some{0n} : Maybe<&2, Nat>}) -> {Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}:
  K.p2.fst({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == 0n : Nat}, K.p2.snd({Bk.Term.Efq{} == m : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == 0n : Nat}), Fl.fl.mat(m, k, h, 0n, e)))

def unit.eq(+k: List<&2, Word(8n)>, ek: {Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}) -> {Sd.Name.is_eq(Cd.Name.unit(), k) == True{} : Bool}:
  %Equal.sym(List<&2, Word(8n)>, k, Cd.Name.unit(), Rn.name.eq(k, Cd.Name.unit(), ek)) : {Sd.Name.is_eq(Cd.Name.unit(), _) == True{} : Bool}
  Rn.name.refl(Cd.Name.unit())

def fit.zero(+n: Nat, m: Bk.Term, +k: List<&2, Word(8n)>, +h: Bk.Term, -G: Type, e: {Nv.Mat.fields(Bk.Term.Mat{k, h, m}) == Some{1n+n} : Maybe<&2, Nat>}) -> G:
  fit.zero.go(n, m, k, G, Fl.fl.mat(m, k, h, 1n+n, e))

def k.mat.unit(+ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +t: Bool, +q: Bk.Quan, +xs: List<&2, Pd.AI>, +hs: Gh.wf(es, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hr: Pd.XOk(xs, tree, ds), ek: {Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, fh: Kt.IH(h, ds, sg, kd, tree, kf, F)) -> Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Mat{k, h, m}, es, Pd.Pn.fds{t, q, Nil{}, xs}, w):
  +rest = Pd.sdx(xs)
  +oh = Pd.OU(sg, h, es, tree, rest)
  +om = Pd.OU(sg, m, es, tree, Con{Nv.Pend.fields{0n, t}, rest})
  Kt.kw.map(sg, kf, tree, ds, kd, Pd.stP(sg, Bk.Term.Mat{k, h, m}, es, tree, Pd.Pn.fds{t, q, Nil{}, xs}, kf), El.Term.spine(Pd.ag(Pd.Pn.fds{t, q, Nil{}, xs}), El.Term.subst(Bk.Term.Mat{k, h, m}, Gh.te(es), 0n)), w, W.WP(Bk.Term.Mat{k, h, m}, Gh.te(es), Pd.ag(Pd.Pn.fds{t, q, Nil{}, xs})), Pd.stP(sg, h, es, tree, Pd.Pn.args{xs}, kf), El.Term.spine(Pd.ag(Pd.Pn.args{xs}), El.Term.subst(h, Gh.te(es), 0n)), Kt.uwP(h, es, Pd.Pn.args{xs}, F), W.WP(h, Gh.te(es), Pd.ag(Pd.Pn.args{xs})), F,
        K.kr.of1(kd, Pd.stP(sg, Bk.Term.Mat{k, h, m}, es, tree, Pd.Pn.fds{t, q, Nil{}, xs}, kf), Pd.stP(sg, h, es, tree, Pd.Pn.args{xs}, kf), N3.mat.unit(t, rest, k, oh, om, kd, Pd.plx(sg, xs), Gh.val(sg, es), kf)),
        Kt.lk.es(tree, ds, El.Term.spine(Pd.ag(Pd.Pn.fds{t, q, Nil{}, xs}), El.Term.subst(Bk.Term.Mat{k, h, m}, Gh.te(es), 0n)), w, W.WP(Bk.Term.Mat{k, h, m}, Gh.te(es), Pd.ag(Pd.Pn.fds{t, q, Nil{}, xs})), El.Term.spine(Pd.ag(Pd.Pn.args{xs}), El.Term.subst(h, Gh.te(es), 0n)), Kt.uwP(h, es, Pd.Pn.args{xs}, F), W.WP(h, Gh.te(es), Pd.ag(Pd.Pn.args{xs})), Ev.mat.hit(tree, ds, k, h, m, Gh.te(es), q, Cd.Name.unit(), Pd.agx(xs), Pd.live.of(q, hq), unit.eq(k, ek), Kt.vx.fds(tree, Nil{}, t, q, ds, {==}))),
        fh(es, Pd.Pn.args{xs}, hs, hr, {==}))

# Mat
# ---

def k.mat(p: Pd.Pn, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +hs: Gh.wf(es, ds), +hp: Pd.POk(p, tree, ds), hf: Pd.Fit(p, Bk.Term.Mat{k, h, m}), hw: Gh.Imp(Kt.nil(p), {w == Kt.uwP(Bk.Term.Mat{k, h, m}, es, p, F) : Nat}), fh: Kt.IH(h, ds, sg, kd, tree, kf, F), fm: Kt.IH(m, ds, sg, kd, tree, kf, F)) -> Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Mat{k, h, m}, es, p, w):
  match p:
    case Pd.Pn.args{Nil{}}:
      Kt.k.wait(Bk.Term.Mat{k, h, m}, ds, sg, kd, tree, kf, F, es, w, hs, {==}, hw)
    case Pd.Pn.args{Con{Pd.AI{+t, +q, +x}, +xs}}:
      ((+hv, +hg), hr) = hp
      Km.k.mat.arg(Cd.Quan.is_dead(q), ds, sg, kd, tree, kf, F, w, es, k, h, m, t, q, x, xs, G2.lv(x, sg, ds, hg), hs, {==}, hr, (hv, hg), fh, fm)
    case Pd.Pn.two{+t, +q, +r, +a, +b, +xs}:
      (+hq, +h1, +h2) = hp
      +hpp = {(hq, h1, h2) : Pd.POk(Pd.Pn.two{t, q, r, a, b, xs}, tree, ds)}
      k.mat.two(Nv.Mat.fields(h), ds, sg, kd, tree, kf, F, w, es, k, h, m, t, q, r, a, b, xs, {==}, hs, hpp, hq, Pd.flat.ok(Pd.Pn.two{t, q, r, a, b, xs}, tree, ds, hpp), fh, fm)
    case Pd.Pn.fds{+t, +q, Nil{}, +xs}:
      (+hq, _, +hr) = hp
      k.mat.unit(ds, sg, kd, tree, kf, F, w, es, k, h, m, t, q, xs, hs, hq, hr, fit.unit(m, k, h, hf), fh)
    case Pd.Pn.fds{+t, +q, Con{+g, +fs}, +xs}:
      fit.zero(Pd.flen(fs), m, k, h, Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Mat{k, h, m}, es, Pd.Pn.fds{t, q, Con{g, fs}, xs}, w), hf)
    case Pd.Pn.fld{+t, +q, +r, +a, +fs, +xs}:
      Pd.mn.no(Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Mat{k, h, m}, es, Pd.Pn.fld{t, q, r, a, fs, xs}, w), 1n+Pd.flen(fs), hf)
