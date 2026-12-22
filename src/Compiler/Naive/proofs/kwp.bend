# Naive: the walk of a case tree by the machine: Lam and Prj, all arguments
# ==========================================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./nodes.bend as N
import ./nodes3.bend as N3
import ./ghost.bend as Gh
import ./ghost2.bend as G2
import ./walk.bend as W
import ./evn.bend as Ev
import ./pend.bend as Pd
import ./kwt.bend as Kt
import ./kwl.bend as Kl

# Lam: a field
# ------------

def mpred(m: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match m:
    case Some{1n+k}:
      Some{k}
    case _:
      None{}

def fit.lam(d: Bool, m: Maybe<&2, Nat>, -n: Nat, e: {Nv.Mat.fields.lam(d, m) == Some{1n+n} : Maybe<&2, Nat>}) -> K.P2({d == False{} : Bool}, {m == Some{n} : Maybe<&2, Nat>}):
  match d m:
    case False{} Some{+k}:
      ({==}, Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, mpred, Some{1n+k}, Some{1n+n}, e))
    case False{} None{}:
      Pd.mn.no(K.P2({False{} == False{} : Bool}, {None{} == Some{n} : Maybe<&2, Nat>}), 1n+n, e)
    case True{} Some{+k}:
      Pd.mn.no(K.P2({True{} == False{} : Bool}, {Some{k} == Some{n} : Maybe<&2, Nat>}), 1n+n, e)
    case True{} None{}:
      Pd.mn.no(K.P2({True{} == False{} : Bool}, {None{} == Some{n} : Maybe<&2, Nat>}), 1n+n, e)

def nt(d: Bool, d2: Bool, h: {d == False{} : Bool}, g: {d2 == False{} : Bool}) -> {Cd.Bool.is_eq(d, d2) == True{} : Bool}:
  match d d2:
    case False{} False{}:
      {==}
    case True{} _:
      K.ft({Cd.Bool.is_eq(True{}, d2) == True{} : Bool}, h)
    case False{} True{}:
      K.ft({False{} == True{} : Bool}, g)

def k.lam.fld(bf: Bool, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +q0: Bk.Quan, +b: Bk.Term, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +fs: List<&2, Pd.FI>, +xs: List<&2, Pd.AI>,
  +hs: Gh.wf(es, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hd: {Cd.Quan.is_dead(r) == False{} : Bool}, +hx: Pd.IOk(tree, t, Bk.Quan.Q1{}, a, ds), +hf: Pd.FOk(fs, tree, t, ds), hr: Pd.XOk(xs, tree, ds),
  +h0: {Cd.Quan.is_dead(q0) == False{} : Bool}, hb: {Nv.Mat.fields(b) == Some{Pd.flen(fs)} : Maybe<&2, Nat>}, +ef: {N.fits(q0, Gh.val(sg, a)) == bf : Bool}, eg: {N.fits(q0, Gh.val(sg, a)) == El.Quan.fits(q0, Gh.tm(a)) : Bool}, f: Kt.IH(b, ds, sg, kd, tree, kf, F)) ->
  Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Lam{q0, b}, es, Pd.Pn.fld{t, q, r, a, fs, xs}, w):
  match bf:
    case False{}:
      +rest = {Con{Nv.Pend.fields{Pd.flen(fs), t}, Pd.sdx(xs)} : List<&2, Nv.Pend>}
      +o = Pd.OU(sg, b, Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.field{t}, rest}), a, es}, tree, rest)
      Kt.KW.none{K.kr.of1(kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, tree, Pd.Pn.fld{t, q, r, a, fs, xs}, kf), Cd.Step.stuck{}, N.lam.field.data(q0, t, rest, o, kd, Gh.val(sg, a), N3.fds(Pd.fvs(sg, fs), Pd.plx(sg, xs)), Gh.val(sg, es), kf, ef)),
        Ev.lam.no(tree, ds, q0, b, Gh.te(es), El.Quan.fld(r, q), Gh.tm(a), Con{El.Arg{q, Pd.bt(fs)}, Pd.agx(xs)},
          Kt.binds.f(q0, El.Quan.fld(r, q), Gh.tm(a), Equal.trans(Bool, El.Quan.fits(q0, Gh.tm(a)), N.fits(q0, Gh.val(sg, a)), False{}, Equal.sym(Bool, N.fits(q0, Gh.val(sg, a)), El.Quan.fits(q0, Gh.tm(a)), eg), ef)),
          Kt.vx.q(tree, El.Quan.fld(r, q), ds, Gh.tm(a), Kt.vx.of(tree, t, Bk.Quan.Q1{}, a, ds, hx)))}
    case True{}:
      (+hv, +hw) = hx
      +rest = {Con{Nv.Pend.fields{Pd.flen(fs), t}, Pd.sdx(xs)} : List<&2, Nv.Pend>}
      +es2 = {Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.field{t}, rest}), a, es} : Gh.G}
      +o = Pd.OU(sg, b, es2, tree, rest)
      Kt.kw.map(sg, kf, tree, ds, kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, tree, Pd.Pn.fld{t, q, r, a, fs, xs}, kf), El.Term.spine(Pd.ag(Pd.Pn.fld{t, q, r, a, fs, xs}), El.Term.subst(Bk.Term.Lam{q0, b}, Gh.te(es), 0n)), w, W.WP(Bk.Term.Lam{q0, b}, Gh.te(es), Pd.ag(Pd.Pn.fld{t, q, r, a, fs, xs})), Pd.stP(sg, b, es2, tree, Pd.Pn.fds{t, q, fs, xs}, kf), El.Term.spine(Pd.ag(Pd.Pn.fds{t, q, fs, xs}), El.Term.subst(b, Gh.te(es2), 0n)), Kt.uwP(b, es2, Pd.Pn.fds{t, q, fs, xs}, F), W.WP(b, Gh.te(es2), Pd.ag(Pd.Pn.fds{t, q, fs, xs})), F,
        K.kr.of1(kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, tree, Pd.Pn.fld{t, q, r, a, fs, xs}, kf), Pd.stP(sg, b, es2, tree, Pd.Pn.fds{t, q, fs, xs}, kf), N.lam.field(q0, t, rest, o, kd, Gh.val(sg, a), N3.fds(Pd.fvs(sg, fs), Pd.plx(sg, xs)), Gh.val(sg, es), kf, ef)),
        Kt.lk.es(tree, ds, El.Term.spine(Pd.ag(Pd.Pn.fld{t, q, r, a, fs, xs}), El.Term.subst(Bk.Term.Lam{q0, b}, Gh.te(es), 0n)), w, W.WP(Bk.Term.Lam{q0, b}, Gh.te(es), Pd.ag(Pd.Pn.fld{t, q, r, a, fs, xs})), El.Term.spine(Pd.ag(Pd.Pn.fds{t, q, fs, xs}), El.Term.subst(b, Gh.te(es2), 0n)), Kt.uwP(b, es2, Pd.Pn.fds{t, q, fs, xs}, F), W.WP(b, Gh.te(es2), Pd.ag(Pd.Pn.fds{t, q, fs, xs})), Ev.lam.ok(tree, ds, q0, b, Gh.te(es), El.Quan.fld(r, q), Gh.tm(a), Con{El.Arg{q, Pd.bt(fs)}, Pd.agx(xs)}, Kt.binds.t(q0, El.Quan.fld(r, q), Gh.tm(a), nt(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(El.Quan.fld(r, q)), h0, Equal.trans(Bool, Cd.Quan.is_dead(El.Quan.fld(r, q)), Cd.Quan.is_dead(r), False{}, Equal.sym(Bool, Cd.Quan.is_dead(r), Cd.Quan.is_dead(El.Quan.fld(r, q)), Pd.dead.fld(r, q, hq)), hd)), Equal.trans(Bool, El.Quan.fits(q0, Gh.tm(a)), N.fits(q0, Gh.val(sg, a)), True{}, Equal.sym(Bool, N.fits(q0, Gh.val(sg, a)), El.Quan.fits(q0, Gh.tm(a)), eg), ef)), Kt.vx.q(tree, El.Quan.fld(r, q), ds, Gh.tm(a), Kt.vx.of(tree, t, Bk.Quan.Q1{}, a, ds, (hv, hw))))),
        f(es2, Pd.Pn.fds{t, q, fs, xs}, (Kt.con.ok3(Cd.Quan.is_dead(q0), False{}, t, tree, Gh.full(a), h0, hv, rest), hw, hs), (hq, hf, hr), hb))

def k.lam.two0(+ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +q0: Bk.Quan, +b: Bk.Term, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +c: Gh.G, +xs: List<&2, Pd.AI>,
  +hs: Gh.wf(es, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +h: Pd.XOk(Pd.flat(Pd.Pn.two{t, q, r, a, c, xs}), tree, ds), f: Kt.IH(b, ds, sg, kd, tree, kf, F)) -> Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Lam{q0, b}, es, Pd.Pn.two{t, q, r, a, c, xs}, w):
  ((+hv, +hg), hr) = h
  Kl.k.lam.two(Cd.Bool.is_eq(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(r)), N.fits(q0, Gh.val(sg, a)), ds, sg, kd, tree, kf, F, w, es, q0, b, t, q, r, a, c, xs, hs, hq, (hv, hg), hr, {==}, {==}, G2.fits.eq(q0, a, sg, ds, hg), f)

def k.lam.fld0(+ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +q0: Bk.Quan, +b: Bk.Term, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +fs: List<&2, Pd.FI>, +xs: List<&2, Pd.AI>,
  +hs: Gh.wf(es, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hd: {Cd.Quan.is_dead(r) == False{} : Bool}, +hx: Pd.IOk(tree, t, Bk.Quan.Q1{}, a, ds), +hf: Pd.FOk(fs, tree, t, ds), hr: Pd.XOk(xs, tree, ds),
  hb: K.P2({Cd.Quan.is_dead(q0) == False{} : Bool}, {Nv.Mat.fields(b) == Some{Pd.flen(fs)} : Maybe<&2, Nat>}), f: Kt.IH(b, ds, sg, kd, tree, kf, F)) -> Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Lam{q0, b}, es, Pd.Pn.fld{t, q, r, a, fs, xs}, w):
  (+hv, +hg) = hx
  (+h0, h1) = hb
  k.lam.fld(N.fits(q0, Gh.val(sg, a)), ds, sg, kd, tree, kf, F, w, es, q0, b, t, q, r, a, fs, xs, hs, hq, hd, (hv, hg), hf, hr, h0, h1, {==}, G2.fits.eq(q0, a, sg, ds, hg), f)

# Lam
# ---

def k.lam(p: Pd.Pn, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +q0: Bk.Quan, +b: Bk.Term, +hs: Gh.wf(es, ds), +hp: Pd.POk(p, tree, ds), hf: Pd.Fit(p, Bk.Term.Lam{q0, b}), hw: Gh.Imp(Kt.nil(p), {w == Kt.uwP(Bk.Term.Lam{q0, b}, es, p, F) : Nat}), f: Kt.IH(b, ds, sg, kd, tree, kf, F)) -> Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Lam{q0, b}, es, p, w):
  match p:
    case Pd.Pn.args{Nil{}}:
      Kt.k.wait(Bk.Term.Lam{q0, b}, ds, sg, kd, tree, kf, F, es, w, hs, {==}, hw)
    case Pd.Pn.args{Con{Pd.AI{+t, +q, +x}, +xs}}:
      ((+hv, +hg), hr) = hp
      Kl.k.lam.arg(Cd.Bool.is_eq(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(q)), N.fits(q0, Gh.val(sg, x)), ds, sg, kd, tree, kf, F, w, es, q0, b, t, q, x, xs, hs, (hv, hg), hr, {==}, {==}, G2.fits.eq(q0, x, sg, ds, hg), f)
    case Pd.Pn.two{+t, +q, +r, +a, +c, +xs}:
      (+hq, _, _) = hp
      k.lam.two0(ds, sg, kd, tree, kf, F, w, es, q0, b, t, q, r, a, c, xs, hs, hq, Pd.flat.ok(Pd.Pn.two{t, q, r, a, c, xs}, tree, ds, hp), f)
    case Pd.Pn.fds{+t, +q, +fs, +xs}:
      Pd.mn.no(Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Lam{q0, b}, es, Pd.Pn.fds{t, q, fs, xs}, w), Pd.flen(fs), hf)
    case Pd.Pn.fld{+t, +q, +r, +a, +fs, +xs}:
      (+hq, (+hd, (+hv, +hg), +hff), hr) = hp
      k.lam.fld0(ds, sg, kd, tree, kf, F, w, es, q0, b, t, q, r, a, fs, xs, hs, hq, hd, (hv, hg), hff, hr, fit.lam(Cd.Quan.is_dead(q0), Nv.Mat.fields(b), Pd.flen(fs), hf), f)
