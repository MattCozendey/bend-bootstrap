# Naive: the walk of a case Nv.Me.tree(me) by the machine: Lam and Prj, all arguments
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

def k.lam.fld(bf: Bool, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +q0: Bk.Quan, +b: Bk.Term, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +fs: List<&2, Pd.FI>, +xs: List<&2, Pd.AI>,
  +hs: Gh.wf(es, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hd: {Cd.Quan.is_dead(r) == False{} : Bool}, +hx: Pd.IOk(Nv.Me.tree(me), t, Bk.Quan.Q1{}, a, ds), +hf: Pd.FOk(fs, Nv.Me.tree(me), t, ds), hr: Pd.XOk(Pd.cat(xs, Y), Nv.Me.tree(me), ds),
  +h0: {Cd.Quan.is_dead(q0) == False{} : Bool}, +hb: {Nv.Mat.fields(b) == Some{Pd.flen(fs)} : Maybe<&2, Nat>}, +ef: {N.fits(q0, Gh.val(sg, a)) == bf : Bool}, +eg: {N.fits(q0, Gh.val(sg, a)) == El.Quan.fits(q0, Gh.tm(a)) : Bool}, +hl: Kt.HL(Y, me, Bk.Term.Lam{q0, b}, es, Pd.Pn.fld{t, q, r, a, fs, xs}), f: Kt.IH(b, ds, sg, kd, me, Z, kf, F)) ->
  Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Lam{q0, b}, es, Pd.Pn.fld{t, q, r, a, fs, xs}, w):
  match bf:
    case False{}:
      +rest = {Con{Nv.Pend.fields{Pd.flen(fs), t}, Pd.sdx(xs)} : List<&2, Nv.Pend>}
      +o = Pd.OU(sg, b, Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.field{t}, rest}), a, es}, me, rest)
      Kt.KW.none{K.kr.of1(kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, me, Z, Y, Pd.Pn.fld{t, q, r, a, fs, xs}, kf), Cd.Step.stuck{}, N.lam.field.data(me, Z, q0, t, rest, o, kd, Gh.val(sg, a), N3.fds(Pd.fvs(sg, fs), Pd.plx(sg, Pd.cat(xs, Y))), Gh.val(sg, es), kf, ef)),
        Ev.lam.no(Nv.Me.tree(me), ds, q0, b, Gh.te(es), El.Quan.fld(r, q), Gh.tm(a), Con{El.Arg{q, Pd.bt(fs)}, Pd.agx(Pd.cat(xs, Y))},
          Kt.binds.f(q0, El.Quan.fld(r, q), Gh.tm(a), Equal.trans(Bool, El.Quan.fits(q0, Gh.tm(a)), N.fits(q0, Gh.val(sg, a)), False{}, Equal.sym(Bool, N.fits(q0, Gh.val(sg, a)), El.Quan.fits(q0, Gh.tm(a)), eg), ef)),
          Kt.vx.q(Nv.Me.tree(me), El.Quan.fld(r, q), ds, Gh.tm(a), Kt.vx.of(Nv.Me.tree(me), t, Bk.Quan.Q1{}, a, ds, hx)))}
    case True{}:
      (+hv, +hw) = hx
      +rest = {Con{Nv.Pend.fields{Pd.flen(fs), t}, Pd.sdx(xs)} : List<&2, Nv.Pend>}
      +es2 = {Gh.G.con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), Con{Nv.Pend.field{t}, rest}), a, es} : Gh.G}
      +o = Pd.OU(sg, b, es2, me, rest)
      Kt.kw.go(me, Z, Y, sg, kf, ds, kd, F, w, Bk.Term.Lam{q0, b}, es, Pd.Pn.fld{t, q, r, a, fs, xs}, b, es2, Pd.Pn.fds{t, q, fs, xs},
        K.kr.of1(kd, Pd.stP(sg, Bk.Term.Lam{q0, b}, es, me, Z, Y, Pd.Pn.fld{t, q, r, a, fs, xs}, kf), Pd.stP(sg, b, es2, me, Z, Y, Pd.Pn.fds{t, q, fs, xs}, kf), N.lam.field(me, Z, q0, t, rest, o, kd, Gh.val(sg, a), N3.fds(Pd.fvs(sg, fs), Pd.plx(sg, Pd.cat(xs, Y))), Gh.val(sg, es), kf, ef)),
        Ev.lam.ok(Nv.Me.tree(me), ds, q0, b, Gh.te(es), El.Quan.fld(r, q), Gh.tm(a), Con{El.Arg{q, Pd.bt(fs)}, Pd.agx(Pd.cat(xs, Y))}, Kt.binds.t(q0, El.Quan.fld(r, q), Gh.tm(a), nt(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(El.Quan.fld(r, q)), h0, Equal.trans(Bool, Cd.Quan.is_dead(El.Quan.fld(r, q)), Cd.Quan.is_dead(r), False{}, Equal.sym(Bool, Cd.Quan.is_dead(r), Cd.Quan.is_dead(El.Quan.fld(r, q)), Pd.dead.fld(r, q, hq)), hd)), Equal.trans(Bool, El.Quan.fits(q0, Gh.tm(a)), N.fits(q0, Gh.val(sg, a)), True{}, Equal.sym(Bool, N.fits(q0, Gh.val(sg, a)), El.Quan.fits(q0, Gh.tm(a)), eg), ef)), Kt.vx.q(Nv.Me.tree(me), El.Quan.fld(r, q), ds, Gh.tm(a), Kt.vx.of(Nv.Me.tree(me), t, Bk.Quan.Q1{}, a, ds, (hv, hw)))),
        f(Y, es2, Pd.Pn.fds{t, q, fs, xs}, (Kt.con.ok3(Cd.Quan.is_dead(q0), False{}, t, Nv.Me.tree(me), Gh.full(a), h0, hv, rest), hw, hs), (hq, hf, hr), hb, Kt.hl.map(Y, me, Bk.Term.Lam{q0, b}, es, Pd.Pn.fld{t, q, r, a, fs, xs}, b, es2, Pd.Pn.fds{t, q, fs, xs}, Y2 => Ev.lam.ok(True{}, ds, q0, b, Gh.te(es), El.Quan.fld(r, q), Gh.tm(a), Con{El.Arg{q, Pd.bt(fs)}, Pd.agx(Pd.cat(xs, Y2))}, Kt.binds.t(q0, El.Quan.fld(r, q), Gh.tm(a), nt(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(El.Quan.fld(r, q)), h0, Equal.trans(Bool, Cd.Quan.is_dead(El.Quan.fld(r, q)), Cd.Quan.is_dead(r), False{}, Equal.sym(Bool, Cd.Quan.is_dead(r), Cd.Quan.is_dead(El.Quan.fld(r, q)), Pd.dead.fld(r, q, hq)), hd)), Equal.trans(Bool, El.Quan.fits(q0, Gh.tm(a)), N.fits(q0, Gh.val(sg, a)), True{}, Equal.sym(Bool, N.fits(q0, Gh.val(sg, a)), El.Quan.fits(q0, Gh.tm(a)), eg), ef)), {==}), hl)))

def k.lam.two0(+ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +q0: Bk.Quan, +b: Bk.Term, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +c: Gh.G, +xs: List<&2, Pd.AI>,
  +hs: Gh.wf(es, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +h: Pd.XOk(Pd.cat(Pd.flat(Pd.Pn.two{t, q, r, a, c, xs}), Y), Nv.Me.tree(me), ds), +hl: Kt.HL(Y, me, Bk.Term.Lam{q0, b}, es, Pd.Pn.two{t, q, r, a, c, xs}), f: Kt.IH(b, ds, sg, kd, me, Z, kf, F)) -> Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Lam{q0, b}, es, Pd.Pn.two{t, q, r, a, c, xs}, w):
  ((+hv, +hg), hr) = h
  Kl.k.lam.two(Cd.Bool.is_eq(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(r)), N.fits(q0, Gh.val(sg, a)), ds, sg, kd, me, Z, Y, kf, F, w, es, q0, b, t, q, r, a, c, xs, hs, hq, (hv, hg), hr, {==}, {==}, G2.fits.eq(q0, a, sg, ds, hg), hl, f)

def k.lam.fld0(+ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +q0: Bk.Quan, +b: Bk.Term, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +fs: List<&2, Pd.FI>, +xs: List<&2, Pd.AI>,
  +hs: Gh.wf(es, ds), +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hd: {Cd.Quan.is_dead(r) == False{} : Bool}, +hx: Pd.IOk(Nv.Me.tree(me), t, Bk.Quan.Q1{}, a, ds), +hf: Pd.FOk(fs, Nv.Me.tree(me), t, ds), hr: Pd.XOk(Pd.cat(xs, Y), Nv.Me.tree(me), ds),
  hb: K.P2({Cd.Quan.is_dead(q0) == False{} : Bool}, {Nv.Mat.fields(b) == Some{Pd.flen(fs)} : Maybe<&2, Nat>}), +hl: Kt.HL(Y, me, Bk.Term.Lam{q0, b}, es, Pd.Pn.fld{t, q, r, a, fs, xs}), f: Kt.IH(b, ds, sg, kd, me, Z, kf, F)) -> Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Lam{q0, b}, es, Pd.Pn.fld{t, q, r, a, fs, xs}, w):
  (+hv, +hg) = hx
  (+h0, h1) = hb
  k.lam.fld(N.fits(q0, Gh.val(sg, a)), ds, sg, kd, me, Z, Y, kf, F, w, es, q0, b, t, q, r, a, fs, xs, hs, hq, hd, (hv, hg), hf, hr, h0, h1, {==}, G2.fits.eq(q0, a, sg, ds, hg), hl, f)

# Lam
# ---

def k.lam.a1(+ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +q0: Bk.Quan, +b: Bk.Term, +t: Bool, +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>,
  +hs: Gh.wf(es, ds), +hp: Pd.POk(Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, Y, Nv.Me.tree(me), ds), +hl: Kt.HL(Y, me, Bk.Term.Lam{q0, b}, es, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}), f: Kt.IH(b, ds, sg, kd, me, Z, kf, F)) ->
  Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Lam{q0, b}, es, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, w):
  ((+hv, +hg), hr) = hp
  Kl.k.lam.arg(Cd.Bool.is_eq(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(q)), N.fits(q0, Gh.val(sg, x)), ds, sg, kd, me, Z, Y, kf, F, w, es, q0, b, t, q, x, xs, hs, (hv, hg), hr, {==}, {==}, G2.fits.eq(q0, x, sg, ds, hg), hl, f)

def k.lam(p: Pd.Pn, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +q0: Bk.Quan, +b: Bk.Term, +hs: Gh.wf(es, ds), +hp: Pd.POk(p, Y, Nv.Me.tree(me), ds), hf: Pd.Fit(p, Bk.Term.Lam{q0, b}), hw: Gh.Imp(Kt.nil(p), {w == Kt.uwP(Bk.Term.Lam{q0, b}, es, p, Y, F) : Nat}), +hl: Kt.HL(Y, me, Bk.Term.Lam{q0, b}, es, p), f: Kt.IH(b, ds, sg, kd, me, Z, kf, F)) -> Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Lam{q0, b}, es, p, w):
  match p:
    case Pd.Pn.args{Nil{}}:
      Kt.k.nil(Y, me, Z, Bk.Term.Lam{q0, b}, ds, sg, kd, kf, F, es, w, hs, hp, {==}, hl, hw, q => x => Y2 => hp2 => hl2 => k.lam.a1(ds, sg, kd, me, Z, Y2, kf, F, w, es, q0, b, False{}, q, x, Nil{}, hs, hp2, hl2, f))
    case Pd.Pn.args{Con{Pd.AI{+t, +q, +x}, +xs}}:
      k.lam.a1(ds, sg, kd, me, Z, Y, kf, F, w, es, q0, b, t, q, x, xs, hs, hp, hl, f)
    case Pd.Pn.two{+t, +q, +r, +a, +c, +xs}:
      (+hq, _, _) = hp
      k.lam.two0(ds, sg, kd, me, Z, Y, kf, F, w, es, q0, b, t, q, r, a, c, xs, hs, hq, Pd.flat.ok(Pd.Pn.two{t, q, r, a, c, xs}, Y, Nv.Me.tree(me), ds, hp, {==}), hl, f)
    case Pd.Pn.fds{+t, +q, +fs, +xs}:
      Pd.mn.no(Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Lam{q0, b}, es, Pd.Pn.fds{t, q, fs, xs}, w), Pd.flen(fs), hf)
    case Pd.Pn.fld{+t, +q, +r, +a, +fs, +xs}:
      (+hq, (+hd, (+hv, +hg), +hff), hr) = hp
      k.lam.fld0(ds, sg, kd, me, Z, Y, kf, F, w, es, q0, b, t, q, r, a, fs, xs, hs, hq, hd, (hv, hg), hff, hr, fit.lam(Cd.Quan.is_dead(q0), Nv.Mat.fields(b), Pd.flen(fs), hf), hl, f)
