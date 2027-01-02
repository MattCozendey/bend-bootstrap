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
import ./evn.bend as Ev
import ./pend.bend as Pd
import ./kwt.bend as Kt
import ./kwl.bend as Kl
import ../../../Shared/proofs/kit.bend as Ki
import ../../../Shared/shared.bend as Sd

# Lam: a field
# ------------

def mpred(m: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match m:
    case Some{1n+k}:
      Some{k}
    case _:
      None{}

def fit.lam(d: Bool, m: Maybe<&2, Nat>, -n: Nat, e: {Nv.Mat.fields.lam(d, m) == Some{1n+n} : Maybe<&2, Nat>}) -> Ki.P2(Ki.No(d), {m == Some{n} : Maybe<&2, Nat>}):
  match d m:
    case False{} Some{+k}:
      ({==}, (%e : {mpred(Some{1n+k}) == mpred(_) : Maybe<&2, Nat>}; {==}))
    case False{} None{}:
      Pd.mn.no(Ki.P2({d == d : Bool}, {m == Some{n} : Maybe<&2, Nat>}), 1n+n, e)
    case True{} _:
      Pd.mn.no(Ki.P2(Ki.No(d), {m == Some{n} : Maybe<&2, Nat>}), 1n+n, e)
def nt(d: Bool, d2: Bool, h: Ki.No(d), g: Ki.No(d2)) -> Ki.Yes(Sd.Bool.is_eq(d, d2)):
  match d d2:
    case False{} False{}:
      {==}
    case True{} _:
      Ki.ft({Sd.Bool.is_eq(d, d2) == d : Bool}, h)
    case False{} True{}:
      Ki.ft({d == d2 : Bool}, g)

# Lam
# ---

def k.lam.a1(+ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +q0: Bk.Quan, +b: Bk.Term, +t: Bool, +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>,
  +hs: Gh.we(es, ds), +hp: Pd.POk(Pd.args.AI(t, q, x, xs), Y, Nv.Me.tree(me), ds), +hl: Kt.HL(Y, me, Bk.Term.Lam{q0, b}, es, Pd.args.AI(t, q, x, xs)), f: Kt.IH(b, ds, sg, kd, me, Z, kf, F)) ->
  Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Lam{q0, b}, es, Pd.args.AI(t, q, x, xs), w):
  ((+hv, +hg), hr) = hp
  Kl.k.lam.arg(Sd.Bool.is_eq(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(q)), N.fits(q0, Gh.val(sg, x)), ds, sg, kd, me, Z, Y, kf, F, w, es, q0, b, t, q, x, xs, hs, (hv, hg), hr, {==}, {==}, G2.fits.eq(q0, x, sg, ds, hg), hl, f)

def k.lam(p: Pd.Pn, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +q0: Bk.Quan, +b: Bk.Term, +hs: Gh.we(es, ds), +hp: Pd.POk(p, Y, Nv.Me.tree(me), ds), hf: Pd.Fit(p, Bk.Term.Lam{q0, b}), hw: Gh.Imp(Kt.nil(p), {w == Kt.uwP(Bk.Term.Lam{q0, b}, es, p, Y, F) : Nat}), +hl: Kt.HL(Y, me, Bk.Term.Lam{q0, b}, es, p), f: Kt.IH(b, ds, sg, kd, me, Z, kf, F)) -> Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Lam{q0, b}, es, p, w):
  match p:
    case Pd.Pn.args{Nil{}}:
      Kt.k.nil(Y, me, Z, Bk.Term.Lam{q0, b}, ds, sg, kd, kf, F, es, w, hs, hp, {==}, hl, hw, q => x => Y2 => hp2 => hl2 => k.lam.a1(ds, sg, kd, me, Z, Y2, kf, F, w, es, q0, b, False{}, q, x, Nil{}, hs, hp2, hl2, f))
    case Pd.Pn.args{Con{Pd.AI{+t, +q, +x}, +xs}}:
      k.lam.a1(ds, sg, kd, me, Z, Y, kf, F, w, es, q0, b, t, q, x, xs, hs, hp, hl, f)
    case Pd.Pn.two{+t, +q, +r, +a, +c, +xs}:
      (+hq, _, _) = hp
      +t1: Pd.Pn = Pd.Pn.two{t, q, r, a, c, xs}
      {\{Tuple: \{Tuple: hv2 => +hg2 => hr2 => Kl.k.lam.two(Sd.Bool.is_eq(Cd.Quan.is_dead(q0), Cd.Quan.is_dead(r)), N.fits(q0, Gh.val(sg, a)), ds, sg, kd, me, Z, Y, kf, F, w, es, q0, b, t, q, r, a, c, xs, hs, hq, (hv2, hg2), hr2, {==}, {==}, G2.fits.eq(q0, a, sg, ds, hg2), hl, f); \{}}; \{}} : @+h2: Pd.XOk(Pd.cat(Pd.flat(t1), Y), Nv.Me.tree(me), ds) -> Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Lam{q0, b}, es, t1, w)}(Pd.flat.ok(t1, Y, Nv.Me.tree(me), ds, hp, {==}))
    case Pd.Pn.fds{+t, +q, +fs, +xs}:
      Pd.mn.no(Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Lam{q0, b}, es, Pd.Pn.fds{t, q, fs, xs}, w), Pd.flen(fs), hf)
    case Pd.Pn.fld{+t, +q, +r, +a, +fs, +xs}:
      (+hq, (+hd, (+hv, +hg), +hff), hr) = hp
      +t10 = N3.fds(Pd.fvs(sg, fs), Pd.plx(sg, Pd.cat(xs, Y)))
      +t9: Pd.Pn = Pd.Pn.fds{t, q, fs, xs}
      +t5 = Nv.Me.tree(me)
      +t4 = Cd.Quan.is_dead(q0)
      +t3: Pd.Pn = Pd.Pn.fld{t, q, r, a, fs, xs}
      -t8 = Pd.stP(sg, Bk.Term.Lam{q0, b}, es, me, Z, Y, t3, kf)
      -t6 = Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Lam{q0, b}, es, t3, w)
      +t2 = El.Quan.fld(r, q)
      {\{Tuple: hv3 => +hg3 => (+t7 = G2.fits.eq(q0, a, sg, ds, hg3); \{Tuple: +h0 => h1 => {\{False: hx2 => +ef2 => (+rest = {Con{Nv.Pend.fields{Pd.flen(fs), t}, Pd.sdx(xs)} : List<&2, Nv.Pend>}; +o = Pd.OU(sg, b, Gh.G.con{Nv.Lam.is_raw(t4, Con{Nv.Pend.field{t}, rest}), a, es}, me, rest); Kt.KW.none{K.kr.of1(kd, t8, Cd.Step.stuck{}, N.lam.field.data(me, Z, q0, t, rest, o, kd, Gh.val(sg, a), t10, Gh.val(sg, es), kf, ef2)), Ev.lam.no(t5, ds, q0, b, Gh.te(es), t2, Gh.tm(a), Con{El.Arg{q, Pd.bt(fs)}, Pd.agx(Pd.cat(xs, Y))}, Kt.binds.f(q0, t2, Gh.tm(a), (%t7 : {_ == False{} : Bool}; ef2)), Kt.vx.q(t5, t2, ds, Gh.tm(a), Kt.vx.of(t5, t, Bk.Quan.Q1{}, a, ds, hx2)))}); \{True: \{Tuple: +hv22 => +hw2 => +ef2 => (+rest = {Con{Nv.Pend.fields{Pd.flen(fs), t}, Pd.sdx(xs)} : List<&2, Nv.Pend>}; +es2 = {Gh.G.con{Nv.Lam.is_raw(t4, Con{Nv.Pend.field{t}, rest}), a, es} : Gh.G}; +o = Pd.OU(sg, b, es2, me, rest); Kt.kw.go(me, Z, Y, sg, kf, ds, kd, F, w, Bk.Term.Lam{q0, b}, es, t3, b, es2, t9, K.kr.of1(kd, t8, Pd.stP(sg, b, es2, me, Z, Y, t9, kf), N.lam.field(me, Z, q0, t, rest, o, kd, Gh.val(sg, a), t10, Gh.val(sg, es), kf, ef2)), Ev.lam.ok(t5, ds, q0, b, Gh.te(es), t2, Gh.tm(a), Con{El.Arg{q, Pd.bt(fs)}, Pd.agx(Pd.cat(xs, Y))}, Kt.binds.t(q0, t2, Gh.tm(a), nt(t4, Cd.Quan.is_dead(t2), h0, (%Pd.dead.fld(r, q, hq) : {_ == False{} : Bool}; hd)), (%t7 : {_ == True{} : Bool}; ef2)), Kt.vx.q(t5, t2, ds, Gh.tm(a), Kt.vx.of(t5, t, Bk.Quan.Q1{}, a, ds, (hv22, hw2)))), f(Y, es2, t9, (Kt.con.ok3(t4, False{}, t, t5, Gh.full(a), h0, hv22, rest), hw2, hs), (hq, hff, hr), h1, Kt.hl.map(Y, me, Bk.Term.Lam{q0, b}, es, t3, b, es2, t9, Y22 => Ev.lam.ok(True{}, ds, q0, b, Gh.te(es), t2, Gh.tm(a), Con{El.Arg{q, Pd.bt(fs)}, Pd.agx(Pd.cat(xs, Y22))}, Kt.binds.t(q0, t2, Gh.tm(a), nt(t4, Cd.Quan.is_dead(t2), h0, (%Pd.dead.fld(r, q, hq) : {_ == False{} : Bool}; hd)), (%t7 : {_ == True{} : Bool}; ef2)), {==}), hl)))); \{}}; \{}}} : @bf2: Bool -> @+hx2: Pd.IOk(t5, t, Bk.Quan.Q1{}, a, ds) -> @+ef2: {N.fits(q0, Gh.val(sg, a)) == bf2 : Bool} -> t6}(N.fits(q0, Gh.val(sg, a)), (hv3, hg3), {==}); \{}}); \{}} : @+hx3: Pd.IOk(t5, t, Bk.Quan.Q1{}, a, ds) -> @hb2: Ki.P2(Ki.No(t4), {Nv.Mat.fields(b) == Some{Pd.flen(fs)} : Maybe<&2, Nat>}) -> t6}((hv, hg), fit.lam(t4, Nv.Mat.fields(b), Pd.flen(fs), hf))
