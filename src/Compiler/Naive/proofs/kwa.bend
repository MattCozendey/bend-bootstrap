# Naive: the walk of a case tree by the machine: its leaves, and applications
# ============================================================================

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
import ./weight.bend as Wt
import ./walk.bend as W
import ./ctx.bend as Cx
import ./evn.bend as Ev
import ./pend.bend as Pd
import ./kwt.bend as Kt
import ./mask.bend as Mk

# Leaves
# ------

# a term that takes no argument apart
def LO(-sg: Nm.Trie<Nv.Sig>, -u: Bk.Term, -tn: List<&2, Bool>, -tree: Bool, -dl: List<&2, Nv.Pend>) -> Data:
  {Nv.Term.out(sg, u, tn, tree, None{}, dl) == Nv.Out.leaf(dl, Nv.Term.out(sg, u, tn, False{}, None{}, Nil{})) : Nv.Out}

def SO(+o: Nv.Out, +dl: List<&2, Nv.Pend>, vs: Cd.Val, p: Cd.Val, kf: List<&2, Cd.Frame>) -> Cd.Step:
  N.St(Nv.Out.code(o), P.env2(dl, P.pick(N.ms(o), vs), p), kf)

def or.dup(t: Bool, -b: Bool) -> {Bool.or(t, b) == Bool.or(t, Bool.or(t, b)) : Bool}:
  match t:
    case True{}:
      {==}
    case False{}:
      {==}

def leaf.k(p: Pd.Pn, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +o: Nv.Out, +vs: Cd.Val, +kf: List<&2, Cd.Frame>, +tree: Bool, -ds: List<&2, Bk.Def>, h: Pd.POk(p, tree, ds), n: {Pd.not.fl(p) == True{} : Bool}) ->
  K.KR(kd, SO(Nv.Out.leaf(Pd.sd(p), o), Pd.sd(p), vs, Pd.pl(sg, p), kf), N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), Pd.apf(sg, Pd.flat(p), kf))):
  match p:
    case Pd.Pn.args{Nil{}}:
      K.kr.refl(kd, N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), kf))
    case Pd.Pn.args{Con{Pd.AI{+t, +q, +x}, +xs}}:
      +r = Pd.plx(sg, Con{Pd.AI{t, q, x}, xs})
      +dl = Pd.sdx(Con{Pd.AI{t, q, x}, xs})
      K.kr.of1(kd, SO(Nv.Out.leaf(dl, o), dl, vs, r, kf), N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), Pd.apf(sg, Con{Pd.AI{t, q, x}, xs}, kf)), L.leaf.run(Nv.Pend.arg{t}, Pd.sdx(xs), o, kd, vs, r, r, kf, {==}))
    case Pd.Pn.two{+t, +q, +r, +a, +b, +xs}:
      +p1 = {Pd.Pn.two{t, q, r, a, b, xs} : Pd.Pn}
      +dl = {Con{Nv.Pend.two{t}, Pd.sdx(xs)} : List<&2, Nv.Pend>}
      +s2 = N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), Con{Cd.Frame{Cd.Code.apply{Nv.Pend.is_raw(dl), Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, P.en1(Pd.plx(sg, Pd.flat(p1)))}, kf})
      %or.dup(t, Nv.Pend.is_raw(Pd.sdx(xs))) : K.KR(kd, SO(Nv.Out.leaf(dl, o), dl, vs, Pd.pl(sg, p1), kf),
        N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), Con{Cd.Frame{Cd.Code.apply{_, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, P.en1(Pd.plx(sg, Pd.flat(p1)))}, kf}))
      K.kr.of1(kd, SO(Nv.Out.leaf(dl, o), dl, vs, Pd.pl(sg, p1), kf), s2, L.leaf.run(Nv.Pend.two{t}, Pd.sdx(xs), o, kd, vs, Pd.pl(sg, p1), Pd.plx(sg, Pd.flat(p1)), kf, Pd.flat.pl(p1, sg, tree, ds, h, {==})))
    case Pd.Pn.fds{+t, +q, +fs, +xs}:
      K.ff(K.KR(kd, SO(Nv.Out.leaf(Pd.sd(Pd.Pn.fds{t, q, fs, xs}), o), Pd.sd(Pd.Pn.fds{t, q, fs, xs}), vs, Pd.pl(sg, Pd.Pn.fds{t, q, fs, xs}), kf), N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), kf)), n)
    case Pd.Pn.fld{+t, +q, +r, +a, +fs, +xs}:
      K.ff(K.KR(kd, SO(Nv.Out.leaf(Pd.sd(Pd.Pn.fld{t, q, r, a, fs, xs}), o), Pd.sd(Pd.Pn.fld{t, q, r, a, fs, xs}), vs, Pd.pl(sg, Pd.Pn.fld{t, q, r, a, fs, xs}), kf), N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), kf)), n)

def leaf.e(tree: Bool, -ds: List<&2, Bk.Def>, +u: Bk.Term, +es: Gh.G, +xs: List<&2, Pd.AI>, -ys: List<&2, El.Arg>, +w: Nat, +F: Nat, +ea: {Pd.agx(xs) == ys : List<&2, El.Arg>},
  ew: Gh.Imp(tree, {W.WP(u, Gh.te(es), ys) == W.WR.leaf{u, Gh.te(es), ys} : W.WR}), hw: {w == 1n+Wt.uw(u, Wt.gws(es), Pd.wX(xs, F)) : Nat}) ->
  Kt.EL(tree, ds, El.Term.spine(ys, El.Term.subst(u, Gh.te(es), 0n)), w, W.WP(u, Gh.te(es), ys), u, es, xs, F):
  match tree:
    case True{}:
      %Equal.sym(List<&2, El.Arg>, Pd.agx(xs), ys, ea) : {W.WP(u, Gh.te(es), ys) == W.WR.leaf{u, Gh.te(es), _} : W.WR}
      ew
    case False{}:
      %ea : Cx.Pg<ds, El.Term.spine(_, El.Term.subst(u, Gh.te(es), 0n)), w, El.Term.spine(Pd.agx(xs), El.Term.subst(u, Gh.te(es), 0n)), Wt.uw(u, Wt.gws(es), Pd.wX(xs, F))>
      Cx.Pg.same{{==}, 0n, hw}

# the walk ends at u at once
def k.leaf(+ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +u: Bk.Term, +p: Pd.Pn, hs: Gh.wf(es, ds), +hp: Pd.POk(p, tree, ds), +hn: {Pd.not.fl(p) == True{} : Bool}, eo: LO(sg, u, Gh.tns(es), tree, Pd.sd(p)),
  ew: Gh.Imp(tree, {W.WP(u, Gh.te(es), Pd.ag(p)) == W.WR.leaf{u, Gh.te(es), Pd.ag(p)} : W.WR}), hw: {w == Kt.uwP(u, es, p, F) : Nat}) -> Kt.KWof(ds, sg, kd, tree, kf, F, u, es, p, w):
  +o = Pd.OU(sg, u, es, False{}, Nil{})
  Kt.KW.leaf{u, es, Pd.flat(p), hs, Pd.flat.ok(p, tree, ds, hp),
    (%Equal.sym(Nv.Out, Pd.OU(sg, u, es, tree, Pd.sd(p)), Nv.Out.leaf(Pd.sd(p), o), eo) : K.KR(kd, SO(_, Pd.sd(p), Gh.val(sg, es), Pd.pl(sg, p), kf), Pd.stE(sg, u, es, False{}, Pd.apf(sg, Pd.flat(p), kf)));
      leaf.k(p, sg, kd, o, Gh.val(sg, es), kf, tree, ds, hp, hn) : K.KR(kd, SO(Pd.OU(sg, u, es, tree, Pd.sd(p)), Pd.sd(p), Gh.val(sg, es), Pd.pl(sg, p), kf), Pd.stE(sg, u, es, False{}, Pd.apf(sg, Pd.flat(p), kf)))),
    leaf.e(tree, ds, u, es, Pd.flat(p), Pd.ag(p), w, F, Pd.flat.ag(p, hn), ew, hw)}

def vx.fst(+tree: Bool, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +b: Gh.G, +xs: List<&2, Pd.AI>, +ds: List<&2, Bk.Def>, +h: Pd.XOk(Pd.flat(Pd.Pn.two{t, q, r, a, b, xs}), tree, ds)) -> Ev.Vx(tree, ds, El.Quan.fld(r, q), Gh.tm(a)):
  ((+hv, +hw), _) = h
  Kt.vx.of(tree, t, El.Quan.fld(r, q), a, ds, (hv, hw))

# Efq
# ---

def k.efq(p: Pd.Pn, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +hs: Gh.wf(es, ds), +hp: Pd.POk(p, tree, ds), hf: Pd.Fit(p, Bk.Term.Efq{}), hw: Gh.Imp(Kt.nil(p), {w == Kt.uwP(Bk.Term.Efq{}, es, p, F) : Nat})) -> Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Efq{}, es, p, w):
  match p:
    case Pd.Pn.args{Nil{}}:
      Kt.k.wait(Bk.Term.Efq{}, ds, sg, kd, tree, kf, F, es, w, hs, {==}, hw)
    case Pd.Pn.args{Con{Pd.AI{+t, +q, +x}, +xs}}:
      ((+hv, +hg), _) = hp
      Kt.KW.none{(1n, {==}), Ev.efq.no(tree, ds, Gh.te(es), q, Gh.tm(x), Pd.agx(xs), Kt.vx.of(tree, t, q, x, ds, (hv, hg)))}
    case Pd.Pn.two{+t, +q, +r, +a, +b, +xs}:
      (+hq, +h1, +h2) = hp
      Kt.KW.none{(1n, {==}), Ev.efq.no(tree, ds, Gh.te(es), El.Quan.fld(r, q), Gh.tm(a), Pd.agx(Con{Pd.AI{t, q, b}, xs}),
        vx.fst(tree, t, q, r, a, b, xs, ds, Pd.flat.ok(Pd.Pn.two{t, q, r, a, b, xs}, tree, ds, (hq, h1, h2))))}
    case Pd.Pn.fds{+t, +q, +fs, +xs}:
      Pd.mn.no(Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Efq{}, es, Pd.Pn.fds{t, q, fs, xs}, w), Pd.flen(fs), hf)
    case Pd.Pn.fld{+t, +q, +r, +a, +fs, +xs}:
      Pd.mn.no(Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.Efq{}, es, Pd.Pn.fld{t, q, r, a, fs, xs}, w), 1n+Pd.flen(fs), hf)

# App: f and x run first
# ----------------------

def mode.mono(tree: Bool, tk: Bool, x: Bk.Term, +dead: Bool, -tn: List<&2, Bool>, e: {Nv.Call.mode(tk, Bool.or(tree, dead), x, tn) == Nv.Call.run{} : Nv.Call}, n: {Bool.and(Bool.or(tree, dead), Bool.and(tk, Mk.is_var(x))) == False{} : Bool}) ->
  {Nv.Call.mode(tk, dead, x, tn) == Nv.Call.run{} : Nv.Call}:
  match tree tk x:
    case False{} _ _:
      e
    case True{} False{} +y:
      Mk.cm.f(y, dead, tn)
    case True{} True{} Bk.Term.Var{+v}:
      K.ft({Nv.Call.mode(True{}, dead, Bk.Term.Var{v}, tn) == Nv.Call.run{} : Nv.Call}, n)
    case True{} True{} Bk.Term.Ref{_}:
      {==}
    case True{} True{} Bk.Term.Ann{_, _}:
      {==}
    case True{} True{} Bk.Term.Let{_, _, _}:
      {==}
    case True{} True{} Bk.Term.Typ{_}:
      {==}
    case True{} True{} Bk.Term.Min{_, _}:
      {==}
    case True{} True{} Bk.Term.All{_, _, _}:
      {==}
    case True{} True{} Bk.Term.Lam{_, _}:
      {==}
    case True{} True{} Bk.Term.App{_, _, _}:
      {==}
    case True{} True{} Bk.Term.Sig{_, _, _}:
      {==}
    case True{} True{} Bk.Term.Tup{_, _, _}:
      {==}
    case True{} True{} Bk.Term.Prj{_}:
      {==}
    case True{} True{} Bk.Term.Enu{_}:
      {==}
    case True{} True{} Bk.Term.Lab{_}:
      {==}
    case True{} True{} Bk.Term.Mat{_, _, _}:
      {==}
    case True{} True{} Bk.Term.Efq{}:
      {==}
    case True{} True{} Bk.Term.Eql{_, _, _}:
      {==}
    case True{} True{} Bk.Term.Rfl{}:
      {==}
    case True{} True{} Bk.Term.Rwt{_, _, _}:
      {==}

def app.leaf(+dead: Bool, +dl: List<&2, Nv.Pend>, f: Nv.Out, x: Nv.Out) -> {Nv.App.out(Nv.Call.run{}, dead, dl, f, x) == Nv.Out.leaf(dl, Nv.App.out(Nv.Call.run{}, dead, Nil{}, f, x)) : Nv.Out}:
  match f x:
    case Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}

def AO(+sg: Nm.Trie<Nv.Sig>, +q: Bk.Quan, +f: Bk.Term, x: Bk.Term, +tn: List<&2, Bool>, +tree: Bool, +dl: List<&2, Nv.Pend>, +o: Nv.Call) -> Nv.Out:
  Nv.App.out(o, Cd.Quan.is_dead(q), dl, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, tree), Some{El.Term.takes(El.Term.head(f))}, Nv.Call.args(o, dl)), Nv.Term.out(sg, x, tn, False{}, None{}, Nil{}))

def app.lo(+sg: Nm.Trie<Nv.Sig>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +tn: List<&2, Bool>, +tree: Bool, +dl: List<&2, Nv.Pend>,
  +e: {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Bool.or(tree, Cd.Quan.is_dead(q)), x, tn) == Nv.Call.run{} : Nv.Call}, n: {Bool.and(Bool.or(tree, Cd.Quan.is_dead(q)), Bool.and(El.Term.takes(El.Term.head(f)), Mk.is_var(x))) == False{} : Bool}) ->
  LO(sg, Bk.Term.App{q, f, x}, tn, tree, dl):
  +tk = El.Term.takes(El.Term.head(f))
  %Equal.sym(Nv.Call, Nv.Call.mode(tk, Bool.or(tree, Cd.Quan.is_dead(q)), x, tn), Nv.Call.run{}, e) : {AO(sg, q, f, x, tn, tree, dl, _) == Nv.Out.leaf(dl, AO(sg, q, f, x, tn, False{}, Nil{}, Nv.Call.mode(tk, Cd.Quan.is_dead(q), x, tn))) : Nv.Out}
  %Equal.sym(Nv.Call, Nv.Call.mode(tk, Cd.Quan.is_dead(q), x, tn), Nv.Call.run{}, mode.mono(tree, tk, x, Cd.Quan.is_dead(q), tn, e, n)) : {AO(sg, q, f, x, tn, tree, dl, Nv.Call.run{}) == Nv.Out.leaf(dl, AO(sg, q, f, x, tn, False{}, Nil{}, _)) : Nv.Out}
  app.leaf(Cd.Quan.is_dead(q), dl, Nv.Term.out(sg, f, tn, False{}, Some{tk}, Nil{}), Nv.Term.out(sg, x, tn, False{}, None{}, Nil{}))

def app.wp(x: Bk.Term, +q: Bk.Quan, +f: Bk.Term, +e: List<&2, Bk.Term>, +ys: List<&2, El.Arg>, n: {Bool.and(El.Term.takes(El.Term.head(f)), Mk.is_var(x)) == False{} : Bool}) ->
  {W.WP(Bk.Term.App{q, f, x}, e, ys) == W.WR.leaf{Bk.Term.App{q, f, x}, e, ys} : W.WR}:
  match x:
    case Bk.Term.Var{+v}:
      %Equal.sym(Bool, El.Term.takes(El.Term.head(f)), False{}, Ev.and.t(El.Term.takes(El.Term.head(f)), n)) :
        {W.WP.app(_, W.WP(f, e, Con{El.Arg{q, El.Env.sub(e, v)}, ys}), Bk.Term.App{q, f, Bk.Term.Var{v}}, e, ys) == W.WR.leaf{Bk.Term.App{q, f, Bk.Term.Var{v}}, e, ys} : W.WR}
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def app.ew(tree: Bool, +x: Bk.Term, +q: Bk.Quan, +f: Bk.Term, +e: List<&2, Bk.Term>, +ys: List<&2, El.Arg>, n: {Bool.and(Bool.or(tree, Cd.Quan.is_dead(q)), Bool.and(El.Term.takes(El.Term.head(f)), Mk.is_var(x))) == False{} : Bool}) ->
  Gh.Imp(tree, {W.WP(Bk.Term.App{q, f, x}, e, ys) == W.WR.leaf{Bk.Term.App{q, f, x}, e, ys} : W.WR}):
  match tree:
    case True{}:
      app.wp(x, q, f, e, ys, n)
    case False{}:
      {==}
