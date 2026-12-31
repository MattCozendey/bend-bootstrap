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
import ./arity.bend as Ar
import ./ctx.bend as Cx
import ./evn.bend as Ev
import ./pend.bend as Pd
import ./kwt.bend as Kt
import ./mask.bend as Mk

# Leaves
# ------

# a term that takes no argument apart
def LO(-sg: Nm.Trie<Nv.Sig>, -u: Bk.Term, -tn: List<&2, Bool>, -me: Maybe<&2, List<&2, Word(8n)>>, -dl: List<&2, Nv.Pend>) -> Data:
  {Nv.Term.out(sg, u, tn, me, None{}, dl) == Nv.Out.leaf(dl, me, Nv.Term.out(sg, u, tn, None{}, None{}, Nil{})) : Nv.Out}

def SO(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +o: Nv.Out, +dl: List<&2, Nv.Pend>, vs: Cd.Val, p: Cd.Val, kf: List<&2, Cd.Frame>) -> Cd.Step:
  N.St(Nv.Out.code(o), P.env2(dl, me, Z, P.pick(N.ms(o), vs), p), kf)

def or.dup(t: Bool, -b: Bool) -> {Bool.or(t, b) == Bool.or(t, Bool.or(t, b)) : Bool}:
  match t:
    case True{}:
      {==}
    case False{}:
      {==}

# the code of a leaf pushes the arguments; it knows of one, or there is none
def leaf.nil(me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +kd: List<&2, Cd.Def>, +o: Nv.Out, +vs: Cd.Val, +kf: List<&2, Cd.Frame>) ->
  K.KR(kd, SO(me, Z, Nv.Out.leaf(Nil{}, me, o), Nil{}, vs, Cd.Val.nil{}, kf), N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), kf)):
  match me:
    case None{}:
      K.kr.refl(kd, N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), kf))
    case Some{+k}:
      K.kr.of1(kd, SO(Some{k}, Z, Nv.Out.leaf(Nil{}, Some{k}, o), Nil{}, vs, Cd.Val.nil{}, kf), N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), kf), L.leaf.tree(k, Z, o, kd, vs, Cd.Val.nil{}, kf))

# at a leaf, the code knows of all arguments
def all(p: Pd.Pn, Y: List<&2, Pd.FI>) -> Bool:
  match p Y:
    case Pd.Pn.args{Nil{}} Con{_, _}:
      False{}
    case _ _:
      True{}

def leaf.k(p: Pd.Pn, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +o: Nv.Out, +vs: Cd.Val, +kf: List<&2, Cd.Frame>, +tree: Bool, -ds: List<&2, Bk.Def>, h: Pd.POk(p, Y, tree, ds), n: {Pd.not.fl(p) == True{} : Bool}, ha: {all(p, Y) == True{} : Bool}) ->
  K.KR(kd, SO(me, Z, Nv.Out.leaf(Pd.sd(p), me, o), Pd.sd(p), vs, Pd.pl(sg, p, Y), kf), N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), Pd.apf(sg, Pd.cat(Pd.flat(p), Y), kf))):
  match p Y:
    case Pd.Pn.args{Nil{}} Nil{}:
      leaf.nil(me, Z, kd, o, vs, kf)
    case Pd.Pn.args{Nil{}} Con{+y, +Y2}:
      K.ff(K.KR(kd, SO(me, Z, Nv.Out.leaf(Nil{}, me, o), Nil{}, vs, Pd.pl(sg, Pd.Pn.args{Nil{}}, Con{y, Y2}), kf), N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), Pd.apf(sg, Pd.cat(Nil{}, Con{y, Y2}), kf))), ha)
    case Pd.Pn.args{Con{Pd.AI{+t, +q, +x}, +xs}} +Y0:
      +r = Pd.plx(sg, Pd.cat(Con{Pd.AI{t, q, x}, xs}, Y0))
      +dl = Pd.sdx(Con{Pd.AI{t, q, x}, xs})
      %Pd.raw.cat(Con{Pd.AI{t, q, x}, xs}, Y0) : K.KR(kd, SO(me, Z, Nv.Out.leaf(dl, me, o), dl, vs, r, kf), N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), Con{Cd.Frame{Cd.Code.apply{_, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, P.en1(r)}, kf}))
      K.kr.of1(kd, SO(me, Z, Nv.Out.leaf(dl, me, o), dl, vs, r, kf), N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), Con{Cd.Frame{Cd.Code.apply{Nv.Pend.is_raw(dl), Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, P.en1(r)}, kf}),
        L.leaf.run(me, Z, Nv.Pend.arg{t}, Pd.sdx(xs), o, kd, vs, r, r, kf, {==}))
    case Pd.Pn.two{+t, +q, +r, +a, +b, +xs} +Y0:
      +p1 = {Pd.Pn.two{t, q, r, a, b, xs} : Pd.Pn}
      +dl = {Con{Nv.Pend.two{t}, Pd.sdx(xs)} : List<&2, Nv.Pend>}
      +w = Pd.plx(sg, Pd.cat(Pd.flat(p1), Y0))
      +s2 = N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), Con{Cd.Frame{Cd.Code.apply{Nv.Pend.is_raw(dl), Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, P.en1(w)}, kf})
      %Pd.raw.cat(Pd.flat(p1), Y0) : K.KR(kd, SO(me, Z, Nv.Out.leaf(dl, me, o), dl, vs, Pd.pl(sg, p1, Y0), kf),
        N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), Con{Cd.Frame{Cd.Code.apply{_, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, P.en1(w)}, kf}))
      %or.dup(t, Nv.Pend.is_raw(Pd.sdx(xs))) : K.KR(kd, SO(me, Z, Nv.Out.leaf(dl, me, o), dl, vs, Pd.pl(sg, p1, Y0), kf),
        N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), Con{Cd.Frame{Cd.Code.apply{_, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, P.en1(w)}, kf}))
      K.kr.of1(kd, SO(me, Z, Nv.Out.leaf(dl, me, o), dl, vs, Pd.pl(sg, p1, Y0), kf), s2, L.leaf.run(me, Z, Nv.Pend.two{t}, Pd.sdx(xs), o, kd, vs, Pd.pl(sg, p1, Y0), w, kf, Pd.flat.pl(p1, Y0, sg, tree, ds, h, {==})))
    case Pd.Pn.fds{+t, +q, +fs, +xs} +Y0:
      +p1 = {Pd.Pn.fds{t, q, fs, xs} : Pd.Pn}
      K.ff(K.KR(kd, SO(me, Z, Nv.Out.leaf(Pd.sd(p1), me, o), Pd.sd(p1), vs, Pd.pl(sg, p1, Y0), kf), N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), Pd.apf(sg, Pd.cat(Pd.flat(p1), Y0), kf))), n)
    case Pd.Pn.fld{+t, +q, +r, +a, +fs, +xs} +Y0:
      +p1 = {Pd.Pn.fld{t, q, r, a, fs, xs} : Pd.Pn}
      K.ff(K.KR(kd, SO(me, Z, Nv.Out.leaf(Pd.sd(p1), me, o), Pd.sd(p1), vs, Pd.pl(sg, p1, Y0), kf), N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), Pd.apf(sg, Pd.cat(Pd.flat(p1), Y0), kf))), n)

# a leaf leaves no argument to Y
def leaf.all(p: Pd.Pn, Y: List<&2, Pd.FI>, me: Maybe<&2, List<&2, Word(8n)>>, -u: Bk.Term, -es: Gh.G, hl: Kt.HL(Y, me, u, es, p),
  hw: @+ys: List<&2, El.Arg> -> Gh.Imp(Nv.Me.tree(me), {W.WP(u, Gh.te(es), ys) == W.WR.leaf{u, Gh.te(es), ys} : W.WR})) -> {all(p, Y) == True{} : Bool}:
  match p Y me:
    case Pd.Pn.args{Nil{}} Nil{} _:
      {==}
    case Pd.Pn.args{Nil{}} Con{_, _} None{}:
      hl
    case Pd.Pn.args{Nil{}} Con{+y, +Y2} Some{_}:
      +ys = Pd.ag(Pd.Pn.args{Nil{}}, Kt.ini(Y2, y))
      Equal.sym(Bool, True{}, False{}, (%hw(ys) : {Ar.is_leaf(_) == False{} : Bool}; hl : {True{} == False{} : Bool}))
    case Pd.Pn.args{Con{_, _}} _ _:
      {==}
    case Pd.Pn.two{_, _, _, _, _, _} _ _:
      {==}
    case Pd.Pn.fds{_, _, _, _} _ _:
      {==}
    case Pd.Pn.fld{_, _, _, _, _, _} _ _:
      {==}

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
def k.leaf(+ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +u: Bk.Term, +p: Pd.Pn, hs: Gh.we(es, ds), +hp: Pd.POk(p, Y, Nv.Me.tree(me), ds), +hn: {Pd.not.fl(p) == True{} : Bool}, eo: LO(sg, u, Gh.tns(es), me, Pd.sd(p)),
  ew: Gh.Imp(Nv.Me.tree(me), {W.WP(u, Gh.te(es), Pd.ag(p, Y)) == W.WR.leaf{u, Gh.te(es), Pd.ag(p, Y)} : W.WR}), hw: {w == Kt.uwP(u, es, p, Y, F) : Nat}, ha: {all(p, Y) == True{} : Bool}) -> Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, u, es, p, w):
  +o = Pd.OU(sg, u, es, None{}, Nil{})
  +xs = Pd.cat(Pd.flat(p), Y)
  Kt.KW.leaf{u, es, xs, hs, Pd.flat.ok(p, Y, Nv.Me.tree(me), ds, hp, hn),
    (%Equal.sym(Nv.Out, Pd.OU(sg, u, es, me, Pd.sd(p)), Nv.Out.leaf(Pd.sd(p), me, o), eo) : K.KR(kd, SO(me, Z, _, Pd.sd(p), Gh.val(sg, es), Pd.pl(sg, p, Y), kf), Pd.stE(sg, u, es, Pd.apf(sg, xs, kf)));
      leaf.k(p, me, Z, Y, sg, kd, o, Gh.val(sg, es), kf, Nv.Me.tree(me), ds, hp, hn, ha) : K.KR(kd, SO(me, Z, Pd.OU(sg, u, es, me, Pd.sd(p)), Pd.sd(p), Gh.val(sg, es), Pd.pl(sg, p, Y), kf), Pd.stE(sg, u, es, Pd.apf(sg, xs, kf)))),
    leaf.e(Nv.Me.tree(me), ds, u, es, xs, Pd.ag(p, Y), w, F, Pd.flat.ag(p, Y, hn), ew, hw)}

def vx.fst(+tree: Bool, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +b: Gh.G, +xs: List<&2, Pd.AI>, +Y: List<&2, Pd.FI>, +ds: List<&2, Bk.Def>, +h: Pd.XOk(Pd.cat(Pd.flat(Pd.Pn.two{t, q, r, a, b, xs}), Y), tree, ds)) -> Ev.Vx(tree, ds, El.Quan.fld(r, q), Gh.tm(a)):
  ((+hv, +hw), _) = h
  Kt.vx.of(tree, t, El.Quan.fld(r, q), a, ds, (hv, hw))

# Efq
# ---

def k.efq.a1(+ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +t: Bool, +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>, +hp: Pd.POk(Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, Y, Nv.Me.tree(me), ds)) ->
  Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Efq{}, es, Pd.Pn.args{Con{Pd.AI{t, q, x}, xs}}, w):
  ((+hv, +hg), _) = hp
  Kt.KW.none{(1n, ({==}, {==})), Ev.efq.no(Nv.Me.tree(me), ds, Gh.te(es), q, Gh.tm(x), Pd.agx(Pd.cat(xs, Y)), Kt.vx.of(Nv.Me.tree(me), t, q, x, ds, (hv, hg)))}

def k.efq(p: Pd.Pn, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +hs: Gh.we(es, ds), +hp: Pd.POk(p, Y, Nv.Me.tree(me), ds), hf: Pd.Fit(p, Bk.Term.Efq{}), hw: Gh.Imp(Kt.nil(p), {w == Kt.uwP(Bk.Term.Efq{}, es, p, Y, F) : Nat}), +hl: Kt.HL(Y, me, Bk.Term.Efq{}, es, p)) ->
  Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Efq{}, es, p, w):
  match p:
    case Pd.Pn.args{Nil{}}:
      Kt.k.nil(Y, me, Z, Bk.Term.Efq{}, ds, sg, kd, kf, F, es, w, hs, hp, {==}, hl, hw, q => x => Y2 => hp2 => hl2 => k.efq.a1(ds, sg, kd, me, Z, Y2, kf, F, w, es, False{}, q, x, Nil{}, hp2))
    case Pd.Pn.args{Con{Pd.AI{+t, +q, +x}, +xs}}:
      k.efq.a1(ds, sg, kd, me, Z, Y, kf, F, w, es, t, q, x, xs, hp)
    case Pd.Pn.two{+t, +q, +r, +a, +b, +xs}:
      (+hq, +h1, +h2) = hp
      Kt.KW.none{(1n, ({==}, {==})), Ev.efq.no(Nv.Me.tree(me), ds, Gh.te(es), El.Quan.fld(r, q), Gh.tm(a), Pd.agx(Pd.cat(Con{Pd.AI{t, q, b}, xs}, Y)),
        vx.fst(Nv.Me.tree(me), t, q, r, a, b, xs, Y, ds, Pd.flat.ok(Pd.Pn.two{t, q, r, a, b, xs}, Y, Nv.Me.tree(me), ds, (hq, h1, h2), {==})))}
    case Pd.Pn.fds{+t, +q, +fs, +xs}:
      Pd.mn.no(Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Efq{}, es, Pd.Pn.fds{t, q, fs, xs}, w), Pd.flen(fs), hf)
    case Pd.Pn.fld{+t, +q, +r, +a, +fs, +xs}:
      Pd.mn.no(Kt.KWof(ds, sg, kd, me, Z, Y, kf, F, Bk.Term.Efq{}, es, Pd.Pn.fld{t, q, r, a, fs, xs}, w), 1n+Pd.flen(fs), hf)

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

def app.leaf(+me: Maybe<&2, List<&2, Word(8n)>>, +dead: Bool, +dl: List<&2, Nv.Pend>, f: Nv.Out, x: Nv.Out) -> {Nv.App.out(me, Nv.Call.run{}, dead, dl, f, x) == Nv.Out.leaf(dl, me, Nv.App.out(None{}, Nv.Call.run{}, dead, Nil{}, f, x)) : Nv.Out}:
  match f x:
    case Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}

def AO(+sg: Nm.Trie<Nv.Sig>, +q: Bk.Quan, +f: Bk.Term, x: Bk.Term, +tn: List<&2, Bool>, +me: Maybe<&2, List<&2, Word(8n)>>, +dl: List<&2, Nv.Pend>, +o: Nv.Call) -> Nv.Out:
  Nv.App.out(me, o, Cd.Quan.is_dead(q), dl, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, me), Some{El.Term.takes(El.Term.head(f))}, Nv.Call.args(o, dl)), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))

def app.lo(+sg: Nm.Trie<Nv.Sig>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +tn: List<&2, Bool>, +me: Maybe<&2, List<&2, Word(8n)>>, +dl: List<&2, Nv.Pend>,
  +e: {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Bool.or(Nv.Me.tree(me), Cd.Quan.is_dead(q)), x, tn) == Nv.Call.run{} : Nv.Call}, n: {Bool.and(Bool.or(Nv.Me.tree(me), Cd.Quan.is_dead(q)), Bool.and(El.Term.takes(El.Term.head(f)), Mk.is_var(x))) == False{} : Bool}) ->
  LO(sg, Bk.Term.App{q, f, x}, tn, me, dl):
  +tk = El.Term.takes(El.Term.head(f))
  %Equal.sym(Nv.Call, Nv.Call.mode(tk, Bool.or(Nv.Me.tree(me), Cd.Quan.is_dead(q)), x, tn), Nv.Call.run{}, e) : {AO(sg, q, f, x, tn, me, dl, _) == Nv.Out.leaf(dl, me, AO(sg, q, f, x, tn, None{}, Nil{}, Nv.Call.mode(tk, Cd.Quan.is_dead(q), x, tn))) : Nv.Out}
  %Equal.sym(Nv.Call, Nv.Call.mode(tk, Cd.Quan.is_dead(q), x, tn), Nv.Call.run{}, mode.mono(Nv.Me.tree(me), tk, x, Cd.Quan.is_dead(q), tn, e, n)) : {AO(sg, q, f, x, tn, me, dl, Nv.Call.run{}) == Nv.Out.leaf(dl, me, AO(sg, q, f, x, tn, None{}, Nil{}, _)) : Nv.Out}
  app.leaf(me, Cd.Quan.is_dead(q), dl, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))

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
