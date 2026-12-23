# Naive: the walk of a case tree by the machine: its result
# =========================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./ghost.bend as Gh
import ./ghost2.bend as G2
import ./weight.bend as Wt
import ./walk.bend as W
import ./arity.bend as Ar
import ./eval.bend as E
import ./ctx.bend as Cx
import ./evn.bend as Ev
import ./pend.bend as Pd
import ./raw.bend as Rw
import ./pick.bend as P
import ./nodes.bend as N
import ./nodes4.bend as L

# the measure of u with the arguments p and then Y, before the walk
def uwP(u: Bk.Term, +es: Gh.G, p: Pd.Pn, +Y: List<&2, Pd.FI>, +F: Nat) -> Nat:
  1n+Wt.uw(u, Wt.gws(es), Pd.wX(Pd.cat(Pd.flat(p), Y), F))

# the walk ends at the term u with the environment es and the arguments xs
def EL(tree: Bool, -ds: List<&2, Bk.Def>, -t: Bk.Term, -w: Nat, -R: W.WR, -u: Bk.Term, -es: Gh.G, -xs: List<&2, Pd.AI>, -F: Nat) -> Data:
  match tree:
    case True{}:
      {R == W.WR.leaf{u, Gh.te(es), Pd.agx(xs)} : W.WR}
    case False{}:
      Cx.Pg<ds, t, w, El.Term.spine(Pd.agx(xs), El.Term.subst(u, Gh.te(es), 0n)), Wt.uw(u, Wt.gws(es), Pd.wX(xs, F))>

# it ends at the node u, with no argument left
def EW(tree: Bool, -ds: List<&2, Bk.Def>, -t: Bk.Term, -w: Nat, -R: W.WR, -u: Bk.Term, -es: Gh.G, -F: Nat) -> Data:
  match tree:
    case True{}:
      {R == W.WR.waits{u, Gh.te(es)} : W.WR}
    case False{}:
      Cx.Pg<ds, t, w, El.Term.subst(u, Gh.te(es), 0n), F>

# from the machine's step s, Eval's term t with the measure w, and Eval's walk
# R, the machine and Eval both get to the end of the walk
type KW<-ds: List<&2, Bk.Def>, -sg: Nm.Trie<Nv.Sig>, -kd: List<&2, Cd.Def>, -me: Maybe<&2, List<&2, Word(8n)>>, -Z: Cd.Val, -s: Cd.Step, -t: Bk.Term, -w: Nat, -R: W.WR, -kf: List<&2, Cd.Frame>, -F: Nat> is Data:
  KW.leaf{u: Bk.Term, es: Gh.G, xs: List<&2, Pd.AI>, hs: Gh.we(es, ds), hx: Pd.XOk(xs, Nv.Me.tree(me), ds),
    k: K.KR(kd, s, Pd.stE(sg, u, es, Pd.apf(sg, xs, kf))), e: EL(Nv.Me.tree(me), ds, t, w, R, u, es, xs, F)}
  KW.wait{u: Bk.Term, es: Gh.G, ht: {El.Term.takes(u) == True{} : Bool}, hs: Gh.we(es, ds),
    k: K.KV(kd, s, Pd.wv(sg, u, es, me, Z), kf), e: EW(Nv.Me.tree(me), ds, t, w, R, u, es, F)}
  KW.none{k: K.KR(kd, s, Cd.Step.stuck{}), e: Ev.EN(Nv.Me.tree(me), ds, t, R)}

# the walk of u with the arguments p and then Y
def KWof(-ds: List<&2, Bk.Def>, -sg: Nm.Trie<Nv.Sig>, -kd: List<&2, Cd.Def>, -me: Maybe<&2, List<&2, Word(8n)>>, -Z: Cd.Val, -Y: List<&2, Pd.FI>, -kf: List<&2, Cd.Frame>, -F: Nat, -u: Bk.Term, -es: Gh.G, -p: Pd.Pn, -w: Nat) -> Data:
  KW<ds, sg, kd, me, Z, Pd.stP(sg, u, es, me, Z, Y, p, kf), El.Term.spine(Pd.ag(p, Y), El.Term.subst(u, Gh.te(es), 0n)), w, W.WP(u, Gh.te(es), Pd.ag(p, Y)), kf, F>

# y, then Y without its last argument
def ini(Y: List<&2, Pd.FI>, +y: Pd.FI) -> List<&2, Pd.FI>:
  match Y:
    case Nil{}:
      Nil{}
    case Con{y2, rest}:
      Con{y, ini(rest, y2)}

# At a leaf the code goes on with the arguments that it knows of. So Y must have
# none there: with an argument less, the walk gets to no leaf. Outside of a
# def's case tree, Y is empty.
def HL(Y: List<&2, Pd.FI>, me: Maybe<&2, List<&2, Word(8n)>>, -u: Bk.Term, -es: Gh.G, -p: Pd.Pn) -> Data:
  match Y me:
    case Nil{} _:
      Gh.Tt()
    case Con{_, _} None{}:
      {False{} == True{} : Bool}
    case Con{y, rest} Some{_}:
      {Ar.is_leaf(W.WP(u, Gh.te(es), Pd.ag(p, ini(rest, y)))) == False{} : Bool}

def IH(-u: Bk.Term, -ds: List<&2, Bk.Def>, -sg: Nm.Trie<Nv.Sig>, -kd: List<&2, Cd.Def>, -me: Maybe<&2, List<&2, Word(8n)>>, -Z: Cd.Val, -kf: List<&2, Cd.Frame>, -F: Nat) -> Type:
  @+Y: List<&2, Pd.FI> -> @+es: Gh.G -> @+p: Pd.Pn -> @+hs: Gh.we(es, ds) -> @+hp: Pd.POk(p, Y, Nv.Me.tree(me), ds) -> @+hf: Pd.Fit(p, u) -> @+hl: HL(Y, me, u, es, p) -> KWof(ds, sg, kd, me, Z, Y, kf, F, u, es, p, uwP(u, es, p, Y, F))

# a move of the walk, with any arguments at the end
def hl.map(Y: List<&2, Pd.FI>, me: Maybe<&2, List<&2, Word(8n)>>, -u: Bk.Term, -es: Gh.G, -p: Pd.Pn, -u2: Bk.Term, -es2: Gh.G, -p2: Pd.Pn,
  f: @+Y2: List<&2, Pd.FI> -> {W.WP(u, Gh.te(es), Pd.ag(p, Y2)) == W.WP(u2, Gh.te(es2), Pd.ag(p2, Y2)) : W.WR}, h: HL(Y, me, u, es, p)) -> HL(Y, me, u2, es2, p2):
  match Y me:
    case Nil{} _:
      {==}
    case Con{_, _} None{}:
      h
    case Con{+y, +rest} Some{_}:
      %f(ini(rest, y)) : {Ar.is_leaf(_) == False{} : Bool}
      h

# the code learns of the first argument of Y
def hl.more(Y: List<&2, Pd.FI>, -k: List<&2, Word(8n)>, -q: Bk.Quan, -x: Gh.G, -u: Bk.Term, -es: Gh.G, h: HL(Con{Pd.FI{q, x}, Y}, Some{k}, u, es, Pd.Pn.args{Nil{}})) -> HL(Y, Some{k}, u, es, Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}}):
  match Y:
    case Nil{}:
      {==}
    case Con{_, _}:
      h

# Moves before the walk
# ---------------------

# a move of Eval, or of the walk, from t and R to t2 and R2
def LK(tree: Bool, -ds: List<&2, Bk.Def>, -t: Bk.Term, -w: Nat, -R: W.WR, -t2: Bk.Term, -w2: Nat, -R2: W.WR) -> Data:
  match tree:
    case True{}:
      {R == R2 : W.WR}
    case False{}:
      Cx.Pg<ds, t, w, t2, w2>

def lk.es(tree: Bool, -ds: List<&2, Bk.Def>, -t: Bk.Term, -w: Nat, -R: W.WR, -t2: Bk.Term, -w2: Nat, -R2: W.WR, e: Ev.ES(tree, ds, t, R, t2, R2)) -> LK(tree, ds, t, w, R, t2, w2, R2):
  match tree:
    case True{}:
      e
    case False{}:
      Cx.Pg.steps{0n, e}

def el.map(tree: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, -w: Nat, -R: W.WR, -t2: Bk.Term, -w2: Nat, -R2: W.WR, +u: Bk.Term, +es: Gh.G, +xs: List<&2, Pd.AI>, +F: Nat,
  l: LK(tree, ds, t, w, R, t2, w2, R2), e: EL(tree, ds, t2, w2, R2, u, es, xs, F)) -> EL(tree, ds, t, w, R, u, es, xs, F):
  match tree:
    case True{}:
      Equal.trans(W.WR, R, R2, W.WR.leaf{u, Gh.te(es), Pd.agx(xs)}, l, e)
    case False{}:
      Cx.pg.trans(ds, t, w, t2, w2, El.Term.spine(Pd.agx(xs), El.Term.subst(u, Gh.te(es), 0n)), Wt.uw(u, Wt.gws(es), Pd.wX(xs, F)), l, e)

def ew.map(tree: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, -w: Nat, -R: W.WR, -t2: Bk.Term, -w2: Nat, -R2: W.WR, +u: Bk.Term, +es: Gh.G, +F: Nat,
  l: LK(tree, ds, t, w, R, t2, w2, R2), e: EW(tree, ds, t2, w2, R2, u, es, F)) -> EW(tree, ds, t, w, R, u, es, F):
  match tree:
    case True{}:
      Equal.trans(W.WR, R, R2, W.WR.waits{u, Gh.te(es)}, l, e)
    case False{}:
      Cx.pg.trans(ds, t, w, t2, w2, El.Term.subst(u, Gh.te(es), 0n), F, l, e)

def stk.pg(+ds: List<&2, Bk.Def>, +t: Bk.Term, -w: Nat, -t2: Bk.Term, -w2: Nat, l: Cx.Pg<ds, t, w, t2, w2>, h: Ev.Stk(ds, t2)) -> Ev.Stk(ds, t):
  match l:
    case Cx.Pg.steps{+j, e}:
      (+i, +v, g, n) = h
      (1n+Nat.add(j, i), v,
        Equal.trans(Maybe<Bk.Term>, El.Eval.run(Nat.add(1n+j, i), ds, Some{t}), El.Eval.run(i, ds, El.Eval.run(1n+j, ds, Some{t})), Some{v}, Cx.run.add(1n+j, i, ds, Some{t}),
          (%Equal.sym(Maybe<Bk.Term>, El.Eval.run(1n+j, ds, Some{t}), Some{t2}, e) : {El.Eval.run(i, ds, _) == Some{v} : Maybe<Bk.Term>}; g : {El.Eval.run(i, ds, El.Eval.run(1n+j, ds, Some{t})) == Some{v} : Maybe<Bk.Term>})), n)
    case Cx.Pg.same{e, _, _}:
      %Equal.sym(Bk.Term, t, t2, e) : Ev.Stk(ds, _)
      h

def en.map(tree: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, -w: Nat, -R: W.WR, -t2: Bk.Term, -w2: Nat, -R2: W.WR,
  l: LK(tree, ds, t, w, R, t2, w2, R2), e: Ev.EN(tree, ds, t2, R2)) -> Ev.EN(tree, ds, t, R):
  match tree:
    case True{}:
      Equal.trans(W.WR, R, R2, W.WR.none{}, l, e)
    case False{}:
      stk.pg(ds, t, w, t2, w2, l, e)

def kw.map(+sg: Nm.Trie<Nv.Sig>, +kf: List<&2, Cd.Frame>, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +ds: List<&2, Bk.Def>, +kd: List<&2, Cd.Def>, +s: Cd.Step, +t: Bk.Term, -w: Nat, -R: W.WR, -s2: Cd.Step, -t2: Bk.Term, -w2: Nat, -R2: W.WR, +F: Nat,
  k: K.KR(kd, s, s2), l: LK(Nv.Me.tree(me), ds, t, w, R, t2, w2, R2), r: KW<ds, sg, kd, me, Z, s2, t2, w2, R2, kf, F>) -> KW<ds, sg, kd, me, Z, s, t, w, R, kf, F>:
  match r:
    case KW.leaf{+u, +es, +xs, hs, hx, k2, e}:
      KW.leaf{u, es, xs, hs, hx, K.kr.trans(kd, s, s2, Pd.stE(sg, u, es, Pd.apf(sg, xs, kf)), k, k2), el.map(Nv.Me.tree(me), ds, t, w, R, t2, w2, R2, u, es, xs, F, l, e)}
    case KW.wait{+u, +es, ht, hs, k2, e}:
      KW.wait{u, es, ht, hs, K.ke.pre(kd, s, s2, Cd.Step.ret(Pd.wv(sg, u, es, me, Z), kf), K.rw(Pd.wv(sg, u, es, me, Z), kf), k, k2), ew.map(Nv.Me.tree(me), ds, t, w, R, t2, w2, R2, u, es, F, l, e)}
    case KW.none{k2, e}:
      KW.none{K.kr.trans(kd, s, s2, Cd.Step.stuck{}, k, k2), en.map(Nv.Me.tree(me), ds, t, w, R, t2, w2, R2, l, e)}

# the machine moves, and Eval does not
def kw.pre(+sg: Nm.Trie<Nv.Sig>, +kf: List<&2, Cd.Frame>, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, -ds: List<&2, Bk.Def>, +kd: List<&2, Cd.Def>, +s: Cd.Step, -t: Bk.Term, -w: Nat, -R: W.WR, -s2: Cd.Step, -F: Nat,
  k: K.KR(kd, s, s2), r: KW<ds, sg, kd, me, Z, s2, t, w, R, kf, F>) -> KW<ds, sg, kd, me, Z, s, t, w, R, kf, F>:
  match r:
    case KW.leaf{+u, +es, +xs, hs, hx, k2, e}:
      KW.leaf{u, es, xs, hs, hx, K.kr.trans(kd, s, s2, Pd.stE(sg, u, es, Pd.apf(sg, xs, kf)), k, k2), e}
    case KW.wait{+u, +es, ht, hs, k2, e}:
      KW.wait{u, es, ht, hs, K.ke.pre(kd, s, s2, Cd.Step.ret(Pd.wv(sg, u, es, me, Z), kf), K.rw(Pd.wv(sg, u, es, me, Z), kf), k, k2), e}
    case KW.none{k2, e}:
      KW.none{K.kr.trans(kd, s, s2, Cd.Step.stuck{}, k, k2), e}

# a move of both, from u with es and p to u2 with es2 and p2
def kw.go(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, Pd.FI>, +sg: Nm.Trie<Nv.Sig>, +kf: List<&2, Cd.Frame>, +ds: List<&2, Bk.Def>, +kd: List<&2, Cd.Def>, +F: Nat, +w: Nat, +u: Bk.Term, +es: Gh.G, +p: Pd.Pn, +u2: Bk.Term, +es2: Gh.G, +p2: Pd.Pn,
  k: K.KR(kd, Pd.stP(sg, u, es, me, Z, Y, p, kf), Pd.stP(sg, u2, es2, me, Z, Y, p2, kf)),
  l: Ev.ES(Nv.Me.tree(me), ds, El.Term.spine(Pd.ag(p, Y), El.Term.subst(u, Gh.te(es), 0n)), W.WP(u, Gh.te(es), Pd.ag(p, Y)), El.Term.spine(Pd.ag(p2, Y), El.Term.subst(u2, Gh.te(es2), 0n)), W.WP(u2, Gh.te(es2), Pd.ag(p2, Y))),
  r: KWof(ds, sg, kd, me, Z, Y, kf, F, u2, es2, p2, uwP(u2, es2, p2, Y, F))) -> KWof(ds, sg, kd, me, Z, Y, kf, F, u, es, p, w):
  +t = El.Term.spine(Pd.ag(p, Y), El.Term.subst(u, Gh.te(es), 0n))
  +t2 = El.Term.spine(Pd.ag(p2, Y), El.Term.subst(u2, Gh.te(es2), 0n))
  kw.map(sg, kf, me, Z, ds, kd, Pd.stP(sg, u, es, me, Z, Y, p, kf), t, w, W.WP(u, Gh.te(es), Pd.ag(p, Y)), Pd.stP(sg, u2, es2, me, Z, Y, p2, kf), t2, uwP(u2, es2, p2, Y, F), W.WP(u2, Gh.te(es2), Pd.ag(p2, Y)), F,
    k, lk.es(Nv.Me.tree(me), ds, t, w, W.WP(u, Gh.te(es), Pd.ag(p, Y)), t2, uwP(u2, es2, p2, Y, F), W.WP(u2, Gh.te(es2), Pd.ag(p2, Y)), l), r)

# Nodes with no argument
# ----------------------

# no argument waits
def nil(p: Pd.Pn) -> Bool:
  match p:
    case Pd.Pn.args{Nil{}}:
      True{}
    case _:
      False{}

def uw.nd(u: Bk.Term, +ws: List<&2, Nat>, +a: Nat, h: {El.Term.takes(u) == True{} : Bool}) -> {Wt.uw(u, ws, a) == 1n+a : Nat}:
  match u:
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Var{+z0}:
      K.ff({Wt.uw(Bk.Term.Var{z0}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Ref{z0}:
      K.ff({Wt.uw(Bk.Term.Ref{z0}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Ann{z0, z1}:
      K.ff({Wt.uw(Bk.Term.Ann{z0, z1}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Let{z0, z1, z2}:
      K.ff({Wt.uw(Bk.Term.Let{z0, z1, z2}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Typ{z0}:
      K.ff({Wt.uw(Bk.Term.Typ{z0}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Min{z0, z1}:
      K.ff({Wt.uw(Bk.Term.Min{z0, z1}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.All{z0, z1, z2}:
      K.ff({Wt.uw(Bk.Term.All{z0, z1, z2}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.App{z0, z1, z2}:
      K.ff({Wt.uw(Bk.Term.App{z0, z1, z2}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Sig{z0, z1, z2}:
      K.ff({Wt.uw(Bk.Term.Sig{z0, z1, z2}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Tup{z0, z1, z2}:
      K.ff({Wt.uw(Bk.Term.Tup{z0, z1, z2}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Enu{z0}:
      K.ff({Wt.uw(Bk.Term.Enu{z0}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Lab{z0}:
      K.ff({Wt.uw(Bk.Term.Lab{z0}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Eql{z0, z1, z2}:
      K.ff({Wt.uw(Bk.Term.Eql{z0, z1, z2}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Rfl{}:
      K.ff({Wt.uw(Bk.Term.Rfl{}, ws, a) == 1n+a : Nat}, h)
    case Bk.Term.Rwt{z0, z1, z2}:
      K.ff({Wt.uw(Bk.Term.Rwt{z0, z1, z2}, ws, a) == 1n+a : Nat}, h)

def wait.e(tree: Bool, -ds: List<&2, Bk.Def>, +u: Bk.Term, +es: Gh.G, +w: Nat, +F: Nat, +ht: {El.Term.takes(u) == True{} : Bool}, hw: {w == uwP(u, es, Pd.Pn.args{Nil{}}, Nil{}, F) : Nat}) ->
  EW(tree, ds, El.Term.subst(u, Gh.te(es), 0n), w, W.WP(u, Gh.te(es), Nil{}), u, es, F):
  match tree:
    case True{}:
      G2.node.waits(u, Gh.te(es), ht)
    case False{}:
      Cx.Pg.same{{==}, 1n, Equal.trans(Nat, w, 1n+Wt.uw(u, Wt.gws(es), F), 2n+F, hw, Equal.cong(Nat, Nat, n => 1n+n, Wt.uw(u, Wt.gws(es), F), 1n+F, uw.nd(u, Wt.gws(es), F, ht)))}

# a node of the case tree of k that finds no argument
def pap.lam(+q: Bk.Quan, o: Nv.Out, +k: List<&2, Word(8n)>, -kd: List<&2, Cd.Def>, +vs: Cd.Val, +Z: Cd.Val, +kf: List<&2, Cd.Frame>) ->
  K.KV(kd, N.St(Nv.Out.code(Nv.Lam.out(Some{k}, Nil{}, q, o)), N.en2(Z, P.pick(N.ms(Nv.Lam.out(Some{k}, Nil{}, q, o)), vs), Cd.Val.nil{}), kf), Cd.Val.pap{k, Cd.Quan.is_dead(q), Z}, kf):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (2n, {==})

def pap.prj(o: Nv.Out, +k: List<&2, Word(8n)>, -kd: List<&2, Cd.Def>, +vs: Cd.Val, +Z: Cd.Val, +kf: List<&2, Cd.Frame>) ->
  K.KV(kd, N.St(Nv.Out.code(Nv.Prj.out(Some{k}, Nil{}, o)), N.en2(Z, P.pick(N.ms(Nv.Prj.out(Some{k}, Nil{}, o)), vs), Cd.Val.nil{}), kf), Cd.Val.pap{k, False{}, Z}, kf):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (2n, {==})

def pap.mat(+m: Nv.Mode, +j: List<&2, Word(8n)>, a: Nv.Out, b: Nv.Out, +k: List<&2, Word(8n)>, -kd: List<&2, Cd.Def>, +vs: Cd.Val, +Z: Cd.Val, +kf: List<&2, Cd.Frame>) ->
  K.KV(kd, N.St(Nv.Out.code(Nv.Mat.out(Some{k}, Nil{}, m, j, a, b)), N.en2(Z, P.pick(N.ms(Nv.Mat.out(Some{k}, Nil{}, m, j, a, b)), vs), Cd.Val.nil{}), kf), Cd.Val.pap{k, False{}, Z}, kf):
  match a b:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      (2n, {==})

def pap.run(u: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +es: Gh.G, +k: List<&2, Word(8n)>, +Z: Cd.Val, -kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>, h: {El.Term.takes(u) == True{} : Bool}) ->
  K.KV(kd, Pd.stP(sg, u, es, Some{k}, Z, Nil{}, Pd.Pn.args{Nil{}}, kf), Cd.Val.pap{k, Nv.Term.is_dead_fun(u), Z}, kf):
  match u:
    case Bk.Term.Lam{+q0, +b}:
      pap.lam(q0, Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), L.arg0()), Gh.tns(es)}, Some{k}, None{}, Nv.Lam.rest(L.arg0())), k, kd, Gh.val(sg, es), Z, kf)
    case Bk.Term.Prj{+f}:
      pap.prj(Nv.Term.out(sg, f, Gh.tns(es), Some{k}, None{}, Nv.Prj.rest(L.arg0())), k, kd, Gh.val(sg, es), Z, kf)
    case Bk.Term.Mat{+j, +a, +m}:
      +o = Nv.Mat.mode(L.arg0(), Nv.Mat.fields(a))
      pap.mat(o, j, Nv.Term.out(sg, a, Gh.tns(es), Some{k}, None{}, Nv.Mat.hit(o, L.arg0())), Nv.Term.out(sg, m, Gh.tns(es), Some{k}, None{}, Nv.Mat.miss(o, L.arg0())), k, kd, Gh.val(sg, es), Z, kf)
    case Bk.Term.Efq{}:
      (2n, {==})
    case Bk.Term.Var{+z0}:
      K.ff(K.KV(kd, Pd.stP(sg, Bk.Term.Var{z0}, es, Some{k}, Z, Nil{}, Pd.Pn.args{Nil{}}, kf), Cd.Val.pap{k, Nv.Term.is_dead_fun(Bk.Term.Var{z0}), Z}, kf), h)
    case Bk.Term.Ref{+z0}:
      K.ff(K.KV(kd, Pd.stP(sg, Bk.Term.Ref{z0}, es, Some{k}, Z, Nil{}, Pd.Pn.args{Nil{}}, kf), Cd.Val.pap{k, Nv.Term.is_dead_fun(Bk.Term.Ref{z0}), Z}, kf), h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(K.KV(kd, Pd.stP(sg, Bk.Term.Ann{z0, z1}, es, Some{k}, Z, Nil{}, Pd.Pn.args{Nil{}}, kf), Cd.Val.pap{k, Nv.Term.is_dead_fun(Bk.Term.Ann{z0, z1}), Z}, kf), h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(K.KV(kd, Pd.stP(sg, Bk.Term.Let{z0, z1, z2}, es, Some{k}, Z, Nil{}, Pd.Pn.args{Nil{}}, kf), Cd.Val.pap{k, Nv.Term.is_dead_fun(Bk.Term.Let{z0, z1, z2}), Z}, kf), h)
    case Bk.Term.Typ{+z0}:
      K.ff(K.KV(kd, Pd.stP(sg, Bk.Term.Typ{z0}, es, Some{k}, Z, Nil{}, Pd.Pn.args{Nil{}}, kf), Cd.Val.pap{k, Nv.Term.is_dead_fun(Bk.Term.Typ{z0}), Z}, kf), h)
    case Bk.Term.Min{+z0, +z1}:
      K.ff(K.KV(kd, Pd.stP(sg, Bk.Term.Min{z0, z1}, es, Some{k}, Z, Nil{}, Pd.Pn.args{Nil{}}, kf), Cd.Val.pap{k, Nv.Term.is_dead_fun(Bk.Term.Min{z0, z1}), Z}, kf), h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff(K.KV(kd, Pd.stP(sg, Bk.Term.All{z0, z1, z2}, es, Some{k}, Z, Nil{}, Pd.Pn.args{Nil{}}, kf), Cd.Val.pap{k, Nv.Term.is_dead_fun(Bk.Term.All{z0, z1, z2}), Z}, kf), h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(K.KV(kd, Pd.stP(sg, Bk.Term.App{z0, z1, z2}, es, Some{k}, Z, Nil{}, Pd.Pn.args{Nil{}}, kf), Cd.Val.pap{k, Nv.Term.is_dead_fun(Bk.Term.App{z0, z1, z2}), Z}, kf), h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff(K.KV(kd, Pd.stP(sg, Bk.Term.Sig{z0, z1, z2}, es, Some{k}, Z, Nil{}, Pd.Pn.args{Nil{}}, kf), Cd.Val.pap{k, Nv.Term.is_dead_fun(Bk.Term.Sig{z0, z1, z2}), Z}, kf), h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff(K.KV(kd, Pd.stP(sg, Bk.Term.Tup{z0, z1, z2}, es, Some{k}, Z, Nil{}, Pd.Pn.args{Nil{}}, kf), Cd.Val.pap{k, Nv.Term.is_dead_fun(Bk.Term.Tup{z0, z1, z2}), Z}, kf), h)
    case Bk.Term.Enu{+z0}:
      K.ff(K.KV(kd, Pd.stP(sg, Bk.Term.Enu{z0}, es, Some{k}, Z, Nil{}, Pd.Pn.args{Nil{}}, kf), Cd.Val.pap{k, Nv.Term.is_dead_fun(Bk.Term.Enu{z0}), Z}, kf), h)
    case Bk.Term.Lab{+z0}:
      K.ff(K.KV(kd, Pd.stP(sg, Bk.Term.Lab{z0}, es, Some{k}, Z, Nil{}, Pd.Pn.args{Nil{}}, kf), Cd.Val.pap{k, Nv.Term.is_dead_fun(Bk.Term.Lab{z0}), Z}, kf), h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff(K.KV(kd, Pd.stP(sg, Bk.Term.Eql{z0, z1, z2}, es, Some{k}, Z, Nil{}, Pd.Pn.args{Nil{}}, kf), Cd.Val.pap{k, Nv.Term.is_dead_fun(Bk.Term.Eql{z0, z1, z2}), Z}, kf), h)
    case Bk.Term.Rfl{}:
      K.ff(K.KV(kd, Pd.stP(sg, Bk.Term.Rfl{}, es, Some{k}, Z, Nil{}, Pd.Pn.args{Nil{}}, kf), Cd.Val.pap{k, Nv.Term.is_dead_fun(Bk.Term.Rfl{}), Z}, kf), h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(K.KV(kd, Pd.stP(sg, Bk.Term.Rwt{z0, z1, z2}, es, Some{k}, Z, Nil{}, Pd.Pn.args{Nil{}}, kf), Cd.Val.pap{k, Nv.Term.is_dead_fun(Bk.Term.Rwt{z0, z1, z2}), Z}, kf), h)

# and one that finds the argument x: its code is the code that knows of x
def go.lam(+q: Bk.Quan, o: Nv.Out, +k: List<&2, Word(8n)>, -kd: List<&2, Cd.Def>, +vs: Cd.Val, +a: Cd.Val, +b: Cd.Val, +Z: Cd.Val, +kf: List<&2, Cd.Frame>) ->
  K.KR1(kd, N.St(Nv.Out.code(Nv.Lam.out(Some{k}, Nil{}, q, o)), N.en2(Z, P.pick(N.ms(Nv.Lam.out(Some{k}, Nil{}, q, o)), vs), Cd.Val.con{a, b}), kf),
    N.St(Nv.Out.code(Nv.Lam.out(Some{k}, L.arg0(), q, o)), N.en2(Z, P.pick(N.ms(Nv.Lam.out(Some{k}, L.arg0(), q, o)), vs), Cd.Val.con{a, b}), kf)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (0n, {==})

def go.prj(o: Nv.Out, +k: List<&2, Word(8n)>, -kd: List<&2, Cd.Def>, +vs: Cd.Val, +a: Cd.Val, +b: Cd.Val, +Z: Cd.Val, +kf: List<&2, Cd.Frame>) ->
  K.KR1(kd, N.St(Nv.Out.code(Nv.Prj.out(Some{k}, Nil{}, o)), N.en2(Z, P.pick(N.ms(Nv.Prj.out(Some{k}, Nil{}, o)), vs), Cd.Val.con{a, b}), kf),
    N.St(Nv.Out.code(Nv.Prj.out(Some{k}, L.arg0(), o)), N.en2(Z, P.pick(N.ms(Nv.Prj.out(Some{k}, L.arg0(), o)), vs), Cd.Val.con{a, b}), kf)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (0n, {==})

def go.mat(+m: Nv.Mode, +j: List<&2, Word(8n)>, h: Nv.Out, d: Nv.Out, +k: List<&2, Word(8n)>, -kd: List<&2, Cd.Def>, +vs: Cd.Val, +a: Cd.Val, +b: Cd.Val, +Z: Cd.Val, +kf: List<&2, Cd.Frame>) ->
  K.KR1(kd, N.St(Nv.Out.code(Nv.Mat.out(Some{k}, Nil{}, m, j, h, d)), N.en2(Z, P.pick(N.ms(Nv.Mat.out(Some{k}, Nil{}, m, j, h, d)), vs), Cd.Val.con{a, b}), kf),
    N.St(Nv.Out.code(Nv.Mat.out(Some{k}, L.arg0(), m, j, h, d)), N.en2(Z, P.pick(N.ms(Nv.Mat.out(Some{k}, L.arg0(), m, j, h, d)), vs), Cd.Val.con{a, b}), kf)):
  match h d:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      (0n, {==})

def go.run(u: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +es: Gh.G, +k: List<&2, Word(8n)>, +Z: Cd.Val, +q: Bk.Quan, +x: Gh.G, +Y: List<&2, Pd.FI>, -kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>, h: {El.Term.takes(u) == True{} : Bool}) ->
  K.KR1(kd, Pd.stP(sg, u, es, Some{k}, Z, Con{Pd.FI{q, x}, Y}, Pd.Pn.args{Nil{}}, kf), Pd.stP(sg, u, es, Some{k}, Z, Y, Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}}, kf)):
  match u:
    case Bk.Term.Lam{+q0, +b}:
      go.lam(q0, Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q0), L.arg0()), Gh.tns(es)}, Some{k}, None{}, Nv.Lam.rest(L.arg0())), k, kd, Gh.val(sg, es), N.fl(Cd.Quan.is_dead(q)), Cd.Val.con{Gh.val(sg, x), Pd.plx(sg, Pd.ay(Y))}, Z, kf)
    case Bk.Term.Prj{+f}:
      go.prj(Nv.Term.out(sg, f, Gh.tns(es), Some{k}, None{}, Nv.Prj.rest(L.arg0())), k, kd, Gh.val(sg, es), N.fl(Cd.Quan.is_dead(q)), Cd.Val.con{Gh.val(sg, x), Pd.plx(sg, Pd.ay(Y))}, Z, kf)
    case Bk.Term.Mat{+j, +a, +m}:
      +o = Nv.Mat.mode(L.arg0(), Nv.Mat.fields(a))
      go.mat(o, j, Nv.Term.out(sg, a, Gh.tns(es), Some{k}, None{}, Nv.Mat.hit(o, L.arg0())), Nv.Term.out(sg, m, Gh.tns(es), Some{k}, None{}, Nv.Mat.miss(o, L.arg0())), k, kd, Gh.val(sg, es), N.fl(Cd.Quan.is_dead(q)), Cd.Val.con{Gh.val(sg, x), Pd.plx(sg, Pd.ay(Y))}, Z, kf)
    case Bk.Term.Efq{}:
      (0n, {==})
    case Bk.Term.Var{+z0}:
      K.ff(K.KR1(kd, Pd.stP(sg, Bk.Term.Var{z0}, es, Some{k}, Z, Con{Pd.FI{q, x}, Y}, Pd.Pn.args{Nil{}}, kf), Pd.stP(sg, Bk.Term.Var{z0}, es, Some{k}, Z, Y, Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}}, kf)), h)
    case Bk.Term.Ref{+z0}:
      K.ff(K.KR1(kd, Pd.stP(sg, Bk.Term.Ref{z0}, es, Some{k}, Z, Con{Pd.FI{q, x}, Y}, Pd.Pn.args{Nil{}}, kf), Pd.stP(sg, Bk.Term.Ref{z0}, es, Some{k}, Z, Y, Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}}, kf)), h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(K.KR1(kd, Pd.stP(sg, Bk.Term.Ann{z0, z1}, es, Some{k}, Z, Con{Pd.FI{q, x}, Y}, Pd.Pn.args{Nil{}}, kf), Pd.stP(sg, Bk.Term.Ann{z0, z1}, es, Some{k}, Z, Y, Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}}, kf)), h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(K.KR1(kd, Pd.stP(sg, Bk.Term.Let{z0, z1, z2}, es, Some{k}, Z, Con{Pd.FI{q, x}, Y}, Pd.Pn.args{Nil{}}, kf), Pd.stP(sg, Bk.Term.Let{z0, z1, z2}, es, Some{k}, Z, Y, Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}}, kf)), h)
    case Bk.Term.Typ{+z0}:
      K.ff(K.KR1(kd, Pd.stP(sg, Bk.Term.Typ{z0}, es, Some{k}, Z, Con{Pd.FI{q, x}, Y}, Pd.Pn.args{Nil{}}, kf), Pd.stP(sg, Bk.Term.Typ{z0}, es, Some{k}, Z, Y, Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}}, kf)), h)
    case Bk.Term.Min{+z0, +z1}:
      K.ff(K.KR1(kd, Pd.stP(sg, Bk.Term.Min{z0, z1}, es, Some{k}, Z, Con{Pd.FI{q, x}, Y}, Pd.Pn.args{Nil{}}, kf), Pd.stP(sg, Bk.Term.Min{z0, z1}, es, Some{k}, Z, Y, Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}}, kf)), h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff(K.KR1(kd, Pd.stP(sg, Bk.Term.All{z0, z1, z2}, es, Some{k}, Z, Con{Pd.FI{q, x}, Y}, Pd.Pn.args{Nil{}}, kf), Pd.stP(sg, Bk.Term.All{z0, z1, z2}, es, Some{k}, Z, Y, Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}}, kf)), h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(K.KR1(kd, Pd.stP(sg, Bk.Term.App{z0, z1, z2}, es, Some{k}, Z, Con{Pd.FI{q, x}, Y}, Pd.Pn.args{Nil{}}, kf), Pd.stP(sg, Bk.Term.App{z0, z1, z2}, es, Some{k}, Z, Y, Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}}, kf)), h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff(K.KR1(kd, Pd.stP(sg, Bk.Term.Sig{z0, z1, z2}, es, Some{k}, Z, Con{Pd.FI{q, x}, Y}, Pd.Pn.args{Nil{}}, kf), Pd.stP(sg, Bk.Term.Sig{z0, z1, z2}, es, Some{k}, Z, Y, Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}}, kf)), h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff(K.KR1(kd, Pd.stP(sg, Bk.Term.Tup{z0, z1, z2}, es, Some{k}, Z, Con{Pd.FI{q, x}, Y}, Pd.Pn.args{Nil{}}, kf), Pd.stP(sg, Bk.Term.Tup{z0, z1, z2}, es, Some{k}, Z, Y, Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}}, kf)), h)
    case Bk.Term.Enu{+z0}:
      K.ff(K.KR1(kd, Pd.stP(sg, Bk.Term.Enu{z0}, es, Some{k}, Z, Con{Pd.FI{q, x}, Y}, Pd.Pn.args{Nil{}}, kf), Pd.stP(sg, Bk.Term.Enu{z0}, es, Some{k}, Z, Y, Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}}, kf)), h)
    case Bk.Term.Lab{+z0}:
      K.ff(K.KR1(kd, Pd.stP(sg, Bk.Term.Lab{z0}, es, Some{k}, Z, Con{Pd.FI{q, x}, Y}, Pd.Pn.args{Nil{}}, kf), Pd.stP(sg, Bk.Term.Lab{z0}, es, Some{k}, Z, Y, Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}}, kf)), h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff(K.KR1(kd, Pd.stP(sg, Bk.Term.Eql{z0, z1, z2}, es, Some{k}, Z, Con{Pd.FI{q, x}, Y}, Pd.Pn.args{Nil{}}, kf), Pd.stP(sg, Bk.Term.Eql{z0, z1, z2}, es, Some{k}, Z, Y, Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}}, kf)), h)
    case Bk.Term.Rfl{}:
      K.ff(K.KR1(kd, Pd.stP(sg, Bk.Term.Rfl{}, es, Some{k}, Z, Con{Pd.FI{q, x}, Y}, Pd.Pn.args{Nil{}}, kf), Pd.stP(sg, Bk.Term.Rfl{}, es, Some{k}, Z, Y, Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}}, kf)), h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(K.KR1(kd, Pd.stP(sg, Bk.Term.Rwt{z0, z1, z2}, es, Some{k}, Z, Con{Pd.FI{q, x}, Y}, Pd.Pn.args{Nil{}}, kf), Pd.stP(sg, Bk.Term.Rwt{z0, z1, z2}, es, Some{k}, Z, Y, Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}}, kf)), h)

# No argument is left that the code knows of: the walk waits, or it goes on with
# the first one of Y.
def k.nil(Y: List<&2, Pd.FI>, me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +u: Bk.Term, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>, +F: Nat, +es: Gh.G, +w: Nat,
  hs: Gh.we(es, ds), hp: Pd.POk(Pd.Pn.args{Nil{}}, Y, Nv.Me.tree(me), ds), +ht: {El.Term.takes(u) == True{} : Bool}, hl: HL(Y, me, u, es, Pd.Pn.args{Nil{}}), hw: {w == uwP(u, es, Pd.Pn.args{Nil{}}, Y, F) : Nat},
  f: @+q: Bk.Quan -> @+x: Gh.G -> @+Y2: List<&2, Pd.FI> -> @+hp2: Pd.POk(Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}}, Y2, Nv.Me.tree(me), ds) -> @+hl2: HL(Y2, me, u, es, Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}}) ->
    KWof(ds, sg, kd, me, Z, Y2, kf, F, u, es, Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}}, w)) -> KWof(ds, sg, kd, me, Z, Y, kf, F, u, es, Pd.Pn.args{Nil{}}, w):
  match Y me:
    case Nil{} None{}:
      KW.wait{u, es, ht, hs, Rw.clo.run(u, sg, es, kd, kf, ht), wait.e(False{}, ds, u, es, w, F, ht, hw)}
    case Nil{} Some{+k}:
      KW.wait{u, es, ht, hs, pap.run(u, sg, es, k, Z, kd, kf, ht), wait.e(True{}, ds, u, es, w, F, ht, hw)}
    case Con{Pd.FI{+q, +x}, +rest} None{}:
      K.ff(KWof(ds, sg, kd, None{}, Z, Con{Pd.FI{q, x}, rest}, kf, F, u, es, Pd.Pn.args{Nil{}}, w), hl)
    case Con{Pd.FI{+q, +x}, +rest} Some{+k}:
      +p1 = {Pd.Pn.args{Con{Pd.AI{False{}, q, x}, Nil{}}} : Pd.Pn}
      +Y1 = {Con{Pd.FI{q, x}, rest} : List<&2, Pd.FI>}
      kw.pre(sg, kf, Some{k}, Z, ds, kd, Pd.stP(sg, u, es, Some{k}, Z, Y1, Pd.Pn.args{Nil{}}, kf), El.Term.spine(Pd.ag(p1, rest), El.Term.subst(u, Gh.te(es), 0n)), w, W.WP(u, Gh.te(es), Pd.ag(p1, rest)), Pd.stP(sg, u, es, Some{k}, Z, rest, p1, kf), F,
        K.kr.of1(kd, Pd.stP(sg, u, es, Some{k}, Z, Y1, Pd.Pn.args{Nil{}}, kf), Pd.stP(sg, u, es, Some{k}, Z, rest, p1, kf), go.run(u, sg, es, k, Z, q, x, rest, kd, kf, ht)),
        f(q, x, rest, hp, hl.more(rest, k, q, x, u, es, hl)))

# Values
# ------

def imp.mk(b: Bool, -A: Data, f: @e: {b == True{} : Bool} -> A) -> Gh.Imp(b, A):
  match b:
    case True{}:
      f({==})
    case False{}:
      {==}

def vl.imp(+x: Gh.G, +ds: List<&2, Bk.Def>, +h: Gh.wf(x, ds)) -> Gh.Imp(Gh.full(x), E.Vl(ds, Gh.tm(x))):
  imp.mk(Gh.full(x), E.Vl(ds, Gh.tm(x)), e => G2.vl.full(x, ds, h, e))

# an argument that is as it should be has no step to take
def vx.of(tree: Bool, +t: Bool, +q: Bk.Quan, +x: Gh.G, +ds: List<&2, Bk.Def>, h: Pd.IOk(tree, t, q, x, ds)) -> Ev.Vx(tree, ds, q, Gh.tm(x)):
  match tree:
    case True{}:
      {==}
    case False{}:
      (hv, hw) = h
      G2.lv.or(q, Gh.full(x), ds, Gh.tm(x), hv, vl.imp(x, ds, hw))

def vx.q(tree: Bool, +q: Bk.Quan, -ds: List<&2, Bk.Def>, -x: Bk.Term, h: Ev.Vx(tree, ds, Bk.Quan.Q1{}, x)) -> Ev.Vx(tree, ds, q, x):
  match tree:
    case True{}:
      {==}
    case False{}:
      Pd.or.r(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{}), h)

def vx.f(fs: List<&2, Pd.FI>, +t: Bool, +ds: List<&2, Bk.Def>, h: Pd.FOk(fs, False{}, t, ds)) -> {El.Eval.vals(ds, Pd.bt(fs), False{}) == True{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{Pd.FI{+r, +a}, +rest}:
      (_, hi, hr) = h
      K.and.i(Bool.or(Bool.not(El.Quan.live(r)), El.Eval.vals(ds, Gh.tm(a), False{})), El.Eval.vals(ds, Pd.bt(rest), False{}), vx.q(False{}, r, ds, Gh.tm(a), vx.of(False{}, t, Bk.Quan.Q1{}, a, ds, hi)), vx.f(rest, t, ds, hr))

# so has the pair of fields
def vx.fds(tree: Bool, +fs: List<&2, Pd.FI>, +t: Bool, +q: Bk.Quan, +ds: List<&2, Bk.Def>, h: Pd.FOk(fs, tree, t, ds)) -> Ev.Vx(tree, ds, q, Pd.bt(fs)):
  match tree:
    case True{}:
      {==}
    case False{}:
      Pd.or.r(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, Pd.bt(fs), False{}), vx.f(fs, t, ds, h))

def iok.q1(+tree: Bool, +t: Bool, q: Bk.Quan, +x: Gh.G, -ds: List<&2, Bk.Def>, hq: {Cd.Quan.is_dead(q) == False{} : Bool}, h: Pd.IOk(tree, t, q, x, ds)) -> Pd.IOk(tree, t, Bk.Quan.Q1{}, x, ds):
  match q:
    case Bk.Quan.Q0{}:
      K.ft(Pd.IOk(tree, t, Bk.Quan.Q1{}, x, ds), hq)
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

# Binders
# -------

def lives.eq(p: Bk.Quan, q: Bk.Quan) -> {El.Quan.lives_as(p, q) == Cd.Bool.is_eq(Cd.Quan.is_dead(p), Cd.Quan.is_dead(q)) : Bool}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def eq.sym(a: Bool, b: Bool) -> {Cd.Bool.is_eq(a, b) == Cd.Bool.is_eq(b, a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def binds.t(+p: Bk.Quan, +q: Bk.Quan, -x: Bk.Term, hd: {Cd.Bool.is_eq(Cd.Quan.is_dead(p), Cd.Quan.is_dead(q)) == True{} : Bool}, hf: {El.Quan.fits(p, x) == True{} : Bool}) -> {El.Quan.binds(p, q, x) == True{} : Bool}:
  K.and.i(El.Quan.lives_as(p, q), El.Quan.fits(p, x), Equal.trans(Bool, El.Quan.lives_as(p, q), Cd.Bool.is_eq(Cd.Quan.is_dead(p), Cd.Quan.is_dead(q)), True{}, lives.eq(p, q), hd), hf)

def binds.d(+p: Bk.Quan, +q: Bk.Quan, -x: Bk.Term, hd: {Cd.Bool.is_eq(Cd.Quan.is_dead(p), Cd.Quan.is_dead(q)) == False{} : Bool}) -> {El.Quan.binds(p, q, x) == False{} : Bool}:
  %Equal.sym(Bool, El.Quan.lives_as(p, q), False{}, Equal.trans(Bool, El.Quan.lives_as(p, q), Cd.Bool.is_eq(Cd.Quan.is_dead(p), Cd.Quan.is_dead(q)), False{}, lives.eq(p, q), hd)) :
    {Bool.and(_, El.Quan.fits(p, x)) == False{} : Bool}
  {==}

def binds.f(+p: Bk.Quan, +q: Bk.Quan, -x: Bk.Term, hf: {El.Quan.fits(p, x) == False{} : Bool}) -> {El.Quan.binds(p, q, x) == False{} : Bool}:
  %Equal.sym(Bool, El.Quan.fits(p, x), False{}, hf) : {Bool.and(El.Quan.lives_as(p, q), _) == False{} : Bool}
  E.and.f(El.Quan.lives_as(p, q))

# the value of a Lam's variable
def con.ok(d0: Bool, d: Bool, t: Bool, tree: Bool, -fx: Bool, hd: {d0 == d : Bool}, h: {Bool.or(tree && t, Bool.or(d, fx)) == True{} : Bool}, -rest: List<&2, Nv.Pend>) ->
  {Bool.or(Nv.Lam.is_raw(d0, Con{Nv.Pend.arg{t}, rest}), fx) == True{} : Bool}:
  match d0 d t tree:
    case True{} _ _ _:
      {==}
    case False{} _ True{} _:
      {==}
    case False{} True{} False{} _:
      K.ff({fx == True{} : Bool}, hd)
    case False{} False{} False{} True{}:
      h
    case False{} False{} False{} False{}:
      h

def con.ok2(d0: Bool, d: Bool, t: Bool, tree: Bool, -fx: Bool, hd: {d0 == d : Bool}, h: {Bool.or(tree && t, Bool.or(d, fx)) == True{} : Bool}, -rest: List<&2, Nv.Pend>) ->
  {Bool.or(Nv.Lam.is_raw(d0, Con{Nv.Pend.two{t}, rest}), fx) == True{} : Bool}:
  match d0 d t tree:
    case True{} _ _ _:
      {==}
    case False{} _ True{} _:
      {==}
    case False{} True{} False{} _:
      K.ff({fx == True{} : Bool}, hd)
    case False{} False{} False{} True{}:
      h
    case False{} False{} False{} False{}:
      h

def con.ok3(d0: Bool, d: Bool, t: Bool, tree: Bool, -fx: Bool, hd: {d0 == d : Bool}, h: {Bool.or(tree && t, Bool.or(d, fx)) == True{} : Bool}, -rest: List<&2, Nv.Pend>) ->
  {Bool.or(Nv.Lam.is_raw(d0, Con{Nv.Pend.field{t}, rest}), fx) == True{} : Bool}:
  match d0 d t tree:
    case True{} _ _ _:
      {==}
    case False{} _ True{} _:
      {==}
    case False{} True{} False{} _:
      K.ff({fx == True{} : Bool}, hd)
    case False{} False{} False{} True{}:
      h
    case False{} False{} False{} False{}:
      h
