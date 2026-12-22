# Naive: the walk of a case tree by the machine: all nodes
# =========================================================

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
import ./pend.bend as Pd
import ./kwt.bend as Kt
import ./mask.bend as Mk
import ./kwa.bend as Ka
import ./kwp.bend as Kp
import ./kwj.bend as Kj
import ./kwm2.bend as K2

# App q f x: the variable x is the next argument of f
# ---------------------------------------------------

def tof(t: Maybe<&2, Bool>) -> Bool:
  match t:
    case Some{b}:
      b
    case None{}:
      True{}

def vof(v: Nat, t: Maybe<&2, Bool>) -> Maybe<&2, Nat>:
  match t:
    case Some{_}:
      Some{v}
    case None{}:
      None{}

def cva.eq(-v: Nat, t: Maybe<&2, Bool>) -> {Mk.cva(v, t) == Nv.Call.arg{vof(v, t), tof(t)} : Nv.Call}:
  match t:
    case Some{_}:
      {==}
    case None{}:
      {==}

# the machine's argument is the value of the variable
def argv.bad(-es: Gh.G, -v: Nat, +sg: Nm.Trie<Nv.Sig>, h: Sigma<&2, &2, Nat, j => {Gh.ng(es, v) == Gh.G.bad{j} : Gh.G}>) -> {Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}} == Gh.val(sg, Gh.ng(es, v)) : Cd.Val}:
  (+j, e) = h
  %Equal.sym(Gh.G, Gh.ng(es, v), Gh.G.bad{j}, e) : {Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}} == Gh.val(sg, _) : Cd.Val}
  {==}

def argv.ok(t: Maybe<&2, Bool>, +es: Gh.G, +v: Nat, +sg: Nm.Trie<Nv.Sig>, eg: {List.get(&2, Bool, Gh.tns(es), v) == t : Maybe<&2, Bool>}) -> {L.argv(vof(v, t), Gh.val(sg, es)) == Gh.val(sg, Gh.ng(es, v)) : Cd.Val}:
  match t:
    case Some{_}:
      Equal.sym(Cd.Val, Gh.val(sg, Gh.ng(es, v)), P.nthv(v, Gh.val(sg, es)), Gh.ng.val(es, v, sg))
    case None{}:
      argv.bad(es, v, sg, Gh.ng.none(es, v, eg))

def iok.arg(tree: Bool, dead: Bool, t: Maybe<&2, Bool>, -fx: Bool, er: {Bool.or(Bool.or(tree, dead), Mk.is_sf(t)) == True{} : Bool}, hf: Gh.Imp(Mk.is_sf(t), {fx == True{} : Bool})) ->
  {Bool.or(tree && tof(t), Bool.or(dead, fx)) == True{} : Bool}:
  match tree dead t:
    case True{} _ Some{True{}}:
      {==}
    case True{} _ None{}:
      {==}
    case True{} True{} Some{False{}}:
      {==}
    case True{} False{} Some{False{}}:
      hf
    case False{} True{} _:
      {==}
    case False{} False{} Some{False{}}:
      hf
    case False{} False{} Some{True{}}:
      K.ff({fx == True{} : Bool}, er)
    case False{} False{} None{}:
      K.ff({fx == True{} : Bool}, er)

def full.sf(t: Maybe<&2, Bool>, +es: Gh.G, +v: Nat, -ds: List<&2, Bk.Def>, hs: Gh.wf(es, ds), eg: {List.get(&2, Bool, Gh.tns(es), v) == t : Maybe<&2, Bool>}) -> Gh.Imp(Mk.is_sf(t), {Gh.full(Gh.ng(es, v)) == True{} : Bool}):
  match t:
    case Some{False{}}:
      Gh.ng.full(es, v, ds, hs, eg)
    case Some{True{}}:
      {==}
    case None{}:
      {==}

def out.hd(u: Bk.Term, -sg: Nm.Trie<Nv.Sig>, -tn: List<&2, Bool>, -tree: Bool, -ds: List<&2, Nv.Pend>) -> {Nv.Term.out(sg, u, tn, tree, Some{El.Term.takes(El.Term.head(u))}, ds) == Nv.Term.out(sg, u, tn, tree, None{}, ds) : Nv.Out}:
  match u:
    case Bk.Term.Var{_}:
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

# the machine
def arg.k(o: Nv.Out, X: Nv.Out, dl: List<&2, Nv.Pend>, +v: Maybe<&2, Nat>, +t: Bool, +dead: Bool, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +p: Cd.Val, +w: Cd.Val, +fs: List<&2, Cd.Frame>, ha: L.ArgsOk(dl, p, w)) ->
  K.KR(kd, Ka.SO(Nv.App.out(Nv.Call.arg{v, t}, dead, dl, o, X), dl, vs, p, fs), N.St(Nv.Out.code(o), N.en2(P.pick(N.ms(o), vs), N.ar(dead, L.argv(v, vs), w)), fs)):
  match o X dl:
    case Nv.Out{+s, +c, _, _, _} _ Nil{}:
      K.kr.of1(kd, Ka.SO(Nv.Out.run(Nv.Call.arg.needs(v, s), Nv.Call.arg.code(v, dead, s, t, Nil{}, c)), Nil{}, vs, p, fs), N.St(c, N.en2(P.pick(s, vs), N.ar(dead, L.argv(v, vs), w)), fs),
        L.arg.run(v, dead, s, t, Nil{}, c, kd, vs, p, w, fs, ha))
    case Nv.Out{+s, +c, _, _, _} _ Con{+d, +rest}:
      K.kr.of1(kd, Ka.SO(Nv.Out.value(Nv.Call.arg.needs(v, s), Nv.Call.arg.code(v, dead, s, t, Con{d, rest}, c)), Con{d, rest}, vs, p, fs), N.St(c, N.en2(P.pick(s, vs), N.ar(dead, L.argv(v, vs), w)), fs),
        L.arg.run(v, dead, s, t, Con{d, rest}, c, kd, vs, p, w, fs, ha))

def mv.app(+ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +es: Gh.G, +q: Bk.Quan, +f: Bk.Term, +v: Nat, +t: Maybe<&2, Bool>, +p: Pd.Pn,
  +hp: Pd.POk(p, tree, ds), +hn: {Pd.not.fl(p) == True{} : Bool}, eg: {List.get(&2, Bool, Gh.tns(es), v) == t : Maybe<&2, Bool>},
  e: {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Bool.or(tree, Cd.Quan.is_dead(q)), Bk.Term.Var{v}, Gh.tns(es)) == Mk.cva(v, t) : Nv.Call}) ->
  K.KR(kd, Pd.stP(sg, Bk.Term.App{q, f, Bk.Term.Var{v}}, es, tree, p, kf), Pd.stP(sg, f, es, tree, Pd.Pn.args{Con{Pd.AI{tof(t), q, Gh.ng(es, v)}, Pd.flat(p)}}, kf)):
  +X = Nv.Term.out(sg, Bk.Term.Var{v}, Gh.tns(es), False{}, None{}, Nil{})
  +o = Nv.Term.out(sg, f, Gh.tns(es), tree, Some{El.Term.takes(El.Term.head(f))}, Con{Nv.Pend.arg{tof(t)}, Nv.Pend.args(Pd.sd(p))})
  +VS = Gh.val(sg, es)
  +PL = Pd.pl(sg, p)
  +W2 = Pd.plx(sg, Pd.flat(p))
  %Equal.sym(Nv.Call, Nv.Call.mode(El.Term.takes(El.Term.head(f)), Bool.or(tree, Cd.Quan.is_dead(q)), Bk.Term.Var{v}, Gh.tns(es)), Nv.Call.arg{vof(v, t), tof(t)},
      Equal.trans(Nv.Call, Nv.Call.mode(El.Term.takes(El.Term.head(f)), Bool.or(tree, Cd.Quan.is_dead(q)), Bk.Term.Var{v}, Gh.tns(es)), Mk.cva(v, t), Nv.Call.arg{vof(v, t), tof(t)}, e, cva.eq(v, t))) :
    K.KR(kd, Ka.SO(Ka.AO(sg, q, f, Bk.Term.Var{v}, Gh.tns(es), tree, Pd.sd(p), _), Pd.sd(p), VS, PL, kf), Pd.stP(sg, f, es, tree, Pd.Pn.args{Con{Pd.AI{tof(t), q, Gh.ng(es, v)}, Pd.flat(p)}}, kf))
  %argv.ok(t, es, v, sg, eg) : K.KR(kd, Ka.SO(Ka.AO(sg, q, f, Bk.Term.Var{v}, Gh.tns(es), tree, Pd.sd(p), Nv.Call.arg{vof(v, t), tof(t)}), Pd.sd(p), VS, PL, kf),
    N.St(Nv.Out.code(Pd.OU(sg, f, es, tree, Con{Nv.Pend.arg{tof(t)}, Pd.sdx(Pd.flat(p))})), N.en2(P.pick(N.ms(Pd.OU(sg, f, es, tree, Con{Nv.Pend.arg{tof(t)}, Pd.sdx(Pd.flat(p))})), VS), N.ar(Cd.Quan.is_dead(q), _, W2)), kf))
  %out.hd(f, sg, Gh.tns(es), tree, Con{Nv.Pend.arg{tof(t)}, Pd.sdx(Pd.flat(p))}) : K.KR(kd, Ka.SO(Ka.AO(sg, q, f, Bk.Term.Var{v}, Gh.tns(es), tree, Pd.sd(p), Nv.Call.arg{vof(v, t), tof(t)}), Pd.sd(p), VS, PL, kf),
    N.St(Nv.Out.code(_), N.en2(P.pick(N.ms(_), VS), N.ar(Cd.Quan.is_dead(q), L.argv(vof(v, t), VS), W2)), kf))
  %Pd.flat.sd(p, hn) : K.KR(kd, Ka.SO(Ka.AO(sg, q, f, Bk.Term.Var{v}, Gh.tns(es), tree, Pd.sd(p), Nv.Call.arg{vof(v, t), tof(t)}), Pd.sd(p), VS, PL, kf),
    N.St(Nv.Out.code(Nv.Term.out(sg, f, Gh.tns(es), tree, Some{El.Term.takes(El.Term.head(f))}, Con{Nv.Pend.arg{tof(t)}, _})), N.en2(P.pick(N.ms(Nv.Term.out(sg, f, Gh.tns(es), tree, Some{El.Term.takes(El.Term.head(f))}, Con{Nv.Pend.arg{tof(t)}, _})), VS), N.ar(Cd.Quan.is_dead(q), L.argv(vof(v, t), VS), W2)), kf))
  arg.k(o, X, Pd.sd(p), vof(v, t), tof(t), Cd.Quan.is_dead(q), kd, VS, PL, W2, kf, Pd.flat.pl(p, sg, tree, ds, hp, hn))

# Eval
def app.w(d: Bool, +f: Bk.Term, +ws: List<&2, Nat>, +n: Nat, +a: Nat, +b: Nat, +F: Nat, eb: {Nat.add(n, a) == b : Nat}) ->
  Sigma<&2, &2, Nat, k => {5n+Wt.uw(f, ws, Wt.ifw(d, 2n+a, 2n+Nat.add(n, 2n+a))) == 1n+Nat.add(k, 1n+Wt.uw(f, ws, 3n+Wt.ifw(d, a, b))) : Nat}>:
  match d:
    case True{}:
      (2n, Equal.sym(Nat, 4n+Wt.uw(f, ws, 3n+a), 5n+Wt.uw(f, ws, 2n+a), Equal.cong(Nat, Nat, n => 4n+n, Wt.uw(f, ws, 3n+a), 1n+Wt.uw(f, ws, 2n+a), Wt.uw.s(f, ws, 2n+a))))
    case False{}:
      (4n, (%eb : {5n+Wt.uw(f, ws, 2n+Nat.add(n, 2n+a)) == 6n+Wt.uw(f, ws, 3n+_) : Nat};
        (%Equal.sym(Nat, Nat.add(n, 2n+a), 2n+Nat.add(n, a), Equal.trans(Nat, Nat.add(n, 2n+a), 1n+Nat.add(n, 1n+a), 2n+Nat.add(n, a), K.add_succ(n, 1n+a), Equal.cong(Nat, Nat, n => 1n+n, Nat.add(n, 1n+a), 1n+Nat.add(n, a), K.add_succ(n, a)))) :
          {5n+Wt.uw(f, ws, 2n+_) == 6n+Wt.uw(f, ws, 3n+Nat.add(n, a)) : Nat};
          Equal.cong(Nat, Nat, n => 5n+n, Wt.uw(f, ws, 4n+Nat.add(n, a)), 1n+Wt.uw(f, ws, 3n+Nat.add(n, a)), Wt.uw.s(f, ws, 3n+Nat.add(n, a)))
          : {5n+Wt.uw(f, ws, 2n+Nat.add(n, 2n+a)) == 6n+Wt.uw(f, ws, 3n+Nat.add(n, a)) : Nat})
        : {5n+Wt.uw(f, ws, 2n+Nat.add(n, 2n+a)) == 6n+Wt.uw(f, ws, 3n+b) : Nat}))

def app.same(+ds: List<&2, Bk.Def>, +t: Bk.Term, -t2: Bk.Term, +w: Nat, -w1: Nat, -w2: Nat, e: {t == t2 : Bk.Term}, hw: {w == w1 : Nat}, h: Sigma<&2, &2, Nat, k => {w1 == 1n+Nat.add(k, w2) : Nat}>) -> Cx.Pg<ds, t, w, t2, w2>:
  (+k, hk) = h
  Cx.Pg.same{e, k, Equal.trans(Nat, w, w1, 1n+Nat.add(k, w2), hw, hk)}

def mv.app.e(tree: Bool, +ds: List<&2, Bk.Def>, +F: Nat, +w: Nat, +es: Gh.G, +q: Bk.Quan, +f: Bk.Term, +v: Nat, -t: Maybe<&2, Bool>, +p: Pd.Pn, +hn: {Pd.not.fl(p) == True{} : Bool},
  ek: {El.Term.takes(El.Term.head(f)) == True{} : Bool}, hw: {w == Kt.uwP(Bk.Term.App{q, f, Bk.Term.Var{v}}, es, p, F) : Nat}) ->
  Kt.LK(tree, ds, El.Term.spine(Pd.ag(p), El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, Gh.te(es), 0n)), w, W.WP(Bk.Term.App{q, f, Bk.Term.Var{v}}, Gh.te(es), Pd.ag(p)), El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{tof(t), q, Gh.ng(es, v)}, Pd.flat(p)}}), El.Term.subst(f, Gh.te(es), 0n)), Kt.uwP(f, es, Pd.Pn.args{Con{Pd.AI{tof(t), q, Gh.ng(es, v)}, Pd.flat(p)}}, F), W.WP(f, Gh.te(es), Pd.ag(Pd.Pn.args{Con{Pd.AI{tof(t), q, Gh.ng(es, v)}, Pd.flat(p)}}))):
  match tree:
    case True{}:
      %Equal.sym(Bool, El.Term.takes(El.Term.head(f)), True{}, ek) : {W.WP.app(_, W.WP(f, Gh.te(es), Con{El.Arg{q, El.Env.sub(Gh.te(es), v)}, Pd.ag(p)}), Bk.Term.App{q, f, Bk.Term.Var{v}}, Gh.te(es), Pd.ag(p)) == W.WP(f, Gh.te(es), Pd.ag(Pd.Pn.args{Con{Pd.AI{tof(t), q, Gh.ng(es, v)}, Pd.flat(p)}})) : W.WR}
      %Gh.ng.tm(es, v) : {W.WP(f, Gh.te(es), Con{El.Arg{q, _}, Pd.ag(p)}) == W.WP(f, Gh.te(es), Pd.ag(Pd.Pn.args{Con{Pd.AI{tof(t), q, Gh.ng(es, v)}, Pd.flat(p)}})) : W.WR}
      %Pd.flat.ag(p, hn) : {W.WP(f, Gh.te(es), Con{El.Arg{q, Gh.tm(Gh.ng(es, v))}, _}) == W.WP(f, Gh.te(es), Pd.ag(Pd.Pn.args{Con{Pd.AI{tof(t), q, Gh.ng(es, v)}, Pd.flat(p)}})) : W.WR}
      {==}
    case False{}:
      app.same(ds, El.Term.spine(Pd.ag(p), El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, Gh.te(es), 0n)), El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{tof(t), q, Gh.ng(es, v)}, Pd.flat(p)}}), El.Term.subst(f, Gh.te(es), 0n)), w, Kt.uwP(Bk.Term.App{q, f, Bk.Term.Var{v}}, es, p, F), Kt.uwP(f, es, Pd.Pn.args{Con{Pd.AI{tof(t), q, Gh.ng(es, v)}, Pd.flat(p)}}, F),
        (%Gh.ng.tm(es, v) : {El.Term.spine(Pd.ag(p), Bk.Term.App{q, El.Term.subst(f, Gh.te(es), 0n), _}) == El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{tof(t), q, Gh.ng(es, v)}, Pd.flat(p)}}), El.Term.subst(f, Gh.te(es), 0n)) : Bk.Term};
          (%Pd.flat.ag(p, hn) : {El.Term.spine(_, Bk.Term.App{q, El.Term.subst(f, Gh.te(es), 0n), Gh.tm(Gh.ng(es, v))}) == El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{tof(t), q, Gh.ng(es, v)}, Pd.flat(p)}}), El.Term.subst(f, Gh.te(es), 0n)) : Bk.Term}; {==}
            : {El.Term.spine(Pd.ag(p), Bk.Term.App{q, El.Term.subst(f, Gh.te(es), 0n), Gh.tm(Gh.ng(es, v))}) == El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{tof(t), q, Gh.ng(es, v)}, Pd.flat(p)}}), El.Term.subst(f, Gh.te(es), 0n)) : Bk.Term})
          : {El.Term.spine(Pd.ag(p), El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, Gh.te(es), 0n)) == El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{tof(t), q, Gh.ng(es, v)}, Pd.flat(p)}}), El.Term.subst(f, Gh.te(es), 0n)) : Bk.Term}), hw,
        app.w(Cd.Quan.is_dead(q), f, Wt.gws(es), Wt.nw(Wt.gws(es), v), Pd.wX(Pd.flat(p), F), Nat.add(Wt.gw(Gh.ng(es, v)), Pd.wX(Pd.flat(p), F)), F,
          Equal.cong(Nat, Nat, n => Nat.add(n, Pd.wX(Pd.flat(p), F)), Wt.nw(Wt.gws(es), v), Wt.gw(Gh.ng(es, v)), Equal.sym(Nat, Wt.gw(Gh.ng(es, v)), Wt.nw(Wt.gws(es), v), Wt.ng.w(es, v)))))

def k.app.arg(+ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +q: Bk.Quan, +f: Bk.Term, +v: Nat, +t: Maybe<&2, Bool>, +p: Pd.Pn, +hs: Gh.wf(es, ds), +hp: Pd.POk(p, tree, ds), +hn: {Pd.not.fl(p) == True{} : Bool},
  ek: {El.Term.takes(El.Term.head(f)) == True{} : Bool}, +eg: {List.get(&2, Bool, Gh.tns(es), v) == t : Maybe<&2, Bool>}, er: {Bool.or(Bool.or(tree, Cd.Quan.is_dead(q)), Mk.is_sf(t)) == True{} : Bool},
  e: {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Bool.or(tree, Cd.Quan.is_dead(q)), Bk.Term.Var{v}, Gh.tns(es)) == Mk.cva(v, t) : Nv.Call}, hw: {w == Kt.uwP(Bk.Term.App{q, f, Bk.Term.Var{v}}, es, p, F) : Nat}, f1: Kt.IH(f, ds, sg, kd, tree, kf, F)) -> Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.App{q, f, Bk.Term.Var{v}}, es, p, w):
  Kt.kw.map(sg, kf, tree, ds, kd, Pd.stP(sg, Bk.Term.App{q, f, Bk.Term.Var{v}}, es, tree, p, kf), El.Term.spine(Pd.ag(p), El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, Gh.te(es), 0n)), w, W.WP(Bk.Term.App{q, f, Bk.Term.Var{v}}, Gh.te(es), Pd.ag(p)), Pd.stP(sg, f, es, tree, Pd.Pn.args{Con{Pd.AI{tof(t), q, Gh.ng(es, v)}, Pd.flat(p)}}, kf), El.Term.spine(Pd.ag(Pd.Pn.args{Con{Pd.AI{tof(t), q, Gh.ng(es, v)}, Pd.flat(p)}}), El.Term.subst(f, Gh.te(es), 0n)), Kt.uwP(f, es, Pd.Pn.args{Con{Pd.AI{tof(t), q, Gh.ng(es, v)}, Pd.flat(p)}}, F), W.WP(f, Gh.te(es), Pd.ag(Pd.Pn.args{Con{Pd.AI{tof(t), q, Gh.ng(es, v)}, Pd.flat(p)}})), F,
    mv.app(ds, sg, kd, tree, kf, es, q, f, v, t, p, hp, hn, eg, e),
    mv.app.e(tree, ds, F, w, es, q, f, v, t, p, hn, ek, hw),
    f1(es, Pd.Pn.args{Con{Pd.AI{tof(t), q, Gh.ng(es, v)}, Pd.flat(p)}}, hs, ((iok.arg(tree, Cd.Quan.is_dead(q), t, Gh.full(Gh.ng(es, v)), er, full.sf(t, es, v, ds, hs, eg)), Gh.ng.wf(es, v, ds, hs)), Pd.flat.ok(p, tree, ds, hp)), {==}))

# App
# ---

def k.app(+ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +p: Pd.Pn, c: Mk.CV<El.Term.takes(El.Term.head(f)), Bool.or(tree, Cd.Quan.is_dead(q)), x, Gh.tns(es)>, +hs: Gh.wf(es, ds), +hp: Pd.POk(p, tree, ds), +hn: {Pd.not.fl(p) == True{} : Bool},
  hw: {w == Kt.uwP(Bk.Term.App{q, f, x}, es, p, F) : Nat}, f1: Kt.IH(f, ds, sg, kd, tree, kf, F)) -> Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.App{q, f, x}, es, p, w):
  match c:
    case Mk.CV.run{+e, +n}:
      Ka.k.leaf(ds, sg, kd, tree, kf, F, w, es, Bk.Term.App{q, f, x}, p, hs, hp, hn, Ka.app.lo(sg, q, f, x, Gh.tns(es), tree, Pd.sd(p), e, n), Ka.app.ew(tree, x, q, f, Gh.te(es), Pd.ag(p), n), hw)
    case Mk.CV.arg{+v, +t, +ex, ek, +eg, er, e}:
      %ex : Kt.KWof(ds, sg, kd, tree, kf, F, Bk.Term.App{q, f, _}, es, p, w)
      k.app.arg(ds, sg, kd, tree, kf, F, w, es, q, f, v, t, p, hs, hp, hn, ek, eg, er,
        (%Equal.sym(Bk.Term, Bk.Term.Var{v}, x, ex) : {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Bool.or(tree, Cd.Quan.is_dead(q)), _, Gh.tns(es)) == Mk.cva(v, t) : Nv.Call}; e : {Nv.Call.mode(El.Term.takes(El.Term.head(f)), Bool.or(tree, Cd.Quan.is_dead(q)), x, Gh.tns(es)) == Mk.cva(v, t) : Nv.Call}),
        (%Equal.sym(Bk.Term, Bk.Term.Var{v}, x, ex) : {w == Kt.uwP(Bk.Term.App{q, f, _}, es, p, F) : Nat}; hw : {w == Kt.uwP(Bk.Term.App{q, f, x}, es, p, F) : Nat}), f1)

# All nodes
# ---------

def imp.is(b: Bool, -A: Data, h: A) -> Gh.Imp(b, A):
  match b:
    case True{}:
      h
    case False{}:
      {==}

# the measure at the start counts at a leaf, and at a node that waits
def Mw(+u: Bk.Term, -es: Gh.G, +p: Pd.Pn, -F: Nat, -w: Nat) -> Data:
  Gh.Imp(Bool.or(Bool.not(El.Term.takes(u)), Kt.nil(p)), {w == Kt.uwP(u, es, p, F) : Nat})

def mw.is(+u: Bk.Term, -es: Gh.G, +p: Pd.Pn, -F: Nat) -> Mw(u, es, p, F, Kt.uwP(u, es, p, F)):
  imp.is(Bool.or(Bool.not(El.Term.takes(u)), Kt.nil(p)), {Kt.uwP(u, es, p, F) == Kt.uwP(u, es, p, F) : Nat}, {==})

# the machine and Eval walk the case tree u with the arguments p
def kw(u: Bk.Term, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +tree: Bool, +kf: List<&2, Cd.Frame>, +F: Nat, +w: Nat, +es: Gh.G, +p: Pd.Pn, +hs: Gh.wf(es, ds), +hp: Pd.POk(p, tree, ds), +hf: Pd.Fit(p, u), hw: Mw(u, es, p, F, w)) -> Kt.KWof(ds, sg, kd, tree, kf, F, u, es, p, w):
  match u:
    case Bk.Term.Lam{+q0, +b}:
      Kp.k.lam(p, ds, sg, kd, tree, kf, F, w, es, q0, b, hs, hp, hf, hw, es2 => p2 => hs2 => hp2 => hf2 => kw(b, ds, sg, kd, tree, kf, F, Kt.uwP(b, es2, p2, F), es2, p2, hs2, hp2, hf2, mw.is(b, es2, p2, F)))
    case Bk.Term.Prj{+h}:
      Kj.k.prj(p, ds, sg, kd, tree, kf, F, w, es, h, hs, hp, hf, hw, es2 => p2 => hs2 => hp2 => hf2 => kw(h, ds, sg, kd, tree, kf, F, Kt.uwP(h, es2, p2, F), es2, p2, hs2, hp2, hf2, mw.is(h, es2, p2, F)))
    case Bk.Term.Mat{+k, +h, +m}:
      K2.k.mat(p, ds, sg, kd, tree, kf, F, w, es, k, h, m, hs, hp, hf, hw, es2 => p2 => hs2 => hp2 => hf2 => kw(h, ds, sg, kd, tree, kf, F, Kt.uwP(h, es2, p2, F), es2, p2, hs2, hp2, hf2, mw.is(h, es2, p2, F)),
        es2 => p2 => hs2 => hp2 => hf2 => kw(m, ds, sg, kd, tree, kf, F, Kt.uwP(m, es2, p2, F), es2, p2, hs2, hp2, hf2, mw.is(m, es2, p2, F)))
    case Bk.Term.Efq{}:
      Ka.k.efq(p, ds, sg, kd, tree, kf, F, w, es, hs, hp, hf, hw)
    case Bk.Term.App{+q, +f, +x}:
      k.app(ds, sg, kd, tree, kf, F, w, es, q, f, x, p, Mk.cv(El.Term.takes(El.Term.head(f)), Bool.or(tree, Cd.Quan.is_dead(q)), x, Gh.tns(es)), hs, hp, Pd.fit.no(p, Bk.Term.App{q, f, x}, hf, {==}, {==}), hw,
        es2 => p2 => hs2 => hp2 => hf2 => kw(f, ds, sg, kd, tree, kf, F, Kt.uwP(f, es2, p2, F), es2, p2, hs2, hp2, hf2, mw.is(f, es2, p2, F)))
    case Bk.Term.Var{+z0}:
      Ka.k.leaf(ds, sg, kd, tree, kf, F, w, es, Bk.Term.Var{z0}, p, hs, hp, Pd.fit.no(p, Bk.Term.Var{z0}, hf, {==}, {==}), {==}, imp.is(tree, {W.WP(Bk.Term.Var{z0}, Gh.te(es), Pd.ag(p)) == W.WR.leaf{Bk.Term.Var{z0}, Gh.te(es), Pd.ag(p)} : W.WR}, {==}), hw)
    case Bk.Term.Ref{+z0}:
      Ka.k.leaf(ds, sg, kd, tree, kf, F, w, es, Bk.Term.Ref{z0}, p, hs, hp, Pd.fit.no(p, Bk.Term.Ref{z0}, hf, {==}, {==}), {==}, imp.is(tree, {W.WP(Bk.Term.Ref{z0}, Gh.te(es), Pd.ag(p)) == W.WR.leaf{Bk.Term.Ref{z0}, Gh.te(es), Pd.ag(p)} : W.WR}, {==}), hw)
    case Bk.Term.Ann{+z0, +z1}:
      Ka.k.leaf(ds, sg, kd, tree, kf, F, w, es, Bk.Term.Ann{z0, z1}, p, hs, hp, Pd.fit.no(p, Bk.Term.Ann{z0, z1}, hf, {==}, {==}), {==}, imp.is(tree, {W.WP(Bk.Term.Ann{z0, z1}, Gh.te(es), Pd.ag(p)) == W.WR.leaf{Bk.Term.Ann{z0, z1}, Gh.te(es), Pd.ag(p)} : W.WR}, {==}), hw)
    case Bk.Term.Let{+z0, +z1, +z2}:
      Ka.k.leaf(ds, sg, kd, tree, kf, F, w, es, Bk.Term.Let{z0, z1, z2}, p, hs, hp, Pd.fit.no(p, Bk.Term.Let{z0, z1, z2}, hf, {==}, {==}), {==}, imp.is(tree, {W.WP(Bk.Term.Let{z0, z1, z2}, Gh.te(es), Pd.ag(p)) == W.WR.leaf{Bk.Term.Let{z0, z1, z2}, Gh.te(es), Pd.ag(p)} : W.WR}, {==}), hw)
    case Bk.Term.Typ{+z0}:
      Ka.k.leaf(ds, sg, kd, tree, kf, F, w, es, Bk.Term.Typ{z0}, p, hs, hp, Pd.fit.no(p, Bk.Term.Typ{z0}, hf, {==}, {==}), {==}, imp.is(tree, {W.WP(Bk.Term.Typ{z0}, Gh.te(es), Pd.ag(p)) == W.WR.leaf{Bk.Term.Typ{z0}, Gh.te(es), Pd.ag(p)} : W.WR}, {==}), hw)
    case Bk.Term.Min{+z0, +z1}:
      Ka.k.leaf(ds, sg, kd, tree, kf, F, w, es, Bk.Term.Min{z0, z1}, p, hs, hp, Pd.fit.no(p, Bk.Term.Min{z0, z1}, hf, {==}, {==}), {==}, imp.is(tree, {W.WP(Bk.Term.Min{z0, z1}, Gh.te(es), Pd.ag(p)) == W.WR.leaf{Bk.Term.Min{z0, z1}, Gh.te(es), Pd.ag(p)} : W.WR}, {==}), hw)
    case Bk.Term.All{+z0, +z1, +z2}:
      Ka.k.leaf(ds, sg, kd, tree, kf, F, w, es, Bk.Term.All{z0, z1, z2}, p, hs, hp, Pd.fit.no(p, Bk.Term.All{z0, z1, z2}, hf, {==}, {==}), {==}, imp.is(tree, {W.WP(Bk.Term.All{z0, z1, z2}, Gh.te(es), Pd.ag(p)) == W.WR.leaf{Bk.Term.All{z0, z1, z2}, Gh.te(es), Pd.ag(p)} : W.WR}, {==}), hw)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      Ka.k.leaf(ds, sg, kd, tree, kf, F, w, es, Bk.Term.Sig{z0, z1, z2}, p, hs, hp, Pd.fit.no(p, Bk.Term.Sig{z0, z1, z2}, hf, {==}, {==}), {==}, imp.is(tree, {W.WP(Bk.Term.Sig{z0, z1, z2}, Gh.te(es), Pd.ag(p)) == W.WR.leaf{Bk.Term.Sig{z0, z1, z2}, Gh.te(es), Pd.ag(p)} : W.WR}, {==}), hw)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      Ka.k.leaf(ds, sg, kd, tree, kf, F, w, es, Bk.Term.Tup{z0, z1, z2}, p, hs, hp, Pd.fit.no(p, Bk.Term.Tup{z0, z1, z2}, hf, {==}, {==}), {==}, imp.is(tree, {W.WP(Bk.Term.Tup{z0, z1, z2}, Gh.te(es), Pd.ag(p)) == W.WR.leaf{Bk.Term.Tup{z0, z1, z2}, Gh.te(es), Pd.ag(p)} : W.WR}, {==}), hw)
    case Bk.Term.Enu{+z0}:
      Ka.k.leaf(ds, sg, kd, tree, kf, F, w, es, Bk.Term.Enu{z0}, p, hs, hp, Pd.fit.no(p, Bk.Term.Enu{z0}, hf, {==}, {==}), {==}, imp.is(tree, {W.WP(Bk.Term.Enu{z0}, Gh.te(es), Pd.ag(p)) == W.WR.leaf{Bk.Term.Enu{z0}, Gh.te(es), Pd.ag(p)} : W.WR}, {==}), hw)
    case Bk.Term.Lab{+z0}:
      Ka.k.leaf(ds, sg, kd, tree, kf, F, w, es, Bk.Term.Lab{z0}, p, hs, hp, Pd.fit.no(p, Bk.Term.Lab{z0}, hf, {==}, {==}), {==}, imp.is(tree, {W.WP(Bk.Term.Lab{z0}, Gh.te(es), Pd.ag(p)) == W.WR.leaf{Bk.Term.Lab{z0}, Gh.te(es), Pd.ag(p)} : W.WR}, {==}), hw)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      Ka.k.leaf(ds, sg, kd, tree, kf, F, w, es, Bk.Term.Eql{z0, z1, z2}, p, hs, hp, Pd.fit.no(p, Bk.Term.Eql{z0, z1, z2}, hf, {==}, {==}), {==}, imp.is(tree, {W.WP(Bk.Term.Eql{z0, z1, z2}, Gh.te(es), Pd.ag(p)) == W.WR.leaf{Bk.Term.Eql{z0, z1, z2}, Gh.te(es), Pd.ag(p)} : W.WR}, {==}), hw)
    case Bk.Term.Rfl{}:
      Ka.k.leaf(ds, sg, kd, tree, kf, F, w, es, Bk.Term.Rfl{}, p, hs, hp, Pd.fit.no(p, Bk.Term.Rfl{}, hf, {==}, {==}), {==}, imp.is(tree, {W.WP(Bk.Term.Rfl{}, Gh.te(es), Pd.ag(p)) == W.WR.leaf{Bk.Term.Rfl{}, Gh.te(es), Pd.ag(p)} : W.WR}, {==}), hw)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      Ka.k.leaf(ds, sg, kd, tree, kf, F, w, es, Bk.Term.Rwt{z0, z1, z2}, p, hs, hp, Pd.fit.no(p, Bk.Term.Rwt{z0, z1, z2}, hf, {==}, {==}), {==}, imp.is(tree, {W.WP(Bk.Term.Rwt{z0, z1, z2}, Gh.te(es), Pd.ag(p)) == W.WR.leaf{Bk.Term.Rwt{z0, z1, z2}, Gh.te(es), Pd.ag(p)} : W.WR}, {==}), hw)
