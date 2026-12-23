# Naive: a value goes back to a Let, a Rwt or a Min
# ==================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./pick.bend as P
import ./nodes.bend as N
import ./ghost.bend as Gh
import ./ghost2.bend as G2
import ./weight.bend as Wt
import ./eval.bend as E
import ./ctx.bend as Cx
import ./evn.bend as Ev
import ./state.bend as S
import ./peak.bend as Pk
import ./bound.bend as Bd
import ./state3.bend as S3
import ./subst.bend as Ssb
import ./vals.bend as V
import ./ops.bend as O
import ./nodes2.bend as M

# Let
# ---

def enter.tr1(o: Nv.Ops, +pd: List<&2, Nv.Pend>, +kd: List<&2, Cd.Def>, +X: Cd.Val, +p: Cd.Atom, +c: Cd.Code, +v: Cd.Val, +r: Cd.Val, +fs: List<&2, Cd.Frame>,
  h: O.Tr(kd, X, X, o, v), hp: P.PV(pd, None{}, Cd.Val.nil{}, kd, X, p, r)) ->
  K.KR1(kd, Cd.Step.next{Cd.State{Nv.Ops.enter(None{}, o, pd, p, c), X, fs}}, Cd.Step.next{Cd.State{c, P.env2(pd, None{}, Cd.Val.nil{}, v, r), fs}}):
  match o:
    case Nv.Ops{+ops, +a, +n}:
      (+Y, he, hx, ha, hn) = h
      K.kr.trans2(kd, Cd.Step.next{Cd.State{Nv.Ops.code(ops, Nv.Code.enter(pd, None{}, a, p, c)), X, fs}}, Cd.Step.next{Cd.State{Nv.Code.enter(pd, None{}, a, p, c), Y, fs}},
        Cd.Step.next{Cd.State{c, P.env2(pd, None{}, Cd.Val.nil{}, v, r), fs}},
        O.ex.run(ops, kd, X, Y, Nv.Code.enter(pd, None{}, a, p, c), fs, he),
        (0n, P.enter.run(pd, None{}, Cd.Val.nil{}, kd, Y, a, p, c, v, r, fs, ha, P.pv.ext(pd, None{}, Cd.Val.nil{}, kd, X, Y, p, r, hx, hp))))

# N.bind.run, which takes one step or more
def bind.run1(+q: Bk.Quan, +s: List<&2, Bool>, +x: Cd.Atom, +n: Nat, +pd: List<&2, Nv.Pend>, +p: Cd.Atom, +c: Cd.Code,
  +kd: List<&2, Cd.Def>, +X: Cd.Val, +v: Cd.Val, +vs: Cd.Val, +r: Cd.Val, +fs: List<&2, Cd.Frame>,
  hn: {V.len(X) == n : Nat}, +hx: {Cd.Atom.val(kd, X, x) == Some{v} : Maybe<&2, Cd.Val>},
  he: {Cd.Val.at(X, 0n) == Some{P.pick(Nv.Mask.tail(s), vs)} : Maybe<&2, Cd.Val>}, hp: P.PV(pd, None{}, Cd.Val.nil{}, kd, X, p, r), hq: {N.fits(q, v) == True{} : Bool}) ->
  K.KR1(kd, N.St(Nv.Lam.bind(None{}, q, s, x, n, pd, p, c), X, fs), N.St(c, P.env2(pd, None{}, Cd.Val.nil{}, P.pick(s, Cd.Val.con{v, vs}), r), fs)):
  +c1 = Nv.Ops.enter(None{}, Nv.Ops.bind(Nv.Mask.head(s), x, Nv.Atom.e(), n, Nil{}), pd, p, c)
  K.kr.trans2(kd, N.St(Nv.Lam.data(q, x, c1), X, fs), N.St(c1, X, fs), N.St(c, P.env2(pd, None{}, Cd.Val.nil{}, P.pick(s, Cd.Val.con{v, vs}), r), fs),
    N.data.run(q, kd, X, x, v, c1, fs, hx, hq),
    enter.tr1(Nv.Ops.bind(Nv.Mask.head(s), x, Nv.Atom.e(), n, Nil{}), pd, kd, X, p, c, P.pick(s, Cd.Val.con{v, vs}), r, fs,
      N.tr.bind(s, kd, X, x, Nv.Atom.e(), n, v, vs, hn, hx, he), hp))

def let.step(q: Bk.Quan, +ds: List<&2, Bk.Def>, +v: Bk.Term, -f: Bk.Term, -b: Bool, hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hv: E.Vl(ds, v), e: {El.Quan.fits(q, v) == b : Bool}) ->
  {El.Eval.step(ds, Bk.Term.Let{q, v, f}) == El.Eval.step.unlet(b, f, v) : Maybe<Bk.Term>}:
  match q:
    case Bk.Quan.Q0{}:
      K.ft({El.Eval.step(ds, Bk.Term.Let{Bk.Quan.Q0{}, v, f}) == El.Eval.step.unlet(b, f, v) : Maybe<Bk.Term>}, hq)
    case Bk.Quan.Q1{}:
      %e : {El.Eval.step(ds, Bk.Term.Let{Bk.Quan.Q1{}, v, f}) == El.Eval.step.unlet(_, f, v) : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), None{}, E.vl.none(ds, v, hv)) :
        {El.Eval.step.let(Bk.Quan.Q1{}, v, f, True{}, _, El.Eval.vals(ds, v, False{}), El.Quan.fits(Bk.Quan.Q1{}, v)) == El.Eval.step.unlet(El.Quan.fits(Bk.Quan.Q1{}, v), f, v) : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, v, False{}), True{}, hv) :
        {El.Eval.step.let(Bk.Quan.Q1{}, v, f, True{}, None{}, _, El.Quan.fits(Bk.Quan.Q1{}, v)) == El.Eval.step.unlet(El.Quan.fits(Bk.Quan.Q1{}, v), f, v) : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q2{}:
      %e : {El.Eval.step(ds, Bk.Term.Let{Bk.Quan.Q2{}, v, f}) == El.Eval.step.unlet(_, f, v) : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), None{}, E.vl.none(ds, v, hv)) :
        {El.Eval.step.let(Bk.Quan.Q2{}, v, f, True{}, _, El.Eval.vals(ds, v, False{}), El.Quan.fits(Bk.Quan.Q2{}, v)) == El.Eval.step.unlet(El.Quan.fits(Bk.Quan.Q2{}, v), f, v) : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, v, False{}), True{}, hv) :
        {El.Eval.step.let(Bk.Quan.Q2{}, v, f, True{}, None{}, _, El.Quan.fits(Bk.Quan.Q2{}, v)) == El.Eval.step.unlet(El.Quan.fits(Bk.Quan.Q2{}, v), f, v) : Maybe<Bk.Term>}
      {==}

def let.k(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), q: Bk.Quan, +f: Bk.Term, +es: Gh.G, hq: {Cd.Quan.is_dead(q) == False{} : Bool}, hb: {N.fits(q, Gh.val(Nv.Sigs.of(ds), g)) == True{} : Bool}) ->
  K.KR1(Nv.Book.code(ds), S.kst(ds, S.Cf.ret{g, Con{S.Fr.let{q, f, es}, fs}}, kf), S.kst(ds, S.Cf.ev{f, Gh.G.con{False{}, g, es}, fs}, kf)):
  match q:
    case Bk.Quan.Q0{}:
      K.ft(K.KR1(Nv.Book.code(ds), S.kst(ds, S.Cf.ret{g, Con{S.Fr.let{Bk.Quan.Q0{}, f, es}, fs}}, kf), S.kst(ds, S.Cf.ev{f, Gh.G.con{False{}, g, es}, fs}, kf)), hq)
    case Bk.Quan.Q1{}:
      +o = Nv.Term.out(Nv.Sigs.of(ds), f, Con{False{}, Gh.tns(es)}, None{}, None{}, Nil{})
      +X = {Cd.Val.con{P.pick(Nv.Mask.tail(N.ms(o)), Gh.val(Nv.Sigs.of(ds), es)), Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), Cd.Val.nil{}}} : Cd.Val}
      bind.run1(Bk.Quan.Q1{}, N.ms(o), Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), Nv.Out.code(o), Nv.Book.code(ds), X, Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), es), Cd.Val.nil{}, S.kfs(Nv.Sigs.of(ds), fs, kf), {==}, {==}, {==}, {==}, hb)
    case Bk.Quan.Q2{}:
      +o = Nv.Term.out(Nv.Sigs.of(ds), f, Con{False{}, Gh.tns(es)}, None{}, None{}, Nil{})
      +X = {Cd.Val.con{P.pick(Nv.Mask.tail(N.ms(o)), Gh.val(Nv.Sigs.of(ds), es)), Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), Cd.Val.nil{}}} : Cd.Val}
      bind.run1(Bk.Quan.Q2{}, N.ms(o), Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), Nv.Out.code(o), Nv.Book.code(ds), X, Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), es), Cd.Val.nil{}, S.kfs(Nv.Sigs.of(ds), fs, kf), {==}, {==}, {==}, {==}, hb)

def r.let.b(b: Bool, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +q: Bk.Quan, +f: Bk.Term, +es: Gh.G, +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hs: Gh.we(es, ds), +hb: {N.fits(q, Gh.val(Nv.Sigs.of(ds), g)) == b : Bool}) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.let{q, f, es}, fs}}>:
  match b:
    case True{}:
      S.Res.go{S.Cf.ev{f, Gh.G.con{False{}, g, es}, fs}, {==}, ((hg, hw, hs), hf), 0n, Bd.bz(ds, S.Cf.ret{g, Con{S.Fr.let{q, f, es}, fs}}, S.Cf.ev{f, Gh.G.con{False{}, g, es}, fs}, kf), let.k(ds, kf, g, fs, hg, hw, hf, q, f, es, hq, hb),
        S3.rv.lift(ds, fs, hf, Bk.Term.Let{q, Gh.tm(g), El.Term.subst(f, Gh.te(es), 1n)}, S.fw(fs), El.Term.subst(f, Con{Gh.tm(g), Gh.te(es)}, 0n), Wt.uw(f, Con{Wt.gw(g), Wt.gws(es)}, S.fw(fs)), Cx.Pg.steps{0n, (%Ssb.inst_subst(f, Gh.tm(g), Gh.te(es)) : {El.Eval.step(ds, Bk.Term.Let{q, Gh.tm(g), El.Term.subst(f, Gh.te(es), 1n)}) == Some{_} : Maybe<Bk.Term>};
          let.step(q, ds, Gh.tm(g), El.Term.subst(f, Gh.te(es), 1n), True{}, hq, G2.vl.full(g, ds, hw, hg), Equal.trans(Bool, El.Quan.fits(q, Gh.tm(g)), N.fits(q, Gh.val(Nv.Sigs.of(ds), g)), True{}, Equal.sym(Bool, N.fits(q, Gh.val(Nv.Sigs.of(ds), g)), El.Quan.fits(q, Gh.tm(g)), G2.fits.eq(q, g, Nv.Sigs.of(ds), ds, hw)), hb))
          : {El.Eval.step(ds, Bk.Term.Let{q, Gh.tm(g), El.Term.subst(f, Gh.te(es), 1n)}) == Some{El.Term.subst(f, Con{Gh.tm(g), Gh.te(es)}, 0n)} : Maybe<Bk.Term>})})}
    case False{}:
      +o = Nv.Term.out(Nv.Sigs.of(ds), f, Con{Cd.Quan.is_dead(q), Gh.tns(es)}, None{}, None{}, Nil{})
      +X = {Cd.Val.con{P.pick(Nv.Mask.tail(N.ms(o)), Gh.val(Nv.Sigs.of(ds), es)), Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), Cd.Val.nil{}}} : Cd.Val}
      +c1 = Nv.Ops.enter(None{}, Nv.Ops.bind(Nv.Mask.head(N.ms(o)), Cd.Atom.loc{1n}, Nv.Atom.e(), 2n, Nil{}), Nil{}, Nv.Atom.p(), Nv.Out.code(o))
      S.Res.stuck{0n, N.data.stuck(q, Nv.Book.code(ds), X, Cd.Atom.loc{1n}, Gh.val(Nv.Sigs.of(ds), g), c1, S.kfs(Nv.Sigs.of(ds), fs, kf), {==}, hb),
        S3.st.lift(ds, fs, hf, Bk.Term.Let{q, Gh.tm(g), El.Term.subst(f, Gh.te(es), 1n)}, S3.no.stk(ds, Bk.Term.Let{q, Gh.tm(g), El.Term.subst(f, Gh.te(es), 1n)},
          (let.step(q, ds, Gh.tm(g), El.Term.subst(f, Gh.te(es), 1n), False{}, hq, G2.vl.full(g, ds, hw, hg), Equal.trans(Bool, El.Quan.fits(q, Gh.tm(g)), N.fits(q, Gh.val(Nv.Sigs.of(ds), g)), False{}, Equal.sym(Bool, N.fits(q, Gh.val(Nv.Sigs.of(ds), g)), El.Quan.fits(q, Gh.tm(g)), G2.fits.eq(q, g, Nv.Sigs.of(ds), ds, hw)), hb)), {==})))}

def r.let(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +q: Bk.Quan, +f: Bk.Term, +es: Gh.G, +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hs: Gh.we(es, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.let{q, f, es}, fs}}>:
  r.let.b(N.fits(q, Gh.val(Nv.Sigs.of(ds), g)), ds, kf, g, fs, hg, hw, hf, q, f, es, hq, hs, {==})

# Rwt
# ---

def isR(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Rfl{}:
      True{}
    case _:
      False{}

def ty.rfl(t: Bk.Term, h: {Gh.is_ty(t) == True{} : Bool}) -> {isR(t) == False{} : Bool}:
  match t:
    case Bk.Term.Rfl{}:
      K.ff({isR(Bk.Term.Rfl{}) == False{} : Bool}, h)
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
    case Bk.Term.Rwt{_, _, _}:
      {==}

def node.rfl(t: Bk.Term, -e: List<&2, Bk.Term>, h: {El.Term.takes(t) == True{} : Bool}) -> {isR(El.Term.subst(t, e, 0n)) == False{} : Bool}:
  match t:
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Var{+z0}:
      K.ff({isR(El.Term.subst(Bk.Term.Var{z0}, e, 0n)) == False{} : Bool}, h)
    case Bk.Term.Ref{z0}:
      K.ff({isR(El.Term.subst(Bk.Term.Ref{z0}, e, 0n)) == False{} : Bool}, h)
    case Bk.Term.Ann{z0, z1}:
      K.ff({isR(El.Term.subst(Bk.Term.Ann{z0, z1}, e, 0n)) == False{} : Bool}, h)
    case Bk.Term.Let{z0, z1, z2}:
      K.ff({isR(El.Term.subst(Bk.Term.Let{z0, z1, z2}, e, 0n)) == False{} : Bool}, h)
    case Bk.Term.Typ{z0}:
      K.ff({isR(El.Term.subst(Bk.Term.Typ{z0}, e, 0n)) == False{} : Bool}, h)
    case Bk.Term.Min{z0, z1}:
      K.ff({isR(El.Term.subst(Bk.Term.Min{z0, z1}, e, 0n)) == False{} : Bool}, h)
    case Bk.Term.All{z0, z1, z2}:
      K.ff({isR(El.Term.subst(Bk.Term.All{z0, z1, z2}, e, 0n)) == False{} : Bool}, h)
    case Bk.Term.App{z0, z1, z2}:
      K.ff({isR(El.Term.subst(Bk.Term.App{z0, z1, z2}, e, 0n)) == False{} : Bool}, h)
    case Bk.Term.Sig{z0, z1, z2}:
      K.ff({isR(El.Term.subst(Bk.Term.Sig{z0, z1, z2}, e, 0n)) == False{} : Bool}, h)
    case Bk.Term.Tup{z0, z1, z2}:
      K.ff({isR(El.Term.subst(Bk.Term.Tup{z0, z1, z2}, e, 0n)) == False{} : Bool}, h)
    case Bk.Term.Enu{z0}:
      K.ff({isR(El.Term.subst(Bk.Term.Enu{z0}, e, 0n)) == False{} : Bool}, h)
    case Bk.Term.Lab{z0}:
      K.ff({isR(El.Term.subst(Bk.Term.Lab{z0}, e, 0n)) == False{} : Bool}, h)
    case Bk.Term.Eql{z0, z1, z2}:
      K.ff({isR(El.Term.subst(Bk.Term.Eql{z0, z1, z2}, e, 0n)) == False{} : Bool}, h)
    case Bk.Term.Rfl{}:
      K.ff({isR(El.Term.subst(Bk.Term.Rfl{}, e, 0n)) == False{} : Bool}, h)
    case Bk.Term.Rwt{z0, z1, z2}:
      K.ff({isR(El.Term.subst(Bk.Term.Rwt{z0, z1, z2}, e, 0n)) == False{} : Bool}, h)

def rt.rfl(xs: List<&2, El.Arg>, -k: List<&2, Word(8n)>) -> {isR(Gh.rt(xs, k)) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{_, _}, _}:
      {==}

def cast.no(t: Bk.Term, -f: Bk.Term, h: {isR(t) == False{} : Bool}) -> {El.Eval.step.cast(t, f) == None{} : Maybe<Bk.Term>}:
  match t:
    case Bk.Term.Rfl{}:
      K.ft({El.Eval.step.cast(Bk.Term.Rfl{}, f) == None{} : Maybe<Bk.Term>}, h)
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
    case Bk.Term.Rwt{_, _, _}:
      {==}

def rwt.no(+ds: List<&2, Bk.Def>, +t: Bk.Term, -P0: Bk.Term, -f: Bk.Term, +hv: E.Vl(ds, t), h: {isR(t) == False{} : Bool}) -> E.No(ds, Bk.Term.Rwt{t, P0, f}):
  ((%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), None{}, E.vl.none(ds, t, hv)) : {El.Eval.step.rwt(t, P0, f, _, El.Eval.vals(ds, t, False{})) == None{} : Maybe<Bk.Term>};
     (%Equal.sym(Bool, El.Eval.vals(ds, t, False{}), True{}, hv) : {El.Eval.step.rwt(t, P0, f, None{}, _) == None{} : Maybe<Bk.Term>}; cast.no(t, f, h)
       : {El.Eval.step.rwt(t, P0, f, None{}, El.Eval.vals(ds, t, False{})) == None{} : Maybe<Bk.Term>})
     : {El.Eval.step(ds, Bk.Term.Rwt{t, P0, f}) == None{} : Maybe<Bk.Term>}), {==})

def rwt.st(+ds: List<&2, Bk.Def>, +g: Gh.G, +fs: List<&2, S.Fr>, hg: {Gh.full(g) == True{} : Bool}, hw: Gh.wf(g, ds), hf: S.FsOk(fs, ds), +P0: Bk.Term, +f: Bk.Term, +es: Gh.G, h: {isR(Gh.tm(g)) == False{} : Bool}) ->
  Gh.Imp(S.al(fs), Ev.Stk(ds, S.tms(S.Cf.ret{g, Con{S.Fr.rwt{P0, f, es}, fs}}))):
  +t = {Bk.Term.Rwt{Gh.tm(g), El.Term.subst(P0, Gh.te(es), 2n), El.Term.subst(f, Gh.te(es), 0n)} : Bk.Term}
  S3.st.lift(ds, fs, hf, t, S3.no.stk(ds, t, rwt.no(ds, Gh.tm(g), El.Term.subst(P0, Gh.te(es), 2n), El.Term.subst(f, Gh.te(es), 0n), G2.vl.full(g, ds, hw, hg), h)))

def r.rwt(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +P0: Bk.Term, +f: Bk.Term, +es: Gh.G, +hs: Gh.we(es, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.rwt{P0, f, es}, fs}}>:
  match g:
    case Gh.G.rfl{}:
      S.Res.go{S.Cf.ev{f, es, fs}, {==}, (hs, hf), 0n, Bd.bz(ds, S.Cf.ret{g, Con{S.Fr.rwt{P0, f, es}, fs}}, S.Cf.ev{f, es, fs}, kf), (1n, {==}),
        S3.rv.lift(ds, fs, hf, Bk.Term.Rwt{Bk.Term.Rfl{}, El.Term.subst(P0, Gh.te(es), 2n), El.Term.subst(f, Gh.te(es), 0n)}, S.fw(fs), El.Term.subst(f, Gh.te(es), 0n), Wt.uw(f, Wt.gws(es), S.fw(fs)), Cx.Pg.steps{0n, {==}})}
    case Gh.G.opq{+t}:
      S.Res.stuck{0n, (1n, {==}), rwt.st(ds, Gh.G.opq{t}, fs, hg, hw, hf, P0, f, es, ty.rfl(t, hw))}
    case Gh.G.fun{+u, +e2}:
      S.Res.stuck{0n, (1n, {==}), rwt.st(ds, Gh.G.fun{u, e2}, fs, hg, hw, hf, P0, f, es, node.rfl(u, Gh.te(e2), K.p2.fst({El.Term.takes(u) == True{} : Bool}, Gh.we(e2, ds), hw)))}
    case Gh.G.par{+k, +v, +xs, +u, +e2}:
      S.Res.stuck{0n, (1n, {==}), rwt.st(ds, Gh.G.par{k, v, xs, u, e2}, fs, hg, hw, hf, P0, f, es, rt.rfl(Gh.xa(xs), k))}
    case Gh.G.bad{+i}:
      K.ff(S.Res<ds, kf, S.Cf.ret{Gh.G.bad{i}, Con{S.Fr.rwt{P0, f, es}, fs}}>, hg)
    case Gh.G.thk{+u, +e2}:
      K.ff(S.Res<ds, kf, S.Cf.ret{Gh.G.thk{u, e2}, Con{S.Fr.rwt{P0, f, es}, fs}}>, hg)
    case Gh.G.lab{+k}:
      S.Res.stuck{0n, (1n, {==}), rwt.st(ds, Gh.G.lab{k}, fs, hg, hw, hf, P0, f, es, {==})}
    case Gh.G.tup{+q, +a, +b}:
      S.Res.stuck{0n, (1n, {==}), rwt.st(ds, Gh.G.tup{q, a, b}, fs, hg, hw, hf, P0, f, es, {==})}
    case Gh.G.ref{+k, +v}:
      S.Res.stuck{0n, (1n, {==}), rwt.st(ds, Gh.G.ref{k, v}, fs, hg, hw, hf, P0, f, es, {==})}
    case Gh.G.nil{}:
      S.Res.stuck{0n, (1n, {==}), rwt.st(ds, Gh.G.nil{}, fs, hg, hw, hf, P0, f, es, {==})}
    case Gh.G.con{+t, +a, +b}:
      S.Res.stuck{0n, (1n, {==}), rwt.st(ds, Gh.G.con{t, a, b}, fs, hg, hw, hf, P0, f, es, {==})}
    case Gh.G.arg{+q, +a, +b}:
      S.Res.stuck{0n, (1n, {==}), rwt.st(ds, Gh.G.arg{q, a, b}, fs, hg, hw, hf, P0, f, es, {==})}

# Min
# ---

def min.step(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +ha: E.Vl(ds, a), +hb: E.Vl(ds, b)) -> {El.Eval.step(ds, Bk.Term.Min{a, b}) == El.Eval.meet(a, b) : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, E.vl.none(ds, a, ha)) :
    {El.Eval.step.min(a, b, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b)) == El.Eval.meet(a, b) : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, ha) :
    {El.Eval.step.min(a, b, None{}, _, El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b)) == El.Eval.meet(a, b) : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, E.vl.none(ds, b, hb)) :
    {El.Eval.step.min(a, b, None{}, True{}, _, El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b)) == El.Eval.meet(a, b) : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(ds, b, False{}), True{}, hb) :
    {El.Eval.step.min(a, b, None{}, True{}, None{}, _, El.Eval.meet(a, b)) == El.Eval.meet(a, b) : Maybe<Bk.Term>}
  {==}

def meet.no.r(-i: List<&2, Word(8n)>, b: Bk.Term, h: {G2.isL(b) == False{} : Bool}) -> {El.Eval.meet(Bk.Term.Lab{i}, b) == None{} : Maybe<Bk.Term>}:
  match b:
    case Bk.Term.Lab{+j}:
      K.ft({El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}) == None{} : Maybe<Bk.Term>}, h)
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

def meet.no.l(a: Bk.Term, -b: Bk.Term, h: {G2.isL(a) == False{} : Bool}) -> {El.Eval.meet(a, b) == None{} : Maybe<Bk.Term>}:
  match a:
    case Bk.Term.Lab{+j}:
      K.ft({El.Eval.meet(Bk.Term.Lab{j}, b) == None{} : Maybe<Bk.Term>}, h)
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

def smin.no.r(-i: List<&2, Word(8n)>, b: Cd.Val, -k: List<&2, Cd.Frame>, h: {M.is_lab(b) == False{} : Bool}) -> {Cd.Step.min(Cd.Val.lab{i}, b, k) == Cd.Step.stuck{} : Cd.Step}:
  match b:
    case Cd.Val.lab{+j}:
      K.ft({Cd.Step.min(Cd.Val.lab{i}, Cd.Val.lab{j}, k) == Cd.Step.stuck{} : Cd.Step}, h)
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def smin.no.l(a: Cd.Val, -b: Cd.Val, -k: List<&2, Cd.Frame>, h: {M.is_lab(a) == False{} : Bool}) -> {Cd.Step.min(a, b, k) == Cd.Step.stuck{} : Cd.Step}:
  match a:
    case Cd.Val.lab{+j}:
      K.ft({Cd.Step.min(Cd.Val.lab{j}, b, k) == Cd.Step.stuck{} : Cd.Step}, h)
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def min.st(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +a: Gh.G, +ha: {Gh.full(a) == True{} : Bool}, +hx: Gh.wf(a, ds), ek: {Cd.Step.min(Gh.val(Nv.Sigs.of(ds), a), Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)) == Cd.Step.stuck{} : Cd.Step}, em: {El.Eval.meet(Gh.tm(a), Gh.tm(g)) == None{} : Maybe<Bk.Term>}) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.mina{a}, fs}}>:
  +t = {Bk.Term.Min{Gh.tm(a), Gh.tm(g)} : Bk.Term}
  +w = K.rw2(Gh.val(Nv.Sigs.of(ds), a), Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf))
  S.Res.stuck{w, (1n, Equal.cong(Cd.Step, K.At, z => K.At{z, w}, Cd.Step.min(Gh.val(Nv.Sigs.of(ds), a), Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), Cd.Step.stuck{}, ek)), S3.st.lift(ds, fs, hf, t, S3.no.stk(ds, t, (Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, t), El.Eval.meet(Gh.tm(a), Gh.tm(g)), None{}, min.step(ds, Gh.tm(a), Gh.tm(g), G2.vl.full(a, ds, hx, ha), G2.vl.full(g, ds, hw, hg)), em), {==})))}

def min.lab(p: Maybe<Bk.Quan>, q: Maybe<Bk.Quan>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +j: List<&2, Word(8n)>, +fs: List<&2, S.Fr>, +hf: S.FsOk(fs, ds), +i: List<&2, Word(8n)>, +ep: {El.Quan.read(i) == p : Maybe<Bk.Quan>}, +eq: {El.Quan.read(j) == q : Maybe<Bk.Quan>}) -> S.Res<ds, kf, S.Cf.ret{Gh.G.lab{j}, Con{S.Fr.mina{Gh.G.lab{i}}, fs}}>:
  match p q:
    case Some{+p0} Some{+q0}:
      +k = El.Quan.name(El.Quan.min(p0, q0))
      +em = {(%Equal.sym(Maybe<Bk.Quan>, El.Quan.read(i), Some{p0}, ep) : {El.Eval.meet.of(_, El.Quan.read(j)) == Some{Bk.Term.Lab{k}} : Maybe<Bk.Term>};
          (%Equal.sym(Maybe<Bk.Quan>, El.Quan.read(j), Some{q0}, eq) : {El.Eval.meet.of(Some{p0}, _) == Some{Bk.Term.Lab{k}} : Maybe<Bk.Term>}; {==} : {El.Eval.meet.of(Some{p0}, El.Quan.read(j)) == Some{Bk.Term.Lab{k}} : Maybe<Bk.Term>})
          : {El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}) == Some{Bk.Term.Lab{k}} : Maybe<Bk.Term>}) : {El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}) == Some{Bk.Term.Lab{k}} : Maybe<Bk.Term>}}
      +w = K.rw2(Cd.Val.lab{i}, Cd.Val.lab{j}, S.kfs(Nv.Sigs.of(ds), fs, kf))
      S.Res.go{S.Cf.ret{Gh.G.lab{k}, fs}, {==}, ({==}, {==}, hf), w, Bd.bl(w, ds, S.Cf.ret{Gh.G.lab{j}, Con{S.Fr.mina{Gh.G.lab{i}}, fs}}, S.Cf.ret{Gh.G.lab{k}, fs}, kf, Bd.ret2(fs, ds, kf, Cd.Val.lab{i}, Cd.Val.lab{j}, Bk.Term.Lab{i}, Bk.Term.Lab{j}, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lab{j}}, hf, {==}, {==}, {==})),
        (0n, (%Equal.sym(Maybe<Bk.Term>, El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), Some{Bk.Term.Lab{k}}, em) : {K.At{Cd.Step.min.of(_, S.kfs(Nv.Sigs.of(ds), fs, kf)), w} == K.At{Cd.Step.ret(Cd.Val.lab{k}, S.kfs(Nv.Sigs.of(ds), fs, kf)), w} : K.At}; {==}
          : {K.path(1n, Nv.Book.code(ds), S.kst(ds, S.Cf.ret{Gh.G.lab{j}, Con{S.Fr.mina{Gh.G.lab{i}}, fs}}, kf)) == K.At{Cd.Step.ret(Cd.Val.lab{k}, S.kfs(Nv.Sigs.of(ds), fs, kf)), w} : K.At})),
        S3.rv.lift(ds, fs, hf, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lab{j}}, S.fw(fs), Bk.Term.Lab{k}, S.fw(fs), Cx.Pg.steps{0n, em})}
    case None{} _:
      min.st(ds, kf, Gh.G.lab{j}, fs, {==}, {==}, hf, Gh.G.lab{i}, {==}, {==},
        (%Equal.sym(Maybe<Bk.Quan>, El.Quan.read(i), None{}, ep) : {Cd.Step.min.of(El.Eval.meet.of(_, El.Quan.read(j)), S.kfs(Nv.Sigs.of(ds), fs, kf)) == Cd.Step.stuck{} : Cd.Step}; {==} : {Cd.Step.min(Cd.Val.lab{i}, Cd.Val.lab{j}, S.kfs(Nv.Sigs.of(ds), fs, kf)) == Cd.Step.stuck{} : Cd.Step}),
        (%Equal.sym(Maybe<Bk.Quan>, El.Quan.read(i), None{}, ep) : {El.Eval.meet.of(_, El.Quan.read(j)) == None{} : Maybe<Bk.Term>}; {==} : {El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}) == None{} : Maybe<Bk.Term>}))
    case Some{+p0} None{}:
      min.st(ds, kf, Gh.G.lab{j}, fs, {==}, {==}, hf, Gh.G.lab{i}, {==}, {==},
        (%Equal.sym(Maybe<Bk.Quan>, El.Quan.read(i), Some{p0}, ep) : {Cd.Step.min.of(El.Eval.meet.of(_, El.Quan.read(j)), S.kfs(Nv.Sigs.of(ds), fs, kf)) == Cd.Step.stuck{} : Cd.Step};
          (%Equal.sym(Maybe<Bk.Quan>, El.Quan.read(j), None{}, eq) : {Cd.Step.min.of(El.Eval.meet.of(Some{p0}, _), S.kfs(Nv.Sigs.of(ds), fs, kf)) == Cd.Step.stuck{} : Cd.Step}; {==} : {Cd.Step.min.of(El.Eval.meet.of(Some{p0}, El.Quan.read(j)), S.kfs(Nv.Sigs.of(ds), fs, kf)) == Cd.Step.stuck{} : Cd.Step})
          : {Cd.Step.min(Cd.Val.lab{i}, Cd.Val.lab{j}, S.kfs(Nv.Sigs.of(ds), fs, kf)) == Cd.Step.stuck{} : Cd.Step}),
        (%Equal.sym(Maybe<Bk.Quan>, El.Quan.read(i), Some{p0}, ep) : {El.Eval.meet.of(_, El.Quan.read(j)) == None{} : Maybe<Bk.Term>};
          (%Equal.sym(Maybe<Bk.Quan>, El.Quan.read(j), None{}, eq) : {El.Eval.meet.of(Some{p0}, _) == None{} : Maybe<Bk.Term>}; {==} : {El.Eval.meet.of(Some{p0}, El.Quan.read(j)) == None{} : Maybe<Bk.Term>})
          : {El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}) == None{} : Maybe<Bk.Term>}))

def r.mina.r(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +i: List<&2, Word(8n)>, w: G2.LV<Nv.Sigs.of(ds), g>) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.mina{Gh.G.lab{i}}, fs}}>:
  match w:
    case G2.LV.lab{+j, e}:
      %e : S.Res<ds, kf, S.Cf.ret{_, Con{S.Fr.mina{Gh.G.lab{i}}, fs}}>
      min.lab(El.Quan.read(i), El.Quan.read(j), ds, kf, j, fs, hf, i, {==}, {==})
    case G2.LV.no{+ht, +hv}:
      min.st(ds, kf, g, fs, hg, hw, hf, Gh.G.lab{i}, {==}, {==}, smin.no.r(i, Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf), hv), meet.no.r(i, Gh.tm(g), ht))

def r.mina.l(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +a: Gh.G, +ha: {Gh.full(a) == True{} : Bool}, +hx: Gh.wf(a, ds), w: G2.LV<Nv.Sigs.of(ds), a>) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.mina{a}, fs}}>:
  match w:
    case G2.LV.lab{+i, e}:
      %e : S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.mina{_}, fs}}>
      r.mina.r(ds, kf, g, fs, hg, hw, hf, i, G2.lv(g, Nv.Sigs.of(ds), ds, hw))
    case G2.LV.no{+ht, +hv}:
      min.st(ds, kf, g, fs, hg, hw, hf, a, ha, hx, smin.no.l(Gh.val(Nv.Sigs.of(ds), a), Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf), hv), meet.no.l(Gh.tm(a), Gh.tm(g), ht))

def r.mina(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +a: Gh.G, +ha: {Gh.full(a) == True{} : Bool}, +hx: Gh.wf(a, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.mina{a}, fs}}>:
  r.mina.l(ds, kf, g, fs, hg, hw, hf, a, ha, hx, G2.lv(a, Nv.Sigs.of(ds), ds, hx))
