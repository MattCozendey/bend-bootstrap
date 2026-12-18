# compiler: the inline prim branches of Cg.ref_call.prim (sxp.br.p1 / sxp.br.p2),
# and the quantity bridge of a call (a live arg read as Q1 changes no step)
# ==============================================================================

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../need_big.bend as N
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/canon/spec.bend as C
import ../Machine/canon/impl.bend as CP
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./sem_spec.bend as SS
import ./sem_expr.bend as SE
import ./sem_tree.bend as ST
import ./sem_tree_eval.bend as STE
import ./sem_tree_g5s.bend as TG
import ./sem_bail_sig.bend as BSG
import ./sem_inline_prims.bend as IPr
import ./sem_vm.bend as VM
import ./sem_expr_mr.bend as MR
import ./sem_expr_main.bend as SX
import ./sem_mem_room.bend as MM
import ./sem_post_mono.bend as PM
import ./sem_expr_room.bend as XR
import ./sem_expr_ops3.bend as OPS3
import ./sem_expr_main3.bend as S3
import ../Machine/prims/impl.bend as PrI
import ./sem_expr_app_eval.bend as AE
import ../Machine/memory/impl.bend as MeI

# =============================================================================
# Section 1: the walk, with live quantities read alike (Eval.walk form of bsg.wk)
# =============================================================================

# xs with its quantities replaced by qs
def sxpp.re(xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>) -> List<&2, El.Arg>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{El.Arg{+q, +t}, +r}:
      Con{El.Arg{BSG.bsg.hq(q, qs), t}, sxpp.re(r, BSG.bsg.tq(qs))}

# each replaced quantity lives as the old one
def sxpp.DA(xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{El.Arg{+q, _}, +r}:
      El.Quan.lives_as(q, BSG.bsg.hq(q, qs)) && sxpp.DA(r, BSG.bsg.tq(qs))

def sxpp.WEq.l(+u1: Bk.Term, w2: Maybe<Maybe<Bk.Term>>) -> Type:
  match w2:
    case None{}:
      {False{} == True{} : Bool}
    case Some{m2}:
      match m2:
        case None{}:
          {False{} == True{} : Bool}
        case Some{+u2}:
          {u1 == u2 : Bk.Term}

def sxpp.WEq.s(m: Maybe<Bk.Term>, w2: Maybe<Maybe<Bk.Term>>) -> Type:
  match m:
    case None{}:
      {False{} == True{} : Bool}
    case Some{+u1}:
      sxpp.WEq.l(u1, w2)

def sxpp.WEq.n(w2: Maybe<Maybe<Bk.Term>>) -> Type:
  match w2:
    case None{}:
      Unit
    case Some{_}:
      {False{} == True{} : Bool}

# two walks that end the same: none, or the same leaf (never a wait)
def sxpp.WEq(w1: Maybe<Maybe<Bk.Term>>, w2: Maybe<Maybe<Bk.Term>>) -> Type:
  match w1:
    case None{}:
      sxpp.WEq.n(w2)
    case Some{m}:
      sxpp.WEq.s(m, w2)

def sxpp.WG(+t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>) -> Type:
  sxpp.WEq(El.Eval.walk(t, e, xs), El.Eval.walk(t, e, sxpp.re(xs, qs)))

def sxpp.wif1(b: Bool, X: Maybe<Maybe<Bk.Term>>, Y: Maybe<Maybe<Bk.Term>>, h: sxpp.WEq(X, Y)) ->
  sxpp.WEq(El.Eval.walk.if(b, X), El.Eval.walk.if(b, Y)):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def sxpp.wif(+b1: Bool, +b2: Bool, X: Maybe<Maybe<Bk.Term>>, Y: Maybe<Maybe<Bk.Term>>, +eb: {b2 == b1 : Bool}, h: sxpp.WEq(X, Y)) ->
  sxpp.WEq(El.Eval.walk.if(b1, X), El.Eval.walk.if(b2, Y)):
  (%Equal.sym(Bool, b2, b1, eb) : sxpp.WEq(El.Eval.walk.if(b1, X), El.Eval.walk.if(_, Y)); sxpp.wif1(b1, X, Y, h))

def sxpp.wpick(c: Bool, X1: Maybe<Maybe<Bk.Term>>, Y1: Maybe<Maybe<Bk.Term>>, X2: Maybe<Maybe<Bk.Term>>, Y2: Maybe<Maybe<Bk.Term>>,
  h1: sxpp.WEq(X1, Y1), h2: sxpp.WEq(X2, Y2)) ->
  sxpp.WEq(El.Eval.walk.pick(c, X1, X2), El.Eval.walk.pick(c, Y1, Y2)):
  match c:
    case True{}:
      h1
    case False{}:
      h2

def sxpp.wapp(+c: Bool, R1: Maybe<Maybe<Bk.Term>>, R2: Maybe<Maybe<Bk.Term>>, +u1: Bk.Term, +u2: Bk.Term,
  +ec: {c == True{} : Bool}, h: sxpp.WEq(R1, R2)) ->
  sxpp.WEq(El.Eval.walk.app(c, R1, u1), El.Eval.walk.app(c, R2, u2)):
  (%Equal.sym(Bool, c, True{}, ec) : sxpp.WEq(El.Eval.walk.app(_, R1, u1), El.Eval.walk.app(_, R2, u2)); h)

def sxpp.wapp_f(+c: Bool, R1: Maybe<Maybe<Bk.Term>>, R2: Maybe<Maybe<Bk.Term>>, +u1: Bk.Term, +u2: Bk.Term,
  +ec: {c == False{} : Bool}, h: sxpp.WEq(Some{Some{u1}}, Some{Some{u2}})) ->
  sxpp.WEq(El.Eval.walk.app(c, R1, u1), El.Eval.walk.app(c, R2, u2)):
  (%Equal.sym(Bool, c, False{}, ec) : sxpp.WEq(El.Eval.walk.app(_, R1, u1), El.Eval.walk.app(_, R2, u2)); h)

# --- the leaf: no argument left ---

def sxpp.LeafEq(+S: Bk.Term, +xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>) -> Type:
  sxpp.WEq(Some{Some{El.Term.spine(xs, S)}}, Some{Some{El.Term.spine(sxpp.re(xs, qs), S)}})

def sxpp.wk.nil(+S: Bk.Term, xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>,
  +hl: {List.length(&2, El.Arg, xs) == 0n : Nat}) -> sxpp.LeafEq(S, xs, qs):
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +r}:
      BSG.bsg.s_z(List.length(&2, El.Arg, r), sxpp.LeafEq(S, Con{a, r}, qs), hl)

def sxpp.wk.leaf2(+S: Bk.Term, +np: Nat, +ar: Nat, m: Nat, +xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>,
  +hnp: {np == ar : Nat}, +hl: {List.length(&2, El.Arg, xs) == m : Nat}, +hm: {Nat.add(m, np) == ar : Nat}) ->
  sxpp.LeafEq(S, xs, qs):
  match m:
    case 0n:
      sxpp.wk.nil(S, xs, qs, hl)
    case 1n+mp:
      BSG.bsg.add_ne(mp, np, sxpp.LeafEq(S, xs, qs),
        Equal.trans(Nat, 1n+Nat.add(mp, np), ar, np, hm, Equal.sym(Nat, np, ar, hnp)))

def sxpp.wk.leaf(+S: Bk.Term, n: Nat, +np: Nat, +qp: U32, +ar: Nat, +qm: U32, +m: Nat,
  +xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>,
  +hg: {TG.tg5.good(Cg.Cg.sig.leaf(n, np, qp), ar, qm) == True{} : Bool},
  +hl: {List.length(&2, El.Arg, xs) == Nat.add(n, m) : Nat}, +hm: {Nat.add(m, np) == ar : Nat}) ->
  sxpp.LeafEq(S, xs, qs):
  match n:
    case 0n:
      TG.tg5.pk(Nat.is_eq(0n, 0n) && Nat.is_ge(np, 1n) && Nat.is_ge(4n, np), Cg.Cg.SigRes.ok{np, qp}, Cg.Cg.SigRes.bad{},
        r => TG.tg5.good(r, ar, qm), sxpp.LeafEq(S, xs, qs), hg,
        +ec => +hx =>
          +hnp = TG.tg5.nat_eq_ok(np, ar, K.bool.and_l(Nat.is_eq(np, ar), U32.is_eq(qp, qm), hx))
          sxpp.wk.leaf2(S, np, ar, m, xs, qs, hnp, hl, hm),
        +ec => +hy => K.bool.ff(sxpp.LeafEq(S, xs, qs), hy))
    case 1n+_:
      K.bool.ff(sxpp.LeafEq(S, xs, qs), hg)

# --- Prj and Mat on their argument ---

def sxpp.prjx(+q: Bk.Quan, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +rest: List<&2, El.Arg>) -> List<&2, El.Arg>:
  Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}}

def sxpp.wk.prj(+h: Bk.Term, +q: Bk.Quan, x: Bk.Term, +rest: List<&2, El.Arg>,
  +e: List<&2, Bk.Term>, +qs: List<&2, Bk.Quan>,
  +hq: {El.Quan.lives_as(q, BSG.bsg.hq(q, qs)) == True{} : Bool},
  ih: @+r:Bk.Quan -> @+a:Bk.Term -> @+b:Bk.Term ->
    sxpp.WG(h, e, sxpp.prjx(q, r, a, b, rest), BSG.bsg.prjq(BSG.bsg.hq(q, qs), r, qs))) ->
  sxpp.WG(Bk.Term.Prj{h}, e, Con{El.Arg{q, x}, rest}, qs):
  match x:
    case Bk.Term.Tup{+r, +a, +b}:
      +q2 = BSG.bsg.hq(q, qs)
      sxpp.wif(El.Quan.live(q), El.Quan.live(q2),
        El.Eval.walk(h, e, sxpp.prjx(q, r, a, b, rest)),
        El.Eval.walk(h, e, sxpp.re(sxpp.prjx(q, r, a, b, rest), BSG.bsg.prjq(q2, r, qs))),
        BSG.bsg.live_eq(q, q2, hq), ih(r, a, b))
    case Bk.Term.Var{_}:
      Unit{}
    case Bk.Term.Ref{_}:
      Unit{}
    case Bk.Term.Ann{_, _}:
      Unit{}
    case Bk.Term.Let{_, _, _}:
      Unit{}
    case Bk.Term.Typ{_}:
      Unit{}
    case Bk.Term.Min{_, _}:
      Unit{}
    case Bk.Term.All{_, _, _}:
      Unit{}
    case Bk.Term.Lam{_, _}:
      Unit{}
    case Bk.Term.App{_, _, _}:
      Unit{}
    case Bk.Term.Sig{_, _, _}:
      Unit{}
    case Bk.Term.Prj{_}:
      Unit{}
    case Bk.Term.Enu{_}:
      Unit{}
    case Bk.Term.Lab{_}:
      Unit{}
    case Bk.Term.Mat{_, _, _}:
      Unit{}
    case Bk.Term.Efq{}:
      Unit{}
    case Bk.Term.Eql{_, _, _}:
      Unit{}
    case Bk.Term.Rfl{}:
      Unit{}
    case Bk.Term.Rwt{_, _, _}:
      Unit{}

def sxpp.wk.mat(+kk: List<&2, Word(8n)>, +h0: Bk.Term, +m0: Bk.Term, +q: Bk.Quan, x: Bk.Term,
  +rest: List<&2, El.Arg>, +e: List<&2, Bk.Term>, +qs: List<&2, Bk.Quan>,
  +hq: {El.Quan.lives_as(q, BSG.bsg.hq(q, qs)) == True{} : Bool},
  ih1: sxpp.WG(h0, e, rest, BSG.bsg.tq(qs)),
  ih2: @+j:List<&2, Word(8n)> -> sxpp.WG(m0, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest}, qs)) ->
  sxpp.WG(Bk.Term.Mat{kk, h0, m0}, e, Con{El.Arg{q, x}, rest}, qs):
  match x:
    case Bk.Term.Lab{+j}:
      +q2 = BSG.bsg.hq(q, qs)
      +r2 = sxpp.re(rest, BSG.bsg.tq(qs))
      sxpp.wif(El.Quan.live(q), El.Quan.live(q2),
        El.Eval.walk.pick(Sd.Name.is_eq(j, kk), El.Eval.walk(h0, e, rest), El.Eval.walk(m0, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest})),
        El.Eval.walk.pick(Sd.Name.is_eq(j, kk), El.Eval.walk(h0, e, r2), El.Eval.walk(m0, e, Con{El.Arg{q2, Bk.Term.Lab{j}}, r2})),
        BSG.bsg.live_eq(q, q2, hq), sxpp.wpick(Sd.Name.is_eq(j, kk), El.Eval.walk(h0, e, rest), El.Eval.walk(h0, e, r2),
          El.Eval.walk(m0, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest}), El.Eval.walk(m0, e, Con{El.Arg{q2, Bk.Term.Lab{j}}, r2}), ih1, ih2(j)))
    case Bk.Term.Var{_}:
      Unit{}
    case Bk.Term.Ref{_}:
      Unit{}
    case Bk.Term.Ann{_, _}:
      Unit{}
    case Bk.Term.Let{_, _, _}:
      Unit{}
    case Bk.Term.Typ{_}:
      Unit{}
    case Bk.Term.Min{_, _}:
      Unit{}
    case Bk.Term.All{_, _, _}:
      Unit{}
    case Bk.Term.Lam{_, _}:
      Unit{}
    case Bk.Term.App{_, _, _}:
      Unit{}
    case Bk.Term.Sig{_, _, _}:
      Unit{}
    case Bk.Term.Tup{_, _, _}:
      Unit{}
    case Bk.Term.Prj{_}:
      Unit{}
    case Bk.Term.Enu{_}:
      Unit{}
    case Bk.Term.Mat{_, _, _}:
      Unit{}
    case Bk.Term.Efq{}:
      Unit{}
    case Bk.Term.Eql{_, _, _}:
      Unit{}
    case Bk.Term.Rfl{}:
      Unit{}
    case Bk.Term.Rwt{_, _, _}:
      Unit{}

# --- Lam ---

def sxpp.wk.lamc(+p: Bk.Quan, +b: Bk.Term, +q: Bk.Quan, +x: Bk.Term, +rest: List<&2, El.Arg>,
  +e: List<&2, Bk.Term>, +qs: List<&2, Bk.Quan>, +hx: {El.Quan.lives_as(q, BSG.bsg.hq(q, qs)) && sxpp.DA(rest, BSG.bsg.tq(qs)) == True{} : Bool},
  ih: sxpp.WG(b, Con{x, e}, rest, BSG.bsg.tq(qs))) ->
  sxpp.WG(Bk.Term.Lam{p, b}, e, Con{El.Arg{q, x}, rest}, qs):
  +q2 = BSG.bsg.hq(q, qs)
  sxpp.wif(El.Quan.binds(p, q, x), El.Quan.binds(p, q2, x),
    El.Eval.walk(b, Con{x, e}, rest),
    El.Eval.walk(b, Con{x, e}, sxpp.re(rest, BSG.bsg.tq(qs))),
    BSG.bsg.binds_eq(p, q, q2, x, K.bool.and_l(El.Quan.lives_as(q, q2), sxpp.DA(rest, BSG.bsg.tq(qs)), hx)), ih)

def sxpp.wk.lam0c(+p: Bk.Quan, +b: Bk.Term, +np: Nat, +ar: Nat, +mp: Nat,
  +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>,
  +hl: {List.length(&2, El.Arg, xs) == 1n+mp : Nat}, +hm: {Nat.add(1n+mp, np) == ar : Nat},
  +hx: {sxpp.DA(xs, qs) == True{} : Bool},
  ih: @+q:Bk.Quan -> @+x:Bk.Term -> @+rest:List<&2, El.Arg> -> @+mp:Nat ->
    @+hl1:{List.length(&2, El.Arg, rest) == mp : Nat} -> @+hm1:{Nat.add(mp, 1n+np) == ar : Nat} ->
    @+hx1:{sxpp.DA(rest, BSG.bsg.tq(qs)) == True{} : Bool} ->
    sxpp.WG(b, Con{x, e}, rest, BSG.bsg.tq(qs))) ->
  sxpp.WG(Bk.Term.Lam{p, b}, e, xs, qs):
  match xs:
    case Nil{}:
      BSG.bsg.z_s(mp, sxpp.WG(Bk.Term.Lam{p, b}, e, Nil{}, qs), hl)
    case Con{El.Arg{+q, +x}, +rest}:
      +hl1 = BSG.bsg.sinj(List.length(&2, El.Arg, rest), mp, hl)
      +hm1 : {Nat.add(mp, 1n+np) == ar : Nat} = Equal.trans(Nat, Nat.add(mp, 1n+np), 1n+Nat.add(mp, np), ar, TG.tg5.add_succ(mp, np), hm)
      +hx1 = K.bool.and_r(El.Quan.lives_as(q, BSG.bsg.hq(q, qs)), sxpp.DA(rest, BSG.bsg.tq(qs)), hx)
      sxpp.wk.lamc(p, b, q, x, rest, e, qs, hx, ih(q, x, rest, mp, hl1, hm1, hx1))

def sxpp.wk.lam0(+p: Bk.Quan, +b: Bk.Term, +np: Nat, +ar: Nat, m: Nat,
  +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>,
  +hle: {Nat.is_le(1n+np, ar) == True{} : Bool},
  +hl: {List.length(&2, El.Arg, xs) == m : Nat}, +hm: {Nat.add(m, np) == ar : Nat},
  +hx: {sxpp.DA(xs, qs) == True{} : Bool},
  ih: @+q:Bk.Quan -> @+x:Bk.Term -> @+rest:List<&2, El.Arg> -> @+mp:Nat ->
    @+hl1:{List.length(&2, El.Arg, rest) == mp : Nat} -> @+hm1:{Nat.add(mp, 1n+np) == ar : Nat} ->
    @+hx1:{sxpp.DA(rest, BSG.bsg.tq(qs)) == True{} : Bool} ->
    sxpp.WG(b, Con{x, e}, rest, BSG.bsg.tq(qs))) ->
  sxpp.WG(Bk.Term.Lam{p, b}, e, xs, qs):
  match m:
    case 0n:
      BSG.bsg.le_self(np, sxpp.WG(Bk.Term.Lam{p, b}, e, xs, qs),
        (%Equal.sym(Nat, np, ar, hm) : {Nat.is_le(1n+np, _) == True{} : Bool}; hle))
    case 1n+mq:
      sxpp.wk.lam0c(p, b, np, ar, mq, e, xs, qs, hl, hm, hx, ih)

def sxpp.wk.lams(+p: Bk.Quan, +b: Bk.Term, +sm: Nat,
  +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>,
  +hl: {List.length(&2, El.Arg, xs) == 1n+sm : Nat},
  +hx: {sxpp.DA(xs, qs) == True{} : Bool},
  ih: @+q:Bk.Quan -> @+x:Bk.Term -> @+rest:List<&2, El.Arg> ->
    @+hl1:{List.length(&2, El.Arg, rest) == sm : Nat} ->
    @+hx1:{sxpp.DA(rest, BSG.bsg.tq(qs)) == True{} : Bool} ->
    sxpp.WG(b, Con{x, e}, rest, BSG.bsg.tq(qs))) ->
  sxpp.WG(Bk.Term.Lam{p, b}, e, xs, qs):
  match xs:
    case Nil{}:
      BSG.bsg.z_s(sm, sxpp.WG(Bk.Term.Lam{p, b}, e, Nil{}, qs), hl)
    case Con{El.Arg{+q, +x}, +rest}:
      +hl1 = BSG.bsg.sinj(List.length(&2, El.Arg, rest), sm, hl)
      +hx1 = K.bool.and_r(El.Quan.lives_as(q, BSG.bsg.hq(q, qs)), sxpp.DA(rest, BSG.bsg.tq(qs)), hx)
      sxpp.wk.lamc(p, b, q, x, rest, e, qs, hx, ih(q, x, rest, hl1, hx1))

# --- Prj ---

def sxpp.wk.prj0c(+h: Bk.Term, +np: Nat, +ar: Nat, +mp: Nat,
  +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>,
  +hl: {List.length(&2, El.Arg, xs) == 1n+mp : Nat}, +hm: {Nat.add(1n+mp, np) == ar : Nat},
  +hx: {sxpp.DA(xs, qs) == True{} : Bool},
  ih: @+q:Bk.Quan -> @+rest:List<&2, El.Arg> -> @+mp:Nat ->
    @+hl1:{List.length(&2, El.Arg, rest) == mp : Nat} -> @+hm1:{Nat.add(mp, 1n+np) == ar : Nat} ->
    @+hx1:{El.Quan.lives_as(q, BSG.bsg.hq(q, qs)) && sxpp.DA(rest, BSG.bsg.tq(qs)) == True{} : Bool} ->
    @+r:Bk.Quan -> @+a:Bk.Term -> @+bb:Bk.Term ->
    sxpp.WG(h, e, sxpp.prjx(q, r, a, bb, rest), BSG.bsg.prjq(BSG.bsg.hq(q, qs), r, qs))) ->
  sxpp.WG(Bk.Term.Prj{h}, e, xs, qs):
  match xs:
    case Nil{}:
      BSG.bsg.z_s(mp, sxpp.WG(Bk.Term.Prj{h}, e, Nil{}, qs), hl)
    case Con{El.Arg{+q, +x}, +rest}:
      +hl1 = BSG.bsg.sinj(List.length(&2, El.Arg, rest), mp, hl)
      +hm1 : {Nat.add(mp, 1n+np) == ar : Nat} = Equal.trans(Nat, Nat.add(mp, 1n+np), 1n+Nat.add(mp, np), ar, TG.tg5.add_succ(mp, np), hm)
      sxpp.wk.prj(h, q, x, rest, e, qs,
        K.bool.and_l(El.Quan.lives_as(q, BSG.bsg.hq(q, qs)), sxpp.DA(rest, BSG.bsg.tq(qs)), hx),
        ih(q, rest, mp, hl1, hm1, hx))

def sxpp.wk.prj0(+h: Bk.Term, +np: Nat, +ar: Nat, m: Nat,
  +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>,
  +hle: {Nat.is_le(1n+np, ar) == True{} : Bool},
  +hl: {List.length(&2, El.Arg, xs) == m : Nat}, +hm: {Nat.add(m, np) == ar : Nat},
  +hx: {sxpp.DA(xs, qs) == True{} : Bool},
  ih: @+q:Bk.Quan -> @+rest:List<&2, El.Arg> -> @+mp:Nat ->
    @+hl1:{List.length(&2, El.Arg, rest) == mp : Nat} -> @+hm1:{Nat.add(mp, 1n+np) == ar : Nat} ->
    @+hx1:{El.Quan.lives_as(q, BSG.bsg.hq(q, qs)) && sxpp.DA(rest, BSG.bsg.tq(qs)) == True{} : Bool} ->
    @+r:Bk.Quan -> @+a:Bk.Term -> @+bb:Bk.Term ->
    sxpp.WG(h, e, sxpp.prjx(q, r, a, bb, rest), BSG.bsg.prjq(BSG.bsg.hq(q, qs), r, qs))) ->
  sxpp.WG(Bk.Term.Prj{h}, e, xs, qs):
  match m:
    case 0n:
      BSG.bsg.le_self(np, sxpp.WG(Bk.Term.Prj{h}, e, xs, qs),
        (%Equal.sym(Nat, np, ar, hm) : {Nat.is_le(1n+np, _) == True{} : Bool}; hle))
    case 1n+mq:
      sxpp.wk.prj0c(h, np, ar, mq, e, xs, qs, hl, hm, hx, ih)

def sxpp.wk.prjs(+h: Bk.Term, +sm: Nat,
  +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>,
  +hl: {List.length(&2, El.Arg, xs) == 1n+sm : Nat},
  +hx: {sxpp.DA(xs, qs) == True{} : Bool},
  ih: @+q:Bk.Quan -> @+rest:List<&2, El.Arg> ->
    @+hl1:{List.length(&2, El.Arg, rest) == sm : Nat} -> @+hx1:{El.Quan.lives_as(q, BSG.bsg.hq(q, qs)) && sxpp.DA(rest, BSG.bsg.tq(qs)) == True{} : Bool} ->
    @+r:Bk.Quan -> @+a:Bk.Term -> @+bb:Bk.Term ->
    sxpp.WG(h, e, sxpp.prjx(q, r, a, bb, rest), BSG.bsg.prjq(BSG.bsg.hq(q, qs), r, qs))) ->
  sxpp.WG(Bk.Term.Prj{h}, e, xs, qs):
  match xs:
    case Nil{}:
      BSG.bsg.z_s(sm, sxpp.WG(Bk.Term.Prj{h}, e, Nil{}, qs), hl)
    case Con{El.Arg{+q, +x}, +rest}:
      +hl1 = BSG.bsg.sinj(List.length(&2, El.Arg, rest), sm, hl)
      sxpp.wk.prj(h, q, x, rest, e, qs,
        K.bool.and_l(El.Quan.lives_as(q, BSG.bsg.hq(q, qs)), sxpp.DA(rest, BSG.bsg.tq(qs)), hx),
        ih(q, rest, hl1, hx))

# --- Mat and Efq ---

def sxpp.wk.mats(+kk: List<&2, Word(8n)>, +h0: Bk.Term, +m0: Bk.Term, +sm: Nat,
  +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>,
  +hl: {List.length(&2, El.Arg, xs) == 1n+sm : Nat},
  +hx: {sxpp.DA(xs, qs) == True{} : Bool},
  ih1: @+rest:List<&2, El.Arg> -> @+hl1:{List.length(&2, El.Arg, rest) == sm : Nat} -> @+hx1:{sxpp.DA(rest, BSG.bsg.tq(qs)) == True{} : Bool} ->
    sxpp.WG(h0, e, rest, BSG.bsg.tq(qs)),
  ih2: @+q:Bk.Quan -> @+rest:List<&2, El.Arg> -> @+hl0:{1n+List.length(&2, El.Arg, rest) == 1n+sm : Nat} -> @+hx0:{El.Quan.lives_as(q, BSG.bsg.hq(q, qs)) && sxpp.DA(rest, BSG.bsg.tq(qs)) == True{} : Bool} ->
    @+j:List<&2, Word(8n)> -> sxpp.WG(m0, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest}, qs)) ->
  sxpp.WG(Bk.Term.Mat{kk, h0, m0}, e, xs, qs):
  match xs:
    case Nil{}:
      BSG.bsg.z_s(sm, sxpp.WG(Bk.Term.Mat{kk, h0, m0}, e, Nil{}, qs), hl)
    case Con{El.Arg{+q, +x}, +rest}:
      +hl1 = BSG.bsg.sinj(List.length(&2, El.Arg, rest), sm, hl)
      +hx1 = K.bool.and_r(El.Quan.lives_as(q, BSG.bsg.hq(q, qs)), sxpp.DA(rest, BSG.bsg.tq(qs)), hx)
      sxpp.wk.mat(kk, h0, m0, q, x, rest, e, qs,
        K.bool.and_l(El.Quan.lives_as(q, BSG.bsg.hq(q, qs)), sxpp.DA(rest, BSG.bsg.tq(qs)), hx),
        ih1(rest, hl1, hx1), ih2(q, rest, hl, hx))

def sxpp.wk.efqs(+sm: Nat, +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>,
  +hl: {List.length(&2, El.Arg, xs) == 1n+sm : Nat}) ->
  sxpp.WG(Bk.Term.Efq{}, e, xs, qs):
  match xs:
    case Nil{}:
      BSG.bsg.z_s(sm, sxpp.WG(Bk.Term.Efq{}, e, Nil{}, qs), hl)
    case Con{El.Arg{+q, +x}, +rest}:
      Unit{}

# --- App of a Var ---

def sxpp.wk.appv(+aq: Bk.Quan, +f: Bk.Term, +vi: Nat,
  +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>,
  +ec: {Cg.Cg.app_takes(f) == True{} : Bool},
  ih: sxpp.WG(f, e, Con{El.Arg{aq, El.Env.sub(e, vi)}, xs}, Con{aq, qs})) ->
  sxpp.WG(Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, xs, qs):
  +et : {El.Term.takes(El.Term.head(f)) == True{} : Bool} =
    Equal.trans(Bool, El.Term.takes(El.Term.head(f)), Cg.Cg.app_takes(f), True{},
      Equal.sym(Bool, Cg.Cg.app_takes(f), El.Term.takes(El.Term.head(f)), BSG.bsg.at_eq(f)), ec)
  +S = El.Term.subst(Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, 0n)
  sxpp.wapp(El.Term.takes(El.Term.head(f)),
    El.Eval.walk(f, e, Con{El.Arg{aq, El.Env.sub(e, vi)}, xs}),
    El.Eval.walk(f, e, Con{El.Arg{aq, El.Env.sub(e, vi)}, sxpp.re(xs, qs)}),
    El.Term.spine(xs, S), El.Term.spine(sxpp.re(xs, qs), S), et, ih)

def sxpp.wk.appl(+aq: Bk.Quan, +f: Bk.Term, +vi: Nat,
  +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>,
  +ec: {Cg.Cg.app_takes(f) == False{} : Bool},
  h: sxpp.LeafEq(El.Term.subst(Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, 0n), xs, qs)) ->
  sxpp.WG(Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, xs, qs):
  +ef : {El.Term.takes(El.Term.head(f)) == False{} : Bool} =
    Equal.trans(Bool, El.Term.takes(El.Term.head(f)), Cg.Cg.app_takes(f), False{},
      Equal.sym(Bool, Cg.Cg.app_takes(f), El.Term.takes(El.Term.head(f)), BSG.bsg.at_eq(f)), ec)
  +S = El.Term.subst(Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, 0n)
  sxpp.wapp_f(El.Term.takes(El.Term.head(f)),
    El.Eval.walk(f, e, Con{El.Arg{aq, El.Env.sub(e, vi)}, xs}),
    El.Eval.walk(f, e, Con{El.Arg{aq, El.Env.sub(e, vi)}, sxpp.re(xs, qs)}),
    El.Term.spine(xs, S), El.Term.spine(sxpp.re(xs, qs), S), ef, h)

# --- the walk ---

# THEOREM: on a good signature (ar params, m of them left), the walk with the
# quantities replaced by ones that live alike ends as the walk does
def sxpp.wk(t: Bk.Term, +n: Nat, +np: Nat, +qp: U32, +ar: Nat, +qm: U32, +m: Nat,
  +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>,
  +hg: {TG.tg5.good(Cg.Cg.sig.go(t, n, np, qp), ar, qm) == True{} : Bool},
  +hl: {List.length(&2, El.Arg, xs) == Nat.add(n, m) : Nat},
  +hm: {Nat.add(m, np) == ar : Nat},
  +hx: {sxpp.DA(xs, qs) == True{} : Bool}) ->
  sxpp.WG(t, e, xs, qs):
  match t:
    case Bk.Term.Lam{+p, +b}:
      match n:
        case 0n:
          +qp1 = U32.or(qp, Bool.pick(U32, El.Quan.live(p), U32.shln(1, np), 0))
          +R = Cg.Cg.sig.go(b, 0n, 1n+np, qp1)
          TG.tg5.pk(Bool.not(El.Quan.live(p)) && Cg.Cg.free_in(b, 0n), Cg.Cg.SigRes.bad{}, Cg.Cg.sig.nany(R),
            r => TG.tg5.good(r, ar, qm), sxpp.WG(Bk.Term.Lam{p, b}, e, xs, qs), hg,
            +ec => +hx0 => K.bool.ff(sxpp.WG(Bk.Term.Lam{p, b}, e, xs, qs), hx0),
            +ec => +hy => BSG.bsg.nany_ok(R, ar, qm, sxpp.WG(Bk.Term.Lam{p, b}, e, xs, qs), hy,
              +hr => sxpp.wk.lam0(p, b, np, ar, m, e, xs, qs, TG.tg5.le_of(b, 0n, 1n+np, qp1, ar, qm, hr), hl, hm, hx,
                +q => +x => +rest => +mp => +hl1 => +hm1 => +hx1 =>
                  sxpp.wk(b, 0n, 1n+np, qp1, ar, qm, mp, Con{x, e}, rest, BSG.bsg.tq(qs),
                    TG.tg5.ok_good(R, ar, qm, hr), hl1, hm1, hx1))))
        case 1n+sm:
          TG.tg5.pk(El.Quan.live(p), Cg.Cg.sig.go(b, sm, np, qp), Cg.Cg.SigRes.bad{},
            r => TG.tg5.good(r, ar, qm), sxpp.WG(Bk.Term.Lam{p, b}, e, xs, qs), hg,
            +ec => +hgb => sxpp.wk.lams(p, b, Nat.add(sm, m), e, xs, qs, hl, hx,
              +q => +x => +rest => +hl1 => +hx1 =>
                sxpp.wk(b, sm, np, qp, ar, qm, m, Con{x, e}, rest, BSG.bsg.tq(qs), hgb, hl1, hm, hx1)),
            +ec => +hy => K.bool.ff(sxpp.WG(Bk.Term.Lam{p, b}, e, xs, qs), hy))
    case Bk.Term.Prj{+h}:
      match n:
        case 0n:
          +qp2 = U32.or(qp, U32.shln(1, np))
          +R = Cg.Cg.sig.go(h, 2n, 1n+np, qp2)
          BSG.bsg.nany_ok(R, ar, qm, sxpp.WG(Bk.Term.Prj{h}, e, xs, qs), hg,
            +hr => sxpp.wk.prj0(h, np, ar, m, e, xs, qs, TG.tg5.le_of(h, 2n, 1n+np, qp2, ar, qm, hr), hl, hm, hx,
              +q => +rest => +mp => +hl1 => +hm1 => +hx1 => +r => +a => +bb =>
                sxpp.wk(h, 2n, 1n+np, qp2, ar, qm, mp, e, sxpp.prjx(q, r, a, bb, rest), BSG.bsg.prjq(BSG.bsg.hq(q, qs), r, qs),
                  TG.tg5.ok_good(R, ar, qm, hr),
                  Equal.cong(Nat, Nat, z => 2n+z, List.length(&2, El.Arg, rest), mp, hl1), hm1,
                  K.bool.and_i(El.Quan.lives_as(El.Quan.fld(r, q), El.Quan.fld(r, BSG.bsg.hq(q, qs))),
                    El.Quan.lives_as(q, BSG.bsg.hq(q, qs)) && sxpp.DA(rest, BSG.bsg.tq(qs)),
                    BSG.bsg.fld_la(r, q, BSG.bsg.hq(q, qs), K.bool.and_l(El.Quan.lives_as(q, BSG.bsg.hq(q, qs)), sxpp.DA(rest, BSG.bsg.tq(qs)), hx1)),
                    hx1))))
        case 1n+sm:
          sxpp.wk.prjs(h, Nat.add(sm, m), e, xs, qs, hl, hx,
            +q => +rest => +hl1 => +hx1 => +r => +a => +bb =>
              sxpp.wk(h, 2n+sm, np, qp, ar, qm, m, e, sxpp.prjx(q, r, a, bb, rest), BSG.bsg.prjq(BSG.bsg.hq(q, qs), r, qs),
                hg,
                Equal.cong(Nat, Nat, z => 2n+z, List.length(&2, El.Arg, rest), Nat.add(sm, m), hl1), hm,
                K.bool.and_i(El.Quan.lives_as(El.Quan.fld(r, q), El.Quan.fld(r, BSG.bsg.hq(q, qs))),
                  El.Quan.lives_as(q, BSG.bsg.hq(q, qs)) && sxpp.DA(rest, BSG.bsg.tq(qs)),
                  BSG.bsg.fld_la(r, q, BSG.bsg.hq(q, qs), K.bool.and_l(El.Quan.lives_as(q, BSG.bsg.hq(q, qs)), sxpp.DA(rest, BSG.bsg.tq(qs)), hx1)),
                  hx1)))
    case Bk.Term.Mat{+kk, +h0, +m0}:
      match n:
        case 0n:
          K.bool.ff(sxpp.WG(Bk.Term.Mat{kk, h0, m0}, e, xs, qs), hg)
        case 1n+sm:
          +R1 = Cg.Cg.sig.go(h0, sm, np, qp)
          +R2 = Cg.Cg.sig.go(m0, 1n+sm, np, qp)
          +g1 = BSG.bsg.jg_l(R1, R2, ar, qm, hg)
          +g2 = BSG.bsg.jg_r(R1, R2, ar, qm, hg)
          sxpp.wk.mats(kk, h0, m0, Nat.add(sm, m), e, xs, qs, hl, hx,
            +rest => +hl1 => +hx1 => sxpp.wk(h0, sm, np, qp, ar, qm, m, e, rest, BSG.bsg.tq(qs), g1, hl1, hm, hx1),
            +q => +rest => +hl0 => +hx0 => +j =>
              sxpp.wk(m0, 1n+sm, np, qp, ar, qm, m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest}, qs, g2, hl0, hm, hx0))
    case Bk.Term.Efq{}:
      match n:
        case 0n:
          K.bool.ff(sxpp.WG(Bk.Term.Efq{}, e, xs, qs), hg)
        case 1n+sm:
          sxpp.wk.efqs(Nat.add(sm, m), e, xs, qs, hl)
    case Bk.Term.App{+aq, +f, +x}:
      match x:
        case Bk.Term.Var{+vi}:
          +G0 : Bk.Term = Bk.Term.App{aq, f, Bk.Term.Var{vi}}
          TG.tg5.pk(Cg.Cg.app_takes(f),
            Bool.pick(Cg.Cg.SigRes, El.Quan.live(aq), Cg.Cg.sig.go(f, 1n+n, np, qp), Cg.Cg.SigRes.bad{}),
            Cg.Cg.sig.leaf(n, np, qp),
            r => TG.tg5.good(r, ar, qm), sxpp.WG(Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, xs, qs), hg,
            +ec => +hx1 => TG.tg5.pk(El.Quan.live(aq), Cg.Cg.sig.go(f, 1n+n, np, qp), Cg.Cg.SigRes.bad{},
              r => TG.tg5.good(r, ar, qm), sxpp.WG(Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, xs, qs), hx1,
              +ec2 => +hgf => sxpp.wk.appv(aq, f, vi, e, xs, qs, ec,
                sxpp.wk(f, 1n+n, np, qp, ar, qm, m, e, Con{El.Arg{aq, El.Env.sub(e, vi)}, xs}, Con{aq, qs}, hgf,
                  Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, El.Arg, xs), Nat.add(n, m), hl), hm,
                  K.bool.and_i(El.Quan.lives_as(aq, aq), sxpp.DA(xs, qs), BSG.bsg.la_refl(aq), hx))),
              +ec2 => +hy2 => K.bool.ff(sxpp.WG(Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, xs, qs), hy2)),
            +ec => +hy => sxpp.wk.appl(aq, f, vi, e, xs, qs, ec, sxpp.wk.leaf(El.Term.subst(G0, e, 0n), n, np, qp, ar, qm, m, xs, qs, hy, hl, hm)))
        case Bk.Term.Ref{+r0}:
          sxpp.wk.leaf(El.Term.subst(Bk.Term.App{aq, f, Bk.Term.Ref{r0}}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
        case Bk.Term.Ann{+a0, +b0}:
          sxpp.wk.leaf(El.Term.subst(Bk.Term.App{aq, f, Bk.Term.Ann{a0, b0}}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
        case Bk.Term.Let{+q0, +a0, +b0}:
          sxpp.wk.leaf(El.Term.subst(Bk.Term.App{aq, f, Bk.Term.Let{q0, a0, b0}}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
        case Bk.Term.Typ{+a0}:
          sxpp.wk.leaf(El.Term.subst(Bk.Term.App{aq, f, Bk.Term.Typ{a0}}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
        case Bk.Term.Min{+a0, +b0}:
          sxpp.wk.leaf(El.Term.subst(Bk.Term.App{aq, f, Bk.Term.Min{a0, b0}}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
        case Bk.Term.All{+q0, +a0, +b0}:
          sxpp.wk.leaf(El.Term.subst(Bk.Term.App{aq, f, Bk.Term.All{q0, a0, b0}}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
        case Bk.Term.Lam{+q0, +a0}:
          sxpp.wk.leaf(El.Term.subst(Bk.Term.App{aq, f, Bk.Term.Lam{q0, a0}}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
        case Bk.Term.App{+q0, +a0, +b0}:
          sxpp.wk.leaf(El.Term.subst(Bk.Term.App{aq, f, Bk.Term.App{q0, a0, b0}}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
        case Bk.Term.Sig{+q0, +a0, +b0}:
          sxpp.wk.leaf(El.Term.subst(Bk.Term.App{aq, f, Bk.Term.Sig{q0, a0, b0}}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
        case Bk.Term.Tup{+q0, +a0, +b0}:
          sxpp.wk.leaf(El.Term.subst(Bk.Term.App{aq, f, Bk.Term.Tup{q0, a0, b0}}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
        case Bk.Term.Prj{+a0}:
          sxpp.wk.leaf(El.Term.subst(Bk.Term.App{aq, f, Bk.Term.Prj{a0}}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
        case Bk.Term.Enu{+a0}:
          sxpp.wk.leaf(El.Term.subst(Bk.Term.App{aq, f, Bk.Term.Enu{a0}}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
        case Bk.Term.Lab{+a0}:
          sxpp.wk.leaf(El.Term.subst(Bk.Term.App{aq, f, Bk.Term.Lab{a0}}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
        case Bk.Term.Mat{+a0, +b0, +c0}:
          sxpp.wk.leaf(El.Term.subst(Bk.Term.App{aq, f, Bk.Term.Mat{a0, b0, c0}}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
        case Bk.Term.Efq{}:
          sxpp.wk.leaf(El.Term.subst(Bk.Term.App{aq, f, Bk.Term.Efq{}}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
        case Bk.Term.Eql{+a0, +b0, +c0}:
          sxpp.wk.leaf(El.Term.subst(Bk.Term.App{aq, f, Bk.Term.Eql{a0, b0, c0}}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
        case Bk.Term.Rfl{}:
          sxpp.wk.leaf(El.Term.subst(Bk.Term.App{aq, f, Bk.Term.Rfl{}}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
        case Bk.Term.Rwt{+a0, +b0, +c0}:
          sxpp.wk.leaf(El.Term.subst(Bk.Term.App{aq, f, Bk.Term.Rwt{a0, b0, c0}}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
    case Bk.Term.Var{+i0}:
      sxpp.wk.leaf(El.Term.subst(Bk.Term.Var{i0}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
    case Bk.Term.Ref{+r0}:
      sxpp.wk.leaf(El.Term.subst(Bk.Term.Ref{r0}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
    case Bk.Term.Ann{+a0, +b0}:
      sxpp.wk.leaf(El.Term.subst(Bk.Term.Ann{a0, b0}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
    case Bk.Term.Let{+q0, +a0, +b0}:
      sxpp.wk.leaf(El.Term.subst(Bk.Term.Let{q0, a0, b0}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
    case Bk.Term.Typ{+a0}:
      sxpp.wk.leaf(El.Term.subst(Bk.Term.Typ{a0}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
    case Bk.Term.Min{+a0, +b0}:
      sxpp.wk.leaf(El.Term.subst(Bk.Term.Min{a0, b0}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
    case Bk.Term.All{+q0, +a0, +b0}:
      sxpp.wk.leaf(El.Term.subst(Bk.Term.All{q0, a0, b0}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
    case Bk.Term.Sig{+q0, +a0, +b0}:
      sxpp.wk.leaf(El.Term.subst(Bk.Term.Sig{q0, a0, b0}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
    case Bk.Term.Tup{+q0, +a0, +b0}:
      sxpp.wk.leaf(El.Term.subst(Bk.Term.Tup{q0, a0, b0}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
    case Bk.Term.Enu{+a0}:
      sxpp.wk.leaf(El.Term.subst(Bk.Term.Enu{a0}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
    case Bk.Term.Lab{+a0}:
      sxpp.wk.leaf(El.Term.subst(Bk.Term.Lab{a0}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
    case Bk.Term.Eql{+a0, +b0, +c0}:
      sxpp.wk.leaf(El.Term.subst(Bk.Term.Eql{a0, b0, c0}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
    case Bk.Term.Rfl{}:
      sxpp.wk.leaf(El.Term.subst(Bk.Term.Rfl{}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)
    case Bk.Term.Rwt{+a0, +b0, +c0}:
      sxpp.wk.leaf(El.Term.subst(Bk.Term.Rwt{a0, b0, c0}, e, 0n), n, np, qp, ar, qm, m, xs, qs, hg, hl, hm)

# THEOREM (the quantity bridge of a walk): a body with sig.go ok{ar, qm}, on ar
# arguments: the walk with each quantity replaced by one that lives alike ends
# as the walk does, and never waits
def sxpp.walk_eq(+v: Bk.Term, +ar: Nat, +qm: U32, +xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>,
  +hs: {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, qm} : Cg.Cg.SigRes},
  +hl: {List.length(&2, El.Arg, xs) == ar : Nat},
  +hx: {sxpp.DA(xs, qs) == True{} : Bool}) ->
  sxpp.WG(v, [], xs, qs):
  +hg : {TG.tg5.good(Cg.Cg.sig.go(v, 0n, 0n, 0), ar, qm) == True{} : Bool} =
    (%Equal.sym(Cg.Cg.SigRes, Cg.Cg.sig.go(v, 0n, 0n, 0), Cg.Cg.SigRes.ok{ar, qm}, hs) : {TG.tg5.good(_, ar, qm) == True{} : Bool};
      K.bool.and_i(Nat.is_eq(ar, ar), U32.is_eq(qm, qm), TG.tg5.nat_refl(ar), TG.tg5.u32_refl(qm)))
  sxpp.wk(v, 0n, 0n, 0, ar, qm, ar, [], xs, qs, hg, hl, BSG.bsg.add0(ar), hx)

# =============================================================================
# Section 2: the call bridge (CallTerm with live quantities vs its Q1 form)
# =============================================================================

# every argument is a value
def sxpp.AllV(xs: List<&2, El.Arg>, +ds: List<&2, Bk.Def>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{El.Arg{_, +t}, +r}:
      El.Eval.vals(ds, t, False{}) && sxpp.AllV(r, ds)

def sxpp.allv_vals(xs: List<&2, El.Arg>, +ds: List<&2, Bk.Def>, +t: Bk.Term,
  +ht: {El.Eval.vals(ds, t, True{}) == True{} : Bool}, +h: {sxpp.AllV(xs, ds) == True{} : Bool}) ->
  {El.Eval.vals(ds, El.Term.spine(xs, t), True{}) == True{} : Bool}:
  match xs:
    case Nil{}:
      ht
    case Con{El.Arg{+q, +x}, +r}:
      +hx = K.bool.and_l(El.Eval.vals(ds, x, False{}), sxpp.AllV(r, ds), h)
      +hr = K.bool.and_r(El.Eval.vals(ds, x, False{}), sxpp.AllV(r, ds), h)
      sxpp.allv_vals(r, ds, Bk.Term.App{q, t, x},
        K.bool.and_i(El.Eval.vals(ds, t, True{}), Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}), ht,
          K.bool.or_r(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{}), hx)), hr)

def sxpp.allv_re(xs: List<&2, El.Arg>, +ds: List<&2, Bk.Def>, +qs: List<&2, Bk.Quan>,
  +h: {sxpp.AllV(xs, ds) == True{} : Bool}) -> {sxpp.AllV(sxpp.re(xs, qs), ds) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +r}:
      K.bool.and_i(El.Eval.vals(ds, x, False{}), sxpp.AllV(sxpp.re(r, BSG.bsg.tq(qs)), ds),
        K.bool.and_l(El.Eval.vals(ds, x, False{}), sxpp.AllV(r, ds), h),
        sxpp.allv_re(r, ds, BSG.bsg.tq(qs), K.bool.and_r(El.Eval.vals(ds, x, False{}), sxpp.AllV(r, ds), h)))

def sxpp.size_re(xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>, +t1: Bk.Term, +t2: Bk.Term,
  +h: {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}) ->
  {Pg.Term.size(El.Term.spine(xs, t1)) == Pg.Term.size(El.Term.spine(sxpp.re(xs, qs), t2)) : Nat}:
  match xs:
    case Nil{}:
      h
    case Con{El.Arg{+q, +x}, +r}:
      sxpp.size_re(r, BSG.bsg.tq(qs), Bk.Term.App{q, t1, x}, Bk.Term.App{BSG.bsg.hq(q, qs), t2, x},
        Equal.cong(Nat, Nat, z => 1n+Nat.add(z, Pg.Term.size(x)), Pg.Term.size(t1), Pg.Term.size(t2), h))

# the two calls take the same step, are no values, and have one size
def sxpp.CallEq(+ds: List<&2, Bk.Def>, +T1: Bk.Term, +T2: Bk.Term) -> Type:
  {El.Eval.step(ds, T1) == El.Eval.step(ds, T2) : Maybe<Bk.Term>} &
  {El.Eval.vals(ds, T1, False{}) == False{} : Bool} &
  {El.Eval.vals(ds, T2, False{}) == False{} : Bool} &
  {Pg.Term.size(T1) == Pg.Term.size(T2) : Nat}

def sxpp.WOut(w1: Maybe<Maybe<Bk.Term>>, w2: Maybe<Maybe<Bk.Term>>) -> Type:
  {El.Eval.call.if(True{}, w1) == El.Eval.call.if(True{}, w2) : Maybe<Bk.Term>} &
  {El.Eval.waits(w1) == False{} : Bool} & {El.Eval.waits(w2) == False{} : Bool}

def sxpp.weq.out(w1: Maybe<Maybe<Bk.Term>>, w2: Maybe<Maybe<Bk.Term>>, h: sxpp.WEq(w1, w2)) -> sxpp.WOut(w1, w2):
  match w1:
    case None{}:
      match w2:
        case None{}:
          ({==}, ({==}, {==}))
        case Some{m2}:
          K.bool.ff(sxpp.WOut(None{}, Some{m2}), h)
    case Some{m}:
      match m:
        case None{}:
          K.bool.ff(sxpp.WOut(Some{None{}}, w2), h)
        case Some{+u1}:
          match w2:
            case None{}:
              K.bool.ff(sxpp.WOut(Some{Some{u1}}, None{}), h)
            case Some{m2}:
              match m2:
                case None{}:
                  K.bool.ff(sxpp.WOut(Some{Some{u1}}, Some{None{}}), h)
                case Some{+u2}:
                  (Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z}, u1, u2, h), ({==}, {==}))

def sxpp.step_w(+ds: List<&2, Bk.Def>, +T: Bk.Term, W: Maybe<Maybe<Bk.Term>>,
  +hv: {El.Eval.vals(ds, T, True{}) == True{} : Bool},
  +cw: {El.Eval.callWalk(ds, T) == W : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.step(ds, T) == El.Eval.call.if(True{}, W) : Maybe<Bk.Term>}:
  Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, T), El.Eval.call.if(True{}, El.Eval.callWalk(ds, T)), El.Eval.call.if(True{}, W),
    STE.ste.step_call(ds, T, hv),
    Equal.cong(Maybe<Maybe<Bk.Term>>, Maybe<Bk.Term>, z => El.Eval.call.if(True{}, z), El.Eval.callWalk(ds, T), W, cw))

def sxpp.vals_w(+ds: List<&2, Bk.Def>, +T: Bk.Term, W: Maybe<Maybe<Bk.Term>>,
  +hv: {El.Eval.vals(ds, T, True{}) == True{} : Bool},
  +cw: {El.Eval.callWalk(ds, T) == W : Maybe<Maybe<Bk.Term>>},
  +hw: {El.Eval.waits(W) == False{} : Bool}) ->
  {El.Eval.vals(ds, T, False{}) == False{} : Bool}:
  Equal.trans(Bool, El.Eval.vals(ds, T, False{}), El.Eval.waits(El.Eval.callWalk(ds, T)), False{},
    STE.ste.vals_f(ds, T, hv),
    Equal.trans(Bool, El.Eval.waits(El.Eval.callWalk(ds, T)), El.Eval.waits(W), False{},
      Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => El.Eval.waits(z), El.Eval.callWalk(ds, T), W, cw), hw))

def sxpp.cw_db(+ds: List<&2, Bk.Def>, +hk: List<&2, Word(8n)>, +b: Bk.Term, +xs: List<&2, El.Arg>,
  +hb: PrI.e.DefBody(ds, hk, b)) ->
  {El.Eval.callWalk(ds, SS.CallTerm(hk, xs)) == El.Eval.walk(b, Nil{}, xs) : Maybe<Maybe<Bk.Term>>}:
  Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, SS.CallTerm(hk, xs)), El.Eval.callWalk.def(El.Book.get(ds, hk), xs),
    El.Eval.walk(b, Nil{}, xs), STE.ste.cw_call(ds, hk, xs), PrI.e.callWalk_def_of(El.Book.get(ds, hk), b, xs, hb))

def sxpp.call_eq.k(+ds: List<&2, Bk.Def>, +hk: List<&2, Word(8n)>, +b: Bk.Term,
  +xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>,
  +hb: PrI.e.DefBody(ds, hk, b),
  +hv: {sxpp.AllV(xs, ds) == True{} : Bool},
  wo: sxpp.WOut(El.Eval.walk(b, [], xs), El.Eval.walk(b, [], sxpp.re(xs, qs)))) ->
  sxpp.CallEq(ds, SS.CallTerm(hk, sxpp.re(xs, qs)), SS.CallTerm(hk, xs)):
  (ec, (ew2, ew1)) = wo
  +ys = sxpp.re(xs, qs)
  +T1 = SS.CallTerm(hk, ys)
  +T2 = SS.CallTerm(hk, xs)
  +hv2 = sxpp.allv_vals(xs, ds, Bk.Term.Ref{hk}, {==}, hv)
  +hv1 = sxpp.allv_vals(ys, ds, Bk.Term.Ref{hk}, {==}, sxpp.allv_re(xs, ds, qs, hv))
  +cw2 = sxpp.cw_db(ds, hk, b, xs, hb)
  +cw1 = sxpp.cw_db(ds, hk, b, ys, hb)
  +s1 = sxpp.step_w(ds, T1, El.Eval.walk(b, [], ys), hv1, cw1)
  +s2 = sxpp.step_w(ds, T2, El.Eval.walk(b, [], xs), hv2, cw2)
  (Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, T1), El.Eval.call.if(True{}, El.Eval.walk(b, [], ys)), El.Eval.step(ds, T2), s1,
     Equal.trans(Maybe<Bk.Term>, El.Eval.call.if(True{}, El.Eval.walk(b, [], ys)), El.Eval.call.if(True{}, El.Eval.walk(b, [], xs)), El.Eval.step(ds, T2),
       Equal.sym(Maybe<Bk.Term>, El.Eval.call.if(True{}, El.Eval.walk(b, [], xs)), El.Eval.call.if(True{}, El.Eval.walk(b, [], ys)), ec),
       Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, T2), El.Eval.call.if(True{}, El.Eval.walk(b, [], xs)), s2))),
   (sxpp.vals_w(ds, T1, El.Eval.walk(b, [], ys), hv1, cw1, ew1),
    (sxpp.vals_w(ds, T2, El.Eval.walk(b, [], xs), hv2, cw2, ew2),
     Equal.sym(Nat, Pg.Term.size(T2), Pg.Term.size(T1), sxpp.size_re(xs, qs, Bk.Term.Ref{hk}, Bk.Term.Ref{hk}, {==})))))

# the bridge, from the def's body alone
def sxpp.call_eq.db(+ds: List<&2, Bk.Def>, +hk: List<&2, Word(8n)>, +b: Bk.Term,
  +ar: Nat, +qm: U32, +xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>,
  +hb: PrI.e.DefBody(ds, hk, b),
  +hs: {Cg.Cg.sig.go(b, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, qm} : Cg.Cg.SigRes},
  +hl: {List.length(&2, El.Arg, xs) == ar : Nat},
  +hx: {sxpp.DA(xs, qs) == True{} : Bool},
  +hv: {sxpp.AllV(xs, ds) == True{} : Bool}) ->
  sxpp.CallEq(ds, SS.CallTerm(hk, sxpp.re(xs, qs)), SS.CallTerm(hk, xs)):
  sxpp.call_eq.k(ds, hk, b, xs, qs, hb, hv,
    sxpp.weq.out(El.Eval.walk(b, [], xs), El.Eval.walk(b, [], sxpp.re(xs, qs)), sxpp.walk_eq(b, ar, qm, xs, qs, hs, hl, hx)))

# THEOREM (the quantity bridge of a call): a def whose body has sig.go
# ok{ar, qm}, called on ar value arguments: the call, and the call with each
# quantity replaced by one that lives alike (e.g. Q2 by Q1), take the same
# step, are no values, and have one size
def sxpp.call_eq(+ds: List<&2, Bk.Def>, +hk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +Ty: Bk.Term, +b: Bk.Term, +o: Bool,
  +ar: Nat, +qm: U32, +xs: List<&2, El.Arg>, +qs: List<&2, Bk.Quan>,
  +hg: {El.Book.get(ds, hk) == Some{Bk.Def{n, Ty, b, o}} : Maybe<Bk.Def>},
  +hs: {Cg.Cg.sig.go(b, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, qm} : Cg.Cg.SigRes},
  +hl: {List.length(&2, El.Arg, xs) == ar : Nat},
  +hx: {sxpp.DA(xs, qs) == True{} : Bool},
  +hv: {sxpp.AllV(xs, ds) == True{} : Bool}) ->
  sxpp.CallEq(ds, SS.CallTerm(hk, sxpp.re(xs, qs)), SS.CallTerm(hk, xs)):
  sxpp.call_eq.db(ds, hk, b, ar, qm, xs, qs,
    Equal.cong(Maybe<Bk.Def>, Maybe<&2, Bk.Term>, m => PrI.e.def_body(m), El.Book.get(ds, hk), Some{Bk.Def{n, Ty, b, o}}, hg),
    hs, hl, hx, hv)

# =============================================================================
# Section 3: two non-values with one step: runs, stuck ends and bounds transfer
# =============================================================================

def sxpp.mdef(m: Maybe<Bk.Term>, +d: Bk.Term) -> Bk.Term:
  match m:
    case None{}:
      d
    case Some{u}:
      u

def sxpp.some_inj(+a: Bk.Term, +b: Bk.Term, +e: {Some{a} == Some{b} : Maybe<Bk.Term>}) -> {a == b : Bk.Term}:
  Equal.cong(Maybe<Bk.Term>, Bk.Term, m => sxpp.mdef(m, a), Some{a}, Some{b}, e)

def sxpp.steps_s(+ds: List<&2, Bk.Def>, +A: Bk.Term, +B: Bk.Term,
  +es: {El.Eval.step(ds, A) == El.Eval.step(ds, B) : Maybe<Bk.Term>}, +m: Nat) ->
  {El.Eval.steps(1n+m, ds, A) == El.Eval.steps(1n+m, ds, B) : Maybe<Bk.Term>}:
  Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, ds, r), El.Eval.step(ds, A), El.Eval.step(ds, B), es)

def sxpp.st0.go(k: Nat, +ds: List<&2, Bk.Def>, +A: Bk.Term, +B: Bk.Term, +v: Bk.Term,
  +es: {El.Eval.step(ds, A) == El.Eval.step(ds, B) : Maybe<Bk.Term>},
  +hva: {El.Eval.vals(ds, A, False{}) == False{} : Bool},
  +hvv: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  +hk: {El.Eval.steps(k, ds, A) == Some{v} : Maybe<Bk.Term>}) -> Pr.Steps0(ds, B, v):
  match k:
    case 0n:
      +e = sxpp.some_inj(A, v, hk)
      +h2 : {El.Eval.vals(ds, A, False{}) == True{} : Bool} =
        (%Equal.sym(Bk.Term, A, v, e) : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; hvv)
      K.bool.tf2(Pr.Steps0(ds, B, v), El.Eval.vals(ds, A, False{}), h2, hva)
    case 1n+(+m):
      (1n+m, Equal.trans(Maybe<Bk.Term>, El.Eval.steps(1n+m, ds, B), El.Eval.steps(1n+m, ds, A), Some{v},
        Equal.sym(Maybe<Bk.Term>, El.Eval.steps(1n+m, ds, A), El.Eval.steps(1n+m, ds, B), sxpp.steps_s(ds, A, B, es, m)), hk))

# a run from A to a value is a run from B to it
def sxpp.st0(+ds: List<&2, Bk.Def>, +A: Bk.Term, +B: Bk.Term, +v: Bk.Term,
  +es: {El.Eval.step(ds, A) == El.Eval.step(ds, B) : Maybe<Bk.Term>},
  +hva: {El.Eval.vals(ds, A, False{}) == False{} : Bool},
  +hvv: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  h: Pr.Steps0(ds, A, v)) -> Pr.Steps0(ds, B, v):
  (+k, hk) = h
  sxpp.st0.go(k, ds, A, B, v, es, hva, hvv, hk)

def sxpp.stuck_t.go(k: Nat, +ds: List<&2, Bk.Def>, +A: Bk.Term, +B: Bk.Term, +u: Bk.Term,
  +es: {El.Eval.step(ds, A) == El.Eval.step(ds, B) : Maybe<Bk.Term>},
  +hvb: {El.Eval.vals(ds, B, False{}) == False{} : Bool},
  +hk: {El.Eval.steps(k, ds, A) == Some{u} : Maybe<Bk.Term>},
  p3: {El.Eval.vals(ds, u, False{}) == False{} : Bool} & {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}) ->
  SS.Eval.stuck(ds, B):
  match k:
    case 0n:
      (hnv, hns) = p3
      +e = sxpp.some_inj(A, u, hk)
      +hsa : {El.Eval.step(ds, A) == None{} : Maybe<Bk.Term>} =
        (%Equal.sym(Bk.Term, A, u, e) : {El.Eval.step(ds, _) == None{} : Maybe<Bk.Term>}; hns)
      (0n, (B, ({==}, (hvb, Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, B), El.Eval.step(ds, A), None{},
        Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, A), El.Eval.step(ds, B), es), hsa)))))
    case 1n+(+m):
      (1n+m, (u, (Equal.trans(Maybe<Bk.Term>, El.Eval.steps(1n+m, ds, B), El.Eval.steps(1n+m, ds, A), Some{u},
        Equal.sym(Maybe<Bk.Term>, El.Eval.steps(1n+m, ds, A), El.Eval.steps(1n+m, ds, B), sxpp.steps_s(ds, A, B, es, m)), hk), p3)))

# A stuck, and B a non-value with A's step: B is stuck
def sxpp.stuck_t(+ds: List<&2, Bk.Def>, +A: Bk.Term, +B: Bk.Term,
  +es: {El.Eval.step(ds, A) == El.Eval.step(ds, B) : Maybe<Bk.Term>},
  +hvb: {El.Eval.vals(ds, B, False{}) == False{} : Bool},
  h: SS.Eval.stuck(ds, A)) -> SS.Eval.stuck(ds, B):
  (+k, p1) = h
  (+u, p2) = p1
  (+hk, p3) = p2
  sxpp.stuck_t.go(k, ds, A, B, u, es, hvb, hk, p3)

# the peak of a run of 1+p steps, by its head's size and first step
def sxpp.pk(+ds: List<&2, Bk.Def>, +p: Nat, +u: Bk.Term, +s: Nat, z: Nat, m: Maybe<Bk.Term>) -> Bool:
  Nat.is_le(z, s) && SS.Eval.peak.step(m, t2 => SS.Eval.peak(ds, p, t2, u, s))

def sxpp.tb_t.go(k: Nat, +ds: List<&2, Bk.Def>, +A: Bk.Term, +B: Bk.Term, +n: Nat, +s: Nat, +u: Bk.Term,
  +es: {El.Eval.step(ds, A) == El.Eval.step(ds, B) : Maybe<Bk.Term>},
  +hz: {Pg.Term.size(A) == Pg.Term.size(B) : Nat},
  +hva: {El.Eval.vals(ds, A, False{}) == False{} : Bool},
  +hp: {Nat.is_le(k, n) && SS.Eval.peak(ds, k, A, u, s) && El.Eval.vals(ds, u, False{}) == True{} : Bool}) ->
  &k2:Nat -> &u2:Bk.Term -> {Nat.is_le(k2, n) && SS.Eval.peak(ds, k2, B, u2, s) && El.Eval.vals(ds, u2, False{}) == True{} : Bool}:
  match k:
    case 0n:
      +h12 = K.bool.and_l(Nat.is_le(0n, n) && SS.Eval.peak(ds, 0n, A, u, s), El.Eval.vals(ds, u, False{}), hp)
      +hpk = K.bool.and_r(Nat.is_le(0n, n), SS.Eval.peak(ds, 0n, A, u, s), h12)
      +hq = K.bool.and_r(Nat.is_le(Pg.Term.size(A), s), C.Term.is_eq(A, u), hpk)
      +e = C.term.is_eq_ok(A, u, hq)
      +hv = K.bool.and_r(Nat.is_le(0n, n) && SS.Eval.peak(ds, 0n, A, u, s), El.Eval.vals(ds, u, False{}), hp)
      +hva2 : {El.Eval.vals(ds, A, False{}) == True{} : Bool} =
        (%Equal.sym(Bk.Term, A, u, e) : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; hv)
      K.bool.tf2(&k2:Nat -> &u2:Bk.Term -> {Nat.is_le(k2, n) && SS.Eval.peak(ds, k2, B, u2, s) && El.Eval.vals(ds, u2, False{}) == True{} : Bool},
        El.Eval.vals(ds, A, False{}), hva2, hva)
    case 1n+p:
      +h0 : {Nat.is_le(1n+p, n) && sxpp.pk(ds, p, u, s, Pg.Term.size(A), El.Eval.step(ds, A)) && El.Eval.vals(ds, u, False{}) == True{} : Bool} = hp
      +h1 : {Nat.is_le(1n+p, n) && sxpp.pk(ds, p, u, s, Pg.Term.size(B), El.Eval.step(ds, A)) && El.Eval.vals(ds, u, False{}) == True{} : Bool} =
        (%hz : {Nat.is_le(1n+p, n) && sxpp.pk(ds, p, u, s, _, El.Eval.step(ds, A)) && El.Eval.vals(ds, u, False{}) == True{} : Bool}; h0)
      +h2 : {Nat.is_le(1n+p, n) && sxpp.pk(ds, p, u, s, Pg.Term.size(B), El.Eval.step(ds, B)) && El.Eval.vals(ds, u, False{}) == True{} : Bool} =
        (%es : {Nat.is_le(1n+p, n) && sxpp.pk(ds, p, u, s, Pg.Term.size(B), _) && El.Eval.vals(ds, u, False{}) == True{} : Bool}; h1)
      (1n+p, (u, h2))

# A has a bounded run to a value, B is A's size and step: so has B
def sxpp.tb_t(+ds: List<&2, Bk.Def>, +A: Bk.Term, +B: Bk.Term, +bd: SS.Bound,
  +es: {El.Eval.step(ds, A) == El.Eval.step(ds, B) : Maybe<Bk.Term>},
  +hz: {Pg.Term.size(A) == Pg.Term.size(B) : Nat},
  +hva: {El.Eval.vals(ds, A, False{}) == False{} : Bool},
  tb: SS.TermBound(ds, A, bd)) -> SS.TermBound(ds, B, bd):
  match bd tb:
    case SS.Bound.any{} _:
      Unit{}
    case SS.Bound.fin{+n, +s, _} tb1:
      (+k, p1) = tb1
      (+u, hp) = p1
      sxpp.tb_t.go(k, ds, A, B, n, s, u, es, hz, hva, hp)

# what the law's post says of its target T0 carries over to T
def sxpp.TgtMap(+ds: List<&2, Bk.Def>, +T0: Bk.Term, +T: Bk.Term, +bd: SS.Bound) -> Type:
  (@+v:Bk.Term -> {El.Eval.vals(ds, v, False{}) == True{} : Bool} -> SS.Steps0B(ds, T0, v, bd) -> SS.Steps0B(ds, T, v, bd)) &
  (SS.Eval.stuck(ds, T0) -> SS.Eval.stuck(ds, T))

def sxpp.tgt.id(+ds: List<&2, Bk.Def>, +T: Bk.Term, +bd: SS.Bound) -> sxpp.TgtMap(ds, T, T, bd):
  (+v => hv => h => h, h => h)

def sxpp.s0mk(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +m: Nat,
  +hm: {El.Eval.steps(m, ds, t) == Some{u} : Maybe<Bk.Term>}) -> Pr.Steps0(ds, t, u):
  (m, hm)

def sxpp.tgt.call.k(+ds: List<&2, Bk.Def>, +T: Bk.Term, +T1: Bk.Term, +T2: Bk.Term, +bd: SS.Bound,
  +es: {El.Eval.step(ds, T1) == El.Eval.step(ds, T2) : Maybe<Bk.Term>},
  +hv1: {El.Eval.vals(ds, T1, False{}) == False{} : Bool},
  +hv2: {El.Eval.vals(ds, T2, False{}) == False{} : Bool},
  +m: Nat, +hm: {El.Eval.steps(m, ds, T) == Some{T2} : Maybe<Bk.Term>},
  tb: SS.TermBound(ds, T, bd)) -> sxpp.TgtMap(ds, T1, T, bd):
  (+v => hvv => h => SE.se.steps0.trans.go(ds, T, T2, v, bd, sxpp.s0mk(ds, T, T2, m, hm),
     sxpp.st0(ds, T1, T2, v, es, hv1, hvv, SE.se.steps0.to_steps(ds, T1, v, bd, h)), tb),
   h => SE.se.eval_stuck.of_steps0(ds, T, T2, sxpp.s0mk(ds, T, T2, m, hm), sxpp.stuck_t(ds, T1, T2, es, hv2, h)))

def sxpp.tgt.call(+ds: List<&2, Bk.Def>, +T: Bk.Term, +T1: Bk.Term, +T2: Bk.Term, +bd: SS.Bound,
  +es: {El.Eval.step(ds, T1) == El.Eval.step(ds, T2) : Maybe<Bk.Term>},
  +hv1: {El.Eval.vals(ds, T1, False{}) == False{} : Bool},
  +hv2: {El.Eval.vals(ds, T2, False{}) == False{} : Bool},
  h0: Pr.Steps0(ds, T, T2), tb: SS.TermBound(ds, T, bd)) -> sxpp.TgtMap(ds, T1, T, bd):
  (+m, hm) = h0
  sxpp.tgt.call.k(ds, T, T1, T2, bd, es, hv1, hv2, m, hm, tb)

# the inputs of a law about the call T1 (= T2 up to quantities), with a
# target T0 whose post carries over to T
def sxpp.LawIn(+ds: List<&2, Bk.Def>, +T: Bk.Term, +T1: Bk.Term, +bd: SS.Bound) -> Type:
  &T0:Bk.Term -> Or(SS.Steps0B(ds, T0, T1, bd), SS.Eval.stuck(ds, T0) & SS.Eval.stuck(ds, T1)) &
    (SS.TermBound(ds, T0, bd) & sxpp.TgtMap(ds, T0, T, bd))

def sxpp.law_in(+ds: List<&2, Bk.Def>, +T: Bk.Term, +T1: Bk.Term, +T2: Bk.Term, +bd: SS.Bound,
  +es: {El.Eval.step(ds, T1) == El.Eval.step(ds, T2) : Maybe<Bk.Term>},
  +hv1: {El.Eval.vals(ds, T1, False{}) == False{} : Bool},
  +hv2: {El.Eval.vals(ds, T2, False{}) == False{} : Bool},
  +hz: {Pg.Term.size(T1) == Pg.Term.size(T2) : Nat},
  hst: Or(SS.Steps0B(ds, T, T2, bd), SS.Eval.stuck(ds, T) & SS.Eval.stuck(ds, T2)),
  tb: SS.TermBound(ds, T, bd)) -> sxpp.LawIn(ds, T, T1, bd):
  match hst:
    case Inl{h0}:
      SE.se.steps0.with_dup(ds, T, T2, bd, h0, sxpp.LawIn(ds, T, T1, bd), h0a => h0b =>
        SE.se.termbound.with_dup(ds, T, bd, tb, sxpp.LawIn(ds, T, T1, bd), tba => tbb =>
          SE.se.termbound.with_dup(ds, T1, bd,
            sxpp.tb_t(ds, T2, T1, bd, Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, T1), El.Eval.step(ds, T2), es),
              Equal.sym(Nat, Pg.Term.size(T1), Pg.Term.size(T2), hz), hv2, SE.se.termbound.step0(ds, T, T2, bd, tba, h0a)),
            sxpp.LawIn(ds, T, T1, bd), t1a => t1b =>
            (T1, (Inl{SE.se.steps0.refl(ds, T1, bd, t1a)},
              (t1b, sxpp.tgt.call(ds, T, T1, T2, bd, es, hv1, hv2, SE.se.steps0.to_steps(ds, T, T2, bd, h0b), tbb)))))))
    case Inr{hp}:
      (hs0, hs2) = hp
      (T, (Inr{(hs0, sxpp.stuck_t(ds, T2, T1, Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, T1), El.Eval.step(ds, T2), es), hv1, hs2))},
        (tb, sxpp.tgt.id(ds, T, bd))))

# =============================================================================
# Section 4: the law's post, moved from the state after the args to the branch's
# =============================================================================

# a post's MemOk from st1 as one from st
def sxpp.memx(+a: Bool, +x: Hp.Cx, +st: Cr.Cir.State, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +L1: List<&2, U32>, +L2: List<&2, U32>, +bd: SS.Bound,
  +hmem1: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +h: {a && SS.MemOk(x, st1, st2, L2, bd) == True{} : Bool}) -> {a && SS.MemOk(x, st, st2, L2, bd) == True{} : Bool}:
  K.bool.and_i(a, SS.MemOk(x, st, st2, L2, bd), K.bool.and_l(a, SS.MemOk(x, st1, st2, L2, bd), h),
    SE.se.op.mem_ok_trans(x, st, st1, st2, L1, L2, bd, hmem1, K.bool.and_r(a, SS.MemOk(x, st1, st2, L2, bd), h)))

# the law's post (base st1, target T0) as the post of the branch (base st, target T)
def sxpp.rb(code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T0: Bk.Term, +T: Bk.Term, +bd: SS.Bound, +L1: List<&2, U32>,
  +F2: {SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hmem1: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +E: {SX.sx.Roots(st1, os, p_args, rs_caller) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>},
  +EP: {SS.ParamRts.go(st1, p_args, 0n) == SS.ParamRts.go(st, p_args, 0n) : List<&2, Hp.Rt>},
  kt: S3.sx3.KT(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)),
  tm: sxpp.TgtMap(Hp.Cx.ds(x), T0, T, bd),
  h: SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st1, os, p_args, rs_caller, sp, fs, T0, bd, st2)
) -> SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2):
  match code_n h:
    case 0n h0:
      (f0, _) = tm
      (+L2, p1) = h0
      (+v, p2) = p1
      (+hb, p3) = p2
      (hs, hk) = p3
      +hv = K.bool.and_r(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, Con{dst, SS.Scratch(ar)}), El.Eval.vals(Hp.Cx.ds(x), v, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, Con{dst, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st1, st2, L2, bd), hb))
      (L2, (v, (K.bool.and_i(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st2, nr, Con{dst, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st, st2, L2, bd), K.bool.and_i(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st2, nr, Con{dst, SS.Scratch(ar)}), El.Eval.vals(Hp.Cx.ds(x), v, False{}), K.bool.and_i(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, st2, nr, Con{dst, SS.Scratch(ar)}), (%E : {SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, _}, sp, fs, []) == True{} : Bool}; K.bool.and_l(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st1, st2, nr, Con{dst, SS.Scratch(ar)}), K.bool.and_l(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, Con{dst, SS.Scratch(ar)}), El.Eval.vals(Hp.Cx.ds(x), v, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, Con{dst, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st1, st2, L2, bd), hb)))), SE.se.op.frame_below_trans(st, st1, st2, nr, nr, Con{dst, SS.Scratch(ar)}, Con{dst, SS.Scratch(ar)}, Con{dst, SS.Scratch(ar)}, SE.se.nat_le_refl(nr), K.bool.and_i(SE.se.subset_below(Con{dst, SS.Scratch(ar)}, nr, Con{dst, SS.Scratch(ar)}), SE.se.subset_below(Con{dst, SS.Scratch(ar)}, nr, Con{dst, SS.Scratch(ar)}), S3.sx3.sub.refl(Con{dst, SS.Scratch(ar)}, nr), S3.sx3.sub.refl(Con{dst, SS.Scratch(ar)}, nr)), F2, K.bool.and_r(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st1, st2, nr, Con{dst, SS.Scratch(ar)}), K.bool.and_l(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, Con{dst, SS.Scratch(ar)}), El.Eval.vals(Hp.Cx.ds(x), v, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, Con{dst, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st1, st2, L2, bd), hb))))), hv), SE.se.op.mem_ok_trans(x, st, st1, st2, L1, L2, bd, hmem1, K.bool.and_r(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, Con{dst, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st1, st2, L2, bd), hb))),
        (f0(v, hv, hs), kt(st2, (%E : {SS.Kept(st1, st2, _) == True{} : Bool}; hk))))))
    case 1n he:
      Empty.absurd(SS.NonTailPost.of(1n, x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2), he)
    case 2n Tuple{+L2, hb}:
      (L2, sxpp.memx(True{} && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []), x, st, st1, st2, L1, L2, bd, hmem1, hb))
    case 3n h3:
      (_, f3) = tm
      (+L2, p1) = h3
      (hb, hs) = p1
      (L2, (sxpp.memx(True{} && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), x, st, st1, st2, L1, L2, bd, hmem1, hb), f3(hs)))
    case 4n Tuple{+L2, hb}:
      (L2, (%EP : {True{} && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, _, rs_caller), sp, fs, []) && SS.MemOk(x, st, st2, L2, bd) == True{} : Bool};
        sxpp.memx(True{} && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts.go(st1, p_args, 0n), rs_caller), sp, fs, []), x, st, st1, st2, L1, L2, bd, hmem1, hb)))
    case 5n+p he:
      Empty.absurd(SS.NonTailPost.of(5n+p, x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2), he)

def sxpp.rebase(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T0: Bk.Term, +T: Bk.Term, +bd: SS.Bound, +L1: List<&2, U32>,
  +F2: {SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hmem1: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +E: {SX.sx.Roots(st1, os, p_args, rs_caller) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>},
  +EP: {SS.ParamRts.go(st1, p_args, 0n) == SS.ParamRts.go(st, p_args, 0n) : List<&2, Hp.Rt>},
  kt: S3.sx3.KT(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)),
  tm: sxpp.TgtMap(Hp.Cx.ds(x), T0, T, bd),
  +hfa1: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  q: SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st1, os, p_args, rs_caller, sp, fs, T0, bd, st2)
) -> SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2):
  (+hfa2, of) = q
  (K.bool.and_i(SS.SameFixed(st, st2), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)),
    SE.se.same_fixed.trans(st, st1, st2,
      K.bool.and_l(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa1),
      K.bool.and_l(SS.SameFixed(st1, st2), I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)), hfa2)),
    SE.se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(st1), Lg.St.cells(st2),
      K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa1),
      K.bool.and_r(SS.SameFixed(st1, st2), I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)), hfa2))),
   sxpp.rb(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, dst, loop_in, st, st1, st2, os, p_args,
     rs_caller, sp, fs, T0, T, bd, L1, F2, hmem1, E, EP, kt, tm, of))


# =============================================================================
# Section 5: the primitives' bodies and signatures
# =============================================================================

# a unary primitive that emit_prim1 inlines: its body, with signature ok{1, 1}
def sxpp.prim.s1(n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -G: Type, ok: Pr.PrimOk.nat(ds, k, n),
  +r0: Nat, +dst: Nat, +ta: Nat, bail: Cr.Cir.Stmt, +s: Cr.Cir.Stmt,
  +hep: {Cg.Cg.emit_prim1.go(n, r0, dst, ta, bail) == Some{s} : Maybe<&2, Cr.Cir.Stmt>},
  kf: @+b:Bk.Term -> @+hb:PrI.e.DefBody(ds, k, b) -> @+hs:{Cg.Cg.sig.go(b, 0n, 0n, 0) == Cg.Cg.SigRes.ok{1n, 1} : Cg.Cg.SigRes} -> G) -> G:
  match n:
    case 0n:
      Empty.absurd(G, ok)
    case 1n:
      (+e, r1) = ok
      (_, r2) = r1
      AE.sxpe.pk(ds, k, Pr.K.uinc(), Mc.Pt.u32_un(Pr.K.winc()), G, e, r2, +hb => kf(Mc.Pt.u32_un(Pr.K.winc()), hb, {==}))
    case 2n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      AE.sxpe.pk(ds, k, Pr.K.ushl(), Mc.Pt.u32_un(Pr.K.wshl()), G, e, r3, +hb => kf(Mc.Pt.u32_un(Pr.K.wshl()), hb, {==}))
    case 3n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      AE.sxpe.pk(ds, k, Pr.K.ushr(), Mc.Pt.u32_un(Pr.K.wshr()), G, e, r3, +hb => kf(Mc.Pt.u32_un(Pr.K.wshr()), hb, {==}))
    case 4n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      AE.sxpe.pk(ds, k, Pr.K.unot(), Mc.Pt.u32_un(Pr.K.wnot()), G, e, r3, +hb => kf(Mc.Pt.u32_un(Pr.K.wnot()), hb, {==}))
    case 5n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      (_, r4) = r3
      (_, r5) = r4
      AE.sxpe.pk(ds, k, Pr.K.uzero(), Pr.B.uzero(), G, e, r5, +hb => kf(Pr.B.uzero(), hb, {==}))
    case 6n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      (_, r4) = r3
      AE.sxpe.pk(ds, k, Pr.K.ufnat(), Pr.B.ufnat(), G, e, r4, +hb => kf(Pr.B.ufnat(), hb, {==}))
    case 7n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      AE.sxpe.pk(ds, k, Pr.K.utnat(), Pr.B.utnat(), G, e, r3, +hb => kf(Pr.B.utnat(), hb, {==}))
    case 8n:
      (+kwlow, r0) = ok
      (_, r1) = r0
      PrI.e.has_def_elim(ds, k, Mc.Pt.byte_from_u32(kwlow), G, r1, +hb => kf(Mc.Pt.byte_from_u32(kwlow), hb, {==}))
    case 9n:
      (+kwpad, r0) = ok
      (_, r1) = r0
      (_, r2) = r1
      PrI.e.has_def_elim(ds, k, Mc.Pt.byte_to_u32(kwpad), G, r2, +hb => kf(Mc.Pt.byte_to_u32(kwpad), hb, {==}))
    case 10n:
      (+e, r1) = ok
      AE.sxpe.pk(ds, k, Pr.K.ndbl(), Pr.B.ndbl(), G, e, r1, +hb => kf(Pr.B.ndbl(), hb, {==}))
    case 11n:
      (+e, r1) = ok
      AE.sxpe.pk(ds, k, Pr.K.bnot(), Pr.B.bnot(), G, e, r1, +hb => kf(Pr.B.bnot(), hb, {==}))
    case 12n+_:
      PrI.e.none_ne_some(Cr.Cir.Stmt, s, G, hep)

# =============================================================================
# Section 6: an inlined prim's statement, then Cg.finish_val (cf = True, ul = False)
# =============================================================================

def sxpp.fin(
  tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +nr: Nat, +dst: Nat, +s: Cr.Cir.Stmt, +loop_in: Bool,
  +st: Cr.Cir.State, +st1: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T0: Bk.Term, +T: Bk.Term, +bd: SS.Bound, +L1: List<&2, U32>,
  +F2: {SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hmem1: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +E: {SX.sx.Roots(st1, os, p_args, rs_caller) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>},
  +EP: {SS.ParamRts.go(st1, p_args, 0n) == SS.ParamRts.go(st, p_args, 0n) : List<&2, Hp.Rt>},
  kt: S3.sx3.KT(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)),
  tm: sxpp.TgtMap(Hp.Cx.ds(x), T0, T, bd),
  +hfa1: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hdst: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nr, os) == True{} : Bool},
  +hnr_le: {Nat.is_le(nr, nregs) == True{} : Bool},
  +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har_nr: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hdst_ne: {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool},
  +hdst_os: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  hdo: SE.DecSSs(List.length(&2, SS.OwnItem, os), extra),
  hdp: SE.DecSSs(ar, extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hs: SS.Exec(x, bd, R.Funcs(extra), s, st1,
    st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st1, os, p_args, rs_caller, sp, fs, T0, bd, st2))
) -> SS.Exec(x, bd, R.Funcs(extra),
       Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, ar, s, Cg.Cg.ret_val(ar, SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, True{}, False{}, loop_in,
         st, os, p_args, rs_caller, sp, fs, T, bd, st2)):
  match tail:
    case False{}:
      SE.se.exec.wk(x, bd, R.Funcs(extra), s, st1,
        st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st1, os, p_args, rs_caller, sp, fs, T0, bd, st2),
        st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2),
        +st2 => q => sxpp.rebase(x, meta, nregs, self_k, ar, nr, dst, loop_in, st, st1, st2, os, p_args, rs_caller, sp, fs, T0, T, bd, L1,
          F2, hmem1, E, EP, kt, tm, hfa1, q),
        hs)
    case True{}:
      SE.se.exec.seq_if(True{}, x, bd, R.Funcs(extra), ar, s, Cg.Cg.ret_val(ar, SS.OwnItems.regs(os), dst), st1,
        st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2),
        st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, T, bd, st2),
        SE.se.exec.wk(x, bd, R.Funcs(extra), s, st1,
          st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st1, os, p_args, rs_caller, sp, fs, T0, bd, st2),
          st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2),
          +st2 => q => sxpp.rebase(x, meta, nregs, self_k, ar, nr, dst, loop_in, st, st1, st2, os, p_args, rs_caller, sp, fs, T0, T, bd, L1,
            F2, hmem1, E, EP, kt, tm, hfa1, q),
          hs),
        +st2 => q1 => SE.se.finish_val.tail_cont_t(x, meta, extra, nregs, self_k, ar, qm, nr, dst, False{}, loop_in,
          st, os, p_args, rs_caller, sp, fs, T, bd, hdst, hos, hnr_le, hpar_len, har_nr, hdst_ne, hdst_os, st2, q1, hdo, hdp, mp, rm, hic))

# =============================================================================
# Section 7: small facts for the prim branches
# =============================================================================

# the prim of hk, from the context invariant's PrimsMetaOk
def sxpp.pm(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +hk: List<&2, Word(8n)>, cok: SS.CtxOk(x, meta, extra, m, ctx),
  +hne: {U32.is_ne(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 0) == True{} : Bool}) -> Pr.PrimOk(Hp.Cx.ds(x), hk, U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255)):
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +c2, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      (sbody, p1) = cok
      (_, p2) = p1
      (_, p3) = p2
      (_, p4) = p3
      (_, p5) = p4
      (_, p6) = p5
      (_, p7) = p6
      (_, p8) = p7
      (pm, _) = p8
      pm(hk, hne)

def sxpp.ar4.k(+ctx: Cg.Cg.Ctx, -G: Type, p: {Nat.is_le(Cg.Cg.ctx.arity(ctx), 4n) == True{} : Bool} & G) ->
  {Nat.is_le(Cg.Cg.ctx.arity(ctx), 4n) == True{} : Bool}:
  (+h4, _) = p
  h4

def sxpp.ar4(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  cok: SS.CtxOk(x, meta, extra, m, ctx)) -> {Nat.is_le(Cg.Cg.ctx.arity(ctx), 4n) == True{} : Bool}:
  sxpp.ar4.k(ctx, SS.CtxOk(x, meta, extra, m, ctx), XR.xr.ctx.ar4(x, meta, extra, m, ctx, cok))

# room for fewer cells
def sxpp.room.wk(+x: Hp.Cx, +n: Nat, +k: Nat, +L: List<&2, U32>, bd: SS.Bound, hn: N.Le(n, k),
  h: SE.BdRoom(x, k, L, bd)) -> SE.BdRoom(x, n, L, bd):
  match bd h:
    case SS.Bound.any{} _:
      Unit{}
    case SS.Bound.fin{_, _, +cap} h1:
      +l = List.length(&2, U32, L)
      MeI.me.fromT(Nat.is_le(Nat.add(n, l), cap), N.le_trans(Nat.add(n, l), Nat.add(k, l), cap,
        N.add_mono(n, k, l, l, hn, N.le_refl(l)), N.toLe(Nat.add(k, l), cap, h1)))

def sxpp.le2(+q: Bk.Quan, +f: Bk.Term, +a: Bk.Term) -> N.Le(2n, Pg.Term.size(Bk.Term.App{q, f, a})):
  N.le_trans(1n, Pg.Term.size(f), Nat.add(Pg.Term.size(f), Pg.Term.size(a)), PM.pm.size_pos(f),
    N.le_add_r(Pg.Term.size(f), Pg.Term.size(a)))

def sxpp.le8(+q: Bk.Quan, +f: Bk.Term, +a: Bk.Term) -> N.Le(8n, Nat.mul(4n, Pg.Term.size(Bk.Term.App{q, f, a}))):
  N.mul_mono_r(4n, 2n, Pg.Term.size(Bk.Term.App{q, f, a}), sxpp.le2(q, f, a))

def sxpp.le48(+n: Nat, +h: {Nat.is_le(n, 4n) == True{} : Bool}) -> N.Le(n, 8n):
  N.le_trans(n, 4n, 8n, N.toLe(n, 4n, h), N.toLe(4n, 8n, {==}))

# a bound statement: the statement it binds
def sxpp.bind(m: Maybe<&2, Cr.Cir.Stmt>, -f: Cr.Cir.Stmt -> Maybe<&2, Cg.Cg.Out>, +o: Cg.Cg.Out,
  +h: {Cg.Cg.bind_stmt(m, f) == Some{o} : Maybe<&2, Cg.Cg.Out>}, -G: Type,
  k: @+s:Cr.Cir.Stmt -> {m == Some{s} : Maybe<&2, Cr.Cir.Stmt>} -> {f(s) == Some{o} : Maybe<&2, Cg.Cg.Out>} -> G) -> G:
  match m:
    case None{}:
      PrI.e.none_ne_some(Cg.Cg.Out, o, G, h)
    case Some{+s}:
      k(s, {==}, h)

def sxpp.po.s(m: Maybe<&2, Cg.Cg.Out>, +d: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  match m:
    case None{}:
      d
    case Some{Cg.Cg.Out{s, _, _, _, _, _, _}}:
      s

def sxpp.po.cf(m: Maybe<&2, Cg.Cg.Out>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{Cg.Cg.Out{_, _, _, cf, _, _, _}}:
      cf

def sxpp.po.ul(m: Maybe<&2, Cg.Cg.Out>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{Cg.Cg.Out{_, _, _, _, _, ul, _}}:
      ul

# the out of Cg.finish_val on a can-fail value statement
def sxpp.fv.s(tail: Bool, +ar: Nat, owned: List<&2, Nat>, +dst: Nat, +s: Cr.Cir.Stmt, +M: Nat, +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool, +h: {Cg.Cg.finish_val(tail, ar, owned, dst, Cg.Cg.Out{s, M, 0, True{}, False{}, False{}, False{}}) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>}) ->
  {Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, ar, s, Cg.Cg.ret_val(ar, owned, dst)), s) == sb : Cr.Cir.Stmt}:
  match tail:
    case False{}:
      Equal.cong(Maybe<&2, Cg.Cg.Out>, Cr.Cir.Stmt, m => sxpp.po.s(m, s), Some{Cg.Cg.Out{s, M, 0, True{}, False{}, False{}, False{}}}, Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}}, h)
    case True{}:
      Equal.cong(Maybe<&2, Cg.Cg.Out>, Cr.Cir.Stmt, m => sxpp.po.s(m, s),
        Some{Cg.Cg.Out{Cg.Cg.seq_if(True{}, ar, s, Cg.Cg.ret_val(ar, owned, dst)), M, 0, True{}, False{}, False{}, False{}}}, Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}}, h)

def sxpp.fv.cf(tail: Bool, +ar: Nat, owned: List<&2, Nat>, +dst: Nat, +s: Cr.Cir.Stmt, +M: Nat, +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool, +h: {Cg.Cg.finish_val(tail, ar, owned, dst, Cg.Cg.Out{s, M, 0, True{}, False{}, False{}, False{}}) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>}) -> {True{} == cfb : Bool}:
  match tail:
    case False{}:
      Equal.cong(Maybe<&2, Cg.Cg.Out>, Bool, m => sxpp.po.cf(m), Some{Cg.Cg.Out{s, M, 0, True{}, False{}, False{}, False{}}}, Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}}, h)
    case True{}:
      Equal.cong(Maybe<&2, Cg.Cg.Out>, Bool, m => sxpp.po.cf(m),
        Some{Cg.Cg.Out{Cg.Cg.seq_if(True{}, ar, s, Cg.Cg.ret_val(ar, owned, dst)), M, 0, True{}, False{}, False{}, False{}}}, Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}}, h)

def sxpp.fv.ul(tail: Bool, +ar: Nat, owned: List<&2, Nat>, +dst: Nat, +s: Cr.Cir.Stmt, +M: Nat, +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool, +h: {Cg.Cg.finish_val(tail, ar, owned, dst, Cg.Cg.Out{s, M, 0, True{}, False{}, False{}, False{}}) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>}) -> {False{} == ulb : Bool}:
  match tail:
    case False{}:
      Equal.cong(Maybe<&2, Cg.Cg.Out>, Bool, m => sxpp.po.ul(m), Some{Cg.Cg.Out{s, M, 0, True{}, False{}, False{}, False{}}}, Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}}, h)
    case True{}:
      Equal.cong(Maybe<&2, Cg.Cg.Out>, Bool, m => sxpp.po.ul(m),
        Some{Cg.Cg.Out{Cg.Cg.seq_if(True{}, ar, s, Cg.Cg.ret_val(ar, owned, dst)), M, 0, True{}, False{}, False{}, False{}}}, Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}}, h)

# ValArgsOk pairs the lists one to one
def sxpp.va.len(args: List<&2, Cg.Cg.Arg>, vargs: List<&2, El.Arg>, +ds: List<&2, Bk.Def>,
  +h: {SS.ValArgsOk(ds, args, vargs) == True{} : Bool}) ->
  {List.length(&2, Cg.Cg.Arg, args) == List.length(&2, El.Arg, vargs) : Nat}:
  match args vargs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.bool.ff({List.length(&2, Cg.Cg.Arg, args) == List.length(&2, El.Arg, vargs) : Nat}, h)
    case Con{_, _} Nil{}:
      K.bool.ff({List.length(&2, Cg.Cg.Arg, args) == List.length(&2, El.Arg, vargs) : Nat}, h)
    case Con{Cg.Cg.Arg{+q1, +t}, +r1} Con{El.Arg{+q2, +v}, +r2}:
      +hr = K.bool.and_r(C.Quan.is_eq(q1, q2) && (Bool.not(El.Quan.live(q1)) || El.Eval.vals(ds, v, False{})),
        SS.ValArgsOk(ds, r1, r2), h)
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Cg.Cg.Arg, r1), List.length(&2, El.Arg, r2), sxpp.va.len(r1, r2, ds, hr))

def sxpp.va1.q(q: Bk.Quan, q2: Bk.Quan, +ds: List<&2, Bk.Def>, +v0: Bk.Term,
  +hv: {C.Quan.is_eq(q, q2) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, v0, False{})) && True{} == True{} : Bool},
  +hq: {U32.or(0, Bool.pick(U32, El.Quan.live(q), U32.shln(1, 0n), 0)) == 1 : U32}) ->
  {El.Quan.lives_as(q2, Bk.Quan.Q1{}) && El.Eval.vals(ds, v0, False{}) == True{} : Bool}:
  match q q2:
    case Bk.Quan.Q0{} _:
      K.bool.tf({El.Quan.lives_as(q2, Bk.Quan.Q1{}) && El.Eval.vals(ds, v0, False{}) == True{} : Bool},
        Equal.cong(U32, Bool, u => U32.is_eq(u, 0), U32.or(0, 0), 1, hq))
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      K.bool.and_l(El.Eval.vals(ds, v0, False{}), True{}, hv)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      K.bool.and_l(El.Eval.vals(ds, v0, False{}), True{}, hv)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.bool.ff({El.Quan.lives_as(Bk.Quan.Q0{}, Bk.Quan.Q1{}) && El.Eval.vals(ds, v0, False{}) == True{} : Bool}, hv)
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      K.bool.ff({El.Quan.lives_as(Bk.Quan.Q2{}, Bk.Quan.Q1{}) && El.Eval.vals(ds, v0, False{}) == True{} : Bool}, hv)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.bool.ff({El.Quan.lives_as(Bk.Quan.Q0{}, Bk.Quan.Q1{}) && El.Eval.vals(ds, v0, False{}) == True{} : Bool}, hv)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K.bool.ff({El.Quan.lives_as(Bk.Quan.Q1{}, Bk.Quan.Q1{}) && El.Eval.vals(ds, v0, False{}) == True{} : Bool}, hv)

# the one arg of a unary prim: live as Q1, and a value
def sxpp.va1(args: List<&2, Cg.Cg.Arg>, +ds: List<&2, Bk.Def>, +q2: Bk.Quan, +v0: Bk.Term,
  +hl: {List.length(&2, Cg.Cg.Arg, args) == 1n : Nat},
  +hv: {SS.ValArgsOk(ds, args, [El.Arg{q2, v0}]) == True{} : Bool},
  +hq: {Cg.Cg.args_qmask(args, 0n, 0) == 1 : U32}) ->
  {El.Quan.lives_as(q2, Bk.Quan.Q1{}) && El.Eval.vals(ds, v0, False{}) == True{} : Bool}:
  match args:
    case Nil{}:
      BSG.bsg.z_s(0n, {El.Quan.lives_as(q2, Bk.Quan.Q1{}) && El.Eval.vals(ds, v0, False{}) == True{} : Bool}, hl)
    case Con{_, Con{_, +r}}:
      BSG.bsg.s_z(List.length(&2, Cg.Cg.Arg, r), {El.Quan.lives_as(q2, Bk.Quan.Q1{}) && El.Eval.vals(ds, v0, False{}) == True{} : Bool},
        BSG.bsg.sinj(1n+List.length(&2, Cg.Cg.Arg, r), 0n, hl))
    case Con{Cg.Cg.Arg{+q, +t}, Nil{}}:
      sxpp.va1.q(q, q2, ds, v0, hv, hq)

def sxpp.law_in.c(+ds: List<&2, Bk.Def>, +T: Bk.Term, +T1: Bk.Term, +T2: Bk.Term, +bd: SS.Bound,
  ceq: sxpp.CallEq(ds, T1, T2),
  hst: Or(SS.Steps0B(ds, T, T2, bd), SS.Eval.stuck(ds, T) & SS.Eval.stuck(ds, T2)),
  tb: SS.TermBound(ds, T, bd)) -> sxpp.LawIn(ds, T, T1, bd):
  (es, p1) = ceq
  (hv1, p2) = p1
  (hv2, hz) = p2
  sxpp.law_in(ds, T, T1, T2, bd, es, hv1, hv2, hz, hst, tb)

# =============================================================================
# Section 8: the unary prim branch (sxp.br.p1)
# =============================================================================

# the law at st1, then Cg.finish_val
def sxpp.p1.law2(
  tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +hk: List<&2, Word(8n)>, +T: Bk.Term, +r0: Nat, +dst: Nat, +nr: Nat, +s: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +loop_in: Bool, +st1: Cr.Cir.State, +L2: List<&2, U32>, +v0: Bk.Term,
  +h0l: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) && SS.LoopOk(loop_in, Lg.St.reg(st1, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) && SS.LoopRefOk(loop_in, ctx) == True{} : Bool},
  +hep: {Cg.Cg.emit_prim1(ctx, SS.OwnItems.regs(os), U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), r0, dst) == Some{s} : Maybe<&2, Cr.Cir.Stmt>},
  hp: Pr.PrimOk(Hp.Cx.ds(x), hk, U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255)),
  +hv0: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, r0), 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st1, os), List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  li: sxpp.LawIn(Hp.Cx.ds(x), T, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
  +hmem: {SS.MemOk(x, st1, st1, L2, bd) == True{} : Bool},
  hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st1), ctx),
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) && SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nregs, os) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hdo1: SE.DecSSs(1n+List.length(&2, SS.OwnItem, os), extra),
  hroom: SE.BdRoom(x, Cg.Cg.ctx.arity(ctx), L2, bd), hroom1: SE.BdRoom(x, 1n, L2, bd),
  +mp1: VM.MetaPrimOk(x, meta), +rm1: VM.RefMetaOk(x, meta, Lg.St.cells(st1)), +hic1: {Hp.ImgOK.cg(x, Lg.St.cells(st1)) == True{} : Bool},
  +F2: {SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) == True{} : Bool},
  +hmem1: {SS.MemOk(x, st, st1, L2, bd) == True{} : Bool},
  +E: {SX.sx.Roots(st1, os, p_args, rs_caller) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>},
  +EP: {SS.ParamRts.go(st1, p_args, 0n) == SS.ParamRts.go(st, p_args, 0n) : List<&2, Hp.Rt>},
  kt: S3.sx3.KT(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)),
  +hfa1: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hdst: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hos: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool},
  +hnr_le: {Nat.is_le(nr, nregs) == True{} : Bool},
  +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +har_nr: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +hdst_ne: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) == True{} : Bool},
  +hdst_os: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  hdo: SE.DecSSs(List.length(&2, SS.OwnItem, os), extra),
  hdp: SE.DecSSs(Cg.Cg.ctx.arity(ctx), extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, True{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)):
  (+T0, p1) = li
  (hst0, p2) = p1
  (tb0, tm) = p2
  sxpp.fin(tail, x, meta, extra, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, s, loop_in, st, st1, os, p_args, rs_caller, sp, fs, T0, T, bd, L2,
    F2, hmem1, E, EP, kt, tm, hfa1, hdst, hos, hnr_le, hpar_len, har_nr, hdst_ne, hdst_os, hdo, hdp, mp, rm, hic,
    SE.se.op.emit_prim1(x, meta, extra, nregs, ctx, nr, dst, r0, hk, U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), v0, T0, loop_in, s, st1, L2, os, p_args, rs_caller, sp, fs, bd,
      h0l, hep, hp, hv0, hh, hst0, tb0, hmem, hctx, hpar, hregs, hmk, hdo1, hroom, hroom1, mp1, rm1, hic1))


# the branch, its one arg read off as v0 (quantity q2)
def sxpp.p1.core(
  tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +hk: List<&2, Word(8n)>, +T: Bk.Term, +r0: Nat, +dst: Nat, +nr: Nat, +mr: Nat, +s: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +st1: Cr.Cir.State, +L2: List<&2, U32>, +q2: Bk.Quan, +v0: Bk.Term, +e: Bk.Term,
  +hP: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hdf: {SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +hnr0: {Nat.is_le(nr, r0) == True{} : Bool}, +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +hcg: {SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, r0), 0n, v0}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) == True{} : Bool},
  +hfb: {SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) == True{} : Bool},
  +hm8: {SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hlv: {El.Quan.lives_as(q2, Bk.Quan.Q1{}) && El.Eval.vals(Hp.Cx.ds(x), v0, False{}) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), T, SS.CallTerm(hk, [El.Arg{q2, v0}]), bd), SS.Eval.stuck(Hp.Cx.ds(x), T) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{q2, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), T, bd),
  her: SS.ERoom(L, e, bd), +hn8: N.Le(8n, Nat.mul(4n, Pg.Term.size(e))),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  ka: SX.sx.Kit(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx),
  kq: SX.sx.Kit(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx) & SX.sx.Kit(Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx),
  +hne: {U32.is_ne(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 0) == True{} : Bool},
  +hep: {Cg.Cg.emit_prim1(ctx, SS.OwnItems.regs(os), U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), r0, dst) == Some{s} : Maybe<&2, Cr.Cir.Stmt>}
) -> SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, True{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)):
  (o1, k3) = kk
  (_, a1) = o1
  (_, b1) = a1
  (mk1, c1) = b1
  (o2, k2) = k3
  (_, a2) = o2
  (dc2, b2) = a2
  (_, c2) = b2
  (o3, k1) = k2
  (_, a3) = o3
  (_, b3) = a3
  (_, c3) = b3
  (o4, _) = k1
  (_, a4) = o4
  (_, b4) = a4
  (_, c4) = b4
  (kdo, kdp) = kq
  +hep0 = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +har = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep0)
  +hnrle = SX.sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep0)
  +hown = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep0)
  +hprm = SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep0)
  +hcg0 = SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep0)
  +hloop = SX.sx.ep.loop(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep0)
  +hlref = SX.sx.ep.lref(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep0)
  +hag0 = SX.sx.pp.agree(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +him = SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hvm = SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hpar_len = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n), hprm)
  +epl = K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx), hpar_len)
  +hplen : {Nat.is_le(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx), epl) : {Nat.is_le(_, Cg.Cg.ctx.arity(ctx)) == True{} : Bool}; SE.se.nat_le_refl(Cg.Cg.ctx.arity(ctx)))
  +hdfw = SX.sx.df.ne(Cg.Cg.ctx.arity(ctx), nr, dst, es, os, hdf)
  +hdlt = SX.sx.df.lt(Cg.Cg.ctx.arity(ctx), nr, dst, es, os, hdf)
  +hdos = SX.sx.df.os(Cg.Cg.ctx.arity(ctx), nr, dst, es, os, hdf)
  +hdst = SE.se.nat_lt_via(dst, nr, nregs, hdlt, hnrle)
  +F2 = SE.se.op.frame_below_trans(st, st, st1, nr, nr, Nil{}, SS.Scratch(Cg.Cg.ctx.arity(ctx)), Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, SE.se.nat_le_refl(nr),
    K.bool.and_i(SE.se.subset_below(Nil{}, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), SE.se.subset_below(SS.Scratch(Cg.Cg.ctx.arity(ctx)), nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), {==},
      S3.sx3.sub.cons(SS.Scratch(Cg.Cg.ctx.arity(ctx)), nr, SS.Scratch(Cg.Cg.ctx.arity(ctx)), dst, S3.sx3.sub.refl(SS.Scratch(Cg.Cg.ctx.arity(ctx)), nr))),
    SE.se.frame_below.refl(st, nr, Nil{}), hfb)
  +hmem1 = MM.mr.mem.wk(x, st, st1, L2, bd, 8n, hm8)
  +E = S3.sx3.fr.roots(Cg.Cg.ctx.arity(ctx), nr, dst, st, st1, os, p_args, rs_caller, F2, hdfw, har, hown, hdos, hplen)
  +EP = SE.se.param_rts.frame.go(p_args, 0n, st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, F2,
    SE.se.nat_le_trans(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx), nr, hplen, S3.sx3.ar_le(Cg.Cg.ctx.arity(ctx), nr, har)),
    SE.se.disj_range_of_dst(Cg.Cg.ctx.arity(ctx), dst, List.length(&2, El.Arg, p_args), 0n, hplen, hdfw))
  +hh : {SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, r0), 0n, v0}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(List<&2, Hp.Rt>, SX.sx.Roots(st1, os, p_args, rs_caller), SX.sx.Roots(st, os, p_args, rs_caller), E) : {SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, r0), 0n, v0}, _}, sp, fs, []) == True{} : Bool}; hcg)
  +hlt_loop : {Nat.is_lt(Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool} =
    SE.se.nat_lt_of_succ_le(Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), nr, SE.se.nat_le_trans(1n+Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, SE.se.nat_le_add_l(3n, 1n+Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), har))
  +eloop = SE.se.frame_below.reg(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx)), Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), hfb, hlt_loop, SX.sx.scr.loop(Cg.Cg.ctx.arity(ctx)))
  +hloop1 : {SS.LoopOk(loop_in, Lg.St.reg(st1, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(st1, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), eloop) : {SS.LoopOk(loop_in, _, p_args) == True{} : Bool}; hloop)
  +h0l = K.bool.and_i(U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) && SS.LoopOk(loop_in, Lg.St.reg(st1, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args), SS.LoopRefOk(loop_in, ctx), K.bool.and_i(U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), SS.LoopOk(loop_in, Lg.St.reg(st1, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args), hz, hloop1), hlref)
  +hown_n = SE.se.owned_ok.weaken(Cg.Cg.ctx.arity(ctx), nr, nregs, os, hnrle, hown)
  +hfn = SE.se.nat_le_trans(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, nregs, har, hnrle)
  +hpar = K.bool.and_i(SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) && SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nregs, os), Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs), K.bool.and_i(SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args), SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nregs, os), hprm, hown_n), hfn)
  +hfr0 = SE.se.nat_le_trans(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, r0, har, hnr0)
  +hdr0 = SE.se.nat_lt_via(dst, nr, r0, hdlt, hnr0)
  +hne0 = K.bool.not_f(Nat.is_eq(dst, r0), SE.se.nat_ne_of_lt(dst, r0, hdr0))
  +hregs = K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r0) && Nat.is_lt(r0, nregs), Bool.not(Nat.is_eq(dst, r0)), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r0), Nat.is_lt(r0, nregs), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs), Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r0), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr), Nat.is_le(nr, nregs), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst), Nat.is_lt(dst, nr), hdfw, hdlt), hnrle), hfr0), hr0), hne0)
  +hmem = SE.se.mem_ok_self(x, st, st1, L2, bd, hmem1)
  +hvm1 = SX.sx.vm.frame(x, meta, st, st1, hfa, hvm)
  +hag01 = SE.se.op.img_agree_trans(x, m0, Lg.St.cells(st), Lg.St.cells(st1), hag0,
    K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa))
  +h4 = sxpp.ar4(x, meta, extra, m0, ctx, c4)
  +hla = K.bool.and_l(El.Quan.lives_as(q2, Bk.Quan.Q1{}), El.Eval.vals(Hp.Cx.ds(x), v0, False{}), hlv)
  +hv0 = K.bool.and_r(El.Quan.lives_as(q2, Bk.Quan.Q1{}), El.Eval.vals(Hp.Cx.ds(x), v0, False{}), hlv)
  +hDA : {sxpp.DA([El.Arg{q2, v0}], [Bk.Quan.Q1{}]) == True{} : Bool} = K.bool.and_i(El.Quan.lives_as(q2, Bk.Quan.Q1{}), True{}, hla, {==})
  +hAV : {sxpp.AllV([El.Arg{q2, v0}], Hp.Cx.ds(x)) == True{} : Bool} = K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), v0, False{}), True{}, hv0, {==})
  sxpp.prim.s1(U32.to_nat(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255)), Hp.Cx.ds(x), hk, SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, True{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)), sxpp.pm(x, meta, extra, m0, ctx, hk, c3, hne),
    r0, dst, Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)), Mc.M.do([Mc.M.dec(r0), Cg.Cg.bail(ctx, SS.OwnItems.regs(os))]), s, hep,
    +b => +hb => +hs =>
      XR.xr.eroom.dup(L, e, bd, her, SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, True{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)), ea => eb =>
        sxpp.p1.law2(tail, x, meta, extra, nregs, ctx, hk, T, r0, dst, nr, s, st, os, p_args, rs_caller, sp, fs, bd, loop_in, st1, L2, v0,
          h0l, hep, sxpp.pm(x, meta, extra, m0, ctx, hk, c2, hne), hv0, hh,
          sxpp.law_in.c(Hp.Cx.ds(x), T, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), SS.CallTerm(hk, [El.Arg{q2, v0}]), bd,
            sxpp.call_eq.db(Hp.Cx.ds(x), hk, b, 1n, 1, [El.Arg{q2, v0}], [Bk.Quan.Q1{}], hb, hs, {==}, hDA, hAV), hst, tb),
          hmem, SE.se.op.ctx_ok_frame(x, meta, extra, m0, Lg.St.cells(st1), ctx, him, hag01, c1), hpar, hregs,
          mk1, (dc2, SX.sx.kit.decs(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx, ka)),
          sxpp.room.wk(x, Cg.Cg.ctx.arity(ctx), 8n, L2, bd, sxpp.le48(Cg.Cg.ctx.arity(ctx), h4), XR.xr.bd_room.mem(x, st, st1, L, L2, e, bd, 8n, ea, hn8, hm8)),
          sxpp.room.wk(x, 1n, 8n, L2, bd, N.toLe(1n, 8n, {==}), XR.xr.bd_room.mem(x, st, st1, L, L2, e, bd, 8n, eb, hn8, hm8)),
          SX.sx.vm.mp(x, meta, st1, hvm1), SX.sx.vm.rm(x, meta, st1, hvm1), SX.sx.vm.ic(x, meta, st1, hvm1),
          F2, hmem1, E, EP, +st2 => hk2 => SE.se.kept.trans(x, meta, nregs, st, st1, st2, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, hcg0, hkept, hk2),
          hfa, hdst, hown, hnrle, hpar_len, har, hdfw, hdos,
          SX.sx.kit.decs(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx, kdo), SX.sx.kit.decs(Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx, kdp),
          SX.sx.vm.mp(x, meta, st, hvm), SX.sx.vm.rm(x, meta, st, hvm), SX.sx.vm.ic(x, meta, st, hvm))))


# the arg lists of the branch have one item each
def sxpp.p1.sh(
  tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +hk: List<&2, Word(8n)>, +T: Bk.Term, +r0: Nat, +dst: Nat, +nr: Nat, +mr: Nat, +s: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +st1: Cr.Cir.State, +L2: List<&2, U32>, +args: List<&2, Cg.Cg.Arg>, +rr: List<&2, Nat>, vargs: List<&2, El.Arg>, +e: Bk.Term,
  +hlv1: {List.length(&2, El.Arg, vargs) == 1n : Nat},
  +hP: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hdf: {SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +hnr0: {Nat.is_le(nr, r0) == True{} : Bool}, +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +hb: {Nat.is_eq(List.length(&2, Nat, Con{r0, rr}), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, rr}, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},


  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  +hl1: {List.length(&2, Cg.Cg.Arg, args) == 1n : Nat},
  +hq: {Cg.Cg.args_qmask(args, 0n, 0) == 1 : U32},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), T, SS.CallTerm(hk, vargs), bd), SS.Eval.stuck(Hp.Cx.ds(x), T) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  tb: SS.TermBound(Hp.Cx.ds(x), T, bd),
  her: SS.ERoom(L, e, bd), +hn8: N.Le(8n, Nat.mul(4n, Pg.Term.size(e))),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  kp: SX.sx.Kit(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx) & SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), x, meta, extra, m0, ctx),
  +hne: {U32.is_ne(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 0) == True{} : Bool},
  +hep: {Cg.Cg.emit_prim1(ctx, SS.OwnItems.regs(os), U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), r0, dst) == Some{s} : Maybe<&2, Cr.Cir.Stmt>}
) -> SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, True{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)):
  match rr vargs:
    case _ Nil{}:
      BSG.bsg.z_s(0n, SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, True{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)), hlv1)
    case _ Con{_, Con{_, +r}}:
      BSG.bsg.s_z(List.length(&2, El.Arg, r), SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, True{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)), BSG.bsg.sinj(1n+List.length(&2, El.Arg, r), 0n, hlv1))
    case Con{+ra, +r1} Con{+a, Nil{}}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, True{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)), K.bool.and_l(Nat.is_eq(List.length(&2, Nat, Con{r0, Con{ra, r1}}), List.length(&2, El.Arg, [a])), SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Con{ra, r1}}, [a]), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), K.bool.and_l(Nat.is_eq(List.length(&2, Nat, Con{r0, Con{ra, r1}}), List.length(&2, El.Arg, [a])) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Con{ra, r1}}, [a]), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), K.bool.and_l(Nat.is_eq(List.length(&2, Nat, Con{r0, Con{ra, r1}}), List.length(&2, El.Arg, [a])) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Con{ra, r1}}, [a]), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)), hb))))
    case Nil{} Con{El.Arg{+q2, +v0}, Nil{}}:
      (ka, kb) = kp
      sxpp.p1.core(tail, x, meta, extra, nregs, m0, ctx, hk, T, r0, dst, nr, mr, s, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
        st1, L2, q2, v0, e, hP, hdf, hnr0, hr0, hfa, hz,
        K.bool.and_r(Nat.is_eq(List.length(&2, Nat, Con{r0, Nil{}}), List.length(&2, El.Arg, [El.Arg{q2, v0}])), SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Nil{}}, [El.Arg{q2, v0}]), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), K.bool.and_l(Nat.is_eq(List.length(&2, Nat, Con{r0, Nil{}}), List.length(&2, El.Arg, [El.Arg{q2, v0}])) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Nil{}}, [El.Arg{q2, v0}]), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), K.bool.and_l(Nat.is_eq(List.length(&2, Nat, Con{r0, Nil{}}), List.length(&2, El.Arg, [El.Arg{q2, v0}])) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Nil{}}, [El.Arg{q2, v0}]), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)), hb))),
        K.bool.and_r(Nat.is_eq(List.length(&2, Nat, Con{r0, Nil{}}), List.length(&2, El.Arg, [El.Arg{q2, v0}])) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Nil{}}, [El.Arg{q2, v0}]), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), K.bool.and_l(Nat.is_eq(List.length(&2, Nat, Con{r0, Nil{}}), List.length(&2, El.Arg, [El.Arg{q2, v0}])) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Nil{}}, [El.Arg{q2, v0}]), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)), hb)),
        K.bool.and_r(Nat.is_eq(List.length(&2, Nat, Con{r0, Nil{}}), List.length(&2, El.Arg, [El.Arg{q2, v0}])) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Nil{}}, [El.Arg{q2, v0}]), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)), hb),
        hkept, sxpp.va1(args, Hp.Cx.ds(x), q2, v0, hl1, hv, hq), hst, tb, her, hn8, kk, ka,
        SX.sx.kit.split(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx, kb), hne, hep)

# finish_val's out, read back into the branch's goal
def sxpp.p1.t2(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +r0: Nat, +rr: List<&2, Nat>, +dst: Nat, +nr: Nat, +nr2: Nat, +mra: Nat, +cfa: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hP: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hdf: {SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +hnr0: {Nat.is_le(nr, r0) == True{} : Bool}, +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +L2: List<&2, U32>, +vargs: List<&2, El.Arg>,
  +hlv1: {List.length(&2, El.Arg, vargs) == 1n : Nat},
  +hb: {Nat.is_eq(List.length(&2, Nat, Con{r0, rr}), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, rr}, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  +hl1: {List.length(&2, Cg.Cg.Arg, args) == 1n : Nat},
  +hq: {Cg.Cg.args_qmask(args, 0n, 0) == 1 : U32},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), SS.CallTerm(hk, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  kp: SX.sx.Kit(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx) & SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), x, meta, extra, m0, ctx),
  +hne: {U32.is_ne(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 0) == True{} : Bool},
  +s: Cr.Cir.Stmt,
  +hep: {Cg.Cg.emit_prim1(ctx, SS.OwnItems.regs(os), U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), r0, dst) == Some{s} : Maybe<&2, Cr.Cir.Stmt>},
  +hfv: {Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst, Cg.Cg.Out{s, Cg.Cg.nat_max(nr2, 1n+dst), 0, True{}, False{}, False{}, False{}}) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>}
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  +E1 = sxpp.fv.s(tail, Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst, s, Cg.Cg.nat_max(nr2, 1n+dst), sb, mrb, dpb, cfb, ueb, ulb, hntb, hfv)
  +Ecf = sxpp.fv.cf(tail, Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst, s, Cg.Cg.nat_max(nr2, 1n+dst), sb, mrb, dpb, cfb, ueb, ulb, hntb, hfv)
  +Eul = sxpp.fv.ul(tail, Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst, s, Cg.Cg.nat_max(nr2, 1n+dst), sb, mrb, dpb, cfb, ueb, ulb, hntb, hfv)
  +Eor : {True{} == Bool.or(cfa, cfb) : Bool} =
    (%Ecf : {True{} == Bool.or(cfa, _) : Bool}; Equal.sym(Bool, Bool.or(cfa, True{}), True{}, K.bool.or_r(cfa, True{}, {==})))
  (%E1 : SS.Exec(x, bd, R.Funcs(extra), _, st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2));
    (%Eul : SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, _,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2));
      (%Eor : SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, _, False{},
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2));
        sxpp.p1.sh(tail, x, meta, extra, nregs, m0, ctx, hk, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), r0, dst, nr, Cg.Cg.nat_max(mra, mrb), s, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
          st1, L2, args, rr, vargs, Bk.Term.App{aq, af, ax}, hlv1, hP, hdf, hnr0, hr0, hfa, hz, hb, hkept, hv, hl1, hq, hst, tb, her, sxpp.le8(aq, af, ax), kk, kp, hne, hep))))


def sxpp.br.p1(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +r0: Nat, +rr: List<&2, Nat>, +dst: Nat, +nr: Nat, +nr2: Nat, +mra: Nat, +cfa: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hrr: {SS.RegsInRange(Con{r0, rr}, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +L2: List<&2, U32>, +vargs: List<&2, El.Arg>,
  +hb: {Nat.is_eq(List.length(&2, Nat, Con{r0, rr}), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, rr}, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), SS.CallTerm(hk, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  kd: SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))), x, meta, extra, m0, ctx),
  +p2: Bool,
  +hp1: {U32.is_ne(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 0) && U32.is_le(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 11) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 1) == True{} : Bool},
  +hmo: {Cg.Cg.ref_call.prim(True{}, p2, Con{r0, rr}, tail, ctx, SS.OwnItems.regs(os), hk, U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), List.length(&2, Cg.Cg.Arg, args), Cg.Cg.args_qmask(args, 0n, 0), args, dst, nr2) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>}
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  +hP = K.bool.and_l(SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os), hpre)
  +hdf = K.bool.and_r(SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os), hpre)
  +RR = SS.RegsInRange(Con{r0, rr}, nr, nr2) && Nat.is_le(nr, nr2)
  +hrin = K.bool.and_l(SS.RegsInRange(Con{r0, rr}, nr, nr2), Nat.is_le(nr, nr2), K.bool.and_l(RR, Nat.is_le(nr2, mra), hrr))
  +h2m = K.bool.and_r(RR, Nat.is_le(nr2, mra), hrr)
  +hr2 = K.bool.and_l(Nat.is_le(nr, r0) && Nat.is_lt(r0, nr2), SS.RegsInRange(rr, nr, nr2), hrin)
  +hnr0 = K.bool.and_l(Nat.is_le(nr, r0), Nat.is_lt(r0, nr2), hr2)
  +hr02 = K.bool.and_r(Nat.is_le(nr, r0), Nat.is_lt(r0, nr2), hr2)
  +hmr = SX.sx.pp.mr(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hr0 = SE.se.nat_lt_via(r0, nr2, nregs, hr02, SE.se.nat_le_trans(nr2, mra, nregs, h2m, SE.se.nat_max_le_l(mra, mrb, nregs, hmr)))
  +h3 = K.bool.and_l(U32.is_ne(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 0) && U32.is_le(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 11) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n), U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 1), hp1)
  +h2 = K.bool.and_l(U32.is_ne(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 0) && U32.is_le(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 11), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n), h3)
  +hne = K.bool.and_l(U32.is_ne(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 0), U32.is_le(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 11), h2)
  +hl1 = TG.tg5.nat_eq_ok(List.length(&2, Cg.Cg.Arg, args), 1n, K.bool.and_r(U32.is_ne(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 0) && U32.is_le(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 11), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n), h3))
  +hq = SE.se.u32_eq_ok(Cg.Cg.args_qmask(args, 0n, 0), 1, K.bool.and_r(U32.is_ne(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 0) && U32.is_le(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 11) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n), U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 1), hp1))
  +hlv1 = Equal.trans(Nat, List.length(&2, El.Arg, vargs), List.length(&2, Cg.Cg.Arg, args), 1n, Equal.sym(Nat, List.length(&2, Cg.Cg.Arg, args), List.length(&2, El.Arg, vargs), sxpp.va.len(args, vargs, Hp.Cx.ds(x), hv)), hl1)
  sxpp.bind(Cg.Cg.emit_prim1(ctx, SS.OwnItems.regs(os), U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), r0, dst),
    sv => Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst, Cg.Cg.Out{sv, Cg.Cg.nat_max(nr2, 1n+dst), 0, True{}, False{}, False{}, False{}}),
    Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}, hmo, SS.Exec(x, bd, R.Funcs(extra), sb, st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)),
    +s => +hep => +hfv =>
      sxpp.p1.t2(x, meta, extra, nregs, m0, ctx, tail, aq, af, ax, hk, args, r0, rr, dst, nr, nr2, mra, cfa,
        sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
        hP, hdf, hnr0, hr0, st1, hfa, hz, L2, vargs, hlv1, hb, hkept, hv, hl1, hq, hst, tb, her, kk,
        SX.sx.kit.split(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), x, meta, extra, m0, ctx, kd), hne, s, hep, hfv))

# =============================================================================
# Section 9: the binary prim branch (sxp.br.p2)
# =============================================================================

# a qmask of 3 over two args: both live
def sxpp.va2.q(qa: Bk.Quan, qb: Bk.Quan, +hq: {U32.or(U32.or(0, Bool.pick(U32, El.Quan.live(qa), U32.shln(1, 0n), 0)), Bool.pick(U32, El.Quan.live(qb), U32.shln(1, 1n), 0)) == 3 : U32}) -> {El.Quan.live(qa) && El.Quan.live(qb) == True{} : Bool}:
  match qa qb:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      K.bool.tf({El.Quan.live(Bk.Quan.Q0{}) && El.Quan.live(Bk.Quan.Q0{}) == True{} : Bool}, Equal.cong(U32, Bool, u => U32.is_eq(u, 0), U32.or(U32.or(0, Bool.pick(U32, El.Quan.live(Bk.Quan.Q0{}), U32.shln(1, 0n), 0)), Bool.pick(U32, El.Quan.live(Bk.Quan.Q0{}), U32.shln(1, 1n), 0)), 3, hq))
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.bool.tf({El.Quan.live(Bk.Quan.Q0{}) && El.Quan.live(Bk.Quan.Q1{}) == True{} : Bool}, Equal.cong(U32, Bool, u => U32.is_eq(u, 2), U32.or(U32.or(0, Bool.pick(U32, El.Quan.live(Bk.Quan.Q0{}), U32.shln(1, 0n), 0)), Bool.pick(U32, El.Quan.live(Bk.Quan.Q1{}), U32.shln(1, 1n), 0)), 3, hq))
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.bool.tf({El.Quan.live(Bk.Quan.Q0{}) && El.Quan.live(Bk.Quan.Q2{}) == True{} : Bool}, Equal.cong(U32, Bool, u => U32.is_eq(u, 2), U32.or(U32.or(0, Bool.pick(U32, El.Quan.live(Bk.Quan.Q0{}), U32.shln(1, 0n), 0)), Bool.pick(U32, El.Quan.live(Bk.Quan.Q2{}), U32.shln(1, 1n), 0)), 3, hq))
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.bool.tf({El.Quan.live(Bk.Quan.Q1{}) && El.Quan.live(Bk.Quan.Q0{}) == True{} : Bool}, Equal.cong(U32, Bool, u => U32.is_eq(u, 1), U32.or(U32.or(0, Bool.pick(U32, El.Quan.live(Bk.Quan.Q1{}), U32.shln(1, 0n), 0)), Bool.pick(U32, El.Quan.live(Bk.Quan.Q0{}), U32.shln(1, 1n), 0)), 3, hq))
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.bool.tf({El.Quan.live(Bk.Quan.Q2{}) && El.Quan.live(Bk.Quan.Q0{}) == True{} : Bool}, Equal.cong(U32, Bool, u => U32.is_eq(u, 1), U32.or(U32.or(0, Bool.pick(U32, El.Quan.live(Bk.Quan.Q2{}), U32.shln(1, 0n), 0)), Bool.pick(U32, El.Quan.live(Bk.Quan.Q0{}), U32.shln(1, 1n), 0)), 3, hq))
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

# a live arg that ValArgsOk pairs with q2: q2 lives as Q1, and v is a value
def sxpp.qv(q: Bk.Quan, q2: Bk.Quan, +ds: List<&2, Bk.Def>, +v: Bk.Term,
  +hv: {C.Quan.is_eq(q, q2) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, v, False{})) == True{} : Bool},
  +hl: {El.Quan.live(q) == True{} : Bool}) ->
  {El.Quan.lives_as(q2, Bk.Quan.Q1{}) && El.Eval.vals(ds, v, False{}) == True{} : Bool}:
  match q q2:
    case Bk.Quan.Q0{} _:
      K.bool.ff({El.Quan.lives_as(q2, Bk.Quan.Q1{}) && El.Eval.vals(ds, v, False{}) == True{} : Bool}, hl)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      hv
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      hv
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.bool.ff({El.Quan.lives_as(Bk.Quan.Q0{}, Bk.Quan.Q1{}) && El.Eval.vals(ds, v, False{}) == True{} : Bool}, hv)
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      K.bool.ff({El.Quan.lives_as(Bk.Quan.Q2{}, Bk.Quan.Q1{}) && El.Eval.vals(ds, v, False{}) == True{} : Bool}, hv)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.bool.ff({El.Quan.lives_as(Bk.Quan.Q0{}, Bk.Quan.Q1{}) && El.Eval.vals(ds, v, False{}) == True{} : Bool}, hv)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K.bool.ff({El.Quan.lives_as(Bk.Quan.Q1{}, Bk.Quan.Q1{}) && El.Eval.vals(ds, v, False{}) == True{} : Bool}, hv)

# the two args of a binary prim: each lives as Q1, and is a value
def sxpp.va2(args: List<&2, Cg.Cg.Arg>, +ds: List<&2, Bk.Def>, +qa2: Bk.Quan, +v0: Bk.Term, +qb2: Bk.Quan, +v1: Bk.Term,
  +hl: {List.length(&2, Cg.Cg.Arg, args) == 2n : Nat},
  +hv: {SS.ValArgsOk(ds, args, [El.Arg{qa2, v0}, El.Arg{qb2, v1}]) == True{} : Bool},
  +hq: {Cg.Cg.args_qmask(args, 0n, 0) == 3 : U32}) ->
  {(El.Quan.lives_as(qa2, Bk.Quan.Q1{}) && El.Eval.vals(ds, v0, False{})) && (El.Quan.lives_as(qb2, Bk.Quan.Q1{}) && El.Eval.vals(ds, v1, False{})) == True{} : Bool}:
  match args:
    case Nil{}:
      BSG.bsg.z_s(1n, {(El.Quan.lives_as(qa2, Bk.Quan.Q1{}) && El.Eval.vals(ds, v0, False{})) && (El.Quan.lives_as(qb2, Bk.Quan.Q1{}) && El.Eval.vals(ds, v1, False{})) == True{} : Bool}, hl)
    case Con{_, Nil{}}:
      BSG.bsg.z_s(0n, {(El.Quan.lives_as(qa2, Bk.Quan.Q1{}) && El.Eval.vals(ds, v0, False{})) && (El.Quan.lives_as(qb2, Bk.Quan.Q1{}) && El.Eval.vals(ds, v1, False{})) == True{} : Bool}, BSG.bsg.sinj(0n, 1n, hl))
    case Con{_, Con{_, Con{_, +r}}}:
      BSG.bsg.s_z(List.length(&2, Cg.Cg.Arg, r), {(El.Quan.lives_as(qa2, Bk.Quan.Q1{}) && El.Eval.vals(ds, v0, False{})) && (El.Quan.lives_as(qb2, Bk.Quan.Q1{}) && El.Eval.vals(ds, v1, False{})) == True{} : Bool},
        BSG.bsg.sinj(1n+List.length(&2, Cg.Cg.Arg, r), 0n, BSG.bsg.sinj(2n+List.length(&2, Cg.Cg.Arg, r), 1n, hl)))
    case Con{Cg.Cg.Arg{+qa, _}, Con{Cg.Cg.Arg{+qb, _}, Nil{}}}:
      +KA = C.Quan.is_eq(qa, qa2) && (Bool.not(El.Quan.live(qa)) || El.Eval.vals(ds, v0, False{}))
      +KB = C.Quan.is_eq(qb, qb2) && (Bool.not(El.Quan.live(qb)) || El.Eval.vals(ds, v1, False{}))
      +hlv = sxpp.va2.q(qa, qb, hq)
      +hka = K.bool.and_l(KA, KB && True{}, hv)
      +hkb = K.bool.and_l(KB, True{}, K.bool.and_r(KA, KB && True{}, hv))
      K.bool.and_i(El.Quan.lives_as(qa2, Bk.Quan.Q1{}) && El.Eval.vals(ds, v0, False{}), El.Quan.lives_as(qb2, Bk.Quan.Q1{}) && El.Eval.vals(ds, v1, False{}),
        sxpp.qv(qa, qa2, ds, v0, hka, K.bool.and_l(El.Quan.live(qa), El.Quan.live(qb), hlv)),
        sxpp.qv(qb, qb2, ds, v1, hkb, K.bool.and_r(El.Quan.live(qa), El.Quan.live(qb), hlv)))


# the law at st1, then Cg.finish_val
def sxpp.p2.law2(
  tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +hk: List<&2, Word(8n)>, +T: Bk.Term, +r0: Nat, +r1: Nat, +dst: Nat, +nr: Nat, +s: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +loop_in: Bool, +st1: Cr.Cir.State, +L2: List<&2, U32>, +v0: Bk.Term, +v1: Bk.Term,
  +h0l: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) && SS.LoopOk(loop_in, Lg.St.reg(st1, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) && SS.LoopRefOk(loop_in, ctx) == True{} : Bool},
  +hep: {Cg.Cg.emit_prim2(ctx, SS.OwnItems.regs(os), U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), r0, r1, dst) == Some{s} : Maybe<&2, Cr.Cir.Stmt>},
  hp: Pr.PrimOk(Hp.Cx.ds(x), hk, U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255)),
  +hv01: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st1, r1), 0n, v1}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st1, os), List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller))}}, sp, fs, []) == True{} : Bool},
  li: sxpp.LawIn(Hp.Cx.ds(x), T, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
  +hmem: {SS.MemOk(x, st1, st1, L2, bd) == True{} : Bool},
  hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st1), ctx),
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) && SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nregs, os) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hdo2: SE.DecSSs(2n+List.length(&2, SS.OwnItem, os), extra),
  hroom: SE.BdRoom(x, Cg.Cg.ctx.arity(ctx), L2, bd), hroom1: SE.BdRoom(x, 1n, L2, bd),
  +mp1: VM.MetaPrimOk(x, meta), +rm1: VM.RefMetaOk(x, meta, Lg.St.cells(st1)), +hic1: {Hp.ImgOK.cg(x, Lg.St.cells(st1)) == True{} : Bool},
  +F2: {SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) == True{} : Bool},
  +hmem1: {SS.MemOk(x, st, st1, L2, bd) == True{} : Bool},
  +E: {SX.sx.Roots(st1, os, p_args, rs_caller) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>},
  +EP: {SS.ParamRts.go(st1, p_args, 0n) == SS.ParamRts.go(st, p_args, 0n) : List<&2, Hp.Rt>},
  kt: S3.sx3.KT(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)),
  +hfa1: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hdst: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hos: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool},
  +hnr_le: {Nat.is_le(nr, nregs) == True{} : Bool},
  +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +har_nr: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +hdst_ne: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) == True{} : Bool},
  +hdst_os: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  hdo: SE.DecSSs(List.length(&2, SS.OwnItem, os), extra),
  hdp: SE.DecSSs(Cg.Cg.ctx.arity(ctx), extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, True{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)):
  (+T0, p1) = li
  (hst0, p2) = p1
  (tb0, tm) = p2
  sxpp.fin(tail, x, meta, extra, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, s, loop_in, st, st1, os, p_args, rs_caller, sp, fs, T0, T, bd, L2,
    F2, hmem1, E, EP, kt, tm, hfa1, hdst, hos, hnr_le, hpar_len, har_nr, hdst_ne, hdst_os, hdo, hdp, mp, rm, hic,
    SE.se.op.emit_prim2(x, meta, extra, nregs, ctx, nr, dst, r0, r1, hk, U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), v0, v1, T0, loop_in, s, st1, L2, os, p_args, rs_caller, sp, fs, bd,
      h0l, hep, hp, hv01, hh, hst0, tb0, hmem, hctx, hpar, hregs, hmk, hdo2, hroom, hroom1, mp1, rm1, hic1))

# the branch, its two args read off as v0, v1
def sxpp.p2.core(
  tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +hk: List<&2, Word(8n)>, +T: Bk.Term, +r0: Nat, +dst: Nat, +nr: Nat, +mr: Nat, +s: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +st1: Cr.Cir.State, +L2: List<&2, U32>, +r1: Nat, +qa2: Bk.Quan, +v0: Bk.Term, +qb2: Bk.Quan, +v1: Bk.Term, +e: Bk.Term,
  +hP: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hdf: {SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +hnr0: {Nat.is_le(nr, r0) == True{} : Bool}, +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +hnr1: {Nat.is_le(nr, r1) == True{} : Bool}, +hr1: {Nat.is_lt(r1, nregs) == True{} : Bool},
  +hcg: {SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st1, r1), 0n, v1}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) == True{} : Bool},
  +hfb: {SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) == True{} : Bool},
  +hm8: {SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hlv: {(El.Quan.lives_as(qa2, Bk.Quan.Q1{}) && El.Eval.vals(Hp.Cx.ds(x), v0, False{})) && (El.Quan.lives_as(qb2, Bk.Quan.Q1{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{})) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), T, SS.CallTerm(hk, [El.Arg{qa2, v0}, El.Arg{qb2, v1}]), bd), SS.Eval.stuck(Hp.Cx.ds(x), T) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{qa2, v0}, El.Arg{qb2, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), T, bd),
  her: SS.ERoom(L, e, bd), +hn8: N.Le(8n, Nat.mul(4n, Pg.Term.size(e))),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  ka: SX.sx.Kit(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx),
  kq: SX.sx.Kit(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx) & SX.sx.Kit(Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx),
  +hge: {U32.is_ge(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 12) == True{} : Bool},
  +hep: {Cg.Cg.emit_prim2(ctx, SS.OwnItems.regs(os), U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), r0, r1, dst) == Some{s} : Maybe<&2, Cr.Cir.Stmt>}
) -> SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, True{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)):
  (o1, k3) = kk
  (_, a1) = o1
  (_, b1) = a1
  (mk1, c1) = b1
  (o2, k2) = k3
  (_, a2) = o2
  (dc2, b2) = a2
  (_, c2) = b2
  (o3, k1) = k2
  (_, a3) = o3
  (dc3, b3) = a3
  (_, c3) = b3
  (o4, _) = k1
  (_, a4) = o4
  (_, b4) = a4
  (_, c4) = b4
  (kdo, kdp) = kq
  +hep0 = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +har = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep0)
  +hnrle = SX.sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep0)
  +hown = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep0)
  +hprm = SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep0)
  +hcg0 = SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep0)
  +hloop = SX.sx.ep.loop(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep0)
  +hlref = SX.sx.ep.lref(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep0)
  +hag0 = SX.sx.pp.agree(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +him = SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hvm = SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hpar_len = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n), hprm)
  +epl = K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx), hpar_len)
  +hplen : {Nat.is_le(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx), epl) : {Nat.is_le(_, Cg.Cg.ctx.arity(ctx)) == True{} : Bool}; SE.se.nat_le_refl(Cg.Cg.ctx.arity(ctx)))
  +hdfw = SX.sx.df.ne(Cg.Cg.ctx.arity(ctx), nr, dst, es, os, hdf)
  +hdlt = SX.sx.df.lt(Cg.Cg.ctx.arity(ctx), nr, dst, es, os, hdf)
  +hdos = SX.sx.df.os(Cg.Cg.ctx.arity(ctx), nr, dst, es, os, hdf)
  +hdst = SE.se.nat_lt_via(dst, nr, nregs, hdlt, hnrle)
  +F2 = SE.se.op.frame_below_trans(st, st, st1, nr, nr, Nil{}, SS.Scratch(Cg.Cg.ctx.arity(ctx)), Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, SE.se.nat_le_refl(nr),
    K.bool.and_i(SE.se.subset_below(Nil{}, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), SE.se.subset_below(SS.Scratch(Cg.Cg.ctx.arity(ctx)), nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), {==},
      S3.sx3.sub.cons(SS.Scratch(Cg.Cg.ctx.arity(ctx)), nr, SS.Scratch(Cg.Cg.ctx.arity(ctx)), dst, S3.sx3.sub.refl(SS.Scratch(Cg.Cg.ctx.arity(ctx)), nr))),
    SE.se.frame_below.refl(st, nr, Nil{}), hfb)
  +hmem1 = MM.mr.mem.wk(x, st, st1, L2, bd, 8n, hm8)
  +E = S3.sx3.fr.roots(Cg.Cg.ctx.arity(ctx), nr, dst, st, st1, os, p_args, rs_caller, F2, hdfw, har, hown, hdos, hplen)
  +EP = SE.se.param_rts.frame.go(p_args, 0n, st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, F2,
    SE.se.nat_le_trans(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx), nr, hplen, S3.sx3.ar_le(Cg.Cg.ctx.arity(ctx), nr, har)),
    SE.se.disj_range_of_dst(Cg.Cg.ctx.arity(ctx), dst, List.length(&2, El.Arg, p_args), 0n, hplen, hdfw))
  +hh : {SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st1, r1), 0n, v1}, SX.sx.Roots(st1, os, p_args, rs_caller)}}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(List<&2, Hp.Rt>, SX.sx.Roots(st1, os, p_args, rs_caller), SX.sx.Roots(st, os, p_args, rs_caller), E) : {SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st1, r1), 0n, v1}, _}}, sp, fs, []) == True{} : Bool}; hcg)
  +hlt_loop : {Nat.is_lt(Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool} =
    SE.se.nat_lt_of_succ_le(Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), nr, SE.se.nat_le_trans(1n+Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, SE.se.nat_le_add_l(3n, 1n+Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), har))
  +eloop = SE.se.frame_below.reg(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx)), Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), hfb, hlt_loop, SX.sx.scr.loop(Cg.Cg.ctx.arity(ctx)))
  +hloop1 : {SS.LoopOk(loop_in, Lg.St.reg(st1, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(st1, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), eloop) : {SS.LoopOk(loop_in, _, p_args) == True{} : Bool}; hloop)
  +h0l = K.bool.and_i(U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) && SS.LoopOk(loop_in, Lg.St.reg(st1, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args), SS.LoopRefOk(loop_in, ctx), K.bool.and_i(U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), SS.LoopOk(loop_in, Lg.St.reg(st1, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args), hz, hloop1), hlref)
  +hown_n = SE.se.owned_ok.weaken(Cg.Cg.ctx.arity(ctx), nr, nregs, os, hnrle, hown)
  +hfn = SE.se.nat_le_trans(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, nregs, har, hnrle)
  +hpar = K.bool.and_i(SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) && SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nregs, os), Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs), K.bool.and_i(SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args), SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nregs, os), hprm, hown_n), hfn)
  +hfr0 = SE.se.nat_le_trans(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, r0, har, hnr0)
  +hdr0 = SE.se.nat_lt_via(dst, nr, r0, hdlt, hnr0)
  +hne0 = K.bool.not_f(Nat.is_eq(dst, r0), SE.se.nat_ne_of_lt(dst, r0, hdr0))
  +hfr1 = SE.se.nat_le_trans(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, r1, har, hnr1)
  +hdr1 = SE.se.nat_lt_via(dst, nr, r1, hdlt, hnr1)
  +hne1 = K.bool.not_f(Nat.is_eq(dst, r1), SE.se.nat_ne_of_lt(dst, r1, hdr1))
  +hregs = K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r1) && Nat.is_lt(r1, nregs), Bool.not(Nat.is_eq(dst, r1)), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r1), Nat.is_lt(r1, nregs), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)), Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r1), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r0) && Nat.is_lt(r0, nregs), Bool.not(Nat.is_eq(dst, r0)), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r0), Nat.is_lt(r0, nregs), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs), Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r0), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr), Nat.is_le(nr, nregs), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst), Nat.is_lt(dst, nr), hdfw, hdlt), hnrle), hfr0), hr0), hne0), hfr1), hr1), hne1)
  +hmem = SE.se.mem_ok_self(x, st, st1, L2, bd, hmem1)
  +hvm1 = SX.sx.vm.frame(x, meta, st, st1, hfa, hvm)
  +hag01 = SE.se.op.img_agree_trans(x, m0, Lg.St.cells(st), Lg.St.cells(st1), hag0,
    K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa))
  +h4 = sxpp.ar4(x, meta, extra, m0, ctx, c4)
  +hA = K.bool.and_l(El.Quan.lives_as(qa2, Bk.Quan.Q1{}) && El.Eval.vals(Hp.Cx.ds(x), v0, False{}), El.Quan.lives_as(qb2, Bk.Quan.Q1{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}), hlv)
  +hB = K.bool.and_r(El.Quan.lives_as(qa2, Bk.Quan.Q1{}) && El.Eval.vals(Hp.Cx.ds(x), v0, False{}), El.Quan.lives_as(qb2, Bk.Quan.Q1{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}), hlv)
  +hlaA = K.bool.and_l(El.Quan.lives_as(qa2, Bk.Quan.Q1{}), El.Eval.vals(Hp.Cx.ds(x), v0, False{}), hA)
  +hv0 = K.bool.and_r(El.Quan.lives_as(qa2, Bk.Quan.Q1{}), El.Eval.vals(Hp.Cx.ds(x), v0, False{}), hA)
  +hlaB = K.bool.and_l(El.Quan.lives_as(qb2, Bk.Quan.Q1{}), El.Eval.vals(Hp.Cx.ds(x), v1, False{}), hB)
  +hv1 = K.bool.and_r(El.Quan.lives_as(qb2, Bk.Quan.Q1{}), El.Eval.vals(Hp.Cx.ds(x), v1, False{}), hB)
  +hDA : {sxpp.DA([El.Arg{qa2, v0}, El.Arg{qb2, v1}], [Bk.Quan.Q1{}, Bk.Quan.Q1{}]) == True{} : Bool} =
    K.bool.and_i(El.Quan.lives_as(qa2, Bk.Quan.Q1{}), El.Quan.lives_as(qb2, Bk.Quan.Q1{}) && True{}, hlaA,
      K.bool.and_i(El.Quan.lives_as(qb2, Bk.Quan.Q1{}), True{}, hlaB, {==}))
  +hAV : {sxpp.AllV([El.Arg{qa2, v0}, El.Arg{qb2, v1}], Hp.Cx.ds(x)) == True{} : Bool} =
    K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), v0, False{}), El.Eval.vals(Hp.Cx.ds(x), v1, False{}) && True{}, hv0,
      K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), v1, False{}), True{}, hv1, {==}))
  +hv01 = K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), v0, False{}), El.Eval.vals(Hp.Cx.ds(x), v1, False{}), hv0, hv1)
  +h12 = AE.sxpe.ge12(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), hge)
  +hne = AE.sxpe.ne0(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), AE.sxpe.ge12(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), hge))
  AE.sxpe.prim.s(U32.to_nat(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255)), Hp.Cx.ds(x), hk, SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, True{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)), sxpp.pm(x, meta, extra, m0, ctx, hk, c3, hne), h12,
    +b => +bq => +hb => +ht => +hs =>
      XR.xr.eroom.dup(L, e, bd, her, SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, True{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)), ea => eb =>
        sxpp.p2.law2(tail, x, meta, extra, nregs, ctx, hk, T, r0, r1, dst, nr, s, st, os, p_args, rs_caller, sp, fs, bd, loop_in, st1, L2, v0, v1,
          h0l, hep, sxpp.pm(x, meta, extra, m0, ctx, hk, c2, hne), hv01, hh,
          sxpp.law_in.c(Hp.Cx.ds(x), T, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), SS.CallTerm(hk, [El.Arg{qa2, v0}, El.Arg{qb2, v1}]), bd,
            sxpp.call_eq.db(Hp.Cx.ds(x), hk, b, 2n, bq, [El.Arg{qa2, v0}, El.Arg{qb2, v1}], [Bk.Quan.Q1{}, Bk.Quan.Q1{}], hb, hs, {==}, hDA, hAV), hst, tb),
          hmem, SE.se.op.ctx_ok_frame(x, meta, extra, m0, Lg.St.cells(st1), ctx, him, hag01, c1), hpar, hregs,
          mk1, (dc2, (dc3, SX.sx.kit.decs(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx, ka))),
          sxpp.room.wk(x, Cg.Cg.ctx.arity(ctx), 8n, L2, bd, sxpp.le48(Cg.Cg.ctx.arity(ctx), h4), XR.xr.bd_room.mem(x, st, st1, L, L2, e, bd, 8n, ea, hn8, hm8)),
          sxpp.room.wk(x, 1n, 8n, L2, bd, N.toLe(1n, 8n, {==}), XR.xr.bd_room.mem(x, st, st1, L, L2, e, bd, 8n, eb, hn8, hm8)),
          SX.sx.vm.mp(x, meta, st1, hvm1), SX.sx.vm.rm(x, meta, st1, hvm1), SX.sx.vm.ic(x, meta, st1, hvm1),
          F2, hmem1, E, EP, +st2 => hk2 => SE.se.kept.trans(x, meta, nregs, st, st1, st2, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, hcg0, hkept, hk2),
          hfa, hdst, hown, hnrle, hpar_len, har, hdfw, hdos,
          SX.sx.kit.decs(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx, kdo), SX.sx.kit.decs(Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx, kdp),
          SX.sx.vm.mp(x, meta, st, hvm), SX.sx.vm.rm(x, meta, st, hvm), SX.sx.vm.ic(x, meta, st, hvm))))


# the arg lists of the branch have two items each
def sxpp.p2.sh(
  tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +hk: List<&2, Word(8n)>, +T: Bk.Term, +r0: Nat, +dst: Nat, +nr: Nat, +mr: Nat, +s: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +st1: Cr.Cir.State, +L2: List<&2, U32>, +r1: Nat, +args: List<&2, Cg.Cg.Arg>, +rr: List<&2, Nat>, vargs: List<&2, El.Arg>, +e: Bk.Term,
  +hlv2: {List.length(&2, El.Arg, vargs) == 2n : Nat},
  +hP: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hdf: {SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +hnr0: {Nat.is_le(nr, r0) == True{} : Bool}, +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +hnr1: {Nat.is_le(nr, r1) == True{} : Bool}, +hr1: {Nat.is_lt(r1, nregs) == True{} : Bool},
  +hb: {Nat.is_eq(List.length(&2, Nat, Con{r0, Con{r1, rr}}), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Con{r1, rr}}, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  +hl2: {List.length(&2, Cg.Cg.Arg, args) == 2n : Nat},
  +hq: {Cg.Cg.args_qmask(args, 0n, 0) == 3 : U32},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), T, SS.CallTerm(hk, vargs), bd), SS.Eval.stuck(Hp.Cx.ds(x), T) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  tb: SS.TermBound(Hp.Cx.ds(x), T, bd),
  her: SS.ERoom(L, e, bd), +hn8: N.Le(8n, Nat.mul(4n, Pg.Term.size(e))),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  kp: SX.sx.Kit(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx) & SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), x, meta, extra, m0, ctx),
  +hge: {U32.is_ge(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 12) == True{} : Bool},
  +hep: {Cg.Cg.emit_prim2(ctx, SS.OwnItems.regs(os), U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), r0, r1, dst) == Some{s} : Maybe<&2, Cr.Cir.Stmt>}
) -> SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, True{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)):
  match rr vargs:
    case _ Nil{}:
      BSG.bsg.z_s(1n, SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, True{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)), hlv2)
    case _ Con{_, Nil{}}:
      BSG.bsg.z_s(0n, SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, True{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)), BSG.bsg.sinj(0n, 1n, hlv2))
    case _ Con{_, Con{_, Con{_, +r}}}:
      BSG.bsg.s_z(List.length(&2, El.Arg, r), SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, True{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)),
        BSG.bsg.sinj(1n+List.length(&2, El.Arg, r), 0n, BSG.bsg.sinj(2n+List.length(&2, El.Arg, r), 1n, hlv2)))
    case Con{+ra, +r2} Con{+a, Con{+b, Nil{}}}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, True{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)), K.bool.and_l(Nat.is_eq(List.length(&2, Nat, Con{r0, Con{r1, Con{ra, r2}}}), List.length(&2, El.Arg, [a, b])), SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Con{r1, Con{ra, r2}}}, [a, b]), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), K.bool.and_l(Nat.is_eq(List.length(&2, Nat, Con{r0, Con{r1, Con{ra, r2}}}), List.length(&2, El.Arg, [a, b])) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Con{r1, Con{ra, r2}}}, [a, b]), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), K.bool.and_l(Nat.is_eq(List.length(&2, Nat, Con{r0, Con{r1, Con{ra, r2}}}), List.length(&2, El.Arg, [a, b])) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Con{r1, Con{ra, r2}}}, [a, b]), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)), hb))))
    case Nil{} Con{El.Arg{+qa2, +v0}, Con{El.Arg{+qb2, +v1}, Nil{}}}:
      (ka, kb) = kp
      sxpp.p2.core(tail, x, meta, extra, nregs, m0, ctx, hk, T, r0, dst, nr, mr, s, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
        st1, L2, r1, qa2, v0, qb2, v1, e, hP, hdf, hnr0, hr0, hfa, hz, hnr1, hr1,
        K.bool.and_r(Nat.is_eq(List.length(&2, Nat, Con{r0, Con{r1, Nil{}}}), List.length(&2, El.Arg, [El.Arg{qa2, v0}, El.Arg{qb2, v1}])), SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Con{r1, Nil{}}}, [El.Arg{qa2, v0}, El.Arg{qb2, v1}]), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), K.bool.and_l(Nat.is_eq(List.length(&2, Nat, Con{r0, Con{r1, Nil{}}}), List.length(&2, El.Arg, [El.Arg{qa2, v0}, El.Arg{qb2, v1}])) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Con{r1, Nil{}}}, [El.Arg{qa2, v0}, El.Arg{qb2, v1}]), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), K.bool.and_l(Nat.is_eq(List.length(&2, Nat, Con{r0, Con{r1, Nil{}}}), List.length(&2, El.Arg, [El.Arg{qa2, v0}, El.Arg{qb2, v1}])) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Con{r1, Nil{}}}, [El.Arg{qa2, v0}, El.Arg{qb2, v1}]), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)), hb))),
        K.bool.and_r(Nat.is_eq(List.length(&2, Nat, Con{r0, Con{r1, Nil{}}}), List.length(&2, El.Arg, [El.Arg{qa2, v0}, El.Arg{qb2, v1}])) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Con{r1, Nil{}}}, [El.Arg{qa2, v0}, El.Arg{qb2, v1}]), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), K.bool.and_l(Nat.is_eq(List.length(&2, Nat, Con{r0, Con{r1, Nil{}}}), List.length(&2, El.Arg, [El.Arg{qa2, v0}, El.Arg{qb2, v1}])) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Con{r1, Nil{}}}, [El.Arg{qa2, v0}, El.Arg{qb2, v1}]), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)), hb)),
        K.bool.and_r(Nat.is_eq(List.length(&2, Nat, Con{r0, Con{r1, Nil{}}}), List.length(&2, El.Arg, [El.Arg{qa2, v0}, El.Arg{qb2, v1}])) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Con{r1, Nil{}}}, [El.Arg{qa2, v0}, El.Arg{qb2, v1}]), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)), hb),
        hkept, sxpp.va2(args, Hp.Cx.ds(x), qa2, v0, qb2, v1, hl2, hv, hq), hst, tb, her, hn8, kk, ka,
        SX.sx.kit.split(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx, kb), hge, hep)


# finish_val's out, read back into the branch's goal
def sxpp.p2.t2(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +r0: Nat, +r1: Nat, +rr: List<&2, Nat>, +dst: Nat, +nr: Nat, +nr2: Nat, +mra: Nat, +cfa: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hP: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hdf: {SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +hnr0: {Nat.is_le(nr, r0) == True{} : Bool}, +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +hnr1: {Nat.is_le(nr, r1) == True{} : Bool}, +hr1: {Nat.is_lt(r1, nregs) == True{} : Bool},
  +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +L2: List<&2, U32>, +vargs: List<&2, El.Arg>,
  +hlv2: {List.length(&2, El.Arg, vargs) == 2n : Nat},
  +hb: {Nat.is_eq(List.length(&2, Nat, Con{r0, Con{r1, rr}}), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Con{r1, rr}}, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  +hl2: {List.length(&2, Cg.Cg.Arg, args) == 2n : Nat},
  +hq: {Cg.Cg.args_qmask(args, 0n, 0) == 3 : U32},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), SS.CallTerm(hk, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  kp: SX.sx.Kit(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx) & SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), x, meta, extra, m0, ctx),
  +hge: {U32.is_ge(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 12) == True{} : Bool},
  +s: Cr.Cir.Stmt,
  +hep: {Cg.Cg.emit_prim2(ctx, SS.OwnItems.regs(os), U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), r0, r1, dst) == Some{s} : Maybe<&2, Cr.Cir.Stmt>},
  +hfv: {Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst, Cg.Cg.Out{s, Cg.Cg.nat_max(nr2, 1n+dst), 0, True{}, False{}, False{}, False{}}) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>}
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  +E1 = sxpp.fv.s(tail, Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst, s, Cg.Cg.nat_max(nr2, 1n+dst), sb, mrb, dpb, cfb, ueb, ulb, hntb, hfv)
  +Ecf = sxpp.fv.cf(tail, Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst, s, Cg.Cg.nat_max(nr2, 1n+dst), sb, mrb, dpb, cfb, ueb, ulb, hntb, hfv)
  +Eul = sxpp.fv.ul(tail, Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst, s, Cg.Cg.nat_max(nr2, 1n+dst), sb, mrb, dpb, cfb, ueb, ulb, hntb, hfv)
  +Eor : {True{} == Bool.or(cfa, cfb) : Bool} =
    (%Ecf : {True{} == Bool.or(cfa, _) : Bool}; Equal.sym(Bool, Bool.or(cfa, True{}), True{}, K.bool.or_r(cfa, True{}, {==})))
  (%E1 : SS.Exec(x, bd, R.Funcs(extra), _, st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2));
    (%Eul : SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, _,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2));
      (%Eor : SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(True{}, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)), s), st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, _, False{},
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2));
        sxpp.p2.sh(tail, x, meta, extra, nregs, m0, ctx, hk, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), r0, dst, nr, Cg.Cg.nat_max(mra, mrb), s, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
          st1, L2, r1, args, rr, vargs, Bk.Term.App{aq, af, ax}, hlv2, hP, hdf, hnr0, hr0, hfa, hz, hnr1, hr1, hb, hkept, hv, hl2, hq, hst, tb, her, sxpp.le8(aq, af, ax), kk, kp, hge, hep))))


def sxpp.br.p2(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +r0: Nat, +r1: Nat, +rr: List<&2, Nat>, +dst: Nat, +nr: Nat, +nr2: Nat, +mra: Nat, +cfa: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hrr: {SS.RegsInRange(Con{r0, Con{r1, rr}}, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +L2: List<&2, U32>, +vargs: List<&2, El.Arg>,
  +hb: {Nat.is_eq(List.length(&2, Nat, Con{r0, Con{r1, rr}}), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Con{r1, rr}}, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), SS.CallTerm(hk, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  kd: SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))), x, meta, extra, m0, ctx),
  +hp1: {U32.is_ne(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 0) && U32.is_le(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 11) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 1) == False{} : Bool},
  +hp2: {U32.is_ge(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 12) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 2n) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 3) == True{} : Bool},
  +hmo: {Cg.Cg.ref_call.prim(False{}, True{}, Con{r0, Con{r1, rr}}, tail, ctx, SS.OwnItems.regs(os), hk, U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), List.length(&2, Cg.Cg.Arg, args), Cg.Cg.args_qmask(args, 0n, 0), args, dst, nr2) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>}
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  +hP = K.bool.and_l(SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os), hpre)
  +hdf = K.bool.and_r(SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os), hpre)
  +RR = SS.RegsInRange(Con{r0, Con{r1, rr}}, nr, nr2) && Nat.is_le(nr, nr2)
  +hrin = K.bool.and_l(SS.RegsInRange(Con{r0, Con{r1, rr}}, nr, nr2), Nat.is_le(nr, nr2), K.bool.and_l(RR, Nat.is_le(nr2, mra), hrr))
  +h2m = K.bool.and_r(RR, Nat.is_le(nr2, mra), hrr)
  +hra = K.bool.and_l(Nat.is_le(nr, r0) && Nat.is_lt(r0, nr2), SS.RegsInRange(Con{r1, rr}, nr, nr2), hrin)
  +hrb = K.bool.and_l(Nat.is_le(nr, r1) && Nat.is_lt(r1, nr2), SS.RegsInRange(rr, nr, nr2), K.bool.and_r(Nat.is_le(nr, r0) && Nat.is_lt(r0, nr2), SS.RegsInRange(Con{r1, rr}, nr, nr2), hrin))
  +hnr0 = K.bool.and_l(Nat.is_le(nr, r0), Nat.is_lt(r0, nr2), hra)
  +hr02 = K.bool.and_r(Nat.is_le(nr, r0), Nat.is_lt(r0, nr2), hra)
  +hnr1 = K.bool.and_l(Nat.is_le(nr, r1), Nat.is_lt(r1, nr2), hrb)
  +hr12 = K.bool.and_r(Nat.is_le(nr, r1), Nat.is_lt(r1, nr2), hrb)
  +hmr = SX.sx.pp.mr(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +h2n = SE.se.nat_le_trans(nr2, mra, nregs, h2m, SE.se.nat_max_le_l(mra, mrb, nregs, hmr))
  +hr0 = SE.se.nat_lt_via(r0, nr2, nregs, hr02, h2n)
  +hr1 = SE.se.nat_lt_via(r1, nr2, nregs, hr12, h2n)
  +h2 = K.bool.and_l(U32.is_ge(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 12) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 2n), U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 3), hp2)
  +hge = K.bool.and_l(U32.is_ge(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 12), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 2n), h2)
  +hl2 = TG.tg5.nat_eq_ok(List.length(&2, Cg.Cg.Arg, args), 2n, K.bool.and_r(U32.is_ge(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 12), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 2n), h2))
  +hq = SE.se.u32_eq_ok(Cg.Cg.args_qmask(args, 0n, 0), 3, K.bool.and_r(U32.is_ge(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 12) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 2n), U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 3), hp2))
  +hlv2 = Equal.trans(Nat, List.length(&2, El.Arg, vargs), List.length(&2, Cg.Cg.Arg, args), 2n, Equal.sym(Nat, List.length(&2, Cg.Cg.Arg, args), List.length(&2, El.Arg, vargs), sxpp.va.len(args, vargs, Hp.Cx.ds(x), hv)), hl2)
  sxpp.bind(Cg.Cg.emit_prim2(ctx, SS.OwnItems.regs(os), U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), r0, r1, dst),
    sv => Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst, Cg.Cg.Out{sv, Cg.Cg.nat_max(nr2, 1n+dst), 0, True{}, False{}, False{}, False{}}),
    Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}, hmo, SS.Exec(x, bd, R.Funcs(extra), sb, st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)),
    +s => +hep => +hfv =>
      sxpp.p2.t2(x, meta, extra, nregs, m0, ctx, tail, aq, af, ax, hk, args, r0, r1, rr, dst, nr, nr2, mra, cfa,
        sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
        hP, hdf, hnr0, hr0, hnr1, hr1, st1, hfa, hz, L2, vargs, hlv2, hb, hkept, hv, hl2, hq, hst, tb, her, kk,
        SX.sx.kit.split(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), x, meta, extra, m0, ctx, kd), hge, s, hep, hfv))
